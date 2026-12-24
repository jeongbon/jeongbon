import Jeongbon.Lib.AbiVals
import Jeongbon.Lib.Realloc
import Jeongbon.Assemble.CompFns

/-!
# 실제 할당자로 값 옮기기 (무신뢰, design.md 8.12.1의 1)

`heap_mover`·`heap_arena`: 크기 등급 할당자(`World`)와 `cabi_realloc`의 계약이 `Arena`와 `Mover`를 채운다.
`export_of`: 성분 export의 의무에서 값 변환이 사라지고, 코어 함수의 계약과 `ArgsAt`·`ResAt`만 남는다.
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-- 자리의 목록이 쥔 블록 (주소, 등급). 크기 0의 자리는 블록이 아니다. -/
def blk : Blks → List (Nat × Nat)
  | [] => []
  | b :: L => bk b.1 b.2 (blk L)

theorem blk_app : ∀ (A B : Blks), blk (A ++ B) = blk A ++ blk B
  | [], _ => rfl
  | a :: A, B => by simp only [List.cons_append, blk, blk_app A B, bk_app]
theorem blk_mem : ∀ {L : Blks} {b : Nat × Nat}, b ∈ L → b.2 ≠ 0 → (b.1, cls b.2) ∈ blk L
  | a :: L, b, h, h0 => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [blk, bk, h0]
    · have := blk_mem h h0; unfold blk bk; split
      · exact this
      · exact List.mem_cons_of_mem _ this
theorem blk_of : ∀ {L : Blks} {b : Nat × Nat}, b ∈ blk L → ∃ n, (b.1, n) ∈ L ∧ n ≠ 0 ∧ b.2 = cls n
  | a :: L, b, h => by
    unfold blk bk at h
    split at h
    · obtain ⟨n, h1, h2⟩ := blk_of h; exact ⟨n, List.mem_cons_of_mem _ h1, h2⟩
    · rename_i h0
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a.2, by simp, h0, rfl⟩
      · obtain ⟨n, h1, h2⟩ := blk_of h; exact ⟨n, List.mem_cons_of_mem _ h1, h2⟩
theorem blk_perm {A B : Blks} (h : A.Perm B) : (blk A).Perm (blk B) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact bk_perm ih
  | swap x y l => unfold blk; unfold blk; unfold bk; split <;> split <;> first | exact .refl _ | exact .swap ..
  | trans _ _ h1 h2 => exact h1.trans h2

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL} {fs : List funcinst} {m : moduleinst} {g : Option val}

/-- 값의 자리 `L`이 살아 있고, 나머지 블록 `L0`과 정적 자리는 `s0` 때 그대로이다 -/
structure Heap (H : HL) (fs : List funcinst) (m : moduleinst) (g : Option val) (s0 : store) (L0 : List (Nat × Nat)) (s : store) (L : Blks) : Prop where
  w : World H fs m s (blk L ++ L0) g
  z : ∀ b ∈ L, b.2 = 0 → b.1 ≤ 8
  e : Eff m s0 s (Kept H L0)

variable {s0 : store} {L0 : List (Nat × Nat)}

theorem Heap.start {s : store} (h : World H fs m s L0 g) : Heap H fs m g s L0 s [] := ⟨h, fun _ h => (by cases h), .refl h.mem⟩

theorem Heap.perm {s : store} {L L' : Blks} (h : Heap H fs m g s0 L0 s L) (hp : L.Perm L') : Heap H fs m g s0 L0 s L' :=
  ⟨h.w.perm ((blk_perm hp).append_right _), fun b hb => h.z b (hp.mem_iff.mpr hb), h.e⟩

theorem Heap.bnd {s : store} {L : Blks} (h : Heap H fs m g s0 L0 s L) {b : Nat × Nat} (hb : b ∈ L) (h0 : b.2 ≠ 0) :
    H.lo ≤ b.1 ∧ b.1 + 2 ^ cls b.2 ≤ mlen s m ∧ b.2 ≤ 2 ^ cls b.2 := by
  have := h.w.ai.nonzero (List.mem_append_left _ (blk_mem hb h0))
  exact ⟨this.1, this.2.1, le_cls _⟩

theorem Heap.inb {s : store} {L : Blks} (h : Heap H fs m g s0 L0 s L) {b : Nat × Nat} (hb : b ∈ L) : b.1 + b.2 ≤ mlen s m := by
  by_cases h0 : b.2 = 0
  · have := h.z b hb h0; have := h.w.lo; have := H.h2; omega
  · have := h.bnd hb h0; omega

/-- 값의 자리 안의 주소는 다른 할당이 지킨다 -/
theorem Heap.kept {s : store} {L : Blks} (h : Heap H fs m g s0 L0 s L) {b : Nat × Nat} (hb : b ∈ L) {a : Nat} (h1 : b.1 ≤ a) (h2 : a < b.1 + b.2) : Kept H (blk L ++ L0) a := by
  have h0 : b.2 ≠ 0 := by omega
  obtain ⟨h3, h4, h5⟩ := h.bnd hb h0
  have := H.h1; have := H.h2
  exact ⟨by unfold Meta; omega, .inr ⟨_, List.mem_append_left _ (blk_mem hb h0), h1, by dsimp only; omega⟩⟩

theorem Heap.sep {s : store} : ∀ {L : Blks}, Heap H fs m g s0 L0 s L → L.Pairwise Apart
  | [], _ => .nil
  | a :: L, h => by
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ?_⟩
    · by_cases ha : a.2 = 0
      · exact .inr (.inr (.inl ha))
      by_cases hb0 : b.2 = 0
      · exact .inr (.inr (.inr hb0))
      have hw := h.w; unfold blk bk at hw; rw [if_neg ha] at hw
      obtain ⟨F, hF⟩ := hw.ai
      have hs := (List.pairwise_cons.mp hF.sepL).1 _ (List.mem_append_left _ (blk_mem hb hb0))
      have := le_cls a.2; have := le_cls b.2
      unfold Sep at hs; unfold Apart; simp only at *; omega
    · have hw := h.w; unfold blk bk at hw
      split at hw
      · exact Heap.sep ⟨hw, fun b hb => h.z b (by simp [hb]), h.e⟩
      · have : ∀ {l : Blks}, (blk l ++ L0).Pairwise (fun a b => Sep a.1 a.2 b.1 b.2) → l.Pairwise Apart := by
          intro l
          induction l with
          | nil => intro _; exact .nil
          | cons c l ih =>
            intro hp
            unfold blk bk at hp
            split at hp <;> rename_i hc
            · exact List.pairwise_cons.mpr ⟨fun b _ => .inr (.inr (.inl hc)), ih hp⟩
            · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih (List.pairwise_cons.mp hp).2⟩
              by_cases hb0 : b.2 = 0
              · exact .inr (.inr (.inr hb0))
              have hs := (List.pairwise_cons.mp hp).1 _ (List.mem_append_left _ (blk_mem hb hb0))
              have := le_cls c.2; have := le_cls b.2
              unfold Sep at hs; unfold Apart; simp only at *; omega
        obtain ⟨F, hF⟩ := hw.ai
        exact this (List.pairwise_cons.mp hF.sepL).2

theorem Heap.put {s : store} {L : Blks} (h : Heap H fs m g s0 L0 s L) {b : Nat × Nat} (hb : b ∈ L) {a : Nat} {bs : List byte} (h1 : b.1 ≤ a) (h2 : a + bs.length ≤ b.1 + b.2) :
    Heap H fs m g s0 L0 (smemSet s m x0 a bs) L := by
  have hin := h.inb hb
  by_cases h0 : bs.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h0; rw [smemSet_nil]; exact h
  have h0 : b.2 ≠ 0 := by omega
  obtain ⟨h3, h4, h5⟩ := h.bnd hb h0
  refine ⟨h.w.setIn (List.mem_append_left _ (blk_mem hb h0)) ⟨h1, by omega⟩, h.z, h.e.trans' (Eff.set h.w.mem a bs (by omega)) fun x hx => ⟨hx, ?_⟩⟩
  have := hx.sepAll h.w _ (blk_mem hb h0)
  simp only at this; omega

theorem win_of_eff {s s' : store} {P : Nat → Prop} (he : Eff m s s' P) {p n : Nat} (hb : p + n ≤ mlen s m) (hP : ∀ a, p ≤ a → a < p + n → P a) : Win (membytes s m) (membytes s' m) p n := by
  intro a h1 h2
  unfold membytes
  rw [List.getElem?_map, List.getElem?_map, he.same a (by omega) (hP a h1 h2)]

/-- `cabi_realloc`의 계약을 지금의 할당자에 댄다 -/
structure ReOk (K : Contracts) (cn : Canon) (T : Prop) (H : HL) (fs : List funcinst) (m : moduleinst) (g : Option val) : Prop where
  mem0 : m.MEMS[0]? = some 0
  cmem : cn.cx.mem = 0
  m64 : cn.cx.mem64 = false
  call : ∃ f, cn.realloc = some f ∧ f ∈ K.names ∧ ∀ s args o os al n L, reallocPre H fs m o os al n L g s args → K.pre f T s args ∧
    ∀ s' vs, K.post f s args s' vs → ∀ L, reallocPre H fs m o os al n L g s args → reallocPost H fs m o os al n L g s args s' vs

variable {K : Contracts} {cn : Canon} {T : Prop}

theorem Al.dvd8 {a : Nat} (h : Al a) : a ∣ 8 := by rcases h with rfl | rfl | rfl | rfl <;> decide

theorem heap_mover (R : ReOk K cn T H fs m g) : Mover K cn T m (Heap H fs m g s0 L0) := by
  intro s L o os al ns Q w ha h
  obtain ⟨f, r1, r2, r3⟩ := R.call
  have ps : cn.cx.ptrSize = 4 := by unfold Opts.ptrSize; rw [R.m64]; rfl
  rw [ps] at h
  unfold reallocate
  rw [R.cmem]
  refine ⟨f, r1, r2, ?_⟩
  simp only [R.m64, Bool.false_eq_true, if_false]
  intro vs hv
  obtain ⟨_, a1, rfl, hv1⟩ := carries_cons hv
  obtain ⟨_, a2, rfl, hv2⟩ := carries_cons hv1
  obtain ⟨_, a3, rfl, hv3⟩ := carries_cons hv2
  obtain ⟨_, a4, rfl, hv4⟩ := carries_cons hv3
  obtain rfl := carries_nil hv4
  have hpre : reallocPre H fs m o os al ns (blk L ++ L0) g s [i32c o, i32c os, i32c al, i32c ns] := ⟨rfl, a1, a2, a3, a4, by rw [bk_app]; exact w.w⟩
  refine ⟨(r3 _ _ _ _ _ _ _ hpre).1, fun s' vs' hp => ?_⟩
  obtain ⟨p, rfl, b1, b2, b3, b4, b5, b6⟩ := (r3 _ _ _ _ _ _ _ hpre).2 s' vs' hp _ hpre
  have hd : al ∣ p := by
    by_cases h0 : ns = 0
    · rw [b4 h0]; exact Nat.dvd_refl _
    · rw [bk, if_neg h0] at b3
      exact Nat.dvd_trans ha.dvd8 (b3.ai.al8 (List.mem_cons_self ..))
  have h8 : al ≤ 8 := Nat.le_of_dvd (by decide) ha.dvd8
  have w' : Heap H fs m g s0 L0 s' ((p, ns) :: L) := by
    refine ⟨by show World H fs m s' (bk p ns (blk L) ++ L0) g; rw [← bk_app]; exact b3, fun b hb h0 => ?_, w.e.trans' b2 fun a h => ⟨h, h.1, ?_⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · rw [b4 h0]; exact h8
      · exact w.z b (by simp [hb]) h0
    · exact h.2.imp_right fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_right _ hc, h⟩
  have hb := w'.inb (b := (p, ns)) (by simp)
  refine ⟨p, rfl, b1, vwp_bind (vwp_rbind (vwp_bind (vwp_trapIf (fun h => absurd (alignTo_self ha.pos hd).symm h) fun _ => ?_)))⟩
  refine vwp_size R.mem0 (vwp_rbind (vwp_bind (vwp_trapIf (fun h => absurd hb (Nat.not_le.mpr h)) fun _ => vwp_ret (h p s' w' hd b1 ?_ b2.len ?_ ?_))))
  · by_cases h0 : ns = 0
    · omega
    · have := (b5 h0).1; omega
  · have wL : Heap H fs m g s' L0 s' L := by
      refine ⟨?_, fun b hb => w.z b (by simp [hb]), .refl b2.mem⟩
      have := b3
      unfold bk at this; split at this
      · exact this
      · exact ⟨this.funcs, this.glob, this.mem, by
          obtain ⟨F, hF⟩ := this.ai
          exact ⟨F, { hF with
            rng := fun p c hb => hF.rng p c (hb.imp_left (List.mem_cons_of_mem _))
            al := fun p c hb => hF.al p c (hb.imp_left (List.mem_cons_of_mem _))
            sepL := (List.pairwise_cons.mp hF.sepL).2
            sepLF := fun p c p' c' hb => hF.sepLF p c p' c' (List.mem_cons_of_mem _ hb) }⟩⟩
    exact fun b hb => win_of_eff b2 (w.inb (by simp [hb])) fun a h1 h2 => wL.kept hb h1 h2
  · intro i h1 h2
    have := b6 i (by omega)
    unfold membytes; rw [List.getElem?_map, List.getElem?_map, this]
/-- **실제 할당자가 `Arena`를 채운다** -/
theorem heap_arena (R : ReOk K cn T H fs m g) : Arena K cn T m (Heap H fs m g s0 L0) where
  mem0 := R.mem0
  cmem := R.cmem
  sep w := w.sep
  inb w hb := w.inb hb
  perm w hp := w.perm hp
  put w hb h1 h2 := w.put hb h1 (by simpa using h2)
  alloc {s L al ns Q} w ha h := by
    refine heap_mover R (s := s) (L := L) (o := 0) (os := 0) ⟨by rw [blk, bk, if_pos rfl]; exact w.w, fun b hb h0 => ?_, w.e⟩ ha fun r s' h1 h2 h3 h4 h5 h6 _ => h r s' h1 h2 h3 h4 h5 h6
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.zero_le _
    · exact w.z b hb h0

/-- `cabi_realloc`의 계약: 보조 변수는 옛 자리, 크기, 정렬, 새 크기, 나머지 블록이다 -/
def reFn (H : HL) (fs : List funcinst) (m : moduleinst) (g : Option val) (nm : String) : CFn where
  name := nm
  ι := Nat × Nat × Nat × Nat × List (Nat × Nat)
  pre i := reallocPre H fs m i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 g
  post i := reallocPost H fs m i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 g
  num h h' := by obtain ⟨p, rfl, -, he, -⟩ := h'; exact ⟨rfl, he.funcs⟩

theorem ReOk.of {Fs : List CFn} {nm : String} (hf : reFn H fs m g nm ∈ Fs) (mem0 : m.MEMS[0]? = some 0) (cmem : cn.cx.mem = 0) (m64 : cn.cx.mem64 = false)
    (hr : cn.realloc = some nm) (hT : T) : ReOk (.of Fs) cn T H fs m g :=
  ⟨mem0, cmem, m64, nm, hr, of_mem hf, fun _ _ o os al n L h => ⟨of_pre hf (fun _ => hT) (i := (o, os, al, n, L)) h, fun _ _ hp L h => of_post hf (i := (o, os, al, n, L)) h hp⟩⟩

/-! ## 성분 export의 의무 -/

theorem flatN_lift {ex : Export} {tk : Nat} (h : ex.canon.cx.async_ = false) :
    let cx : Opts := { ex.canon.cx with direction := .lift, scope := tk }
    (flattenFunctype cx ex.ft).params = flatN cx.reverseDirection MAX_FLAT_PARAMS ex.ft.params ∧ (flattenFunctype cx ex.ft).results = flatN cx MAX_FLAT_RESULTS ex.ft.result := by
  dsimp only
  unfold flattenFunctype flatN
  dsimp only
  rw [h]
  simp only [Bool.not_false, if_true]
  split <;> exact ⟨rfl, rfl⟩

/-- **성분 export의 일반 정리**: 값의 타입이 무엇이든 값 변환은 끝나 있다. 남는 것은 코어 함수의 계약이
놓인 인자(`ArgsAt`)에서 놓인 결과(`ResAt`)를 만든다는 것이다. `Inv`는 쉬는 동안의 불변식이고 다른 할당에 그대로다. -/
theorem export_of {C : CompSpec} {nm : String} {ex : Export} {Inv : C.A → List (Nat × Nat) → store → Prop}
    (hs1 : ex.ft.async_ = false) (hs2 : ex.canon.cx.async_ = false) (hp : PlainTs ex.ft.params)
    (hr : ∀ a args, C.req a nm args → ReOk K ex.canon (C.mayTrap a nm args) H fs m g)
    (hI : ∀ {a L s s'}, Inv a L s → World H fs m s L g → Eff m s s' (Kept H L) → Inv a L s')
    (hc : ex.core ∈ K.names)
    (hb : ∀ a args s L L0 flat vs tk, C.req a nm args → FitsL AnyH ex.ft.params args → World H fs m s (blk L ++ L0) g → Inv a L0 s →
      let cx : Opts := { ex.canon.cx with direction := .lift, scope := tk }
      ArgsAt cx.reverseDirection MAX_FLAT_PARAMS (membytes s m) ex.ft.params ((flatN cx.reverseDirection MAX_FLAT_PARAMS ex.ft.params).zip flat) args L →
      CarriesAll ((flatN cx.reverseDirection MAX_FLAT_PARAMS ex.ft.params).zip flat) vs → K.pre ex.core (C.mayTrap a nm args) s vs ∧
      ∀ s2 vs' rs, K.post ex.core s vs s2 vs' → coreResults vs' = some rs →
        ∃ res Lr e, ResAt cx MAX_FLAT_RESULTS (membytes s2 m) e ex.ft.result ((flatN cx MAX_FLAT_RESULTS ex.ft.result).zip rs) res Lr ∧ (C.mayTrap a nm args ∨ SmallB Lr) ∧
          ∀ ws, SameL res ws → C.ok a nm args ws ∧
            match ex.canon.postReturn with
            | none => ∃ L, World H fs m s2 L g ∧ Inv (C.next a nm args ws) L s2
            | some pr => pr ∈ K.names ∧ ∀ vs, CarriesAll ((flatN cx MAX_FLAT_RESULTS ex.ft.result).zip rs) vs → K.pre pr False s2 vs ∧
                ∀ s4 vs' rs', K.post pr s2 vs s4 vs' → coreResults vs' = some rs' → ∃ L, World H fs m s4 L g ∧ Inv (C.next a nm args ws) L s4) :
    ExportOkC C K (fun a s => ∃ L, World H fs m s L g ∧ Inv a L s) nm ex := by
  refine ⟨hs1, hs2, ?_⟩
  rintro a args s hs ⟨L0, hw, hi⟩ hreq hg tk
  have R := hr a args hreq
  obtain ⟨e1, e2⟩ := flatN_lift (ex := ex) (tk := tk) hs2
  dsimp only at e1 e2 ⊢
  rw [e1, e2]
  have hfit := given_fits hg hp
  refine vwp_mono ?_ (lower_vals (cx := Opts.reverseDirection { ex.canon.cx with direction := .lift, scope := tk }) (heap_arena (s0 := s) (L0 := L0) R) ⟨R.cmem, rfl⟩ (fun _ _ => .inr (heap_mover R)) hp hfit (Heap.start hw))
  rintro flat s1 ⟨L, w1, -, -, -, h1⟩
  rw [List.append_nil] at w1
  refine ⟨hc, fun vs hv => ?_⟩
  obtain ⟨h2, h3⟩ := hb a args s1 L L0 flat vs tk hreq hfit w1.w (hI hi hw w1.e) h1 hv
  refine ⟨h2, fun s2 vs' rs hpost hrs => ?_⟩
  obtain ⟨res, Lr, e, h4, h5, h6⟩ := h3 s2 vs' rs hpost hrs
  exact lift_vals (cx := { ex.canon.cx with direction := .lift, scope := tk }) R.mem0 R.cmem h4 h5 fun ws hws => h6 ws hws

/-! ## 놓인 값과 메모리 읽기 -/

theorem intAt4 {s : store} {p x : Nat} : IntAt (membytes s m) p 4 x ↔ p + 4 ≤ mlen s m ∧ sld32 s m x0 p = x := by
  unfold IntAt; rw [membytes_len]
  refine and_congr_right fun h => ?_
  rw [membytes_txt h, fromBytes_txt h]

/-- 네 바이트로 쓴 작은 수는 첫 바이트에서도 그 수이다 (꼬리표) -/
theorem intAt1 {s : store} {p x : Nat} (h : p + 4 ≤ mlen s m) (hv : sld32 s m x0 p = x) (hx : x < 256) : IntAt (membytes s m) p 1 x := by
  refine ⟨by rw [membytes_len]; omega, ?_⟩
  have h4 := (intAt4 (m := m)).mpr ⟨h, hv⟩
  have h4 := h4.2
  have hl : p < (membytes s m).length := by rw [membytes_len]; omega
  rw [List.drop_eq_getElem_cons hl] at h4 ⊢
  simp only [List.take_succ_cons, List.take_zero, fromBytes] at h4 ⊢
  omega

/-- `utf8`로 놓인 글 -/
theorem strAt8 {cx : Opts} (hc : cx.stringEncoding = .utf8) {s : store} {q n b : Nat} {str : String} :
    StrAt cx (membytes s m) q n str b ↔ q + n ≤ mlen s m ∧ b = n ∧ txt s m q n = utf8Encode str := by
  unfold StrAt; rw [hc, membytes_len]; dsimp only
  constructor
  · rintro ⟨h, rfl, h2⟩; exact ⟨h, rfl, by rw [← membytes_txt h]; exact h2⟩
  · rintro ⟨h, rfl, h2⟩; exact ⟨h, rfl, by rw [membytes_txt h]; exact h2⟩
end
end Jeongbon.Lib
