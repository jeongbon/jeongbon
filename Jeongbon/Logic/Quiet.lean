import Jeongbon.Logic.Create

/-!
# 조용한 스텝과 인스턴스화 스텝 (무신뢰, design.md 8.6)

- `stepW_quiet`: 공유 메모리 데이터 동작이 없는 스텝(호출, 반환, trap, 준비 끝, 깨우기). 주인은 앎을 얻거나 칸과 고스트를 버린다.
- `stepW_init`: 인스턴스화가 막 만든 공유 메모리를 통째로 갖는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA

theorem memIs_uniq {acts : Nat → Option (Actor × WAct)} {n a k v v' : Nat} (h : MemIs acts n a k v) (h' : MemIs acts n a k v') : v = v' := by
  obtain ⟨j, e, x, h1, h2, h3, h4⟩ := h
  obtain ⟨j', e', x', h1', h2', h3', h4'⟩ := h'
  cases lastWriter_uniq h1 h1'
  rw [h2] at h2'; cases h2'
  rw [h3] at h3'; cases h3'
  rw [h4] at h4'; cases h4'; rfl

section
set_option linter.unusedSectionVars false

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event}

theorem trace_acts (he : trace (upd acts n (some yy)) n = some e) : e.acts = yy.2.mem := by
  obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
  rw [he] at h1; cases h1; exact h2

/-- 동작이 길이 읽기와 대기 큐 동작뿐이다 -/
def QuietA (acts : List Act) : Prop := ∀ x ∈ acts, (∃ a m, x = lenRd a m) ∨ isQueue x = true

theorem quiet_dat (he : trace (upd acts n (some yy)) n = some e) (hq : QuietA yy.2.mem) (a : Nat) : actAt (dataReg a) e = none := by
  cases h : actAt (dataReg a) e with
  | none => rfl
  | some x =>
    obtain ⟨h1, h2, h3⟩ := actAt_spec h
    rw [trace_acts he] at h1
    rcases hq x h1 with ⟨b, m, rfl⟩ | h4
    · simp [lenRd, loc?, lenLoc, dataReg] at h3
    · rw [h2] at h4; cases h4

theorem quiet_len (he : trace (upd acts n (some yy)) n = some e) (hq : QuietA yy.2.mem) (a : Nat) (x : Act) (h : actAt (lenReg a) e = some x) : write x = [] := by
  obtain ⟨h1, h2, h3⟩ := actAt_spec h
  rw [trace_acts he] at h1
  rcases hq x h1 with ⟨b, m, rfl⟩ | h4
  · rfl
  · rw [h2] at h4; cases h4

theorem stepA_quiet (ho : owner yy.1 yy.2 = some t) (he : trace (upd acts n (some yy)) n = some e) (hq : QuietA yy.2.mem) :
    StepA acts n t rs W yy e := by
  refine ⟨ho, he, fun a x0 k h => ?_, fun r b hb hi => ?_, fun z hz => ?_⟩
  · rw [quiet_dat he hq] at h; cases h
  · obtain ⟨h1, h2, h3⟩ := actAt_spec hb
    rw [trace_acts he] at h1
    rcases hq b h1 with ⟨b, m, rfl⟩ | h4
    · simp [lenRd, ord?] at hi
    · rw [h2] at h4; cases h4
  · rcases hq z hz with ⟨b, m, rfl⟩ | h4
    · exact lenOk_lenRd _ _
    · exact lenOk_queue h4

theorem world_self (W : World G) (ι : Nat) : ({ W with ri := upd W.ri ι (W.ri ι), gi := upd W.gi ι (W.gi ι) } : World G) = W := by
  have h1 : upd W.ri ι (W.ri ι) = W.ri := by funext j; simp only [upd]; split <;> simp_all
  have h2 : upd W.gi ι (W.gi ι) = W.gi := by funext j; simp only [upd]; split <;> simp_all
  rw [h1, h2]

theorem upd_unit {A : Type} [RA A] (a : A) : Upd a RA.unit := fun f h => by
  rw [unit_op]; exact valid_op_right _ _ h

/-- 자원을 버리거나 고스트를 갱신해도 함께 유효하다 -/
theorem compat2_set (h : Compat2 rs W) {u : Option Nat} {r' : OwnR G} (hh : Upd (rs u).heap r'.heap) (hg : Upd (rs u).ghost r'.ghost) :
    Compat2 (setR rs u r') W := by
  have := compat2_move h (t := u) (ι := 0) (r' := r') (ri' := W.ri 0) (gi' := W.gi 0) (Upd.frame _ hh) (Upd.frame _ hg)
  rwa [world_self] at this

/-- **조용한 스텝** -/
theorem stepW_quiet (hs : SIw WS acts n rs W) (hA : StepA acts n t rs W yy e) (hq : QuietA yy.2.mem) {r' : OwnR G}
    (hheap : r'.heap = (rs (some t)).heap ∨ r'.heap = RA.unit) (hg : Upd (rs (some t)).ghost r'.ghost)
    (hk : ∀ ι p, r'.know ι = some p → KSrc acts yy rs W t n e none ι p)
    (hws : WS (upd acts n (some yy)) (n + 1) W) :
    StepW WS acts n t rs W yy e none r' W := by
  have hnd := quiet_dat hA.he hq
  have hsub : ∀ c, fr (r'.heap c) ≤ fr ((rs (some t)).heap c) := by
    intro c
    rcases hheap with h | h <;> rw [h]
    · grind
    · have h1 := (fr_nonneg (compat2_h hs.compat (some t) c)).1
      show (0 : Rat) ≤ _; exact h1
  have hnw : ∀ y, ¬ WritesY (upd acts n (some yy)) y n := by
    rintro y ⟨e', x', k, he', hx', -⟩
    rw [hA.he] at he'; cases he'
    rw [hnd] at hx'; cases hx'
  have hnt : ∀ ι, ¬ Tch (upd acts n (some yy)) n W W ι := by
    rintro ι ⟨y, c, hreg, hw | hn⟩
    · exact hnw y hw
    · rw [hreg] at hn; cases hn
  have hsame : ∀ c, r'.heap c = (rs (some t)).heap c ∨ r'.heap c = .none := fun c => by
    rcases hheap with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl
  refine StepW.mk hA.ho hA.he hA.acc hA.fresh hA.len (fun a k M _ hM => .inr ⟨[], by simp, by simp, ?cons⟩)
    hk (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun ι _ => ⟨fun a k q v hq => ⟨q, hq, Rat.le_refl⟩, fun _ _ h => h⟩) (fun ι ht => absurd ht (hnt ι))
    (fun ι y c hreg k hin => ⟨by
      rcases hsame (y.a, k) with h | h
      · rw [h]; exact (hs.excl ι y c hreg k hin).1 _
      · exact h, (hs.excl ι y c hreg k hin).2⟩)
    (compat2_set hs.compat (by rcases hheap with h | h <;> rw [h]; exact Upd.refl _; exact upd_unit _) hg)
    (fun a k q v hq => ?val) (fun ι ht => absurd ht (hnt ι)) hws
  case cons =>
    have h0 : fsum M (fun ι => fr (W.ri ι (a, k))) = 0 := by
      refine fsum_zero fun ι hι => ?_
      exfalso
      rcases hM ι hι with ⟨y, c, b, -, -, hb, -⟩ | ht
      · rw [hnd] at hb; cases hb
      · exact hnt ι ht
    have := hsub (a, k)
    simp only [h0, fsum_nil]; grind
  case val =>
    have hq' : (rs (some t)).heap (a, k) = .own q v := by
      rcases hsame (a, k) with h | h
      · rw [← h]; exact hq
      · rw [hq] at h; cases h
    apply memIs_keep (hs.agree _ a k q v hq')
    rintro ⟨e', he', x', hx', -⟩
    rw [hA.he] at he'; cases he'
    rw [hnd] at hx'; cases hx'

theorem quiet_ws {K : Nat → Meaning G} (hs : SIw (WSof K) acts n rs W) (he : trace (upd acts n (some yy)) n = some e) (hq : QuietA yy.2.mem) :
    WSof K (upd acts n (some yy)) (n + 1) W :=
  wsOf_keep hs.ws he fun ι y c _ x0 k hx => by rw [quiet_dat he hq] at hx; cases hx

/-! ## 인스턴스화 -/

theorem init_spec {s2 : store} {x : Act} (hx : x ∈ initActs emptyStore s2) :
    ∃ a mi, s2.MEMS[a]? = some mi ∧ isShared mi = true ∧
      (x = .WR .INIT (lenLoc a) (.val mi.BYTES.length) false ∨ x = .WR .INIT (dataLoc a 0) (bsv mi.BYTES) false) := by
  simp only [initActs, List.mem_flatMap] at hx
  obtain ⟨a, -, hx⟩ := hx
  split at hx
  · rename_i mi hmi
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨a, mi, hmi, ‹_›, hx⟩
    · cases hx
  · cases hx

theorem init_mem {s2 : store} {a : Nat} {mi : meminst} (h : s2.MEMS[a]? = some mi) (hs : isShared mi = true) :
    Act.WR .INIT (dataLoc a 0) (bsv mi.BYTES) false ∈ initActs emptyStore s2 := by
  simp only [initActs, List.mem_flatMap]
  refine ⟨a, ?_, by simp [h, hs]⟩
  have := (List.getElem?_eq_some_iff.1 h).1
  simpa [emptyStore] using this

/-- 공유 메모리 전부의 온전한 권한 -/
noncomputable def πall (s : store) : Perm := fun c => open Classical in if Shr s c.1 then some 1 else none

theorem init_dat {s2 : store} (hy : yy.2.mem = initActs emptyStore s2) (he : trace (upd acts n (some yy)) n = some e) {a : Nat} (hs : Shr s2 a) :
    ∃ mi, s2.MEMS[a]? = some mi ∧ actAt (dataReg a) e = some (.WR .INIT (dataLoc a 0) (bsv mi.BYTES) false) := by
  unfold Shr at hs
  cases hm : s2.MEMS[a]? with
  | none => rw [hm] at hs; simp at hs
  | some mi =>
    rw [hm] at hs; simp only [Option.any_some] at hs
    refine ⟨mi, rfl, ?_⟩
    have hmem := init_mem hm hs
    cases h : actAt (dataReg a) e with
    | none =>
      unfold actAt at h
      rw [List.find?_eq_none] at h
      have := h _ (by rw [trace_acts he, hy]; exact hmem)
      simp [isQueue, loc?, dataLoc, dataReg] at this
    | some x =>
      obtain ⟨h1, h2, h3⟩ := actAt_spec h
      rw [trace_acts he, hy] at h1
      obtain ⟨b, mi', hb, -, rfl | rfl⟩ := init_spec h1
      · simp [loc?, lenLoc, dataReg] at h3
      · simp [loc?, dataLoc, dataReg] at h3
        subst h3; rw [hm] at hb; cases hb; rfl

theorem big_unit {A X : Type} [RA A] {f : X → A} (h : ∀ x, f x = RA.unit) : ∀ L : List X, big (L.map f) = RA.unit
  | [] => rfl
  | a :: l => by rw [List.map_cons, big, h, big_unit h l, unit_op]

theorem big_one {A : Type} [RA A] {u : Option Nat} {f : Option Nat → A} (hf : ∀ v, v ≠ u → f v = RA.unit) :
    ∀ L : List (Option Nat), L.Nodup → big (L.map f) = RA.unit ∨ big (L.map f) = f u
  | [], _ => .inl rfl
  | v :: l, hL => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hL
    by_cases hv : v = u
    · subst hv
      have : l.map f = l.map fun _ => (RA.unit : A) := List.map_congr_left fun w hw => hf w fun e => h1 (e ▸ hw)
      right; rw [List.map_cons, big, this, big_unit (fun _ => rfl), op_unit]
    · rw [List.map_cons, big, hf v hv, unit_op]; exact big_one hf l h2

theorem compat2_one {W : World G} {u : Option Nat} {r' : OwnR G} (hr : ∀ v, v ≠ u → (rs v).heap = RA.unit ∧ (rs v).ghost = RA.unit)
    (hW : ∀ ι, W.ri ι = RA.unit ∧ W.gi ι = RA.unit) (h1 : RA.valid r'.heap) (h2 : RA.valid r'.ghost) :
    Compat2 (setR rs u r') W := by
  intro L M hL _
  rw [big_unit fun ι => (hW ι).1, big_unit fun ι => (hW ι).2, op_unit, op_unit]
  constructor
  · rcases big_one (u := u) (f := fun v => (setR rs u r' v).heap) (fun v hv => by simp only [setR, hv, ite_false]; exact (hr v hv).1) L hL with h | h <;> rw [h]
    · exact RA.valid_unit
    · simp only [setR, ite_true]; exact h1
  · rcases big_one (u := u) (f := fun v => (setR rs u r' v).ghost) (fun v hv => by simp only [setR, hv, ite_false]; exact (hr v hv).2) L hL with h | h <;> rw [h]
    · exact RA.valid_unit
    · simp only [setR, ite_true]; exact h2

/-- **인스턴스화 스텝** -/
theorem stepW_init {K : Nat → Meaning G} {s2 : store} (hy : yy.2.mem = initActs emptyStore s2)
    (ho : owner yy.1 yy.2 = some t) (he : trace (upd acts n (some yy)) n = some e)
    (hpre : ∀ j ej, j < n → trace acts j = some ej → ej.acts = [])
    (hr : ∀ v, v ≠ some t → (rs v).heap = RA.unit ∧ (rs v).ghost = RA.unit)
    (hW : ∀ ι, W.ri ι = RA.unit ∧ W.gi ι = RA.unit) (hreg : ∀ ι, W.reg ι = none) (hki : ∀ ι ι', W.ki ι ι' = none)
    {g : G} (hg : RA.valid g) :
    StepA acts n t rs W yy e ∧ StepW (WSof K) acts n t rs W yy e none ⟨hp (πall s2) s2, fun _ => none, g⟩ W := by
  have hea := trace_acts he
  have noact : ∀ j ej r x, j < n → trace acts j = some ej → actAt r ej ≠ some x := by
    intro j ej r x hj hej hx
    have := (actAt_spec hx).1
    rw [hpre j ej hj hej] at this; cases this
  have hvir : ∀ a k, Virgin acts n a k := fun a k j ej x hj hej hx => absurd hx (noact j ej _ x hj hej)
  have hA : StepA acts n t rs W yy e := by
    refine ⟨ho, he, fun a x0 k _ _ _ => .inr (.inr (hvir a k)), fun r b _ _ j ej a hj hej hx => absurd hx (noact j ej _ a hj hej), fun z hz => ?_⟩
    rw [hy] at hz
    obtain ⟨a, mi, -, -, rfl | rfl⟩ := init_spec hz
    · exact lenOk_initLen _ _
    · exact lenOk_dataLoc rfl
  refine ⟨hA, StepW.mk ho he hA.acc hA.fresh hA.len (fun a k M _ _ => .inl (hvir a k)) (fun _ _ h => by cases h)
    (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun ι _ => ⟨fun a k q v hq => ⟨q, hq, Rat.le_refl⟩, fun _ _ h => h⟩) (fun ι _ ι' p h => by rw [hki] at h; cases h)
    (fun ι y c h => by rw [hreg] at h; cases h)
    (compat2_one hr hW (fun c => ?_) hg) (fun a k q v hq => ?_) (fun ι _ a k q v hq => by rw [(hW ι).1] at hq; cases hq)
    (fun ι y c h => by rw [hreg] at h; cases h)⟩
  · obtain ⟨a, k⟩ := c
    rcases hp_def (π := πall s2) (S := s2) a k with h | ⟨q, v, h1, -, h3⟩
    · show CellR.valid (hp (πall s2) s2 (a, k)); rw [h]; trivial
    · show CellR.valid (hp (πall s2) s2 (a, k)); rw [h3]
      unfold πall at h1; split at h1
      · cases h1; exact ⟨by decide, by decide⟩
      · cases h1
  · obtain ⟨h1, h2⟩ := hp_own hq
    have hs : Shr s2 a := by unfold πall at h1; split at h1; assumption; cases h1
    obtain ⟨mi, hm, hx⟩ := init_dat hy he hs
    have hb : (mi.BYTES[k]?).map byteVal = some v := by unfold bval at h2; rw [bytes_get hm] at h2; exact h2
    have hk : k < mi.BYTES.length := by
      cases hc : mi.BYTES[k]? with
      | none => rw [hc] at hb; cases hb
      | some b => exact (List.getElem?_eq_some_iff.1 hc).1
    refine memIs_written he hx ?_ ?_
    · simp [range, loc?, dataLoc, Relaxed.read, Relaxed.write, bsv, StoreVal.elems, List.mem_range'_1]; exact hk
    · simp [offset, loc?, dataLoc, Relaxed.write, bsv, StoreVal.elems]; simpa using hb

theorem init_lenC {s2 : store} (hy : yy.2.mem = initActs emptyStore s2) (he : trace (upd acts n (some yy)) n = some e)
    (hpre : ∀ j ej, j < n → trace acts j = some ej → ej.acts = []) : LenC (upd acts n (some yy)) (n + 1) s2 ∧ DatC (upd acts n (some yy)) (n + 1) s2 := by
  have hea := trace_acts he
  constructor
  · intro j ej a x hj hej hx v hv
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [trace_upd_lt hjn] at hej
      have := (actAt_spec hx).1
      rw [hpre j ej hjn hej] at this; cases this
    · have : j = n := by omega
      subst this; rw [he] at hej; cases hej
      obtain ⟨h1, h2, h3⟩ := actAt_spec hx
      rw [hea, hy] at h1
      obtain ⟨b, mi, hb, -, rfl | rfl⟩ := init_spec h1
      · simp [loc?, lenLoc, lenReg] at h3
        subst h3
        simp [Relaxed.write, StoreVal.elems] at hv
        rw [bytes_get hb]; exact hv
      · simp [loc?, dataLoc, lenReg] at h3
  · intro j ej a x hj hej hx k hk
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [trace_upd_lt hjn] at hej
      have := (actAt_spec hx).1
      rw [hpre j ej hjn hej] at this; cases this
    · have : j = n := by omega
      subst this; rw [he] at hej; cases hej
      obtain ⟨h1, h2, h3⟩ := actAt_spec hx
      rw [hea, hy] at h1
      obtain ⟨b, mi, hb, -, rfl | rfl⟩ := init_spec h1
      · simp [loc?, lenLoc, dataReg] at h3
      · simp [loc?, dataLoc, dataReg] at h3
        subst h3
        rw [bytes_get hb]
        simpa [range, loc?, dataLoc, Relaxed.read, Relaxed.write, bsv, StoreVal.elems, List.mem_range'_1] using hk

end

end Jeongbon.Logic.Conc
