import Jeongbon.Rules.AtF

/-!
# 락 (무신뢰, design.md 8.6)

락 단어 `y`가 0이면 열려 있고, 아니면 잠겨 있다. 열려 있는 동안 불변식이 영역 `D`의 바이트와 추상 상태의 열쇠를 갖고,
그 내용은 `Inv a`를 만족한다(`lockK`).
- `astep_word`: 락을 쥐지 않은 스레드의 원자 명령 (읽기, 비교 교환, 맞바꾸기). 0을 읽고 0이 아닌 값을 쓰면 영역과 열쇠를 얻는다.
  0이 아니면 0이 아닌 값만 쓸 수 있고 얻는 것이 없다.
- `astep_release`: 0을 쓰는 원자 명령. `Inv a'`를 보이고 돌려준다. 이 순간 호출이 일어난 것으로 할 수 있다.
- `C`가 거짓이 아닌 락(futex)은 값이 `C v`일 때 잠든 스레드가 있을 수 있다. 그런 값을 지운 스레드는 깨움 빚을 진다.
락의 구현(스핀, 값의 종류, 폭)은 `AtF` 뒤에 숨는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab

/-- 위치 `o`부터 `k`바이트의 값 (작은 쪽이 앞) -/
def lev (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | o, k + 1 => f o + 256 * lev f (o + 1) k

theorem lev_congr {f f' : Nat → Nat} : ∀ {o k}, (∀ i, o ≤ i → i < o + k → f i = f' i) → lev f o k = lev f' o k
  | _, 0, _ => rfl
  | o, k + 1, h => by
    simp only [lev]
    rw [h o (Nat.le_refl _) (by omega), lev_congr (o := o + 1) (k := k) fun i h1 h2 => h i (by omega) (by omega)]

theorem lev_ldv {f : Nat → Nat} : ∀ {bs : List byte} {o}, (∀ i, i < bs.length → (bs[i]?).map byteVal = some (f (o + i))) → lev f o bs.length = ldv bs
  | [], _, _ => rfl
  | b :: bs, o, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Nat.add_zero] at h0
    have ih := lev_ldv (bs := bs) (o := o + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rw [List.getElem?_cons_succ] at this; rw [this]; congr 2; omega
    have e : ldv (b :: bs) = byteVal b + 256 * ldv bs := by cases b; simp [ldv, byteVal, Rules.bval]
    simp only [List.length_cons, lev]; rw [ih, e, h0]

/-- 위치 `y`의 값 -/
abbrev yv (y : ILoc) (f : Nat → Nat) : Nat := lev f y.off y.len

theorem yv_congr {y : ILoc} {f f' : Nat → Nat} (h : ∀ k, inY y k → f k = f' k) : yv y f = yv y f' :=
  lev_congr fun i h1 h2 => h i ⟨h1, h2⟩

/-- 락이 잡혀 있다: 값이 0이 아니다 -/
def LHeld (y : ILoc) (f : Nat → Nat) : Prop := yv y f ≠ 0

/-- 락 하나의 다툼 표시. `C v`: 값이 `v`이면 잠들어 기다리는 스레드가 있을 수 있다. 도는 락은 `C`가 늘 거짓이다. -/
def lockBz (y : Nat → ILoc) (C : Nat → Nat → Prop) : Bz where
  b ι := LHeld (y ι)
  cont ι f := LHeld (y ι) f ∧ C ι (yv (y ι) f)
  cb _ _ h := h.1

def πD (D : Nat × Nat → Bool) : Perm := fun c => if D c then some 1 else none

/-- 락이 갖는 추상 상태의 열쇠. `tk`가 거짓인 락(보조 락)은 메모리만 지키고 열쇠는 다른 락이 갖는다. -/
def tkG {A U : Type} [RA U] (tk : Bool) (a : A) : GG A U := (bif tk then .some a else .none, RA.unit)

def lockK {A U : Type} [RA U] (y : ILoc) (D : Nat × Nat → Bool) (Inv : A → store → Prop) (tk : Bool := true) : Meaning (GG A U) := fun f ri gi ki =>
  ki = (fun _ => none) ∧
  ((¬ LHeld y f ∧ ∃ a S', store.wf S' ∧ (∀ c, D c = true → (bval S' c.1 c.2).isSome) ∧ ri = hp (πD D) S' ∧ gi = tkG tk a ∧ Inv a S') ∨
   (LHeld y f ∧ ri = RA.unit ∧ gi = RA.unit))

/-- 이름 `ι`가 위치 `y`의 락이고 영역 `D`를 지킨다 -/
structure LockAt {A U : Type} [RA U] (K : Nat → Meaning (GG A U)) (busy : Bz) (ι : Nat) (y : ILoc) (D : Nat × Nat → Bool)
    (Inv : A → store → Prop) (C : Nat → Prop := fun _ => False) (tk : Bool := true) : Prop where
  hK : K ι = lockK y D Inv tk
  hB : ∀ f, busy ι f ↔ LHeld y f
  hC : ∀ f, busy.cont ι f ↔ LHeld y f ∧ C (yv y f)
  inv : ∀ a S S', (∀ c, D c = true → bval S c.1 c.2 = bval S' c.1 c.2) → Inv a S → Inv a S'
  off : ∀ k, inY y k → D (y.a, k) = false
  mem : ∀ c, D c = true → c.1 = y.a
  /-- 지키는 것이 있다 -/
  ne : ∃ c, D c = true

theorem hp_eq {π π' : Perm} {S S' : store} {a k : Nat} (h1 : π (a, k) = π' (a, k)) (h2 : bval S a k = bval S' a k) :
    hp π S (a, k) = hp π' S' (a, k) := by unfold hp; simp only [h1, h2]

theorem byteVal_inj {b b' : byte} (h : byteVal b = byteVal b') : b = b' := by cases b; cases b'; simp [byteVal] at h; rw [h]

theorem bval_slice {S : store} {a o k i : Nat} (hi : i < k) : bval S a (o + i) = ((slice (bytesOf S a) o k)[i]?).map byteVal := by
  unfold bval slice; rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem slice_eq {S : store} {y : ILoc} {bs : List byte} {f0 : Nat → Nat} (hb : y.off + y.len ≤ (bytesOf S y.a).length) (hl : bs.length = y.len)
    (h : ∀ i, i < y.len → bval S y.a (y.off + i) = some (f0 (y.off + i)) ∧ (bs[i]?).map byteVal = some (f0 (y.off + i))) :
    slice (bytesOf S y.a) y.off y.len = bs := by
  have hl' := slice_len hb
  apply List.ext_getElem (hl'.trans hl.symm)
  intro i h1 h2
  obtain ⟨h3, h4⟩ := h i (by omega)
  rw [bval_slice (by omega : i < y.len)] at h3
  rw [← h4, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h3
  simp only [Option.map_some, Option.some.injEq] at h3
  exact byteVal_inj h3

theorem yv_ldv {y : ILoc} {bs : List byte} {f0 : Nat → Nat} (hl : bs.length = y.len)
    (h : ∀ i, i < y.len → (bs[i]?).map byteVal = some (f0 (y.off + i))) : yv y f0 = ldv bs := by
  unfold yv; rw [← hl]; exact lev_ldv fun i hi => h i (by omega)

section
variable {A U : Type} [RA U] {K : Nat → Meaning (GG A U)} {busy : Bz} {ι : Nat} {y : ILoc} {D : Nat × Nat → Bool} {Inv : A → store → Prop} {C : Nat → Prop} {tk : Bool}

theorem busy_held (L : LockAt K busy ι y D Inv C tk) (f : Nat → Nat) : Busy busy ι y f ↔ LHeld y f := by
  constructor
  · rintro ⟨f', h1, h2⟩
    have := (L.hB f').1 h2
    unfold LHeld at this ⊢; rwa [← yv_congr h1]
  · exact fun h => ⟨f, fun _ _ => rfl, (L.hB f).2 h⟩

theorem cont_held (L : LockAt K busy ι y D Inv C tk) (f : Nat → Nat) : Cont busy ι y f ↔ LHeld y f ∧ C (yv y f) := by
  constructor
  · rintro ⟨f', h1, h2⟩
    have := (L.hC f').1 h2
    unfold LHeld at this ⊢; rwa [← yv_congr h1]
  · exact fun h => ⟨f, fun _ _ => rfl, (L.hC f).2 h⟩

end

theorem bval_256 {S : store} (hS : store.wf S) {a k v : Nat} (h : bval S a k = some v) : v < 256 := by
  unfold bval bytesOf at h
  cases hm : S.MEMS[a]? with
  | none => rw [hm] at h; simp at h
  | some mi =>
    rw [hm] at h
    simp only [Option.map_some, Option.getD_some] at h
    cases hb : mi.BYTES[k]? with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h
      cases hS with
      | mk _ _ h2 =>
        have := h2 mi (List.mem_of_getElem? hm)
        cases this with
        | mk _ h3 =>
          have := h3 b (List.mem_of_getElem? hb)
          cases this with
          | «%» h4 => simp [byteVal] at h h4; omega

theorem putR_bval' {S : store} {h : SHeap} (hs : ∀ a k q v, h (a, k) = .own q v → Shr S a) (a k : Nat) :
    bval (putR S h) a k = (bval S a k).map fun v0 => match h (a, k) with
      | .own _ v => v
      | _ => v0 := by
  by_cases h1 : Shr S a
  · exact putR_bval h1 k
  · have e : bytesOf (putR S h) a = bytesOf S a := by
      unfold bytesOf; rw [putR_get]
      unfold Shr at h1
      cases hm : S.MEMS[a]? with
      | none => rfl
      | some m => rw [hm] at h1; simp only [Option.any_some] at h1; simp [h1]
    have e2 : ∀ q v, h (a, k) ≠ .own q v := fun q v hh => h1 (hs _ _ _ _ hh)
    unfold bval; rw [e]
    cases (bytesOf S a)[k]? with
    | none => rfl
    | some b =>
      cases h3 : h (a, k) with
      | own q v => exact (e2 q v h3).elim
      | _ => rfl

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
  {ι : Nat} {y : ILoc} {D : Nat × Nat → Bool} {Inv : S.A → store → Prop} {C : Nat → Prop} {tk : Bool} {F : frame} {S0 : store} {l : List instr}
  {rd : Bool} {wr : List byte → Bool} {W : List byte → List byte} {R : List byte → List instr} {cb : Nat}

/-- 원자 명령 앞에서 스레드가 지키는 것 -/
structure LockPre (r : TR S.A U) (S0 : store) (y : ILoc) (ι cb : Nat) : Prop where
  kn : r.kn ι = some (y, cb)
  wf : store.wf S0
  sh : Shr S0 y.a
  len : y.off + y.len ≤ (bytesOf S0 y.a).length
  πy : ∀ k, inY y k → r.π (y.a, k) = none
  πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a

/-- 락을 얻은 뒤의 자원 -/
def TR.lock (r : TR S.A U) (D : Nat × Nat → Bool) (a : S.A) (ι : Nat) (tk : Bool := true) : TR S.A U :=
  { r with π := fun c => if D c then some 1 else r.π c, tok := bif tk then some a else r.tok, hold := ι :: r.hold }

/-- 락을 놓은 뒤의 자원 -/
def TR.unlock (r : TR S.A U) (D : Nat × Nat → Bool) (st : CallSt) (ι : Nat) (tk : Bool := true) : TR S.A U :=
  { r with π := fun c => if D c then none else r.π c, tok := bif tk then none else r.tok, st := st, hold := r.hold.erase ι }

/-- `y` 밖과 `D` 밖은 그대로 -/
def SameOut (D : Nat × Nat → Bool) (y : ILoc) (S0 S' : store) : Prop :=
  ∀ a k, D (a, k) = false → ¬ (a = y.a ∧ inY y k) → bval S' a k = bval S0 a k

/-- 빚의 갱신: 다른 이름의 빚은 그대로 두고, 이 이름의 빚은 `p`일 때만 지울 수 있다 -/
def DebtOk (ι : Nat) (d0 d : List Nat) (p : Prop) : Prop := (∀ i ∈ d0, i ≠ ι → i ∈ d) ∧ (ι ∈ d0 → p ∨ ι ∈ d)

theorem DebtOk.refl {ι d p} : DebtOk ι d d p := ⟨fun _ h _ => h, .inr⟩

theorem astep_word (L : LockAt K busy ι y D Inv C tk) (h : AtF I F l y true wr W R) {c : Option Cls} {r : TR S.A U} (hp0 : LockPre r S0 y ι cb)
    (hho : ι ∉ r.hold) (htok : tk = true → r.tok = none) (hπ : ∀ c, D c = true → r.π c = none) (hDin : ∀ c, D c = true → c.2 < (bytesOf S0 y.a).length)
    {Q : Option Cls → TR S.A U → state → List instr → Prop}
    (got : ∀ S' bs a, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → ldv bs = 0 → ldv (W bs) ≠ 0 → store.wf S' → Virt S0 S' → SameOut D y S0 S' → Inv a S' →
      sdepth (R bs) ≤ S.depth ∧ ∃ d, DebtOk ι r.debt d (C (ldv (W bs))) ∧ Q none ((r.lock D a ι tk).owe d) (.«%;%» S' F) (R bs))
    (zero : ∀ S' bs, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → ldv bs = 0 → ldv (W bs) = 0 → store.wf S' → Virt S0 S' → SameOut D y S0 S' →
      sdepth (R bs) ≤ S.depth ∧ Q c r (.«%;%» S' F) (R bs))
    (held : ∀ S' bs, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → ldv bs ≠ 0 → store.wf S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      sdepth (R bs) ≤ S.depth ∧ ldv (W bs) ≠ 0 ∧ (C (ldv bs) → C (ldv (W bs))) ∧ ∃ d, DebtOk ι r.debt d (C (ldv (W bs))) ∧
        ((∃ k, c = some k ∧ k.ι = ι ∧ k.J d (.«%;%» S' F) (R bs)) ∨
         ∃ c', (c' = none ∨ (c' = c ∧ ∀ i ∈ d, i ∈ r.debt)) ∧ Q c' (r.owe d) (.«%;%» S' F) (R bs))) :
    AStep S I K busy Q c r (.«%;%» S0 F) l := by
  refine ⟨ι, y, cb, true, wr, hp0.kn, h.aa, hp0.sh, h.al, h.pos, h.acc, (h.step S0 hp0.wf hp0.len).1, ?_⟩
  intro f0 ri gi ki hK hv1 hv2 S2 bs hV hw2 hsame hlen hrd S' f' l' hst
  have hrd := hrd rfl
  have hb2 : y.off + y.len ≤ (bytesOf S2 y.a).length := by rw [← virt_len hV]; exact hp0.len
  obtain ⟨e1, e2, hw3⟩ := (h.step S2 hw2 hb2).2 _ _ hst
  rw [slice_eq hb2 hlen hrd] at e1 e2 hw3
  injection e1 with e1 e3; subst e1; subst e3; subst e2
  have hsh2 : Shr S2 y.a := (shr_virt hV).2 hp0.sh
  have hbw : ∀ b ∈ bs, byte.wf b := by rw [← slice_eq hb2 hlen hrd]; exact slice_wf hw2
  have hWl := h.wlen bs hlen
  have hV2 : Virt S2 (putB S2 y.a y.off (W bs)) := putB_virt hsh2 (by rw [hWl]; exact hb2)
  have hv0 : yv y f0 = ldv bs := yv_ldv hlen fun i hi => (hrd i hi).2
  have hout : ∀ a k, ¬ (a = y.a ∧ inY y k) → bval (putB S2 y.a y.off (W bs)) a k = bval S0 a k := fun a k hh => by
    rw [putB_out (by rw [hWl]; exact hb2) (by rw [hWl]; exact h.pos) (by rw [hWl]; exact hh)]; exact hsame a k hh
  have hin : ∀ i, i < y.len → bval (putB S2 y.a y.off (W bs)) y.a (y.off + i) = ((W bs)[i]?).map byteVal := fun i hi =>
    putB_in (by rw [hWl]; exact hb2) (by rw [hWl]; exact hi)
  refine ⟨hV2, ?_⟩
  generalize hS1 : putB S2 y.a y.off (W bs) = S1 at hV2 hout hin hw3 ⊢
  let f1 : Nat → Nat := fun k => (bval S1 y.a k).getD 0
  have hf1 : ∀ k, inY y k → bval S1 y.a k = some (f1 k) := fun k hk => by
    obtain ⟨v, hv⟩ := bval_of_lt (S := S1) (a := y.a) (k := k) (by rw [← virt_len hV2]; have := hk.2; omega)
    simp only [f1, hv, Option.getD_some]
  have hvw : yv y f1 = ldv (W bs) := yv_ldv hWl fun i hi => by
    rw [← hin i hi]; exact hf1 _ ⟨by omega, by omega⟩
  have hV1 : Virt S0 S1 := virt_trans hV hV2
  rw [L.hK] at hK
  obtain ⟨rfl, ⟨hz, a, S3, hw4, hsm, rfl, rfl, hInv⟩ | ⟨hh, rfl, rfl⟩⟩ := hK
  · -- 열려 있다: 얻는다
    have hz : ldv bs = 0 := by rw [← hv0]; exact Classical.byContradiction hz
    have hshD : ∀ a k q v, hp (πD D) S3 (a, k) = .own q v → Shr S1 a := fun a k q v hh => by
      have h1 := (hp_own hh).1
      unfold πD at h1; split at h1
      · rename_i hd; rw [show a = y.a from L.mem _ hd]; exact (shr_virt hV1).2 hp0.sh
      · cases h1
    have hpb := putR_bval' (S := S1) (h := hp (πD D) S3) hshD
    have hw5 : store.wf (putR S1 (hp (πD D) S3)) := putR_wf hw3 fun a k q v hh => bval_256 hw4 (hp_own hh).2
    have hbD : ∀ a k, D (a, k) = true → bval (putR S1 (hp (πD D) S3)) a k = bval S3 a k := fun a k hd => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd)
      rw [hpb, hp_some (q := 1) (by simp [πD, hd]) hv]
      have e := L.mem _ hd
      simp only at e; subst e
      obtain ⟨w, hw⟩ := bval_of_lt (S := S1) (a := y.a) (k := k) (by rw [← virt_len hV1]; exact hDin _ hd)
      rw [hw, hv]; rfl
    have hbN : ∀ a k, D (a, k) = false → bval (putR S1 (hp (πD D) S3)) a k = bval S1 a k := fun a k hd => by
      rw [hpb]
      have : hp (πD D) S3 (a, k) = .none := by unfold hp; simp [πD, hd]
      rw [this]; cases bval S1 a k <;> rfl
    have hvR : Virt S0 (putR S1 (hp (πD D) S3)) := virt_trans hV1 (putR_virt _ _)
    have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
    have hnc : ¬ Cont busy ι y f0 := fun h => ((cont_held L _).1 h).1 (hv0.trans hz)
    have hπe : hp r.π (putR S1 (hp (πD D) S3)) = hp r.π S0 := by
      funext ⟨a, k⟩
      cases hπ' : r.π (a, k) with
      | none => unfold hp; simp [hπ']
      | some q =>
        have hd' : D (a, k) = false := by
          cases hd' : D (a, k) with
          | false => rfl
          | true => rw [hπ _ hd'] at hπ'; cases hπ'
        exact hp_eq rfl ((hbN a k hd').trans (hout a k (hy a k (by rw [hπ']; simp))))
    by_cases hwz : ldv (W bs) = 0
    · -- 0을 그대로 둔다
      obtain ⟨hd, hQ⟩ := zero _ bs hlen hbw hz hwz hw5 hvR fun a k h1 h2 => (hbN a k h1).trans (hout a k h2)
      have hnh : ¬ LHeld y f1 := fun h => h (hvw.trans hwz)
      refine ⟨r, f1, hp (πD D) S3, tkG tk a, fun _ => none, ?_, .inr ⟨c, .inr ⟨rfl, r.debt, rfl, fun _ h => h⟩, .inl hd, hQ⟩⟩
      refine { val := hf1, fh := ?_, fi := fun a k q v h => .inr ⟨rfl, q, h⟩, kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun _ => ⟨fun _ _ q _ h => ⟨q, h, Rat.le_refl⟩, fun _ _ h => (nomatch h)⟩, nr := fun h => (nomatch h), uh := ?_, ug := Upd.refl _, mean := ?_, lin := .inl ⟨rfl, fun _ h => h⟩, bsy := fun h => absurd ((busy_held L _).1 h) hnh, hld := fun i _ h => h, shr := hp0.πs, dbt := fun h => .inr (h.resolve_left hnc), dho := fun _ _ h => h }
      · show FromL _ _ _ (hp r.π _); rw [hπe]; exact fun _ _ q _ h => .inl ⟨q, h⟩
      · show Upd _ (hp r.π _ ⊙ _); rw [hπe]; exact Upd.refl _
      · rw [L.hK]; exact ⟨rfl, .inl ⟨hnh, a, S3, hw4, hsm, rfl, rfl, hInv⟩⟩
    obtain ⟨hd, d, hdb, hQ⟩ := got _ bs a hlen hbw hz hwz hw5 hvR (fun a k h1 h2 => (hbN a k h1).trans (hout a k h2))
      (L.inv a S3 _ (fun c hd => (hbD c.1 c.2 hd).symm) hInv)
    have hh1 : LHeld y f1 := fun h => hwz (hvw.symm.trans h)
    refine ⟨(r.lock D a ι tk).owe d, f1, RA.unit, RA.unit, fun _ => none, ?_, .inr ⟨none, .inl rfl, .inl hd, hQ⟩⟩
    refine { val := hf1, fh := ?_, fi := fun _ _ _ _ h => (nomatch h), kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, nr := fun h => (nomatch h), uh := ?_, ug := ?_, mean := ?_, lin := .inl ⟨rfl, ?_⟩, bsy := fun _ => .inl (.head _), hld := fun i _ h => .tail _ h, shr := ?_, dbt := fun h => (hdb.2 (h.resolve_left hnc)).imp (fun h => (cont_held L _).2 ⟨hh1, by rw [hvw]; exact h⟩) id, dho := fun i hi h => hdb.1 i h hi }
    · intro a k q v hh
      obtain ⟨h1, h2⟩ := hp_own hh
      simp only [TR.lock, TR.owe] at h1
      split at h1
      · rename_i hd'; cases h1
        rw [hbD a k hd'] at h2
        exact .inr ⟨rfl, 1, hp_some (by simp [πD, hd']) h2⟩
      · rename_i hd'
        rw [hbN a k (by simpa using hd'), hout a k (hy a k (by rw [h1]; simp))] at h2
        exact .inl ⟨q, hp_some h1 h2⟩
    · have : hp r.π S0 ⊙ hp (πD D) S3 = hp ((r.lock D a ι tk).owe d).π (putR S1 (hp (πD D) S3)) ⊙ (RA.unit : SHeap) := by
        rw [op_unit]
        funext ⟨a, k⟩
        show hp r.π S0 (a, k) ⊙ hp (πD D) S3 (a, k) = _
        cases hd' : D (a, k) with
        | true =>
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd')
          have e1 : hp r.π S0 (a, k) = .none := by unfold hp; simp [hπ _ hd']
          rw [e1, hp_some (q := 1) (π := πD D) (by simp [πD, hd']) hv,
            hp_some (q := 1) (v := v) (by simp [TR.lock, TR.owe, hd']) ((hbD a k hd').trans hv)]
          rfl
        | false =>
          have e1 : hp (πD D) S3 (a, k) = .none := by unfold hp; simp [πD, hd']
          rw [e1]
          show CellR.op _ .none = _
          rw [CellR.op_none]
          cases hπ' : r.π (a, k) with
          | none => unfold hp; simp [TR.lock, TR.owe, hd', hπ']
          | some q =>
            have := (hbN a k hd').trans (hout a k (hy a k (by rw [hπ']; simp)))
            have h9 : ∀ b, ((r.lock D b ι tk).owe d).π (a, k) = some q := fun b => by simp [TR.lock, TR.owe, hd', hπ']
            exact hp_eq (hπ'.trans (h9 _).symm) this.symm
      show Upd (hp r.π S0 ⊙ hp (πD D) S3) _
      rw [this]; exact Upd.refl _
    · have : (((tokG r.tok, r.g) : GG S.A U) ⊙ tkG tk a) = (((tokG (r.lock D a ι tk).tok, (r.lock D a ι tk).g) : GG S.A U) ⊙ (RA.unit : GG S.A U)) := by
        rw [op_unit]
        cases tk with
        | false =>
          show ((tokG r.tok, r.g) : GG S.A U) ⊙ (RA.unit : GG S.A U) = _
          rw [op_unit]; rfl
        | true =>
          rw [htok rfl]
          show ((ExR.none ⊙ ExR.some a, r.g ⊙ RA.unit) : GG S.A U) = _
          rw [op_unit]; rfl
      rw [this]; exact Upd.refl _
    · rw [L.hK]; exact ⟨rfl, .inr ⟨hh1, rfl, rfl⟩⟩
    · intro b hb
      cases tk with
      | false =>
        rcases hb with hb | hb
        · exact .inl hb
        · cases hb
      | true =>
        rcases hb with hb | hb
        · injection hb with hb; subst hb; exact .inr rfl
        · cases hb
    · intro a k q h1
      simp only [TR.lock, TR.owe] at h1
      split at h1
      · rename_i hd'; rw [show a = y.a from L.mem _ hd']; exact hp0.sh
      · exact hp0.πs a k q h1
  · -- 잠겨 있다
    have hz : ldv bs ≠ 0 := fun h => hh (hv0.trans h)
    have hpb := putR_bval' (S := S1) (h := (RA.unit : SHeap)) (fun _ _ _ _ h => by cases h)
    have hbN : ∀ a k, bval (putR S1 RA.unit) a k = bval S1 a k := fun a k => by
      rw [hpb]; cases bval S1 a k <;> rfl
    have hvR : Virt S0 (putR S1 RA.unit) := virt_trans hV1 (putR_virt _ _)
    obtain ⟨hd, hwz, hCC, d, hdb, hQ⟩ := held (putR S1 RA.unit) bs hlen hbw hz (putR_wf hw3 fun _ _ _ _ h => by cases h) hvR (fun a k _ h2 => (hbN a k).trans (hout a k h2))
    have hh1 : LHeld y f1 := fun h => hwz (hvw.symm.trans h)
    refine ⟨r.owe d, f1, RA.unit, RA.unit, fun _ => none, ?_, ?_⟩
    · have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
      have hpe : hp r.π (putR S1 RA.unit) = hp r.π S0 := by
        funext ⟨a, k⟩
        cases hπ' : r.π (a, k) with
        | none => unfold hp; simp [hπ']
        | some q => exact hp_eq rfl ((hbN a k).trans (hout a k (hy a k (by rw [hπ']; simp))))
      refine { val := hf1, fh := ?_, fi := fun _ _ _ _ h => (nomatch h), kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, nr := fun h => (nomatch h), uh := ?_, ug := Upd.refl _, mean := ?_, lin := .inl ⟨rfl, fun _ h => h⟩, bsy := fun _ => .inr ⟨(busy_held L _).2 hh, hho⟩, hld := fun i _ h => h, shr := hp0.πs, dbt := fun h => ?_, dho := fun i hi h => hdb.1 i h hi }
      · show FromL _ _ _ (hp r.π (putR S1 RA.unit)); rw [hpe]; exact fun _ _ q _ h => .inl ⟨q, h⟩
      · show Upd _ (hp r.π (putR S1 RA.unit) ⊙ RA.unit); rw [hpe]; exact Upd.refl _
      · rw [L.hK]; exact ⟨rfl, .inr ⟨hh1, rfl, rfl⟩⟩
      · have hC1 : C (ldv (W bs)) → Cont busy ι y f1 := fun h => (cont_held L _).2 ⟨hh1, by rw [hvw]; exact h⟩
        rcases h with h | h
        · exact .inl (hC1 (hCC (by rw [← hv0]; exact ((cont_held L _).1 h).2)))
        · exact (hdb.2 h).imp hC1 id
    · rcases hQ with ⟨k, h1, h2, h3⟩ | ⟨c', h1, h2⟩
      · exact .inl ⟨k, d, h1, h2, rfl, hd, (busy_held L _).2 hh, h3⟩
      · exact .inr ⟨c', h1.imp id fun ⟨h3, h4⟩ => ⟨h3, d, rfl, h4⟩, .inl hd, h2⟩

/-- 호출이 지금 일어난 것으로 하거나 그대로 둔다: 추상 상태 `a`에서 `a'`로, 호출 상태 `st`에서 `st'`로 -/
def Lin (S : ConcSpec) (a a' : S.A) (st st' : CallSt) : Prop :=
  (st' = st ∧ a' = a) ∨ ∃ nm args vs, st = .pend nm args ∧ S.ok a nm args vs ∧ st' = .done vs ∧ a' = S.next a nm args vs

theorem astep_release (L : LockAt K busy ι y D Inv C tk) (h : AtF I F l y rd wr W R) {c : Option Cls} {r : TR S.A U} (hp0 : LockPre r S0 y ι cb)
    {a a' : S.A} {st' : CallSt} (htok : tk = true → r.tok = some a) (hπ : ∀ c, D c = true → r.π c = some 1) (hDin : ∀ c, D c = true → c.2 < (bytesOf S0 y.a).length)
    (hl : if tk = true then Lin S a a' r.st st' else st' = r.st) (hInv : Inv a' S0)
    (hW : ∀ bs, bs.length = y.len → ldv (W bs) = 0) (hN : ∀ bs, wr bs = true)
    {Q : Option Cls → TR S.A U → state → List instr → Prop}
    (ok : ∀ S' bs, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → (rd = true → ldv bs ≠ 0) → store.wf S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      sdepth (R bs) ≤ S.depth ∧ ∃ d, (∀ i ∈ r.debt, i ≠ ι → i ∈ d) ∧ (ι ∈ r.debt ∨ (∃ v, (rd = true → v = ldv bs) ∧ C v) → ι ∈ d) ∧
        Q none ((r.unlock D st' ι tk).owe d) (.«%;%» S' F) (R bs)) :
    AStep S I K busy Q c r (.«%;%» S0 F) l := by
  refine ⟨ι, y, cb, rd, wr, hp0.kn, h.aa, hp0.sh, h.al, h.pos, h.acc, (h.step S0 hp0.wf hp0.len).1, ?_⟩
  intro f0 ri gi ki hK hv1 hv2 S2 bs0 hV hw2 hsame hlen0 hrd S' f' l' hst
  have hb2 : y.off + y.len ≤ (bytesOf S2 y.a).length := by rw [← virt_len hV]; exact hp0.len
  obtain ⟨e1, e2, hw3⟩ := (h.step S2 hw2 hb2).2 _ _ hst
  have hlen := slice_len hb2
  have hrd0 : rd = true → yv y f0 = ldv (slice (bytesOf S2 y.a) y.off y.len) := fun h => by
    rw [slice_eq hb2 hlen0 (hrd h)]; exact yv_ldv hlen0 fun i hi => (hrd h i hi).2
  have hbw : ∀ b ∈ slice (bytesOf S2 y.a) y.off y.len, byte.wf b := slice_wf hw2
  generalize slice (bytesOf S2 y.a) y.off y.len = bs at e1 e2 hw3 hlen hrd0 hbw
  injection e1 with e1 e3; subst e1; subst e3; subst e2
  have hsh2 : Shr S2 y.a := (shr_virt hV).2 hp0.sh
  have hWl := h.wlen bs hlen
  have hV2 : Virt S2 (putB S2 y.a y.off (W bs)) := putB_virt hsh2 (by rw [hWl]; exact hb2)
  have hout : ∀ a k, ¬ (a = y.a ∧ inY y k) → bval (putB S2 y.a y.off (W bs)) a k = bval S0 a k := fun a k hh => by
    rw [putB_out (by rw [hWl]; exact hb2) (by rw [hWl]; exact h.pos) (by rw [hWl]; exact hh)]; exact hsame a k hh
  have hin : ∀ i, i < y.len → bval (putB S2 y.a y.off (W bs)) y.a (y.off + i) = ((W bs)[i]?).map byteVal := fun i hi =>
    putB_in (by rw [hWl]; exact hb2) (by rw [hWl]; exact hi)
  refine ⟨hV2, ?_⟩
  generalize hS1 : putB S2 y.a y.off (W bs) = S1 at hV2 hout hin hw3 ⊢
  let f1 : Nat → Nat := fun k => (bval S1 y.a k).getD 0
  have hf1 : ∀ k, inY y k → bval S1 y.a k = some (f1 k) := fun k hk => by
    obtain ⟨v, hv⟩ := bval_of_lt (S := S1) (a := y.a) (k := k) (by rw [← virt_len hV2]; have := hk.2; omega)
    simp only [f1, hv, Option.getD_some]
  have hvw : yv y f1 = ldv (W bs) := yv_ldv hWl fun i hi => by
    rw [← hin i hi]; exact hf1 _ ⟨by omega, by omega⟩
  have hfree : ¬ LHeld y f1 := fun hh => hh (hvw.trans (hW bs hlen))
  have hV1 : Virt S0 S1 := virt_trans hV hV2
  rw [L.hK] at hK
  obtain ⟨rfl, ⟨-, a0, S3, -, hsm0, rfl, -, -⟩ | ⟨hh, rfl, rfl⟩⟩ := hK
  · -- 열려 있을 수 없다: 영역을 내가 다 갖고 있다
    obtain ⟨c, hc⟩ := L.ne
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm0 c hc)
    obtain ⟨v', hv'⟩ := bval_of_lt (S := S0) (a := y.a) (k := c.2) (hDin c hc)
    have ea := L.mem c hc
    have := hv1 (c.1, c.2)
    rw [show (hp r.π («$sof» (.«%;%» S0 f')) ⊙ hp (πD D) S3 : SHeap) (c.1, c.2) = CellR.op (hp r.π S0 (c.1, c.2)) (hp (πD D) S3 (c.1, c.2)) from rfl,
      hp_some (q := 1) (hπ c hc) (by rw [ea]; exact hv'), hp_some (q := 1) (by simp [πD, hc]) hv] at this
    have := (pair_perm rfl rfl this).2.2
    grind
  have hpb := putR_bval' (S := S1) (h := (RA.unit : SHeap)) (fun _ _ _ _ h => by cases h)
  have hbN : ∀ a k, bval (putR S1 RA.unit) a k = bval S1 a k := fun a k => by
    rw [hpb]; cases bval S1 a k <;> rfl
  have hvR : Virt S0 (putR S1 RA.unit) := virt_trans hV1 (putR_virt _ _)
  have hw5 : store.wf (putR S1 RA.unit) := putR_wf hw3 fun _ _ _ _ h => by cases h
  obtain ⟨hd, d, hd1, hd2, hQ⟩ := ok (putR S1 RA.unit) bs hlen hbw (fun h h' => hh ((hrd0 h).trans h')) hw5 hvR (fun a k _ h2 => (hbN a k).trans (hout a k h2))
  have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
  have hbD : ∀ a k, D (a, k) = true → bval (putR S1 RA.unit) a k = bval S0 a k := fun a k hd' =>
    (hbN a k).trans (hout a k (hy a k (by rw [hπ _ hd']; simp)))
  have hsm : ∀ c, D c = true → (bval (putR S1 RA.unit) c.1 c.2).isSome := fun ⟨a, k⟩ hd' => by
    have e : a = y.a := L.mem _ hd'
    subst e
    obtain ⟨v, hv⟩ := bval_of_lt (S := putR S1 RA.unit) (a := y.a) (k := k) (by rw [← virt_len hvR]; exact hDin _ hd')
    simp [hv]
  refine ⟨(r.unlock D st' ι tk).owe d, f1, hp (πD D) (putR S1 RA.unit), tkG tk a', fun _ => none, ?_, .inr ⟨none, .inl rfl, .inl hd, hQ⟩⟩
  refine { val := hf1, fh := ?_, fi := ?_, kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun hw => absurd (hN bs0) (by rw [hw]; simp), nr := fun _ _ => rfl, uh := ?_, ug := ?_, mean := ?_, lin := ?_, bsy := fun hb => (hfree ((busy_held L _).1 hb)).elim, hld := fun i hi h => (List.mem_erase_of_ne hi).2 h, shr := ?_, dbt := fun h => .inr (hd2 (h.symm.imp id fun h => ⟨yv y f0, hrd0, ((cont_held L _).1 h).2⟩)), dho := fun i hi h => hd1 i h hi }
  · intro a k q v hh
    obtain ⟨h1, h2⟩ := hp_own hh
    simp only [TR.unlock, TR.owe] at h1
    split at h1
    · cases h1
    · rw [hbN, hout a k (hy a k (by rw [h1]; simp))] at h2
      exact .inl ⟨q, hp_some h1 h2⟩
  · intro a k q v hh
    obtain ⟨h1, h2⟩ := hp_own hh
    unfold πD at h1; split at h1
    · rename_i hd'; rw [hbD a k hd'] at h2
      exact .inl ⟨1, hp_some (hπ _ hd') h2⟩
    · cases h1
  · have : hp ((r.unlock D st' ι tk).owe d).π (putR S1 RA.unit) ⊙ hp (πD D) (putR S1 RA.unit) = hp r.π S0 ⊙ (RA.unit : SHeap) := by
      rw [op_unit]
      funext ⟨a, k⟩
      show hp ((r.unlock D st' ι tk).owe d).π (putR S1 RA.unit) (a, k) ⊙ hp (πD D) (putR S1 RA.unit) (a, k) = _
      cases hd' : D (a, k) with
      | true =>
        have e1 : hp ((r.unlock D st' ι tk).owe d).π (putR S1 RA.unit) (a, k) = .none := by unfold hp; simp [TR.unlock, TR.owe, hd']
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd')
        rw [e1, hp_some (q := 1) (π := πD D) (by simp [πD, hd']) hv, hp_some (q := 1) (v := v) (hπ _ hd') ((hbD a k hd').symm.trans hv)]
        rfl
      | false =>
        have e1 : hp (πD D) (putR S1 RA.unit) (a, k) = .none := by unfold hp; simp [πD, hd']
        rw [e1]
        show CellR.op _ .none = _
        rw [CellR.op_none]
        cases hπ' : r.π (a, k) with
        | none => unfold hp; simp [TR.unlock, TR.owe, hd', hπ']
        | some q =>
          have := (hbN a k).trans (hout a k (hy a k (by rw [hπ']; simp)))
          have h9 : ((r.unlock D st' ι tk).owe d).π (a, k) = some q := by simp [TR.unlock, TR.owe, hd', hπ']
          unfold hp; simp only [hπ', h9, this]
    show Upd _ (hp ((r.unlock D st' ι tk).owe d).π (putR S1 RA.unit) ⊙ hp (πD D) (putR S1 RA.unit))
    rw [this]; exact Upd.refl _
  · cases tk with
    | false => exact Upd.refl _
    | true =>
      rw [htok rfl]
      rintro ⟨f1, f2⟩ ⟨h1, h2⟩
      constructor
      · cases f1 with
        | none => trivial
        | _ => exact h1.elim
      · exact h2
  · rw [L.hK]
    exact ⟨rfl, .inl ⟨hfree, a', _, hw5, hsm, rfl, rfl, L.inv a' S0 _ (fun c hd' => (hbD c.1 c.2 hd').symm) hInv⟩⟩
  · cases tk with
    | false =>
      refine .inl ⟨show st' = r.st by simpa using hl, fun b hb => ?_⟩
      rcases hb with hb | hb
      · exact .inl hb
      · cases hb
    | true =>
      have htok := htok rfl
      simp only [ite_true] at hl
      rcases hl with ⟨h1, h2⟩ | ⟨nm, args, vs, h1, h2, h3, h4⟩
      · refine .inl ⟨h1, fun b hb => ?_⟩
        rcases hb with hb | hb
        · cases hb
        · injection hb with hb; subst hb; exact .inl (by rw [htok, h2])
      · refine .inr ⟨a, nm, args, vs, .inl htok, h1, h2, h3, fun b hb => ?_⟩
        rcases hb with hb | hb
        · cases hb
        · injection hb with hb; rw [← hb]; exact h4
  · intro a k q h1
    simp only [TR.unlock, TR.owe] at h1
    split at h1
    · cases h1
    · exact hp0.πs a k q h1

end
end Jeongbon.Logic.Conc
