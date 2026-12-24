import Jeongbon.Rules.AtF

/-!
# 락 (무신뢰, design.md 8.6)

락 단어 `y`가 0이면 열려 있고, 아니면 잠겨 있다. 열려 있는 동안 불변식이 영역 `D`의 바이트와 추상 상태의 열쇠를 갖고,
그 내용은 `Inv a`를 만족한다(`lockK`).
- `astep_acquire`: 0을 읽고 0이 아닌 값을 쓰는 원자 명령. 영역과 열쇠를 얻는다. 0이 아니면 아무것도 바뀌지 않는다.
- `astep_release`: 0을 쓰는 원자 명령. `Inv a'`를 보이고 돌려준다. 이 순간 호출이 일어난 것으로 할 수 있다.
- `tw_acquire`: 얻을 때까지 도는 루프.
락의 구현(스핀, 값의 종류, 폭)은 `AtF` 뒤에 숨는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab

def LHeld (y : ILoc) (f : Nat → Nat) : Prop := ∃ k, inY y k ∧ f k ≠ 0

def πD (D : Nat × Nat → Bool) : Perm := fun c => if D c then some 1 else none

def lockK {A U : Type} [RA U] (y : ILoc) (D : Nat × Nat → Bool) (Inv : A → store → Prop) : Meaning (GG A U) := fun f ri gi ki =>
  ki = (fun _ => none) ∧
  ((¬ LHeld y f ∧ ∃ a S', store.wf S' ∧ (∀ c, D c = true → (bval S' c.1 c.2).isSome) ∧ ri = hp (πD D) S' ∧ gi = (.some a, RA.unit) ∧ Inv a S') ∨
   (LHeld y f ∧ ri = RA.unit ∧ gi = RA.unit))

/-- 이름 `ι`가 위치 `y`의 락이고 영역 `D`를 지킨다 -/
structure LockAt {A U : Type} [RA U] (K : Nat → Meaning (GG A U)) (busy : Nat → (Nat → Nat) → Prop) (ι : Nat) (y : ILoc) (D : Nat × Nat → Bool)
    (Inv : A → store → Prop) : Prop where
  hK : K ι = lockK y D Inv
  hB : ∀ f, busy ι f ↔ LHeld y f
  inv : ∀ a S S', (∀ c, D c = true → bval S c.1 c.2 = bval S' c.1 c.2) → Inv a S → Inv a S'
  off : ∀ k, inY y k → D (y.a, k) = false
  mem : ∀ c, D c = true → c.1 = y.a

theorem hp_eq {π π' : Perm} {S S' : store} {a k : Nat} (h1 : π (a, k) = π' (a, k)) (h2 : bval S a k = bval S' a k) :
    hp π S (a, k) = hp π' S' (a, k) := by unfold hp; simp only [h1, h2]

/-- 바이트가 모두 0 -/
def Zb (bs : List byte) : Prop := ∀ b ∈ bs, byteVal b = 0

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

theorem held_iff {y : ILoc} {bs : List byte} {f0 : Nat → Nat} (hl : bs.length = y.len)
    (h : ∀ i, i < y.len → (bs[i]?).map byteVal = some (f0 (y.off + i))) : LHeld y f0 ↔ ¬ Zb bs := by
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3⟩ hz
    have h4 := h (k - y.off) (by omega)
    rw [List.getElem?_eq_getElem (by omega), show y.off + (k - y.off) = k by omega] at h4
    simp only [Option.map_some, Option.some.injEq] at h4
    exact h3 (h4 ▸ hz _ (List.getElem_mem _))
  · intro hz
    refine Classical.byContradiction fun hn => hz fun b hb => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    have h4 := h i (by omega)
    rw [List.getElem?_eq_getElem hi] at h4
    simp only [Option.map_some, Option.some.injEq] at h4
    refine Classical.byContradiction fun h5 => hn ⟨y.off + i, ⟨by omega, by omega⟩, ?_⟩
    rw [← h4]; exact h5

theorem busy_held {A U : Type} [RA U] {K : Nat → Meaning (GG A U)} {busy ι y D} {Inv : A → store → Prop} (L : LockAt K busy ι y D Inv) (f : Nat → Nat) :
    Busy busy ι y f ↔ LHeld y f := by
  constructor
  · rintro ⟨f', h1, h2⟩
    obtain ⟨k, h3, h4⟩ := (L.hB f').1 h2
    exact ⟨k, h3, by rw [← h1 k h3]; exact h4⟩
  · exact fun h => ⟨f, fun _ _ => rfl, (L.hB f).2 h⟩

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
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Nat → (Nat → Nat) → Prop}
  {ι : Nat} {y : ILoc} {D : Nat × Nat → Bool} {Inv : S.A → store → Prop} {F : frame} {S0 : store} {l : List instr}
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
def TR.lock (r : TR S.A U) (D : Nat × Nat → Bool) (a : S.A) (ι : Nat) : TR S.A U :=
  { r with π := fun c => if D c then some 1 else r.π c, tok := some a, hold := ι :: r.hold }

/-- 락을 놓은 뒤의 자원 -/
def TR.unlock (r : TR S.A U) (D : Nat × Nat → Bool) (st : CallSt) (ι : Nat) : TR S.A U :=
  { r with π := fun c => if D c then none else r.π c, tok := none, st := st, hold := r.hold.erase ι }

/-- `y` 밖과 `D` 밖은 그대로 -/
def SameOut (D : Nat × Nat → Bool) (y : ILoc) (S0 S' : store) : Prop :=
  ∀ a k, D (a, k) = false → ¬ (a = y.a ∧ inY y k) → bval S' a k = bval S0 a k

theorem astep_acquire (L : LockAt K busy ι y D Inv) (h : AtF I F l y true wr W R) {c : Option Cls} {r : TR S.A U} (hp0 : LockPre r S0 y ι cb)
    (hho : ι ∉ r.hold) (htok : r.tok = none) (hπ : ∀ c, D c = true → r.π c = none) (hDin : ∀ c, D c = true → c.2 < (bytesOf S0 y.a).length)
    (hW : ∀ bs, bs.length = y.len → Zb bs → ¬ Zb (W bs)) (hN : ∀ bs, bs.length = y.len → ¬ Zb bs → wr bs = false ∧ W bs = bs)
    {Q : TR S.A U → state → List instr → Prop}
    (ok : ∀ S' bs a, bs.length = y.len → Zb bs → store.wf S' → Virt S0 S' → SameOut D y S0 S' → Inv a S' →
      sdepth (R bs) ≤ S.depth ∧ Q (r.lock D a ι) (.«%;%» S' F) (R bs))
    (no : ∀ S' bs, bs.length = y.len → ¬ Zb bs → (∀ b ∈ bs, byte.wf b) → store.wf S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      sdepth (R bs) ≤ S.depth ∧ (∀ k, c = some k → k.ι = ι ∧ k.J (.«%;%» S' F) (R bs)) ∧ (c = none → Q r (.«%;%» S' F) (R bs))) :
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
  have hheld := held_iff hlen fun i hi => (hrd i hi).2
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
  have hheld1 : LHeld y f1 ↔ ¬ Zb (W bs) := held_iff hWl fun i hi => by
    rw [← hin i hi]; exact hf1 _ ⟨by omega, by omega⟩
  have hV1 : Virt S0 S1 := virt_trans hV hV2
  rw [L.hK] at hK
  obtain ⟨rfl, ⟨hz, a, S3, hw4, hsm, rfl, rfl, hInv⟩ | ⟨hh, rfl, rfl⟩⟩ := hK
  · -- 열려 있다: 얻는다
    have hz : Zb bs := Classical.byContradiction fun hn => hz (hheld.2 hn)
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
    obtain ⟨hd, hQ⟩ := ok _ bs a hlen hz hw5 hvR (fun a k h1 h2 => (hbN a k h1).trans (hout a k h2))
      (L.inv a S3 _ (fun c hd => (hbD c.1 c.2 hd).symm) hInv)
    refine .inr ⟨r.lock D a ι, f1, RA.unit, RA.unit, fun _ => none, .inl hd, ?_, hQ⟩
    have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
    refine { val := hf1, fh := ?_, fi := fun _ _ _ _ h => (nomatch h), kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, nr := fun h => (nomatch h), uh := ?_, ug := ?_, mean := ?_, lin := .inl ⟨rfl, ?_⟩, bsy := fun _ => .inl (.head _), hld := fun i _ h => .tail _ h, shr := ?_ }
    · intro a k q v hh
      obtain ⟨h1, h2⟩ := hp_own hh
      simp only [TR.lock] at h1
      split at h1
      · rename_i hd'; cases h1
        rw [hbD a k hd'] at h2
        exact .inr ⟨rfl, 1, hp_some (by simp [πD, hd']) h2⟩
      · rename_i hd'
        rw [hbN a k (by simpa using hd'), hout a k (hy a k (by rw [h1]; simp))] at h2
        exact .inl ⟨q, hp_some h1 h2⟩
    · have : hp r.π S0 ⊙ hp (πD D) S3 = hp (r.lock D a ι).π (putR S1 (hp (πD D) S3)) ⊙ (RA.unit : SHeap) := by
        rw [op_unit]
        funext ⟨a, k⟩
        show hp r.π S0 (a, k) ⊙ hp (πD D) S3 (a, k) = _
        cases hd' : D (a, k) with
        | true =>
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd')
          have e1 : hp r.π S0 (a, k) = .none := by unfold hp; simp [hπ _ hd']
          rw [e1, hp_some (q := 1) (π := πD D) (by simp [πD, hd']) hv,
            hp_some (q := 1) (v := v) (by simp [TR.lock, hd']) ((hbD a k hd').trans hv)]
          rfl
        | false =>
          have e1 : hp (πD D) S3 (a, k) = .none := by unfold hp; simp [πD, hd']
          rw [e1]
          show CellR.op _ .none = _
          rw [CellR.op_none]
          cases hπ' : r.π (a, k) with
          | none => unfold hp; simp [TR.lock, hd', hπ']
          | some q =>
            have := (hbN a k hd').trans (hout a k (hy a k (by rw [hπ']; simp)))
            have h9 : ∀ b, (r.lock D b ι).π (a, k) = some q := fun b => by simp [TR.lock, hd', hπ']
            exact hp_eq (hπ'.trans (h9 _).symm) this.symm
      show Upd (hp r.π S0 ⊙ hp (πD D) S3) _
      rw [this]; exact Upd.refl _
    · have : (((tokG r.tok, r.g) : GG S.A U) ⊙ (.some a, RA.unit)) = (((tokG (r.lock D a ι).tok, (r.lock D a ι).g) : GG S.A U) ⊙ (RA.unit : GG S.A U)) := by
        rw [op_unit, htok]
        show ((ExR.none ⊙ ExR.some a, r.g ⊙ RA.unit) : GG S.A U) = _
        rw [op_unit]; rfl
      rw [this]; exact Upd.refl _
    · rw [L.hK]; exact ⟨rfl, .inr ⟨hheld1.2 (hW bs hlen hz), rfl, rfl⟩⟩
    · intro b hb
      rcases hb with hb | hb
      · injection hb with hb; subst hb; exact .inr rfl
      · cases hb
    · intro a k q h1
      simp only [TR.lock] at h1
      split at h1
      · rename_i hd'; rw [show a = y.a from L.mem _ hd']; exact hp0.sh
      · exact hp0.πs a k q h1
  · -- 잠겨 있다
    have hz := hheld.1 hh
    obtain ⟨hwr, hWb⟩ := hN bs hlen hz
    have hpb := putR_bval' (S := S1) (h := (RA.unit : SHeap)) (fun _ _ _ _ h => by cases h)
    have hbN : ∀ a k, bval (putR S1 RA.unit) a k = bval S1 a k := fun a k => by
      rw [hpb]; cases bval S1 a k <;> rfl
    have hvR : Virt S0 (putR S1 RA.unit) := virt_trans hV1 (putR_virt _ _)
    obtain ⟨hd, hQ⟩ := no (putR S1 RA.unit) bs hlen hz hbw (putR_wf hw3 fun _ _ _ _ h => by cases h) hvR (fun a k _ h2 => (hbN a k).trans (hout a k h2))
    cases c with
    | some k =>
      obtain ⟨-, hJ, -⟩ := no S1 bs hlen hz hbw hw3 hV1 (fun a k _ h2 => hout a k h2)
      exact .inl ⟨k, rfl, (hJ k rfl).1, hd, (busy_held L _).2 hh, hwr, (hJ k rfl).2⟩
    | none =>
      refine .inr ⟨r, f1, RA.unit, RA.unit, fun _ => none, .inl hd, ?_, hQ.2 rfl⟩
      have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
      have hpe : hp r.π (putR S1 RA.unit) = hp r.π S0 := by
        funext ⟨a, k⟩
        cases hπ' : r.π (a, k) with
        | none => unfold hp; simp [hπ']
        | some q => unfold hp; simp only [hπ', hbN, hout a k (hy a k (by rw [hπ']; simp))]
      refine { val := hf1, fh := ?_, fi := fun _ _ _ _ h => (nomatch h), kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, nr := fun h => (nomatch h), uh := ?_, ug := Upd.refl _, mean := ?_, lin := .inl ⟨rfl, fun _ h => h⟩, bsy := fun _ => .inr ⟨(busy_held L _).2 hh, hho⟩, hld := fun i _ h => h, shr := hp0.πs }
      · show FromL _ _ _ (hp r.π (putR S1 RA.unit)); rw [hpe]; exact fun _ _ q _ h => .inl ⟨q, h⟩
      · show Upd _ (hp r.π (putR S1 RA.unit) ⊙ RA.unit); rw [hpe]; exact Upd.refl _
      · rw [L.hK]; exact ⟨rfl, .inr ⟨hheld1.2 (by rw [hWb]; exact hz), rfl, rfl⟩⟩

/-- 호출이 지금 일어난 것으로 하거나 그대로 둔다: 추상 상태 `a`에서 `a'`로, 호출 상태 `st`에서 `st'`로 -/
def Lin (S : ConcSpec) (a a' : S.A) (st st' : CallSt) : Prop :=
  (st' = st ∧ a' = a) ∨ ∃ nm args vs, st = .pend nm args ∧ S.ok a nm args vs ∧ st' = .done vs ∧ a' = S.next a nm args vs

theorem astep_release (L : LockAt K busy ι y D Inv) (h : AtF I F l y rd wr W R) {c : Option Cls} {r : TR S.A U} (hp0 : LockPre r S0 y ι cb)
    {a a' : S.A} {st' : CallSt} (htok : r.tok = some a) (hπ : ∀ c, D c = true → r.π c = some 1) (hDin : ∀ c, D c = true → c.2 < (bytesOf S0 y.a).length)
    (hl : Lin S a a' r.st st') (hInv : Inv a' S0)
    (hW : ∀ bs, bs.length = y.len → Zb (W bs)) (hN : ∀ bs, wr bs = true)
    {Q : TR S.A U → state → List instr → Prop}
    (ok : ∀ S' bs, bs.length = y.len → store.wf S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      sdepth (R bs) ≤ S.depth ∧ Q (r.unlock D st' ι) (.«%;%» S' F) (R bs)) :
    AStep S I K busy Q c r (.«%;%» S0 F) l := by
  refine ⟨ι, y, cb, rd, wr, hp0.kn, h.aa, hp0.sh, h.al, h.pos, h.acc, (h.step S0 hp0.wf hp0.len).1, ?_⟩
  intro f0 ri gi ki hK hv1 hv2 S2 bs0 hV hw2 hsame hlen0 hrd S' f' l' hst
  have hb2 : y.off + y.len ≤ (bytesOf S2 y.a).length := by rw [← virt_len hV]; exact hp0.len
  obtain ⟨e1, e2, hw3⟩ := (h.step S2 hw2 hb2).2 _ _ hst
  have hlen := slice_len hb2
  generalize slice (bytesOf S2 y.a) y.off y.len = bs at e1 e2 hw3 hlen
  injection e1 with e1 e3; subst e1; subst e3; subst e2
  have hsh2 : Shr S2 y.a := (shr_virt hV).2 hp0.sh
  have hWl := h.wlen bs hlen
  have hV2 : Virt S2 (putB S2 y.a y.off (W bs)) := putB_virt hsh2 (by rw [hWl]; exact hb2)
  have hout : ∀ a k, ¬ (a = y.a ∧ inY y k) → bval (putB S2 y.a y.off (W bs)) a k = bval S0 a k := fun a k hh => by
    rw [putB_out (by rw [hWl]; exact hb2) (by rw [hWl]; exact h.pos) (by rw [hWl]; exact hh)]; exact hsame a k hh
  have hin : ∀ i, i < y.len → bval (putB S2 y.a y.off (W bs)) y.a (y.off + i) = ((W bs)[i]?).map byteVal := fun i hi =>
    putB_in (by rw [hWl]; exact hb2) (by rw [hWl]; exact hi)
  refine ⟨hV2, .inr ?_⟩
  generalize hS1 : putB S2 y.a y.off (W bs) = S1 at hV2 hout hin hw3 ⊢
  let f1 : Nat → Nat := fun k => (bval S1 y.a k).getD 0
  have hf1 : ∀ k, inY y k → bval S1 y.a k = some (f1 k) := fun k hk => by
    obtain ⟨v, hv⟩ := bval_of_lt (S := S1) (a := y.a) (k := k) (by rw [← virt_len hV2]; have := hk.2; omega)
    simp only [f1, hv, Option.getD_some]
  have hheld1 : LHeld y f1 ↔ ¬ Zb (W bs) := held_iff hWl fun i hi => by
    rw [← hin i hi]; exact hf1 _ ⟨by omega, by omega⟩
  have hfree : ¬ LHeld y f1 := fun hh => hheld1.1 hh (hW bs hlen)
  have hV1 : Virt S0 S1 := virt_trans hV hV2
  rw [L.hK] at hK
  obtain ⟨rfl, ⟨-, a0, S3, -, -, -, rfl, -⟩ | ⟨hh, rfl, rfl⟩⟩ := hK
  · rw [htok] at hv2; exact hv2.1.elim
  have hpb := putR_bval' (S := S1) (h := (RA.unit : SHeap)) (fun _ _ _ _ h => by cases h)
  have hbN : ∀ a k, bval (putR S1 RA.unit) a k = bval S1 a k := fun a k => by
    rw [hpb]; cases bval S1 a k <;> rfl
  have hvR : Virt S0 (putR S1 RA.unit) := virt_trans hV1 (putR_virt _ _)
  have hw5 : store.wf (putR S1 RA.unit) := putR_wf hw3 fun _ _ _ _ h => by cases h
  obtain ⟨hd, hQ⟩ := ok (putR S1 RA.unit) bs hlen hw5 hvR (fun a k _ h2 => (hbN a k).trans (hout a k h2))
  have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
  have hbD : ∀ a k, D (a, k) = true → bval (putR S1 RA.unit) a k = bval S0 a k := fun a k hd' =>
    (hbN a k).trans (hout a k (hy a k (by rw [hπ _ hd']; simp)))
  have hsm : ∀ c, D c = true → (bval (putR S1 RA.unit) c.1 c.2).isSome := fun ⟨a, k⟩ hd' => by
    have e : a = y.a := L.mem _ hd'
    subst e
    obtain ⟨v, hv⟩ := bval_of_lt (S := putR S1 RA.unit) (a := y.a) (k := k) (by rw [← virt_len hvR]; exact hDin _ hd')
    simp [hv]
  refine ⟨r.unlock D st' ι, f1, hp (πD D) (putR S1 RA.unit), (.some a', RA.unit), fun _ => none, .inl hd, ?_, hQ⟩
  refine { val := hf1, fh := ?_, fi := ?_, kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun hw => absurd (hN bs0) (by rw [hw]; simp), nr := fun _ _ => rfl, uh := ?_, ug := ?_, mean := ?_, lin := ?_, bsy := fun hb => (hfree ((busy_held L _).1 hb)).elim, hld := fun i hi h => (List.mem_erase_of_ne hi).2 h, shr := ?_ }
  · intro a k q v hh
    obtain ⟨h1, h2⟩ := hp_own hh
    simp only [TR.unlock] at h1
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
  · have : hp (r.unlock D st' ι).π (putR S1 RA.unit) ⊙ hp (πD D) (putR S1 RA.unit) = hp r.π S0 ⊙ (RA.unit : SHeap) := by
      rw [op_unit]
      funext ⟨a, k⟩
      show hp (r.unlock D st' ι).π (putR S1 RA.unit) (a, k) ⊙ hp (πD D) (putR S1 RA.unit) (a, k) = _
      cases hd' : D (a, k) with
      | true =>
        have e1 : hp (r.unlock D st' ι).π (putR S1 RA.unit) (a, k) = .none := by unfold hp; simp [TR.unlock, hd']
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd')
        rw [e1, hp_some (q := 1) (π := πD D) (by simp [πD, hd']) hv, hp_some (q := 1) (v := v) (hπ _ hd') ((hbD a k hd').symm.trans hv)]
        rfl
      | false =>
        have e1 : hp (πD D) (putR S1 RA.unit) (a, k) = .none := by unfold hp; simp [πD, hd']
        rw [e1]
        show CellR.op _ .none = _
        rw [CellR.op_none]
        cases hπ' : r.π (a, k) with
        | none => unfold hp; simp [TR.unlock, hd', hπ']
        | some q =>
          have := (hbN a k).trans (hout a k (hy a k (by rw [hπ']; simp)))
          have h9 : (r.unlock D st' ι).π (a, k) = some q := by simp [TR.unlock, hd', hπ']
          unfold hp; simp only [hπ', h9, this]
    show Upd _ (hp (r.unlock D st' ι).π (putR S1 RA.unit) ⊙ hp (πD D) (putR S1 RA.unit))
    rw [this]; exact Upd.refl _
  · rw [htok]
    rintro ⟨f1, f2⟩ ⟨h1, h2⟩
    constructor
    · cases f1 with
      | none => trivial
      | _ => exact h1.elim
    · exact h2
  · rw [L.hK]
    exact ⟨rfl, .inl ⟨hfree, a', _, hw5, hsm, rfl, rfl, L.inv a' S0 _ (fun c hd' => (hbD c.1 c.2 hd').symm) hInv⟩⟩
  · rcases hl with ⟨h1, h2⟩ | ⟨nm, args, vs, h1, h2, h3, h4⟩
    · refine .inl ⟨h1, fun b hb => ?_⟩
      rcases hb with hb | hb
      · cases hb
      · injection hb with hb; subst hb; exact .inl (by rw [htok, h2])
    · refine .inr ⟨a, nm, args, vs, .inl htok, h1, h2, h3, fun b hb => ?_⟩
      rcases hb with hb | hb
      · cases hb
      · injection hb with hb; rw [← hb]; exact h4
  · intro a k q h1
    simp only [TR.unlock] at h1
    split at h1
    · cases h1
    · exact hp0.πs a k q h1

variable {kp : Prop} {Φ : TR S.A U → state → List instr → Prop}

/-- 락을 얻으려 도는 루프의 머리 -/
structure SpinHd (S : ConcSpec) {U : Type} [RA U] (I : Impl) (K : Nat → Meaning (GG S.A U)) (busy : Nat → (Nat → Nat) → Prop) (kp : Prop)
    (Φ : TR S.A U → state → List instr → Prop) (y : ILoc) (D : Nat × Nat → Bool) (Inv : S.A → store → Prop) (ι cb : Nat)
    (r : TR S.A U) (H : state → List instr → Prop) (S0 : store) (F : frame) (l : List instr) (wr : List byte → Bool) (W : List byte → List byte)
    (R : List byte → List instr) : Prop where
  at' : AtF I F l y true wr W R
  pre : LockPre r S0 y ι cb
  din : ∀ c, D c = true → c.2 < (bytesOf S0 y.a).length
  hW : ∀ bs, bs.length = y.len → Zb bs → ¬ Zb (W bs)
  hN : ∀ bs, bs.length = y.len → ¬ Zb bs → wr bs = false ∧ W bs = bs
  ok : ∀ S' bs a, bs.length = y.len → Zb bs → store.wf S' → Virt S0 S' → SameOut D y S0 S' → Inv a S' →
      sdepth (R bs) ≤ S.depth ∧ TW S I K busy kp Φ none (r.lock D a ι) (.«%;%» S' F) (R bs)
  no : ∀ S' bs, bs.length = y.len → ¬ Zb bs → (∀ b ∈ bs, byte.wf b) → store.wf S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      sdepth (R bs) ≤ S.depth ∧
      @WPK I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect I.rtrunc noHost
        (Rt S kp r (some ⟨ι, fun _ _ => False⟩) S') (fun z l => state.wf z ∧ H z l) (.«%;%» S' F) (R bs)

/-- **락을 얻는 루프** -/
theorem tw_acquire (L : LockAt K busy ι y D Inv) {r : TR S.A U} (hh : ∀ i ∈ r.hold, i < ι) (htok : r.tok = none) (hπ : ∀ c, D c = true → r.π c = none)
    {H : state → List instr → Prop}
    (hd : ∀ z l, H z l → ∃ S0 F wr W R, z = .«%;%» S0 F ∧ SpinHd S I K busy kp Φ y D Inv ι cb r H S0 F l wr W R) :
    ∀ z l, H z l → TW S I K busy kp Φ none r z l := by
  have hho : ι ∉ r.hold := fun h => Nat.lt_irrefl _ (hh ι h)
  let J : state → List instr → Prop := fun z l => sdepth l ≤ S.depth ∧
      @WPK I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect I.rtrunc noHost
        (Rt S kp r (some ⟨ι, fun _ _ => False⟩) («$sof» z)) (fun z l => state.wf z ∧ H z l) z l
  have A : ∀ z l, H z l → TW S I K busy kp Φ (some ⟨ι, J⟩) r z l := fun z l hz => by
    obtain ⟨S0, F, wr, W, R, rfl, h⟩ := hd z l hz
    refine tw_atom (astep_acquire L h.at' h.pre hho htok hπ h.din h.hW h.hN h.ok fun S' bs h1 h2 h3 h4 h5 h6 => ?_)
    obtain ⟨h7, h8⟩ := h.no S' bs h1 h2 h3 h4 h5 h6
    exact ⟨h7, fun k hk => by cases hk; exact ⟨rfl, h7, h8⟩, fun h => by cases h⟩
  have B : ∀ z l, J z l → TW S I K busy kp Φ (some ⟨ι, J⟩) r z l := fun z l ⟨h1, h2⟩ => by
    refine tw_of_wp (S0 := «$sof» z) ?_ (.refl _ _) (.inl h1)
    have e : Rt S kp r (some ⟨ι, J⟩) («$sof» z) = Rt S kp r (some ⟨ι, fun _ _ => False⟩) («$sof» z) := by
      unfold Rt Mt; simp
    rw [e]
    useI I, noHost
    exact h2.mono fun z l h => ⟨h.1, fun _ _ => A z l h.2⟩
  intro z l hz
  obtain ⟨S0, F, wr, W, R, rfl, h⟩ := hd z l hz
  refine tw_atom (astep_acquire L h.at' h.pre hho htok hπ h.din h.hW h.hN h.ok fun S' bs h1 h2 h3 h4 h5 h6 => ?_)
  obtain ⟨h7, h8⟩ := h.no S' bs h1 h2 h3 h4 h5 h6
  exact ⟨h7, fun k hk => by (cases hk), fun _ => tw_enter ⟨ι, J⟩ hh ⟨h7, h8⟩ B⟩

end
end Jeongbon.Logic.Conc
