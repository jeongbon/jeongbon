import Jeongbon.Logic.SIInv

/-!
# 자원 옮기기와 합성 가능 (무신뢰, design.md 8.6·8.9)

주인 `t`와 불변식 `ι`의 자원 합을 프레임 보존 갱신(`Upd`)으로 바꾸면(칸을 불변식에 넣거나 꺼냄,
고스트 갱신), 나머지 주인·불변식은 그대로이므로 합성 가능(`Compat2`)이 남는다(`compat2_move`).
주인 혼자의 갱신(`compat2_own`)은 그 특수한 경우다. 락·채널 같은 부품의 열기·닫기 스텝이 이것을 쓴다.
-/

namespace Jeongbon.Logic.Conc

open RA Jeongbon.Wasm

section

variable {A : Type} [RA A]

instance : Std.Associative (RA.op (α := A)) := ⟨op_assoc⟩
instance : Std.Commutative (RA.op (α := A)) := ⟨op_comm⟩

/-- 주인 쪽과 불변식 쪽 자원의 합성 가능 -/
def CompatAB {K : Type} (f : K → A) (g : Nat → A) : Prop :=
  ∀ (L : List K) (M : List Nat), L.Nodup → M.Nodup → valid (big (L.map f) ⊙ big (M.map g))

theorem big_erase {K : Type} [DecidableEq K] (f : K → A) :
    ∀ {L : List K} {u : K}, u ∈ L → big (L.map f) = f u ⊙ big ((L.erase u).map f)
  | [], _, h => by cases h
  | v :: l, u, h => by
    by_cases hv : v = u
    · subst hv; simp [big]
    · have hu : u ∈ l := by simpa [Ne.symm hv] using h
      rw [List.erase_cons_tail (by simpa using hv)]
      simp only [List.map_cons, big]
      rw [big_erase f hu, op_left_comm]

theorem big_erase_not {K : Type} [DecidableEq K] (f : K → A) {L : List K} {u : K} (h : u ∉ L) :
    big (L.map f) = big ((L.erase u).map f) := by
  rw [List.erase_of_not_mem h]

theorem map_erase_eq {K : Type} [DecidableEq K] {f f' : K → A} {L : List K} {u : K} (hL : L.Nodup)
    (hf : ∀ v, v ≠ u → f' v = f v) : (L.erase u).map f' = (L.erase u).map f := by
  apply List.map_congr_left
  intro v hv
  apply hf
  intro hvu; subst hvu
  exact (List.Nodup.not_mem_erase hL) hv

/-- **옮기기** -/
theorem compatAB_move {K : Type} [DecidableEq K] {f : K → A} {g : Nat → A} (h : CompatAB f g)
    {t : K} {ι : Nat} {a' b' : A} (hu : Upd (f t ⊙ g ι) (a' ⊙ b')) :
    CompatAB (fun v => if v = t then a' else f v) (fun j => if j = ι then b' else g j) := by
  intro L M hL hM
  have hL1 : (t :: L.erase t).Nodup := List.nodup_cons.mpr ⟨List.Nodup.not_mem_erase hL, hL.erase t⟩
  have hM1 : (ι :: M.erase ι).Nodup := List.nodup_cons.mpr ⟨List.Nodup.not_mem_erase hM, hM.erase ι⟩
  have hold := h _ _ hL1 hM1
  simp only [List.map_cons, big] at hold
  have eL : (L.erase t).map (fun v => if v = t then a' else f v) = (L.erase t).map f :=
    map_erase_eq hL fun v hv => by simp [hv]
  have eM : (M.erase ι).map (fun j => if j = ι then b' else g j) = (M.erase ι).map g :=
    map_erase_eq hM fun j hj => by simp [hj]
  have key : ∀ X Y : A, valid (f t ⊙ X ⊙ (g ι ⊙ Y)) →
      valid (a' ⊙ X ⊙ (b' ⊙ Y)) ∧ valid (X ⊙ (b' ⊙ Y)) ∧ valid (a' ⊙ X ⊙ Y) ∧ valid (X ⊙ Y) := by
    intro X Y hv
    have e1 : f t ⊙ X ⊙ (g ι ⊙ Y) = (f t ⊙ g ι) ⊙ (X ⊙ Y) := by ac_rfl
    rw [e1] at hv
    have hn := hu _ hv
    have e2 : (a' ⊙ b') ⊙ (X ⊙ Y) = a' ⊙ X ⊙ (b' ⊙ Y) := by ac_rfl
    have e3 : (a' ⊙ b') ⊙ (X ⊙ Y) = a' ⊙ (X ⊙ (b' ⊙ Y)) := by ac_rfl
    have e4 : (a' ⊙ b') ⊙ (X ⊙ Y) = b' ⊙ (a' ⊙ X ⊙ Y) := by ac_rfl
    have e5 : (a' ⊙ b') ⊙ (X ⊙ Y) = (a' ⊙ b') ⊙ (X ⊙ Y) := rfl
    refine ⟨e2 ▸ hn, valid_op_right _ _ (e3 ▸ hn), valid_op_right _ _ (e4 ▸ hn), valid_op_right _ _ (e5 ▸ hn)⟩
  obtain ⟨k1, k2, k3, k4⟩ := key _ _ hold
  by_cases htL : t ∈ L <;> by_cases hιM : ι ∈ M
  · rw [big_erase _ htL, big_erase _ hιM, eL, eM]; simpa using k1
  · rw [big_erase _ htL, big_erase_not _ hιM, eL, eM]; simpa using k3
  · rw [big_erase_not _ htL, big_erase _ hιM, eL, eM]; simpa using k2
  · rw [big_erase_not _ htL, big_erase_not _ hιM, eL, eM]; exact k4

end

variable {G : Type} [RA G]

theorem compat2_split {rs : Option Nat → OwnR G} {W : World G} (h : Compat2 rs W) :
    CompatAB (fun u => (rs u).heap) W.ri ∧ CompatAB (fun u => (rs u).ghost) W.gi :=
  ⟨fun L M hL hM => by simpa [List.map_map] using (h L M hL hM).1,
   fun L M hL hM => by simpa [List.map_map] using (h L M hL hM).2⟩

/-- **주인 `t`와 불변식 `ι` 사이의 옮기기** -/
theorem compat2_move {rs : Option Nat → OwnR G} {W : World G} (h : Compat2 rs W) {t : Option Nat}
    {ι : Nat} {r' : OwnR G} {ri' : SHeap} {gi' : G}
    (hh : Upd ((rs t).heap ⊙ W.ri ι) (r'.heap ⊙ ri')) (hg : Upd ((rs t).ghost ⊙ W.gi ι) (r'.ghost ⊙ gi')) :
    Compat2 (setR rs t r') { W with ri := upd W.ri ι ri', gi := upd W.gi ι gi' } := by
  obtain ⟨h1, h2⟩ := compat2_split h
  have m1 := compatAB_move h1 hh
  have m2 := compatAB_move h2 hg
  have e1 : (fun u => (setR rs t r' u).heap) = fun v => if v = t then r'.heap else (rs v).heap := by
    funext u; simp only [setR]; split <;> rfl
  have e2 : (fun u => (setR rs t r' u).ghost) = fun v => if v = t then r'.ghost else (rs v).ghost := by
    funext u; simp only [setR]; split <;> rfl
  intro L M hL hM
  constructor
  · show valid (big (L.map fun u => (setR rs t r' u).heap) ⊙ big (M.map (upd W.ri ι ri')))
    rw [e1]; exact m1 L M hL hM
  · show valid (big (L.map fun u => (setR rs t r' u).ghost) ⊙ big (M.map (upd W.gi ι gi')))
    rw [e2]; exact m2 L M hL hM

end Jeongbon.Logic.Conc
