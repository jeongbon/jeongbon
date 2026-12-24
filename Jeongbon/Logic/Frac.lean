import Jeongbon.Logic.AtomInv

/-!
# 칸 몫의 합 (무신뢰, design.md 8.6 "분수 권한 합치기")

- `fr c`: 칸이 쥔 몫(`own q`면 `q`, 아니면 0).
- `fsum L f`: 목록 위의 합. 지우기·거르기·덧붙이기로 나누는 보조정리.
- 유효한 합의 몫은 몫의 합이고 1을 넘지 않는다(`fr_big`).
- 프레임 보존 갱신은 칸의 몫을 늘리지 않는다(`upd_fr`).
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

def fr : CellR Nat → Rat
  | .own q _ => q
  | _ => 0

def fsum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + fsum l f

section

variable {α : Type}

@[simp] theorem fsum_nil (f : α → Rat) : fsum [] f = 0 := rfl
@[simp] theorem fsum_cons (a : α) (l : List α) (f : α → Rat) : fsum (a :: l) f = f a + fsum l f := rfl

theorem fsum_append (l1 l2 : List α) (f : α → Rat) : fsum (l1 ++ l2) f = fsum l1 f + fsum l2 f := by
  induction l1 with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem fsum_le {l : List α} {f g : α → Rat} (h : ∀ a ∈ l, f a ≤ g a) : fsum l f ≤ fsum l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp; grind

theorem fsum_congr {l : List α} {f g : α → Rat} (h : ∀ a ∈ l, f a = g a) : fsum l f = fsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem fsum_nonneg {l : List α} {f : α → Rat} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ fsum l f := by
  have h0 : fsum l (fun _ => (0 : Rat)) = 0 := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]; grind
  have := fsum_le (f := fun _ => 0) (g := f) h
  grind

theorem fsum_zero {l : List α} {f : α → Rat} (h : ∀ a ∈ l, f a = 0) : fsum l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]; grind

theorem fsum_erase [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) (f : α → Rat) :
    fsum l f = f x + fsum (l.erase x) f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax; simp
    · have hx' : x ∈ l := by
        simp at hx; rcases hx with h | h
        · exact absurd h.symm hax
        · exact h
      rw [List.erase_cons_tail (by simpa using hax)]
      simp [ih hx']; grind

theorem fsum_filter (l : List α) (p : α → Bool) (f : α → Rat) :
    fsum l f = fsum (l.filter p) f + fsum (l.filter fun a => !p a) f := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih] <;> grind

theorem nodup_filter {l : List α} (p : α → Bool) (h : l.Nodup) : (l.filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist h

end

theorem fr_nonneg {c : CellR Nat} (h : RA.valid c) : 0 ≤ fr c ∧ fr c ≤ 1 := by
  cases c with
  | none => simp [fr]; grind
  | own q v => have : 0 < q ∧ q ≤ 1 := h; simp only [fr]; grind
  | bad => exact h.elim

theorem fr_op {c1 c2 : CellR Nat} (h : RA.valid (c1 ⊙ c2)) : fr (c1 ⊙ c2) = fr c1 + fr c2 := by
  cases c1 with
  | none => show fr c2 = 0 + fr c2; grind
  | bad => cases c2 <;> exact (h : CellR.valid _).elim
  | own q v =>
    cases c2 with
    | none => show fr (.own q v) = fr (.own q v) + 0; grind
    | bad => exact (h : CellR.valid _).elim
    | own q' v' =>
      change CellR.valid (CellR.op _ _) at h
      show fr (CellR.op _ _) = q + q'
      simp only [CellR.op] at h ⊢
      split
      · rfl
      · rename_i hn; simp only [hn, ↓reduceIte] at h; exact h.elim

theorem fr_big {cs : List (CellR Nat)} (h : RA.valid (RA.big cs)) : fr (RA.big cs) = fsum cs fr := by
  induction cs with
  | nil => rfl
  | cons c l ih =>
    simp only [RA.big] at h ⊢
    rw [fr_op h, ih (RA.valid_op_right _ _ h)]; rfl

theorem big_apply {β : Type} (L : List β) (F : β → SHeap) (c : Nat × Nat) :
    (RA.big (L.map F)) c = RA.big (L.map fun u => F u c) := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map, RA.big]; show F a c ⊙ _ = _; rw [ih]

theorem fsum_map {β γ : Type} (L : List β) (g : β → γ) (f : γ → Rat) :
    fsum (L.map g) f = fsum L (fun u => f (g u)) := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- 두 묶음 합이 유효하면 몫의 합은 1 이하다 -/
theorem fsum_two_le {β γ : Type} (L : List β) (M : List γ) (F : β → SHeap) (H : γ → SHeap)
    (hv : RA.valid (RA.big (L.map F) ⊙ RA.big (M.map H))) (c : Nat × Nat) :
    fsum L (fun u => fr (F u c)) + fsum M (fun ι => fr (H ι c)) ≤ 1 := by
  have hc : RA.valid ((RA.big (L.map F)) c ⊙ (RA.big (M.map H)) c) := hv c
  rw [big_apply, big_apply] at hc
  have h1 := fr_op hc
  rw [fr_big (RA.valid_op _ _ hc), fr_big (RA.valid_op_right _ _ hc), fsum_map, fsum_map] at h1
  have := (fr_nonneg hc).2
  grind

/-- 칸 하나만 채운 힙 -/
def single (c : Nat × Nat) (x : CellR Nat) : SHeap := fun c' => if c' = c then x else .none

/-- 남은 몫을 채우는 칸 -/
def fill (x : CellR Nat) : CellR Nat :=
  match x with
  | .own q v => if q < 1 then .own (1 - q) v else .none
  | _ => .own 1 0

theorem fill_valid {x : CellR Nat} (hx : CellR.valid x) : CellR.valid (CellR.op x (fill x)) := by
  cases x with
  | none => simp [fill, CellR.op, CellR.valid]; grind
  | bad => exact hx.elim
  | own q v =>
    have : 0 < q ∧ q ≤ 1 := hx
    simp only [fill]
    split
    · simp only [CellR.op]
      split
      · simp only [CellR.valid]; grind
      · rename_i hn; exfalso; apply hn; grind
    · rw [CellR.op_none]; exact hx

theorem fill_bound {x y : CellR Nat} (hx : CellR.valid x) (hy : CellR.valid y)
    (h : CellR.valid (CellR.op y (fill x))) : fr y ≤ fr x := by
  cases x with
  | bad => exact hx.elim
  | none =>
    cases y with
    | none => simp [fr]
    | bad => exact hy.elim
    | own q v =>
      simp only [fill, CellR.op] at h
      split at h
      · simp only [CellR.valid] at h; grind
      · exact h.elim
  | own q0 v0 =>
    have h0 : 0 < q0 ∧ q0 ≤ 1 := hx
    by_cases hlt : q0 < 1
    · simp only [fill, hlt, ↓reduceIte] at h
      cases y with
      | none => simp only [fr]; grind
      | bad => exact hy.elim
      | own q v =>
        simp only [CellR.op] at h
        split at h
        · simp only [CellR.valid] at h; simp only [fr]; grind
        · exact h.elim
    · have := (fr_nonneg hy).2; simp only [fr] at this ⊢; grind

/-- 프레임 보존 갱신은 칸의 몫을 늘리지 않는다 -/
theorem upd_fr {A B : SHeap} (hA : RA.valid A) (hU : RA.Upd A B) (c : Nat × Nat) : fr (B c) ≤ fr (A c) := by
  have hB : RA.valid B := by
    have := hU RA.unit (by rw [RA.op_unit]; exact hA)
    rwa [RA.op_unit] at this
  have hAf : RA.valid (A ⊙ single c (fill (A c))) := by
    intro c'
    show CellR.valid (CellR.op (A c') (single c (fill (A c)) c'))
    by_cases hc' : c' = c
    · subst hc'; simp only [single, ↓reduceIte]; exact fill_valid (hA c')
    · simp only [single, hc', ↓reduceIte]; rw [CellR.op_none]; exact hA c'
  have hBf : CellR.valid (CellR.op (B c) (single c (fill (A c)) c)) := hU _ hAf c
  simp only [single, ↓reduceIte] at hBf
  exact fill_bound (hA c) (hB c) hBf

end Jeongbon.Logic.Conc
