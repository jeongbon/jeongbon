import Jeongbon.Num.Inv

/-!
# `$irem_`을 계산한다 (무신뢰, design.md 8.4)

IL의 "추측" 절(`j_1 = signed(i_1)`, `j_2 = signed(i_2)`)은 맞는 추측이 하나뿐이라 그 값을 바로 넣으면 된다.
`cirem`의 본문은 `Spec.lean`의 정의에서 추측만 바꾼 것이다.
-/

set_option linter.deprecated false

namespace Jeongbon.Num
open Jeongbon.Wasm

/-- 값이 정해진 두 정수의 추측 -/
def cguess2 {R : Type} (A B : Option Int) (K : Int → Int → Option (Option R)) : Option (Option R) :=
  match A, B with
  | some a, some b => match K a b with
    | some (some r) => some (some r)
    | _ => none
  | _, _ => some none

theorem guess_uniq {R : Type} (ok : Int × Int → Prop) (hok : ∀ g, ok g) (k : Int × Int → Option (Option R)) (a b : Int)
    (h : ∀ g, g ≠ (a, b) → k g = none) :
    guessC ok k = match k (a, b) with
      | some (some r) => some (some r)
      | _ => none := by
  have hn : ∃ g, ok g ∧ k g = none := ⟨(a + 1, b), hok _, h _ (by simp; omega)⟩
  unfold guessC
  by_cases hK : ∃ r, k (a, b) = some (some r)
  · obtain ⟨r, hr⟩ := hK
    have hex : ∃ r g, ok g ∧ k g = some (some r) := ⟨r, _, hok _, hr⟩
    rw [dif_pos hex]
    obtain ⟨g, -, hg⟩ := Classical.choose_spec hex
    have e : g = (a, b) := Classical.byContradiction fun hc => by rw [h g hc] at hg; cases hg
    rw [e, hr] at hg
    simp only [Option.some.injEq] at hg
    rw [hr, ← hg]
  · have hno : ¬ ∃ r g, ok g ∧ k g = some (some r) := by
      rintro ⟨r, g, -, hg⟩
      have e : g = (a, b) := Classical.byContradiction fun hc => by rw [h g hc] at hg; cases hg
      exact hK ⟨r, e ▸ hg⟩
    rw [dif_neg hno, if_pos hn]
    cases h : k (a, b) with
    | none => rfl
    | some x => cases x with
      | none => rfl
      | some r => exact absurd ⟨r, h⟩ hK

theorem guess2 {R : Type} (A B : Option Int) (K : Int → Int → Option (Option R)) :
    guessC (fun (g : Int × Int) => match g with | (_, _) => True) (fun (g : Int × Int) => match g with
      | (j_1, j_2) => (match (A >>= fun v => some (decide (j_1 = v))) >>= fun x => (B >>= fun v => some (decide (j_2 = v))) >>= fun y =>
          some (x && y) with | none => some none | some t => if t = true then K j_1 j_2 else none)) = cguess2 A B K := by
  cases A with
  | none =>
    unfold guessC cguess2
    rw [dif_neg (by rintro ⟨r, ⟨x, y⟩, -, h⟩; cases h), if_neg (by rintro ⟨⟨x, y⟩, -, h⟩; cases h)]
  | some a =>
    cases B with
    | none =>
      unfold guessC cguess2
      rw [dif_neg (by rintro ⟨r, ⟨x, y⟩, -, h⟩; cases h), if_neg (by rintro ⟨⟨x, y⟩, -, h⟩; cases h)]
    | some b =>
      rw [guess_uniq _ (fun ⟨_, _⟩ => trivial) _ a b]
      · simp [cguess2]
      · rintro ⟨x, y⟩ hne
        have : ¬ (x = a ∧ y = b) := fun ⟨h1, h2⟩ => hne (by rw [h1, h2])
        simp; intro h1 h2; exact absurd ⟨h1, h2⟩ this

/-- 추측이 맞았을 때의 결과 -/
def remK (N' : N) (j_1 j_2 : Int) : Option (Option (Option (iN N'))) :=
  (some (((((((((((ratDiv (((j_1 : Int) : Rat)) (((j_2 : Int) : Rat))) >>= fun v248 => some (v248)) >>= fun v249 => some («$truncz» (v249))) >>= fun v250 => some ((j_2 * v250))) >>= fun v251 => some ((j_1 - v251))) >>= fun v252 => some (v252)) >>= fun v253 => «$inv_signed_» (N') (v253)) >>= fun v254 => some (v254)) >>= fun v255 => (@uN.«%».ok? (N') (v255)) >>= fun _ => some (@uN.«%» (N') (v255))) >>= fun v256 => some (some (v256))) >>= fun v257 => some (v257)))

def cirem (N' : N) (sx' : sx) (iN' : iN (N')) (iN'' : iN (N')) : Option (Option (iN (N'))) :=
  let κ4 := fun (N' : N) (sx' : sx) (iN' : iN (N')) (iN'' : iN (N')) (_ : Unit) => (none : Option (Option (iN (N'))))
  let κ3 := fun (N' : N) (sx' : sx) (iN' : iN (N')) (iN'' : iN (N')) (_ : Unit) => (match sx', iN', iN'' with | sx.S, i_1, i_2 => ((match cguess2 ((«$signed_» (N') (((match i_1 with | uN.«%» x0 => x0)))) >>= fun v260 => some (v260)) ((«$signed_» (N') (((match i_2 with | uN.«%» x0 => x0)))) >>= fun v258 => some (v258)) (remK N') with | none => κ4 (N') ((sx.S)) ((i_1)) ((i_2)) () | some v265 => v265)) | v266, v267, v268 => κ4 (N') (v266) (v267) (v268) () : Option (Option (iN (N'))))
  let κ2 := fun (N' : N) (sx' : sx) (iN' : iN (N')) (iN'' : iN (N')) (_ : Unit) => (match sx', iN', iN'' with | sx.S, i_1, uN.«%» (0) => (some (none)) | v245, v246, v247 => κ3 (N') (v245) (v246) (v247) () : Option (Option (iN (N'))))
  let κ1 := fun (N' : N) (sx' : sx) (iN' : iN (N')) (iN'' : iN (N')) (_ : Unit) => (match sx', iN', iN'' with | sx.U, i_1, i_2 => ((((((((((ratDiv (((((match i_1 with | uN.«%» x0 => x0)) : Nat) : Rat)) (((((match i_2 with | uN.«%» x0 => x0)) : Nat) : Rat))) >>= fun v233 => some (v233)) >>= fun v234 => some («$truncz» (v234))) >>= fun v235 => some ((((((match i_2 with | uN.«%» x0 => x0)) : Nat) : Int) * v235))) >>= fun v236 => some ((((((match i_1 with | uN.«%» x0 => x0)) : Nat) : Int) - v236))) >>= fun v237 => intToNat (v237)) >>= fun v238 => some (v238)) >>= fun v239 => (@uN.«%».ok? (N') (v239)) >>= fun _ => some (@uN.«%» (N') (v239))) >>= fun v240 => some (some (v240))) >>= fun v241 => some (v241)) | v242, v243, v244 => κ2 (N') (v242) (v243) (v244) () : Option (Option (iN (N'))))
  let κ0 := fun (N' : N) (sx' : sx) (iN' : iN (N')) (iN'' : iN (N')) (_ : Unit) => (match sx', iN', iN'' with | sx.U, i_1, uN.«%» (0) => (some (none)) | v230, v231, v232 => κ1 (N') (v230) (v231) (v232) () : Option (Option (iN (N'))))
  κ0 (N') (sx') (iN') (iN'') ()

theorem irem_all : «$irem_» = cirem := by
  funext N s i1 i2
  obtain ⟨n1⟩ := i1
  obtain ⟨n2⟩ := i2
  cases s <;> cases n2 with
  | zero => rfl
  | succ n2 => first
    | rfl
    | exact congrArg (fun (x : Option (Option (Option (iN N)))) => match x with | none => none | some v => v)
        (guess2 («$signed_» N n1 >>= fun v => some v) («$signed_» N (n2 + 1) >>= fun v => some v) (remK N))

end Jeongbon.Num
