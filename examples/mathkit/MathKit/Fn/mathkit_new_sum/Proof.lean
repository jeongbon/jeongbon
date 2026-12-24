import MathKit.Fn.mathkit_new_sum.Deps

/-! # `new_sum`: 새 블록에 두 수의 합을 놓는다 -/

namespace MathKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn MathKit.Fn.mathkit_new_sum (a b : Nat) (L : List (Nat × Nat)) (g : Option val) may_trap
  requires args = [i32c a, i32c b] ∧ World H fs m S L g ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures ∃ p, vs = [i32c p] ∧ p < 2 ^ 32 ∧ H.lo ≤ p ∧ p + 16 ≤ mlen S' m ∧ World H fs m S' ((p, cls 16) :: L) g ∧ sld 8 S' m x0 p = a + b ∧ Eff m S S' (Kept H L)
  by
    wpe_run

end MathKit
