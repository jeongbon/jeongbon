import MathKit.Fn.mean.Deps

/-! # `mean`: 평균. 빌린 블록은 모두 돌려준다 -/

namespace MathKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn MathKit.Fn.mean (a b : Nat) (L : List (Nat × Nat)) (g : Option val) may_trap
  requires args = [i32c a, i32c b] ∧ World H fs m S L g ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures vs = [i32c ((a + b) / 2)] ∧ World H fs m S' L g ∧ Eff m S S' (Kept H L)

end MathKit
