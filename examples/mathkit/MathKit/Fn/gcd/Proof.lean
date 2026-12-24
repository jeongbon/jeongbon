import MathKit.Fn.gcd.Deps

/-! # `gcd`: 유클리드 호제법 -/

namespace MathKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn MathKit.Fn.gcd (a b : Nat)
  requires args = [i32c a, i32c b] ∧ S.FUNCS = fs ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures S' = S ∧ vs = [i32c (Nat.gcd a b)] ∧ Nat.gcd a b < 2 ^ 32

end MathKit
