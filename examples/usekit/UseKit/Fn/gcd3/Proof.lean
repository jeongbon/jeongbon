import UseKit.Fn.gcd3.Deps

/-! # `gcd3`: 라이브러리의 `gcd`를 두 번 -/

namespace UseKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn UseKit.Fn.gcd3 (a b c : Nat)
  requires args = [i32c a, i32c b, i32c c] ∧ S.FUNCS = fs ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32
  ensures S' = S ∧ vs = [i32c (Nat.gcd (Nat.gcd a b) c)]

end UseKit
