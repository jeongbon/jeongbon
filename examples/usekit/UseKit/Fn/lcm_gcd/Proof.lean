import UseKit.Fn.lcm_gcd.Deps

/-! # `lcm_gcd`: 최소공배수와 최대공약수의 곱은 두 수의 곱이다 -/

namespace UseKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn UseKit.Fn.lcm_gcd (a b : Nat)
  requires args = [i32c a, i32c b] ∧ S.FUNCS = fs ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures S' = S ∧ vs = [i32c (a * b % 2 ^ 32)]
  by
    wpe_run
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, Nat.gcd_mul_lcm]

end UseKit
