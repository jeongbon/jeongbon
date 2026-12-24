import MathKit.Fn.lcm.Deps

/-! # `lcm`: 최대공약수로 나눠 곱한다 -/

namespace MathKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

theorem lcm_eq (a b : Nat) : a / Nat.gcd a b * b = Nat.lcm a b := by
  rw [Nat.lcm, Nat.div_mul_right_comm (Nat.gcd_dvd_left a b)]

jb_fn MathKit.Fn.lcm (a b : Nat)
  requires args = [i32c a, i32c b] ∧ S.FUNCS = fs ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures S' = S ∧ vs = [i32c (Nat.lcm a b % 2 ^ 32)]
  by
    wpe_run
    all_goals first
      | (rw [lcm_eq]; done)
      | (subst_vars; rw [← lcm_eq, ‹Nat.gcd _ _ = 0›, Nat.div_zero, Nat.zero_mul]; done)
      | skip

end MathKit
