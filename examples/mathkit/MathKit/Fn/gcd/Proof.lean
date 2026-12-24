import MathKit.Fn.gcd.Deps

/-! # `gcd`: 유클리드 호제법 -/

namespace MathKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

/-- 유클리드 호제법의 한 걸음 -/
theorem gcd_step (x y : Nat) : Nat.gcd x y = Nat.gcd y (x % y) := by
  rw [Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]

theorem gcd_end {x y g : Nat} (h : Nat.gcd x y = g) (h0 : x % y = 0) : y = g := by
  rw [← h, gcd_step, h0, Nat.gcd_zero_right]

theorem gcd_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Nat.gcd a b < 2 ^ 32 := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simpa using hb
  · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b h) ha

jb_fn MathKit.Fn.gcd (a b : Nat)
  requires args = [i32c a, i32c b] ∧ S.FUNCS = fs ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures S' = S ∧ vs = [i32c (Nat.gcd a b)] ∧ Nat.gcd a b < 2 ^ 32
  by
    jb_loop 0 (X : store) (x y t : Nat)
      locals [i32c x, i32c y, i32c t]
      invariant X = S ∧ y ≠ 0 ∧ x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ t < 2 ^ 32 ∧ Nat.gcd x y = Nat.gcd a b
      decreasing y
    wpe_run
    -- 한 바퀴 돌아도 최대공약수가 같고, 끝나면 나머지가 0이다
    all_goals first
      | exact gcd_lt (by assumption) (by assumption)
      | (subst_vars; simp only [Nat.gcd_zero_right]; done)
      | (rw [← gcd_step]; assumption)
      | (have e := gcd_end (by assumption) (by assumption); rw [e])

end MathKit
