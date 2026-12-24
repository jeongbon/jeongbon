import TallyEx.Fn.largest.Deps

/-! # `largest`: 앞 `n`개 가운데 가장 큰 수 -/

namespace TallyEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

/-- 단어 `k`개의 최댓값 -/
def mx (S : store) (m : moduleinst) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (sld32 S m x0 (p + 4 * k)) (mx S m p k)

jb_fn TallyEx.Fn.largest (n : Nat)
  requires args = [] ∧ MemS fs m S 1114112 ∧ n ≤ 256 ∧ sld32 S m x0 1048576 = n
  ensures S' = S ∧ vs = [i32c (mx S m 1048592 n)]
  by
    jb_loop 0 (b c p t : Nat)
      locals [i32c b, i32c c, i32c p, i32c t]
      invariant 0 < c ∧ c ≤ n ∧ p = 1048592 + 4 * (n - c) ∧ b = mx S m 1048592 (n - c) ∧ b < 2 ^ 32
      decreasing c
    wpe_run
    all_goals wpe_vc [mx]

end TallyEx
