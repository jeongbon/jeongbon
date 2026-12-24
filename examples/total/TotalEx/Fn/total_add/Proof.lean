import TotalEx.Fn.total_add.Deps

/-! # `add`: 버퍼의 앞 `n`개를 더한다 -/

namespace TotalEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn TotalEx.Fn.total_add (n x : Nat)
  requires args = [i32c n, i32c x] ∧ n ≤ 64 ∧ x < 2 ^ 32 ∧ MemS fs m S 1114112
  ensures vs = [i32c ((x + (wds S m 1048576 n).sum) % 2 ^ 32)] ∧ S' = S

end TotalEx
