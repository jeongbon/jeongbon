import TallyEx.Fn.add.Deps

/-! # `add`: 자리가 남았으면 끝에 적는다 -/

namespace TallyEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn TallyEx.Fn.add (x n : Nat)
  requires args = [i32c x] ∧ MemS fs m S 1114112 ∧ x < 2 ^ 32 ∧ n ≤ 256 ∧ sld32 S m x0 1048576 = n
  ensures MemS fs m S' 1114112 ∧
    (n < 256 → vs = [i32c 1] ∧ sld32 S' m x0 1048576 = n + 1 ∧ wds S' m 1048592 (n + 1) = wds S m 1048592 n ++ [x]) ∧
    (256 ≤ n → vs = [i32c 0] ∧ S' = S)

end TallyEx
