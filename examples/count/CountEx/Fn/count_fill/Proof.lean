import CountEx.Fn.count_fill.Deps

/-! # `fill`: 버퍼의 앞 `n`개를 `i`, `i + 1`, …로 채운다 -/

namespace CountEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CountEx.Fn.count_fill (n i : Nat)
  requires args = [i32c n, i32c i] ∧ n ≤ 64 ∧ i + n < 2 ^ 32 ∧ MemS fs m S 1114112
  ensures vs = [] ∧ MemS fs m S' 1114112 ∧ wds S' m 1048576 n = (List.range n).map (i + ·)

end CountEx
