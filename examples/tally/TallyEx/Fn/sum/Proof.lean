import TallyEx.Fn.sum.Deps

/-! # `sum`: 앞 `n`개의 합 -/

namespace TallyEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn TallyEx.Fn.sum (n : Nat)
  requires args = [] ∧ MemS fs m S 1114112 ∧ n ≤ 256 ∧ sld32 S m x0 1048576 = n
  ensures S' = S ∧ vs = [i32c (wsum S m 1048592 n % 2 ^ 32)]
  by wpe_auto

end TallyEx
