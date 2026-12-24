import CartEx.Fn.get.Deps

/-! # `get`: `i`번째 수, 없으면 0 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.get (i n : Nat) (L : List (Nat × Nat)) (g : Option val)
  requires args = [i32c i] ∧ VecS H fs m S 1048632 4 n L g ∧ i < 2 ^ 32
  ensures S' = S ∧ vs = [i32c ((wds S m (sld32 S m x0 1048636) n).getD i 0)]

end CartEx
