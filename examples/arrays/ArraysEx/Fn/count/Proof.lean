import ArraysEx.Fn.count.Deps
import Jeongbon.Lib.ArrInfer

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn ArraysEx.Fn.count (v : Nat)
  requires args = [i32c v] ∧ MemS fs m S 1114112 ∧ v < 2 ^ 32
  ensures vs = [i32c ((wds S m 1048860 1000).countP (· == v))] ∧ MemS fs m S' 1114112 ∧
    wds S' m 1048860 1000 = wds S m 1048860 1000 ∧
    wds S' m 1052860 1000 = wds S m 1052860 1000
  by wpe_arr
