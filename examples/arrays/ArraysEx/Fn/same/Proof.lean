import ArraysEx.Fn.same.Deps
import Jeongbon.Lib.ArrInfer

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn ArraysEx.Fn.same
  requires args = [] ∧ MemS fs m S 1114112
  ensures vs = [i32c (if wds S m 1048860 1000 = wds S m 1052860 1000 then 1 else 0)] ∧ MemS fs m S' 1114112 ∧
    wds S' m 1048860 1000 = wds S m 1048860 1000 ∧
    wds S' m 1052860 1000 = wds S m 1052860 1000
  by wpe_arr
