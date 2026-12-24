import ArraysEx.Fn.prefix.Deps
import Jeongbon.Lib.ArrInfer

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn ArraysEx.Fn.prefix
  requires args = [] ∧ MemS fs m S 1114112
  ensures vs = [] ∧ MemS fs m S' 1114112 ∧
    wds S' m 1048860 1000 = (List.range 1000).map (fun i => ((wds S m 1048860 1000).take (i + 1)).sum % 2 ^ 32) ∧
    wds S' m 1052860 1000 = wds S m 1052860 1000
  by wpe_arr
