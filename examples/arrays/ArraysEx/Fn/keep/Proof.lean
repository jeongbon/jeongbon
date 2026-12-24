import ArraysEx.Fn.keep.Deps
import Jeongbon.Lib.ArrInfer

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn ArraysEx.Fn.keep (k : Nat)
  requires args = [i32c k] ∧ MemS fs m S 1114112 ∧ k < 2 ^ 32
  ensures vs = [i32c ((wds S m 1048860 1000).filter (decide <| · < k)).length] ∧ MemS fs m S' 1114112 ∧
    wds S' m 1048860 1000 = wds S m 1048860 1000 ∧
    wds S' m 1052860 1000 = (wds S m 1048860 1000).filter (decide <| · < k) ++ (wds S m 1052860 1000).drop ((wds S m 1048860 1000).filter (decide <| · < k)).length
  by wpe_arr
