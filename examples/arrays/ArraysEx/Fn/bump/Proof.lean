import ArraysEx.Fn.bump.Deps
import Jeongbon.Lib.ArrInfer

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn ArraysEx.Fn.bump (k : Nat)
  requires args = [i32c k] ∧ MemS fs m S 1114112 ∧ k < 2 ^ 32
  ensures vs = [] ∧ MemS fs m S' 1114112 ∧
    wds S' m 1048860 1000 = (wds S m 1048860 1000).map (fun v => (v + k) % 2 ^ 32) ∧
    wds S' m 1052860 1000 = wds S m 1052860 1000
  by wpe_arr
