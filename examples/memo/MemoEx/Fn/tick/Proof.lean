import MemoEx.Fn.tick.Deps

/-! # `tick`: 계약을 채운다 -/

namespace MemoEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn MemoEx.Fn.tick may_trap
  requires args = [] ∧ S.FUNCS = fs
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end MemoEx
