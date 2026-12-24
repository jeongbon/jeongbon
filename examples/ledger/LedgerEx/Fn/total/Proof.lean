import LedgerEx.Fn.total.Deps

/-! # `total`: 계약을 채운다 -/

namespace LedgerEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn LedgerEx.Fn.total may_trap
  requires args = [] ∧ S.FUNCS = fs
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end LedgerEx
