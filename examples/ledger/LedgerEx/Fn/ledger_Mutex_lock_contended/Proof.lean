import LedgerEx.Fn.ledger_Mutex_lock_contended.Deps

/-! # `ledger_Mutex_lock_contended`: 계약을 채운다 -/

namespace LedgerEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn LedgerEx.Fn.ledger_Mutex_lock_contended may_trap
  requires args = [] ∧ S.FUNCS = fs
  ensures vs.length = 0 ∧ S'.FUNCS = fs

end LedgerEx
