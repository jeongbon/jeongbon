import LedgerEx.Fn.add.Deps

/-! # `add`: 계약을 채운다 -/

namespace LedgerEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn LedgerEx.Fn.add (a0 : Nat) may_trap
  requires args = [i32c a0] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end LedgerEx
