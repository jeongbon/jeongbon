import RelayEx.Fn._callback__async_lift_run.Deps

/-! # `_callback__async_lift_run`: 계약을 채운다 -/

namespace RelayEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn RelayEx.Fn._callback__async_lift_run (a0 : Nat) (a1 : Nat) (a2 : Nat) may_trap
  requires args = [i32c a0, i32c a1, i32c a2] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧ a2 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end RelayEx
