import LoopsEx.Fn.fill.Deps

/-! # `fill`: 계약을 채운다 -/

namespace LoopsEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn LoopsEx.Fn.fill (a0 : Nat) (a1 : Nat) (a2 : Nat) may_trap
  requires args = [i32c a0, i32c a1, i32c a2] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧ a2 < 2 ^ 32
  ensures vs.length = 0 ∧ S'.FUNCS = fs

end LoopsEx
