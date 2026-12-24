import LoopsEx.Fn.areas.Deps

/-! # `areas`: 계약을 채운다 -/

namespace LoopsEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn LoopsEx.Fn.areas (a0 : Nat) (a1 : Nat) may_trap
  requires args = [i32c a0, i32c a1] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end LoopsEx
