import LoopsEx.Fn.loops_area_of.Deps

/-! # `loops_area_of`: 계약을 채운다 -/

namespace LoopsEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn LoopsEx.Fn.loops_area_of (a0 : Nat) (a1 : Nat) may_trap
  requires args = [i32c a0, i32c a1] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end LoopsEx
