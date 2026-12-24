import ArraysEx.Fn.core_fmt_num_imp_Display_fmt.Deps

/-! # `core_fmt_num_imp_Display_fmt`: 계약을 채운다 -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_fmt_num_imp_Display_fmt (a0 : Nat) (a1 : Nat) may_trap
  requires args = [i32c a0, i32c a1] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end ArraysEx
