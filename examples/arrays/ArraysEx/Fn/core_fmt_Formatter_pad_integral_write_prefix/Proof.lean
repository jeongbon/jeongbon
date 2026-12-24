import ArraysEx.Fn.core_fmt_Formatter_pad_integral_write_prefix.Deps

/-! # `core_fmt_Formatter_pad_integral_write_prefix`: 계약을 채운다 -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_fmt_Formatter_pad_integral_write_prefix (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) may_trap
  requires args = [i32c a0, i32c a1, i32c a2, i32c a3, i32c a4] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧ a2 < 2 ^ 32 ∧ a3 < 2 ^ 32 ∧ a4 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end ArraysEx
