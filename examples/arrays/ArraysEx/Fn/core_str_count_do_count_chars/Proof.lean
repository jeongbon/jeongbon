import ArraysEx.Fn.core_str_count_do_count_chars.Deps

/-! # `core_str_count_do_count_chars`: 계약을 채운다 -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_str_count_do_count_chars (a0 : Nat) (a1 : Nat) may_trap
  requires args = [i32c a0, i32c a1] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32
  ensures vs.length = 1 ∧ S'.FUNCS = fs

end ArraysEx
