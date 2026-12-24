import ArraysEx.Fn.core_panicking_panic_bounds_check.Deps

/-! # `core_panicking_panic_bounds_check`: 계약을 채운다 -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_panicking_panic_bounds_check (a0 : Nat) (a1 : Nat) (a2 : Nat) may_trap
  requires False ∧ args = [i32c a0, i32c a1, i32c a2] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧ a2 < 2 ^ 32
  ensures True

end ArraysEx
