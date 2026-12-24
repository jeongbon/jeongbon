import ArraysEx.Fn.__rustc_rust_begin_unwind.Deps

/-! # `__rustc_rust_begin_unwind`: 계약을 채운다 -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.__rustc_rust_begin_unwind (a0 : Nat) may_trap
  requires False ∧ args = [i32c a0] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32
  ensures True

end ArraysEx
