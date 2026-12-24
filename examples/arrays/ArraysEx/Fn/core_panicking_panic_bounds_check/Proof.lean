import ArraysEx.Fn.core_panicking_panic_bounds_check.Deps

/-! # `core_panicking_panic_bounds_check`: 불리지 않는다 (끝나지 않는 패닉이거나 그 안에서만 쓰인다) -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_panicking_panic_bounds_check (a0 : Nat) (a1 : Nat) (a2 : Nat)
  requires False
  ensures True

end ArraysEx
