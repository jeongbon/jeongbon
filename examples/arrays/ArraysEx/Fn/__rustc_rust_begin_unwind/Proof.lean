import ArraysEx.Fn.__rustc_rust_begin_unwind.Deps

/-! # `__rustc_rust_begin_unwind`: 불리지 않는다 (끝나지 않는 패닉이거나 그 안에서만 쓰인다) -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.__rustc_rust_begin_unwind (a0 : Nat)
  requires False
  ensures True

end ArraysEx
