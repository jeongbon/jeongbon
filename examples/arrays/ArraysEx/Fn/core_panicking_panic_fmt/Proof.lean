import ArraysEx.Fn.core_panicking_panic_fmt.Deps

/-! # `core_panicking_panic_fmt`: 계약을 채운다 -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_panicking_panic_fmt (a0 : Nat) (a1 : Nat) (a2 : Nat)
  requires False
  ensures True

end ArraysEx
