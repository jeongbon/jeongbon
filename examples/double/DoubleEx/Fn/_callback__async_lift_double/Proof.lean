import DoubleEx.Fn._callback__async_lift_double.Deps

/-! # `_callback__async_lift_double`: 계약을 채운다 -/

namespace DoubleEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn DoubleEx.Fn._callback__async_lift_double
  requires False
  ensures True

end DoubleEx
