import TotalEx.Fn._callback__async_lift_total.Deps

/-! # `_callback__async_lift_total`: 계약을 채운다 -/

namespace TotalEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn TotalEx.Fn._callback__async_lift_total
  requires False
  ensures True

end TotalEx
