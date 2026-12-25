import CountEx.Fn._callback__async_lift_count.Deps

/-! # `_callback__async_lift_count`: 불리지 않는다 (첫 호출이 늘 끝까지 간다) -/

namespace CountEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CountEx.Fn._callback__async_lift_count
  requires False
  ensures True

end CountEx
