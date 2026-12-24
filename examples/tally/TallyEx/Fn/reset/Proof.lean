import TallyEx.Fn.reset.Deps

/-! # `reset`: 개수를 0으로 -/

namespace TallyEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn TallyEx.Fn.reset
  requires args = [] ∧ MemS fs m S 1114112
  ensures vs = [] ∧ MemS fs m S' 1114112 ∧ sld32 S' m x0 1048576 = 0

end TallyEx
