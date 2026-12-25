import AskEx.Fn.ask_take.Deps

/-! # `take`: 빈 자리를 찾아 `tx`를 적는다 -/

namespace AskEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn AskEx.Fn.ask_take (tx : Nat)
  requires args = [i32c tx] ∧ MemS fs m S 1114112 ∧ tx < 2 ^ 32
  ensures vs = [i32c ((wds S m 1048576 64).findIdx (· == 0))] ∧ MemS fs m S' 1114112 ∧
    wds S' m 1048576 64 = (wds S m 1048576 64).set ((wds S m 1048576 64).findIdx (· == 0)) tx ∧ wds S' m 1048832 129 = wds S m 1048832 129

end AskEx
