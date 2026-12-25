import DoubleEx.Fn.double_twice.Deps

/-! # `twice`: 버퍼의 앞 `n`개를 두 배로 만든다 -/

namespace DoubleEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn DoubleEx.Fn.double_twice (n : Nat)
  requires args = [i32c n] ∧ n ≤ 64 ∧ MemS fs m S 1114112
  ensures vs = [] ∧ MemS fs m S' 1114112 ∧ wds S' m 1048576 n = (wds S m 1048576 n).map fun x => x * 2 % 2 ^ 32

end DoubleEx
