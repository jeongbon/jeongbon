import UpperEx.Fn.upper_upper.Deps
import UpperEx.Mem

/-! # `upper`: 버퍼의 앞 `n`바이트를 대문자로 -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

set_option arr.trace true in
jb_fn UpperEx.Fn.upper_upper (n : Nat)
  requires args = [i32c n] ∧ S.FUNCS = fs ∧ Mem m S ∧ 0 < n ∧ n ≤ 1024
  ensures vs = [] ∧ S'.FUNCS = fs ∧ Mem m S' ∧ txt S' m 1048576 n = (txt S m 1048576 n).map up

end UpperEx
