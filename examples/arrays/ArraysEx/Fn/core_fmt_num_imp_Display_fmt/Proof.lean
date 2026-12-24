import ArraysEx.Fn.core_fmt_num_imp_Display_fmt.Deps

/-! # `core_fmt_num_imp_Display_fmt`: 불리지 않는다 (끝나지 않는 패닉이거나 그 안에서만 쓰인다) -/

namespace ArraysEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn ArraysEx.Fn.core_fmt_num_imp_Display_fmt (a0 : Nat) (a1 : Nat)
  requires False
  ensures True

end ArraysEx
