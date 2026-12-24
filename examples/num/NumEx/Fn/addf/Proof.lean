import NumEx.Fn.addf.Deps

/-! # `addf`: 실수의 합 -/

namespace NumEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn NumEx.Fn.addf (a0 : num_ .F64) (a1 : num_ .F64)
  requires args = [.CONST .F64 a0, .CONST .F64 a1] ∧ S.FUNCS = fs ∧ num_.wf .F64 a0 ∧ num_.wf .F64 a1
  ensures S' = S ∧ ∃ (_nd : «$ND.Impl») (r : _), r ∈ «$fadd_» 64 a0 a1 ∧ vs = [.CONST .F64 r]

end NumEx
