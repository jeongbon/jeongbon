import NumEx.Spec
import NumEx.Link
import Jeongbon.Tool.Export

/-! # num 모듈의 최종 정리 -/

namespace NumEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 상태가 없다: 함수 표가 그대로라는 것뿐이다 -/
def J (_ : Unit) (s : store) : Prop := s.FUNCS = F

jb_module NumEx

end NumEx
