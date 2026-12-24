import MathKit.Spec
import MathKit.Link
import Jeongbon.Tool.Export

/-! # mathkit 모듈의 최종 정리 -/

namespace MathKit
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 명세의 상태는 없다: 할당자가 제 상태를 지킨다는 것뿐이다 -/
def J (_ : Unit) (s : store) : Prop := World H F m s [] G

jb_module MathKit

end MathKit
