import UseKit.Spec
import UseKit.Link
import Jeongbon.Tool.Export

/-! # usekit 모듈의 최종 정리 -/

namespace UseKit
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 명세의 상태와 메모리의 관계: 할당자와 열여섯 칸 -/
def J (l : List Nat) (s : store) : Prop := World H F m s [] G ∧ l.length = 16 ∧ wds s m 1048576 16 = l

jb_module UseKit

end UseKit
