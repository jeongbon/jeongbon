import ArraysEx.Spec
import ArraysEx.Link
import Jeongbon.Tool.Export

/-! # arrays 모듈의 최종 정리 -/

namespace ArraysEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 명세의 상태와 메모리의 관계: 두 배열 -/
def J (a : St) (s : store) : Prop :=
  MemS F m s 1114112 ∧ wds s m 1048860 1000 = a.x ∧ wds s m 1052860 1000 = a.y

jb_module ArraysEx

end ArraysEx
