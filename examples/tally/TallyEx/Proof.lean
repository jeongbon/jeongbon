import TallyEx.Spec
import TallyEx.Link
import Jeongbon.Tool.Export

/-! # tally 모듈의 최종 정리 -/

namespace TallyEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 명세의 상태와 메모리의 관계: 개수와 그만큼의 수 -/
def J (l : List Nat) (s : store) : Prop :=
  MemS F m s 1114112 ∧ l.length ≤ 256 ∧ sld32 s m x0 1048576 = l.length ∧ wds s m 1048592 l.length = l

jb_module TallyEx

end TallyEx
