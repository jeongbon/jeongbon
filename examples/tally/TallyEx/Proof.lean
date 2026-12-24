import TallyEx.Spec
import TallyEx.Link
import Jeongbon.Tool.Export

/-! # tally 모듈의 최종 정리 -/

set_option linter.unusedSectionVars false

namespace TallyEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 명세의 상태와 메모리의 관계: 개수와 그만큼의 수 -/
def J (l : List Nat) (s : store) : Prop :=
  MemS F m s 1114112 ∧ l.length ≤ 256 ∧ sld32 s m x0 1048576 = l.length ∧ wds s m 1048592 l.length = l

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
theorem mx_eq' {s : store} {p : Nat} : ∀ n, mx s m p n = (wds s m p n).foldl max 0
  | 0 => rfl
  | n + 1 => by rw [mx, mx_eq' n, wds_succ, List.foldl_append, Nat.max_comm]; rfl
@[jb_norm] theorem mx_eq {s : store} {p : Nat} {l : List Nat} (h : wds s m p l.length = l) :
    mx s m p l.length = l.foldl max 0 := by rw [mx_eq', h]


end

jb_module TallyEx

end TallyEx
