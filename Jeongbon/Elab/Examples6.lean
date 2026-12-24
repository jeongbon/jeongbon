import Jeongbon.Elab.Infer
import Jeongbon.Elab.Examples2
import Jeongbon.Elab.Examples3
import Jeongbon.Elab.Examples4

/-!
# 단계 4 끝 기준: 힌트 없는 루프 (design.md 단계 4)

단계 2·3의 루프 예제(`sum`, `asum`의 루프 둘, `fib`의 루프)를 힌트 없이 `wpe_auto` 한 줄로 증명한다.
불변식과 감소량은 `wpe_solve`가 후보(귀납 변수, 경계, 명세 일반화)와 후디니로 찾는다.
-/

open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules

namespace Jeongbon.Elab.Ex6

/-- 저장소를 바꾸지 않는다 (trap과 깊이는 보지 않는다) -/
abbrev R0 : Foot := ⟨fun _ _ => False, True, 0, fun _ => True⟩

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

open Jeongbon.Elab.Ex2 in
set_option maxHeartbeats 0 in
theorem sum_auto (S : store) (m : moduleinst) (n : Nat) (hn : n < 2^32 - 1)
    (hz : state.wf (.«%;%» S ⟨[some (i32v n), some (i32v 0), some (i32v 0)], m⟩)) :
    WPK R0 (fun _ l => l = [.CONST .I32 (uN.«%» (tri n % 2^32))])
      (.«%;%» S ⟨[some (i32v n), some (i32v 0), some (i32v 0)], m⟩) sumBody := by
  unfold sumBody lg i32v ci bt0 at *
  wpe_auto

open Jeongbon.Elab.Ex3 in
set_option maxHeartbeats 0 in
theorem asum_auto (S : store) (m : moduleinst) (p n : Nat) (hp : p + 4 * n < 2^32) (hn : n < 2^32)
    (hlen : p + 4 * n ≤ (smbytes S m (uN.«%» 0)).length)
    (hz : state.wf (.«%;%» S ⟨[some (i32v p), some (i32v n), some (i32v 0), some (i32v 0), some (i32v 0),
      some (i32v 0)], m⟩)) :
    WPK R0 (fun _ l => ∃ c, l.head? = some (.CONST .I32 (uN.«%» c)) ∧ c = asm S m p n % 2^32)
      (.«%;%» S ⟨[some (i32v p), some (i32v n), some (i32v 0), some (i32v 0), some (i32v 0),
      some (i32v 0)], m⟩) asumBody := by
  unfold asumBody lg i32v ci bt0 ls lt ld add ma at *
  wpe_auto

open Jeongbon.Elab.Ex4 in
set_option maxHeartbeats 0 in
theorem fib_auto {a : addr} {fi : funcinst} {x : idx} {ts t1 t2 : List valtype}
    (hF : FnFacts fi x ts fibBody t1 t2 [some (i32v 0)]) (h1 : t1.length = 1) (h2 : t2.length = 1)
    (hm : fi.MODULE.FUNCS[6]? = some a) (v : Nat) :
    Contract R0 a 1 1 (fibPre a fi v) (fibPost v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
  refine contract_of_body hF h1 h2 (.inr trivial) (fun S args h => h.2.1) ?_
  rintro S args - ⟨rfl, hfa, hv⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fi [i32v v] [some (i32v 0)])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw; subst hw; exact val.wf.CONST (Jeongbon.Rules.u32wf v hv))
    (by intro o ho w hw; simp at ho; subst ho; cases hw; exact val.wf.CONST (Jeongbon.Rules.u32wf 0 (by decide))))
  unfold callFrame fibBody lg ci ls lt bt0 add fibPre fibPost i32v at *
  wpe_auto

end

#print axioms sum_auto
#print axioms asum_auto
#print axioms fib_auto

end Jeongbon.Elab.Ex6
