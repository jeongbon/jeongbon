import CrewEx.Fn.crew_worker.Deps
import CrewEx.Kit

/-! # `crew_worker`: 제곱을 두고, 기다리는 스레드를 깨운다 -/

namespace CrewEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co CrewEx.Fn.crew_worker (t o x i g : Nat) (W0 : World)
  requires args = [i32c x] ∧ x < 2 ^ 32 ∧ r = kid t o ∧ W = W0.woke o ∧ Mem m S ∧ ¬ T ∧ W0.w = .called (t + 1) x ∧ Bare W0 2 ∧ W0.sh t = some (false, false) ∧ o ≠ t + 2 ∧
    sld32 S m x0 1048580 = i ∧ W0.tb i = some (t + 2) ∧ W0.pk (t + 2) = some true ∧ W0.L = upd (upd (fun _ => none) (t + 2) (some ⟨g, boss t, .core⟩)) o (some ⟨x, kid t o, .thr⟩)
  ensures vs = [] ∧ r' = kid t o ∧ W' = { W0.woke o with pk := upd (W0.woke o).pk (t + 2) (some false) } ∧ Mem m S' ∧ sld32 S' m x0 1048576 = x * x % 2 ^ 32
  by
    unfold Mem at *
    jb_split
    subst_vars
    hw_go
    co_imp c__thread_resume_later_
    refine thr_wake (o := _r0.task + 2) ?_ ?_ ?_
    · first | assumption | (simp only [CW.woke]; assumption)
    · simp only [CW.woke, upd]; rw [if_neg (Ne.symm ‹o ≠ _›)]; assumption
    co_back
    hw_go
    co_end
    refine ⟨rfl, rfl, ⟨⟨?_, ?_⟩, ‹Tbl S 0 _›.mem _ _ _ _⟩, ?_⟩
    all_goals first | wpe_mem | assumption | exact (memOk_smemSet _ _ ‹MemOk S m x0›).mpr trivial | (simp (disch := wpe_mem) only [wpe_ld]; done) | (simp (disch := wpe_mem) only [wpe_ld]; first | assumption | omega) | (trace_state; fail "남음")

end CrewEx
