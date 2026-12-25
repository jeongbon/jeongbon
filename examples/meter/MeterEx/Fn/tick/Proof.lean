import MeterEx.Fn.tick.Deps
import MeterEx.Kit

namespace MeterEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co MeterEx.Fn.tick (n : Nat)
  requires args = [] ∧ r.ret = false ∧ r.solo = true ∧ W = { w := { last := n, ph := .called (r.task + 1) }, nt := 1 } ∧ Mem m n S ∧ ¬ T
  ensures ∃ t : Nat, t < 2 ^ 32 ∧ r' = r ∧ W' = { w := { last := n, ph := .got (r.task + 1) t }, nt := 1 } ∧ vs = [i32c ((t + 2 ^ 32 - n) % 2 ^ 32)] ∧ Mem m t S'
  by
    unfold Mem at *
    jb_split
    subst_vars
    hw_go
    co_imp c_now
    refine func_one (args := []) closed (by assumption) ⟨rfl, rfl⟩ rfl (by decide) (by decide) quiet0 (.inl (show 1 < TMAX by decide)) (fun _ _ _ => .inl (show 1 < TMAX by decide)) rfl trivial (fun o => ⟨rfl, _, rfl⟩) ?_
    intro o rs _ hr hf ys hys
    obtain ⟨t, rfl⟩ : ∃ t, rs = [.int t] := by
      match rs, hf with
      | [v], h => cases v <;> simp [Fits, FitsL, nowT] at h; exact ⟨_, rfl⟩
    simp only [nowT, FitsL, Fits, and_true] at hf hys
    clear c_now hr
    co_back
    hw_go
    co_end
    refine ⟨t.toNat, by omega, rfl, rfl, by rw [Nat.add_comm], by omega, ?_, ?_⟩
    · wpe_mem
    · simp (disch := wpe_mem) only [wpe_ld]

end MeterEx
