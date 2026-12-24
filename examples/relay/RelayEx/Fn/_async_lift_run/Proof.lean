import RelayEx.Fn._async_lift_run.Deps
import RelayEx.Kit

namespace RelayEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co RelayEx.Fn._async_lift_run (t x : Nat)
  requires args = [i32c x] ∧ x < 2 ^ 32 ∧ r = { task := t, ex := run } ∧ W = busy t (.called (t + 1) x) {} ∧ Mem m S ∧ ¬ T
  ensures (vs = [i32c 0] ∧ r' = ⟨t, run, true, 0, 0⟩ ∧ W' = busy t .idle {} ∧ Mem m S') ∨
    ∃ o i ws j st, Num o i ws j ∧ vs = [i32c (2 ||| j <<< 4)] ∧ r' = cs t x ∧ W' = busy t (ph t x o st) (pic o i ws j 0 (sub x i ws st)) ∧ Mem m S' ∧ Saved m i j S'
  by
    unfold Mem at *
    jb_split
    subst_vars
    hw_go
    co_imp c__async_lower_ask
    refine func_async closed (by assumption) (args := [.int x]) (out := out) rfl quiet0 ?_ (fun _ => .inl (show 1 < TMAX by decide)) (fun o => ⟨rfl, _, x, rfl, rfl⟩) (show 0 < TMAX by decide) ?_ ?_
    · exact ⟨⟨rfl, rfl⟩, by decide, by decide, ⟨_, rfl, rfl⟩, ⟨⟨by omega, by omega⟩, trivial⟩, 1048576, rfl, by decide, by show 1048576 + 4 ≤ mlen S m; omega, by decide, by assumption⟩
    · intro o rs s' _ hr hf hw
      obtain ⟨y, rfl⟩ : ∃ y, rs = [.int y] := by
        match rs, hf with
        | [v], h => cases v <;> simp [Fits, FitsL, askT] at h; exact ⟨_, rfl⟩
      obtain ⟨he, hl, -, hv⟩ := hw 1048576 rfl
      simp only [askT, FitsL, Fits, and_true] at hf
      dsimp only [AtOne, szOne] at hv
      have hm' := he.mem
      clear c__async_lower_ask hr
      co_back
      hw_go
      co_imp c__task_return_run
      trace_state; sorry
    · intro o i ho hi1 hi2 hi3
      sorry

end RelayEx
