import RelayEx.Fn._async_lift_run.Deps
import RelayEx.Kit

namespace RelayEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co RelayEx.Fn._async_lift_run (t x : Nat)
  requires args = [i32c x] ∧ x < 2 ^ 32 ∧ r = { task := t, ex := run } ∧ W = busy t (.called (t + 1) x) {} ∧ Mem m S ∧ ¬ T
  ensures (vs = [i32c 0] ∧ r' = CS.returned { task := t, ex := run, sto := (0, 0) } ∧ W' = busy t .idle {} ∧ Mem m S') ∨
    ∃ o i ws j st, Num o i ws j ∧ vs = [i32c (j * 16 + 2)] ∧ r' = cs t x ∧ W' = busy t (ph t x o st) (pic o i ws j 0 (sub x i ws st)) ∧ Mem m S' ∧ Saved m i j S'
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
      have ev : (sld32 s' m x0 1048576 + x) % 2 ^ 32 = (x + y.toNat) % 2 ^ 32 := by rw [show sld32 s' m x0 1048576 = y.toNat from hv, Nat.add_comm]
      rw [ev]
      refine ret_one (by assumption) [.int ((x + y.toNat) % 2 ^ 32 : Nat)] (by simp [run, ValType.beqList, ValType.beq]) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, Nat.le_of_ble_eq_true rfl⟩ (.inl (show 1 < TMAX by decide)) rfl ⟨⟨by omega, by omega⟩, trivial⟩ ⟨rfl, rfl, x, y.toNat, rfl, rfl⟩ (trn_quiet closed quiet0 ?_)
      co_back
      hw_go
      co_end
      exact .inl ⟨rfl, rfl, by assumption, by omega⟩
    · intro o i ho hi1 hi2 hi3
      rw [code_eq (by decide), code_eq (by decide)]
      clear c__async_lower_ask
      constructor
      · co_world (busy _r0.task (ph _r0.task x o false) (pic1 o i (fresh x i false)))
        co_back
        hw_go
        co_imp c__context_set_0_
        refine ctx_set0 ?_
        co_back
        hw_go
        co_imp c__waitable_set_new_
        refine ws_new (show 1 < TMAX by decide) fun ws j hw hj1 hj2 hj3 => ?_
        co_back
        hw_go
        co_imp c__waitable_join_
        have e1 : (i * 16 + 0) / 16 = i := by omega
        rw [e1]
        have now : o ≠ ws := by rintro rfl; simp [busy, pic1, upd] at hw
        have nij : i ≠ j := by rintro rfl; simp [busy, pic1, upd] at hj3
        refine join_set (x := fresh x i false) (o := o) (ws := ws) (es := []) (n := 0) ?_ ?_ ⟨rfl, rfl⟩ (Nat.ne_of_gt hj1) ?_ ?_ ?_
        · simp [busy, pic1, upd, nij]
        · simp [busy, pic1, upd, now]
        · simp [busy, pic1, upd]
        · simp [busy, pic1, upd]
        co_world (busy _r0.task (ph _r0.task x o false) (pic o i ws j 0 (sub x i ws false))) using [busy, pic1, pic]
        co_back
        hw_go
        co_end
        refine .inr ⟨o, i, ws, j, false, ⟨now, nij, hi1, hi2, hj1, hj2⟩, ?_, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [code_or (by decide), Nat.mod_eq_of_lt (by omega)]
        all_goals first | wpe_mem | assumption | exact (memOk_smemSet _ _ ((memOk_smemSet _ _ ‹MemOk S m x0›).mpr trivial)).mpr trivial | (simp (disch := wpe_mem) only [wpe_ld]; done) | (simp (disch := wpe_mem) only [wpe_ld]; first | assumption | omega) | (trace_state; sorry)
      · co_world (busy _r0.task (ph _r0.task x o true) (pic1 o i (fresh x i true)))
        co_back
        hw_go
        co_imp c__context_set_0_
        refine ctx_set0 ?_
        co_back
        hw_go
        co_imp c__waitable_set_new_
        refine ws_new (show 1 < TMAX by decide) fun ws j hw hj1 hj2 hj3 => ?_
        co_back
        hw_go
        co_imp c__waitable_join_
        have e1 : (i * 16 + 1) / 16 = i := by omega
        rw [e1]
        have now : o ≠ ws := by rintro rfl; simp [busy, pic1, upd] at hw
        have nij : i ≠ j := by rintro rfl; simp [busy, pic1, upd] at hj3
        refine join_set (x := fresh x i true) (o := o) (ws := ws) (es := []) (n := 0) ?_ ?_ ⟨rfl, rfl⟩ (Nat.ne_of_gt hj1) ?_ ?_ ?_
        · simp [busy, pic1, upd, nij]
        · simp [busy, pic1, upd, now]
        · simp [busy, pic1, upd]
        · simp [busy, pic1, upd]
        co_world (busy _r0.task (ph _r0.task x o true) (pic o i ws j 0 (sub x i ws true))) using [busy, pic1, pic]
        co_back
        hw_go
        co_end
        refine .inr ⟨o, i, ws, j, true, ⟨now, nij, hi1, hi2, hj1, hj2⟩, ?_, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [code_or (by decide), Nat.mod_eq_of_lt (by omega)]
        all_goals first | wpe_mem | assumption | exact (memOk_smemSet _ _ ((memOk_smemSet _ _ ‹MemOk S m x0›).mpr trivial)).mpr trivial | (simp (disch := wpe_mem) only [wpe_ld]; done) | (simp (disch := wpe_mem) only [wpe_ld]; first | assumption | omega) | (trace_state; sorry)

end RelayEx
