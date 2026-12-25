import PairEx.Fn.run.Deps
import PairEx.Kit

/-! # `run`: 일꾼을 만들어 맡기고, 멈춰 서서 기다렸다가 답을 돌려준다 -/

namespace PairEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co PairEx.Fn.run (t x : Nat)
  requires args = [i32c x] ∧ x < 2 ^ 32 ∧ r = { task := t, ex := run } ∧ Mem m S ∧ ¬ T ∧ W.w = .called (t + 1) x ∧ Bare W 1 ∧ W.L = (fun _ => none) ∧ (∀ u b c, W.sh u = some (b, c) → b = true) ∧
    Worker (Env0.mk I prog fs tys names m) (Kt fs m) (Inv m)
  ensures (∃ y, vs = [i32c (y * y % 2 ^ 32)] ∧ y < 2 ^ 32 ∧ W'.w = .called (t + 1) y) ∧ Bare W' 1 ∧ r'.rt W'.sh = false ∧ Mem m S' ∧ W'.L = (fun _ => none) ∧ (∀ u b c, (W'.rtS r').sh u = some (b, c) → b = true)
  by
    unfold Mem at *
    jb_split
    subst_vars
    hw_go
    co_imp c__thread_index_
    refine thr_idx fun i hi1 hi2 hi3 => ?_
    co_back
    hw_go
    co_imp c__thread_new_indirect_v0_
    have hB := ‹Bare W 1›
    have hW := ‹Worker _ _ _›
    have hw := ‹W.w = _›
    have hL := ‹W.L = _›
    have hr : W.nt < TMAX := by rw [hB.2.1]; decide
    refine thr_make (l := [none, some 4]) (fa := 4) (.inr trivial) (.inl hr) (smemSet_fields _ _ _ _ _).2.2.1 (‹Tbl S 0 _›.mem _ _ _ _) rfl hW.1 ?_ ?_
    · co_back
      hw_go
      co_end
      refine ⟨⟨x, rfl, by assumption, hw⟩, hB, rfl, ⟨⟨?_, ?_⟩, ‹Tbl S 0 _›.mem _ _ _ _⟩, hL, by assumption⟩
      all_goals first | wpe_mem | assumption | exact (memOk_smemSet _ _ ‹MemOk S m x0›).mpr trivial | (trace_state; fail "남음")
    · intro o ho1 ho2 ho3
      refine ⟨x, hW.2 _ o x (by assumption), fun j hj1 hj2 hj3 => ?_⟩
      co_back
      hw_go
      co_imp c__thread_suspend_then_resume_
      have hij : i ≠ j := by rintro rfl; exact (hj3 _ (by simp [upd])).2 rfl
      have hot : o ≠ _r0.task + 2 := Nat.ne_of_gt ho2
      refine thr_swap (o := o) 0 (by simp [CW.born, upd]) (by simp [CW.born, upd]) hot (.inr trivial) ?_ (fun W1 s1 hI h1 h2 => ?_)
      · refine ⟨⟨⟨?_, ?_⟩, ‹Tbl S 0 _›.mem _ _ _ _⟩, .inr (.inl ⟨_r0.task, x, i, o, 0, by assumption, hw, ⟨hB.1, by show W.nt + 1 = 2; rw [hB.2.1], hB.2.2⟩, by simp [CW.born, upd], ?_, hot, ?_, ?_, ?_, by simp [upd], ?_⟩)⟩
        · exact (memOk_smemSet _ _ ‹MemOk S m x0›).mpr trivial
        · first | assumption | wpe_mem
        · intro u b c hu h; simp only [CW.born, upd, if_true, ite_eq_right hu] at h; exact ‹∀ u b c, W.sh u = some (b, c) → b = true› u b c h
        · simp (disch := wpe_mem) only [wpe_ld]; first | done | omega
        · simp only [CW.born, upd]; rw [ite_eq_right hij]; rfl
        · simp only [CW.born, upd]; rw [ite_eq_right (Ne.symm hot)]; simp [CS.a]
        · simp only [CW.born, hL]
          funext k
          by_cases e1 : k = o
          · subst e1; simp only [upd, if_true]; rw [ite_eq_right (by exact hot)]; rfl
          · by_cases e2 : k = _r0.task + 2
            · subst e2; simp only [upd, CS.a, if_true]; rw [ite_eq_right e1]; rfl
            · simp only [upd, CS.a]; simp [e1, e2]
      · obtain ⟨⟨⟨hm1, hm2⟩, hT⟩, ⟨-, -, h3, -⟩ | ⟨t', x', i', o', g', -, -, -, -, -, h7, -, -, h8, -, h9⟩ | ⟨t', x', g', hx', hw', hB', hs', hp', ho', -, hL'⟩⟩ := hI
        · rw [h3] at h1; cases h1
        · exfalso
          rw [h9] at h1
          rcases upd_two h1 with ⟨-, h⟩ | ⟨h, -⟩
          · cases h
          · rw [show _r0.task = t' by simpa [CS.a] using h] at h2; exact h2 h8
        · obtain rfl : _r0.task = t' := by
            rw [hL'] at h1; simpa [CS.a] using (upd_one h1).1
          co_back
          hw_go
          co_end
          refine ⟨⟨x', ?_, hx', hw'⟩, hB', by simp [CS.rt, CW.woke, hs'], ⟨⟨hm1, hm2⟩, hT⟩, ?_, fun u b c h => ?_⟩
          · first | rw [ho'] | rfl
          · show upd W1.L _ none = _
            rw [hL']; exact upd_none _ _
          · by_cases e : u = _r0.task
            · subst e; simp [CW.rtS, rtSh, CW.woke, hs'] at h; exact h.1
            · simp only [CW.rtS, rtSh, CW.woke, ite_eq_right e] at h; exact hp' u b c e h

end PairEx
