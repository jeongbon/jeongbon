import CountEx.Fn._async_lift_count.Deps
import CountEx.Kit

/-! # `count`: 스트림을 돌려주고, 0부터 흘려 보낸 뒤 닫는다 -/

namespace CountEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co CountEx.Fn._async_lift_count (t n : Nat) (calls : Nat → Option Nat) (ob : Nat → Option Obj) (nw : Nat) (L : Nat → Option (WT Gh))
  requires args = [i32c n] ∧ n < 2 ^ 32 ∧ r = cs t ∧ Qd calls L ∧ L (t + 2) = none ∧ calls (t + 1) = some n ∧ Subs ob ∧
    RestW (sts calls) al cl (bas ob nw L 1 (some (t + 2))) (Mem m) W S ∧ ¬ T
  ensures vs = [i32c 0] ∧ r' = csr t ∧ Rest m 1 (some (t + 2)) W' S'
  by
    jb_split
    subst_vars
    have hQ : Qd calls L := by assumption
    have hL : L (_r0.task + 2) = none := by assumption
    have hc : calls (_r0.task + 1) = some n := by assumption
    have hO : Subs ob := by assumption
    have hn : n < 2 ^ 32 := by assumption
    have hr1 : 1 < TMAX := by decide
    have hW : RestW (sts calls) al cl (bas ob nw L 1 (some (_r0.task + 2))) (Mem m) W S := by assumption
    have hr0 : W.nt < TMAX := by obtain ⟨_, _, _, _, _, rfl⟩ := hW; exact hr1
    hw_go
    co_imp c__stream_new_0_count
    refine out_new (E := Env0.mk I prog S.FUNCS tys names m) (sts := sts calls) (al := al) (fi := cl) (Wb := bas ob nw L 1 (some (_r0.task + 2))) (Mm := Mem m) (p := n) hW (.inl hr0) (.inr (show 0 + 1 < TMAX by decide)) ⟨0, Nat.zero_le _, rfl⟩ ?_
    intro g h i j W1 hgh hi0 hi hj0 hj hij _ _ hW1
    obtain ⟨e, he, he0, e1, e2⟩ := ends_eq hi hj
    rw [he]
    clear he
    refine ⟨by first | exact False.elim | (intro h; simp_all; done), ?_⟩
    rintro vs1 hc1 - wd1 d1 hF1 hd1 hOn1 - - - hz1
    obtain rfl := carr64 hc1
    hw_flat
    hw_go
    co_imp c__task_return_count
    rw [e1]
    show TaskRetOk (Env0.mk I prog S.FUNCS tys names m) _ _ [.stream (some .u32)] lifted [(.i32, i)] (cs _r0.task) W1 S _
    have hQ' : Qd (CountEx.set calls (_r0.task + 1) none) L := hQ.set hL none
    refine out_ret (E := Env0.mk I prog S.FUNCS tys names m) (sts := sts calls) (sts' := sts (CountEx.set calls (_r0.task + 1) none)) (al := al) (fi := cl) (i := i) (R := { ix := some j }) (p := n) (g := g) (h := h) (r := cs _r0.task)
      (Wb := { bas ob nw L 1 (some (_r0.task + 2)) with V := { (bas ob nw L 1 (some (_r0.task + 2))).V with hd := upd (upd (fun _ => none) i (some h)) j (some g), n := 2 } }) (snk _) hgh
      (by simp [cs, count, ValType.beqList, ValType.beqOpt, ValType.beq]) rfl (by simp [ValType.beqOpt, ValType.beq]) ⟨rfl, rfl, rfl⟩ rfl (by omega) (fun _ => .inl hr1) (fun _ => .inl hr1) hO ?hh hW1 rfl rfl rfl ?hok ?hk
    case hh => simp [upd, hij]
    case hok =>
      intro f
      refine ⟨by show (calls (_r0.task + 1)).isSome = true; rw [hc]; rfl, ?_⟩
      show (match calls (_r0.task + 1) with | some n => _ | none => _) = _
      rw [hc]
      exact congrArg (St.mk _) (set_str f h (some ⟨n, [], none, false⟩))
    intro W2 s2 hW2
    replace hW2 : OutW (sts (CountEx.set calls (_r0.task + 1) none)) al cl .u32 { ix := some j } n (wr ob nw L _r0.task j g) g h none none [] (Mem m) W2 s2 :=
      Eq.mp (congrArg (fun w => OutW (sts (CountEx.set calls (_r0.task + 1) none)) al cl .u32 { ix := some j } n w g h none none [] (Mem m) W2 s2) (wr_eq (h := h) hij rfl)) hW2
    co_back
    hw_go
    all_goals simp only [show e / 4294967296 = j from e2] at *
    · -- `n = 0`: 바로 닫는다
      obtain rfl : n = 0 := by assumption
      co_imp c__stream_drop_writable_0_count
      refine drop_ok (k := 0) (gone := false) hgh (fun _ => rfl) hQ' hO hW2 ?_
      intro W4 s4 hR
      co_back
      hw_go
      co_end
      exact ⟨rfl, hR⟩
    refine hw_stream (fun wd s ls => s.FUNCS = S.FUNCS ∧ ∃ k x calls ob nw L W d, k < n ∧ (d = true → _d = true) ∧ On _ (Kt S.FUNCS m) (csr _r0.task) W d wd ∧
        ls = [some (i32c n), some (.CONST .I64 (.«%» e)), some (i32c j), some (i32c k), some (i32c x)] ∧ Qd calls L ∧ L (_r0.task + 2) = none ∧ Subs ob ∧
        OutW (sts calls) al cl .u32 { ix := some j } n (wr ob nw L _r0.task j g) g h none none (upto k) (Mem m) W s) (by assumption)
      ?ini ?_
    case ini =>
      refine ⟨by assumption, 0, 0, CountEx.set calls (_r0.task + 1) none, ob, nw, L, W2, _, ?h1, ?hd, by assumption, rfl, hQ', hL, hO, hW2⟩
      case h1 => omega
      case hd => intro h; simp_all
    rintro Ψ hΨ wd1 s1 _ ⟨hF1, k, x, calls1, ob1, nw1, L1, W3, d3, hk, hd3, hOn3, rfl, hQ1, hL1, hO1, hW3⟩ hz3 ih
    have hM1 := out_mem hW3
    unfold Mem at hM1
    obtain ⟨hM1, hM2, hM3⟩ := hM1
    unfold i32c at *
    hw_in
    have hq1 : k + min (n - k) 64 ≤ n := by omega
    have hq2 : min (n - k) 64 ≤ 64 := Nat.min_le_right _ _
    have hq3 : 0 < min (n - k) 64 := by omega
    generalize min (n - k) 64 = q at *
    co_imp c__stream_write_0_count
    refine write_ok (by assumption) hgh hn hq1 hq2 hQ1 hL1 hO1 hW3 ?hG ?_
    case hG => exact ⟨⟨by assumption, by assumption, by assumption⟩, by unfold Words; rw [seg_len, ‹wds _ m 1048576 q = _›, List.map_map]; rfl⟩
    rintro gone q' calls4 ob4 nw4 L4 W4 s4 hq' hQ4 hL4 hO4 hW4
    rw [code_eq (by cases gone <;> decide)]
    rcases gone with _ | _
    all_goals simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
    all_goals co_back
    all_goals hw_go
    -- 더 보낼 것이 있으면 다시, 아니면 닫는다
    any_goals
      refine ih _ _ _ ⟨by assumption, k + q', q' * 16, calls4, ob4, nw4, L4, W4, _, ?h1, ?h2, by assumption, ?h3, hQ4, hL4, hO4, hW4⟩ (by assumption)
      case h1 => omega
      case h2 => intro h; simp_all
      case h3 => rw [show q' * 16 / 16 + k = k + q' by omega]
    all_goals
      co_imp c__stream_drop_writable_0_count
      refine drop_ok hgh ?hf hQ4 hO4 hW4 ?_
      case hf => intro h; first | (cases h; done) | omega
      intro W5 s5 hR
      co_back
      hw_go
      refine hw_bind (fun _ _ _ h => hw_done (hΨ _ _ _ h)) ?_
      co_end
      exact ⟨rfl, hR⟩

end CountEx
