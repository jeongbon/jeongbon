import CountEx.Fn._async_lift_count.Deps
import CountEx.Kit

/-! # `count`: 스트림을 돌려주고, 0부터 흘려 보낸 뒤 닫는다 -/

namespace CountEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

jb_co CountEx.Fn._async_lift_count (t n : Nat)
  requires args = [i32c n] ∧ n < 2 ^ 32 ∧ r = cs t ∧ Run (Kt fs m) (cf I fs tys names m) () (fun _ => Mem m) t { x := some n } W S ∧ ¬ T
  ensures vs = [i32c 0] ∧ r' = csr t ∧ Run (Kt fs m) (cf I fs tys names m) () (fun _ => Mem m) t {} W' S'
  by
    jb_split
    subst_vars
    have hn : n < 2 ^ 32 := by assumption
    have hW : Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { x := some n } W S := by assumption
    have ho := cfok (K := Kt S.FUNCS m) (I := I) (F := S.FUNCS) (tys := tys) (names := names) (m := m)
    hw_go
    co_imp c__stream_new_0_count
    refine run_new (c' := fun g h i j => Ch j n (some i) [] g h) ho hW (.inr ⟨rfl, show 0 + 1 < TMAX by decide⟩) (fun _ _ _ _ => ⟨rfl, rfl, .nil, sOut_born ⟨0, Nat.zero_le _, rfl⟩⟩) (fun _ _ _ _ => ch_ok) ?_
    intro g h i j W1 hgh hi0 hi hj0 hj hij hW1
    obtain ⟨e, he, he0, e1, e2⟩ := ends_eq hi hj
    try rw [he]
    clear he
    refine ⟨by first | exact False.elim | (intro h; simp_all; done), ?_⟩
    rintro vs1 hc1 - wd1 d1 hF1 hd1 hOn1 - - - hz1
    obtain rfl := carr64 hc1
    hw_flat
    hw_go
    co_imp c__task_return_count
    rw [e1]
    refine run_give (c1 := Ch j n none [] g h) (d' := ()) (v := .stream) (l1 := some ⟨n, [], none, false⟩) (x' := none) (r := cs _r0.task) ho (hW1.permH (List.Perm.swap ..)) rfl (st := true) (ty := some .u32) (rts := [.stream (some .u32)]) ⟨rfl, rfl⟩
      (show ValType.beqList [.stream (some .u32)] [.stream (some .u32)] = true by simp [ValType.beqList, ValType.beqOpt, ValType.beq]) rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl .id (sOut_give (mk := id) (by simp [ValType.beqOpt, ValType.beq])) ?hok (fun _ => id) (gds1 fun _ => ch_ok) ?hk
    case hok =>
      intro calls f hc _
      refine ⟨by show (calls (_r0.task + 1)).isSome = true; rw [hc]; rfl, ?_⟩
      show (match calls (_r0.task + 1) with | some n => _ | none => _) = _
      rw [hc]
      exact congrArg (St.mk _) (set_str f h (some ⟨n, [], none, false⟩))
    intro W2 s2 hW2
    co_back
    hw_go
    all_goals simp only [show e / 4294967296 = j from e2] at *
    · -- `n = 0`: 바로 닫는다
      obtain rfl : n = 0 := by assumption
      co_imp c__stream_drop_writable_0_count
      refine str_dropW (rs := {}) (hs := []) (rest := []) (R := { ix := some j }) ho hW2 ⟨_, _, rfl⟩ (good_sOutD (fun _ _ => trivial) (fun calls => sol calls) (fun _ h => by cases h)) (by simp [ValType.beqOpt, ValType.beq]) rfl (fun _ => rfl) ?_
      intro W4 s4 hR
      co_back
      hw_go
      co_end
      exact ⟨rfl, hR⟩
    refine hw_stream (fun wd s ls => s.FUNCS = S.FUNCS ∧ ∃ k x W d, k < n ∧ (d = true → _d = true) ∧ On _ (Kt S.FUNCS m) (csr _r0.task) W d wd ∧
        ls = [some (i32c n), some (.CONST .I64 (.«%» e)), some (i32c j), some (i32c k), some (i32c x)] ∧
        Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { hs := [(j, g)], cs := [Ch j n none (upto k) g h] } W s) (by assumption)
      ?ini ?_
    case ini =>
      refine ⟨by assumption, 0, 0, W2, _, ?h1, ?hd, by assumption, rfl, hW2⟩
      case h1 => omega
      case hd => intro h; simp_all
    rintro Ψ hΨ wd1 s1 _ ⟨hF1, k, x, W3, d3, hk, hd3, hOn3, rfl, hW3⟩ hz3 ih
    obtain ⟨-, hM1⟩ := hW3.fact
    unfold Mem at hM1
    obtain ⟨hM1, hM2, hM3⟩ := hM1
    unfold i32c at *
    hw_in
    have hq1 : k + min (n - k) 64 ≤ n := by omega
    have hq2 : min (n - k) 64 ≤ 64 := Nat.min_le_right _ _
    have hq3 : 0 < min (n - k) 64 := by omega
    generalize min (n - k) 64 = q at *
    co_imp c__stream_write_0_count
    refine str_write (r := csr _r0.task) (al := al) (fi := cl) (rs := { hs := [(j, g)] }) (rest := []) (xs := seg k q) ho (fun _ _ => trivial) (hW3.mem (m' := fun _ => Got m k q) ?hG (gds1 fun _ => ch_ok)) rfl rfl rfl rfl (fun calls => sol calls) (fun _ h => by cases h) (by assumption) (by simp [ValType.beqOpt, ValType.beq]) ⟨rfl, rfl⟩ (List.mem_cons_self ..)
      (Nat.le_trans hq2 (by decide)) (by decide) ?hb (fun _ h => h) (fun _ _ _ => Iff.rfl) (fun _ => lds I (by assumption)) (al_seg hq1) gds0 ?_
    case hG => exact fun _ _ => ⟨⟨by assumption, by assumption, by assumption⟩, by unfold Words; rw [seg_len, ‹wds _ m 1048576 q = _›, List.map_map]; rfl⟩
    case hb => show 1048576 + q * 4 ≤ mlen _ m; omega
    rintro gone q' W4 s4 hq' hW4
    rw [seg_len] at hq'
    rw [upto_seg hq'] at hW4
    replace hW4 := hW4.mem (m' := fun _ => Mem m) (fun _ h => h.1) (gds1 fun _ => good_sOut (al := al) (fi := cl) (fun _ _ => trivial) (fun calls => sol calls) (fun _ h => by cases h) (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩))
    rw [code_eq (by cases gone <;> decide)]
    rcases gone with _ | _
    all_goals simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
    all_goals co_back
    all_goals hw_go
    -- 더 보낼 것이 있으면 다시, 아니면 닫는다
    any_goals
      refine ih _ _ _ ⟨by assumption, k + q', q' * 16, W4, _, ?h1, ?h2, by assumption, ?h3, hW4⟩ (by assumption)
      case h1 => omega
      case h2 => intro h; simp_all
      case h3 => rw [show q' * 16 / 16 + k = k + q' by omega]
    all_goals
      co_imp c__stream_drop_writable_0_count
      refine str_dropW (rs := {}) (hs := []) (rest := []) (R := { ix := some j, fin := _ }) ho hW4 ⟨_, _, rfl⟩ (good_sOutD (fun _ _ => trivial) (fun calls => sol calls) (fun _ h => by cases h)) (by simp [ValType.beqOpt, ValType.beq]) rfl ?hf ?_
      case hf => intro h; first | (cases h; done) | (show upto _ = upto _; congr 1; omega)
      intro W5 s5 hR
      co_back
      hw_go
      refine hw_bind (fun _ _ _ h => hw_done (hΨ _ _ _ h)) ?_
      co_end
      exact ⟨rfl, hR⟩

end CountEx
