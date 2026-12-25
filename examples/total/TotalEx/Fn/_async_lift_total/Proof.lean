import TotalEx.Fn._async_lift_total.Deps
import TotalEx.Kit

/-! # `total`: 닫힐 때까지 읽어 더한다 -/

namespace TotalEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

jb_co TotalEx.Fn._async_lift_total (t o e i : Nat)
  requires args = [i32c i] ∧ i < 2 ^ 28 ∧ r = cs t ∧ Run (Kt fs m) (cf I fs tys names m) () (fun _ => Mem m) t { hs := [(i, o)], cs := [Ch o e i false []], x := some o } W S ∧ ¬ T
  ensures vs = [i32c 0] ∧ r' = csr t ∧ Run (Kt fs m) (cf I fs tys names m) () (fun _ => Mem m) t {} W' S'
  by
    jb_split
    subst_vars
    have hW : Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { hs := [(i, o)], cs := [Ch o e i false []], x := some o } W S := by assumption
    have ho := cfok (K := Kt S.FUNCS m) (I := I) (F := S.FUNCS) (tys := tys) (names := names) (m := m)
    hw_go
    refine hw_stream (fun wd s ls => s.FUNCS = S.FUNCS ∧ ∃ rcv W d x, (d = true → _d = true) ∧ On _ (Kt S.FUNCS m) (cs _r0.task) W d wd ∧
        ls = [some (i32c i), some (i32c (sum rcv % 2 ^ 32)), some (i32c x)] ∧
        Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { hs := [(i, o)], cs := [Ch o e i false rcv], x := some o } W s) (by assumption) ⟨rfl, [], W, _d, 0, id, by assumption, rfl, hW⟩ ?_
    rintro Ψ hΨ wd1 s1 _ ⟨hF1, rcv, W1, d1, x, hd1, hOn1, rfl, hW1⟩ hz1 ih
    unfold i32c at *
    hw_in
    co_imp c__stream_read_0_total
    obtain ⟨-, hM1⟩ := hW1.fact
    refine str_read (r := cs _r0.task) (rs := { hs := [(i, o)], x := some o }) (rest := []) (m2 := fun got _ => Got m got) ho hW1 rfl rfl rfl rfl (fun calls => sil calls o e) plain (by assumption) (by simp [ValType.beqOpt, ValType.beq]) ⟨rfl, rfl⟩ (List.mem_cons_self ..)
      (by decide) (by decide) ?h3 (fun _ h => ⟨h, rfl⟩) (fun _ _ _ _ => Iff.rfl) (fun _ => dst I (by assumption)) gds0 (fun _ => gds0) ?_
    case h3 => show 1048576 + 64 * 4 ≤ mlen s1 m; rw [hM1.2]; decide
    intro cl got W2 s2 hlen hW2
    obtain ⟨-, hM2, hw2⟩ := hW2.fact
    have hW3 : Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { hs := [(i, o)], cs := [Ch o e i cl (rcv ++ got)], x := some o } W2 s2 := hW2.mem (fun _ h => h.1) (gds1 fun _ => ch_ok)
    co_back
    have hs : sum (rcv ++ got) % 2 ^ 32 = (sum rcv % 2 ^ 32 + (wds s2 m 1048576 got.length).sum) % 2 ^ 32 := by rw [sum_app, sum_words hw2]; omega
    clear hW1 hW2
    unfold Mem at hM2
    obtain ⟨hM2, hl2⟩ := hM2
    rw [code_eq (by cases cl <;> decide)]
    rcases cl with _ | _
    all_goals simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
    · hw_go
      refine ih _ _ _ ⟨by assumption, rcv ++ got, W2, ?d2, got.length * 16, ?hd, ?hOn, ?hls, hW3⟩ (by assumption)
      case hOn => assumption
      case hd => exact fun h => hd1 (‹_ = true → d1 = true› h)
      case hls => rw [hs, show got.length * 16 / 16 = got.length by omega]
    · hw_go
      co_imp c__stream_drop_readable_0_total
      refine str_closeR (r := cs _r0.task) (rs := { x := some o }) (hs := []) (rest := []) ho hW3 (by simp [ValType.beqOpt, ValType.beq]) (fun _ _ h => h) ?_
      intro W3 s3 hW4
      co_back
      hw_go
      co_imp c__task_return_total
      rw [show (got.length * 16 + 1) / 16 = got.length by omega, ← hs]
      refine run_ret (r := cs _r0.task) (d' := ()) (x' := none) ho hW4 rfl (by assumption) [.int (sum (rcv ++ got) % 2 ^ 32 : Nat)] (by simp [cs, total, ValType.beqList, ValType.beq]) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, Nat.le_of_ble_eq_true rfl⟩ rfl rfl rfl ⟨⟨by omega, by omega⟩, trivial⟩
        ?hok (fun _ => id) (gds1 fun _ => good_gone) ?_
      case hok =>
        intro calls f hc hS
        obtain ⟨_, _, _, -, -, -, b, hf⟩ := hS _ (List.mem_singleton.mpr rfl)
        exact ⟨⟨o, e, _, hc, hf, rfl, rfl, rfl⟩, rfl⟩
      intro W4 s4 hW5
      have hW6 := Run.leave (rs := {}) ho hW5 (.inr ⟨_, _, _, rfl⟩) rfl rfl fun _ _ _ _ h => h
      co_back
      hw_go
      refine hw_bind (fun _ _ _ h => hw_done (hΨ _ _ _ h)) ?_
      co_end
      exact ⟨rfl, hW6⟩

end TotalEx
