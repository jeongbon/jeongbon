import TotalEx.Fn._async_lift_total.Deps
import TotalEx.Kit

/-! # `total`: 닫힐 때까지 읽어 더한다 -/

namespace TotalEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co TotalEx.Fn._async_lift_total (t o e i : Nat) (f : Nat → Option Obj) (l : Led) (V : HV)
  requires args = [i32c i] ∧ i < 2 ^ 28 ∧ o ≠ e ∧ Quiet { ob := f } ∧ r = cs t ∧ W = { busy t f i o with w := st o e (some (t + 1)) l, V := V } ∧
    PipeV .u32 { ix := some i } (pic f i o) o e none [] (fun _ s => Mem m s) l V S ∧ ¬ T
  ensures vs = [i32c 0] ∧ r' = CS.returned { task := t, ex := total } ∧ Rest m 1 (some (t + 2)) W' S'
  by
    jb_split
    subst_vars
    hw_go
    refine hw_stream (fun wd s ls => s.FUNCS = S.FUNCS ∧ ∃ rcv l V d x, (d = true → _d = true) ∧
        On _ (Kt S.FUNCS m) (cs _r0.task) { busy _r0.task f i o with w := st o e (some (_r0.task + 1)) l, V := V } d wd ∧
        ls = [some (i32c i), some (i32c (sum rcv % 2 ^ 32)), some (i32c x)] ∧
        PipeV .u32 { ix := some i } (pic f i o) o e none rcv (fun _ s => Mem m s) l V s) (by assumption) ⟨rfl, [], l, V, _d, 0, id, by assumption, rfl, by assumption⟩ ?_
    rintro Ψ hΨ wd1 s1 _ ⟨hF1, rcv, l1, V1, d1, x, hd1, hOn1, rfl, hP1⟩ hz1 ih
    unfold i32c at *
    hw_in
    co_imp c__stream_read_0_total
    have hne : o ≠ e := by assumption
    have hq : Quiet { ob := f } := by assumption
    have hM1 : Mem m s1 := by obtain ⟨_, _, _, _, _, _, h⟩ := hP1; exact h
    show CopyOk (Env0.mk I prog S.FUNCS tys names m) _ _ _ true true (some .u32) reads [(.i32, i), (.i32, 1048576), (.i32, 64)] (cs _r0.task) { busy _r0.task f i o with w := st o e (some (_r0.task + 1)) l1, V := V1 } s1 _
    refine pipe_read_wait (E := Env0.mk I prog S.FUNCS tys names m) (Wb := busy _r0.task f i o) (st := st o e (some (_r0.task + 1))) (R := { ix := some i }) (rcv := rcv) (Mm := Got m) (o := o) (e := e)
      (M0 := fun _ s => Mem m s) (l := l1) (V := V1) ?h0 hne (src hne) plain ?hb ?hrm (quiet_ne hq) hq.1 rfl rfl rfl rfl rfl rfl rfl ?hh rfl ?h1 ?h2 ?h3 ?hP ⟨hM1, rfl⟩ ?hD (.inl rfl) rfl ⟨o, e, i, f, rcv⟩ ?hin ?hout ?hk
    case h0 => assumption
    case hb => simp [ValType.beqOpt, ValType.beq]
    case hrm => exact fun _ => .inl (show 1 < TMAX by decide)
    case hh => simp [busy, pic, upd]
    case h1 => decide
    case h2 => decide
    case h3 => show 1048576 + 64 * 4 ≤ mlen s1 m; rw [hM1.2]; decide
    case hP => exact hP1
    case hD => exact dst I (by assumption)
    case hin => exact fun W s h => .inr ⟨_r0.task, ⟨o, e, i, f, rcv⟩, hne, hq, h⟩
    case hout => exact fun W s h h1 => inv_core h h1
    intro l2 got V2 s2 hP2 hlen
    obtain ⟨hM2, hw2⟩ : Got m got s2 := by obtain ⟨_, _, _, _, _, _, h⟩ := hP2; exact h
    co_back
    have hP3 : PipeV .u32 { ix := some i, fin := l2.closed } (pic f i o) o e none (rcv ++ got) (fun _ s => Mem m s) l2 V2 s2 := by
      obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hP2; exact ⟨a, b, c, h1, h2, h3, h4.1⟩
    have hs : sum (rcv ++ got) % 2 ^ 32 = (sum rcv % 2 ^ 32 + (wds s2 m 1048576 got.length).sum) % 2 ^ 32 := by rw [sum_app, sum_words hw2]; omega
    clear hP1 hP2
    unfold Mem at hM2
    obtain ⟨hM2, hl2⟩ := hM2
    rcases hcl : l2.closed with _ | _
    · rw [show ({ ix := some i } : Rd).code l2 = 0 by simp [Rd.code, hcl], code_eq (by decide)]
      rw [hcl] at hP3
      hw_go
      refine ih _ _ _ ⟨by assumption, rcv ++ got, l2, V2, ?d2, got.length * 16, ?hd, ?hOn, ?hls, hP3⟩ (by assumption)
      case hOn => assumption
      case hd => exact fun h => hd1 (‹_ = true → d1 = true› h)
      case hls => rw [hs, show got.length * 16 / 16 = got.length by omega]
    · rw [show ({ ix := some i } : Rd).code l2 = 1 by simp [Rd.code, hcl], code_eq (by decide)]
      rw [hcl] at hP3
      hw_go
      co_imp c__stream_drop_readable_0_total
      show DropEndOk (Env0.mk I prog S.FUNCS tys names m) _ _ true true (some .u32) [(.i32, i)] (cs _r0.task) { busy _r0.task f i o with w := st o e (some (_r0.task + 1)) l2, V := V2 } s2 _
      refine pipe_drop (E := Env0.mk I prog S.FUNCS tys names m) (Wb := busy _r0.task f i o) (st := st o e (some (_r0.task + 1))) (R := { ix := some i, fin := true }) (rcv := rcv ++ got) (Mm := fun _ s => Mem m s) (o := o) (e := e)
        (l := l2) (V := V2) hne (src hne) plain ?hb ?hrm (quiet_ne hq) hq.1 rfl rfl rfl rfl ?hh ?hP ?hk
      case hb => simp [ValType.beqOpt, ValType.beq]
      case hrm => exact fun _ => .inl (show 1 < TMAX by decide)
      case hh => simp [busy, pic, upd]
      case hP => exact hP3
      rintro _ s3 ⟨l3, V3, hP4, rfl⟩
      obtain ⟨h1, h2, h3, f', rfl, h4⟩ := done_pipe hne hq hP4
      co_back
      hw_go
      co_imp c__task_return_total
      rw [show (got.length * 16 + 1) / 16 = got.length by omega, ← hs]
      refine ret_one (by assumption) [.int (sum (rcv ++ got) % 2 ^ 32 : Nat)] (by simp [cs, total, ValType.beqList, ValType.beq]) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, Nat.le_of_ble_eq_true rfl⟩ (.inl (show 1 < TMAX by decide)) rfl ⟨⟨by omega, by omega⟩, trivial⟩ ⟨rfl, rfl, rfl, h1, by rw [← h2]⟩ ?_
      refine ⟨Rest m 1 (some (_r0.task + 2)), rest_moves (by decide), .inl ⟨f', rfl, h4, h3⟩, fun W4 s4 h5 => ?_⟩
      co_back
      hw_go
      refine hw_bind (fun _ _ _ h => hw_done (hΨ _ _ _ h)) ?_
      co_end
      exact ⟨rfl, h5⟩

end TotalEx
