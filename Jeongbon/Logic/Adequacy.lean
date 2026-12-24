import Jeongbon.Logic.WP
import Jeongbon.Trusted.Wasm.Sem

/-!
# 적합성 (무신뢰, design.md 8.8)

WP가 실행에 대해 말하는 것. `WP Φ z l`이면
1. `Φ`도 trap도 아직 아니면 한 스텝 갈 수 있고(진행),
2. 그때 어떤 스텝을 밟아도 WP가 남으며(보존),
3. `Φ`에도 trap에도 닿지 않고 끝없이 가는 실행은 없다(종료).
`WP`는 trap을 허락하는 발자국(`Foot.top`)의 WP다. trap을 금하는 발자국이면 `WPK.trap`이 거짓에서만 나온다.
최상위 의미론(`Wasm.sem`)에서 스레드의 `tau` 스텝은 활성 레코드의 IL 스텝(호스트 없음)이므로,
스레드 맨 위 활성 레코드의 WP는 그 스레드의 `tau` 스텝마다 보존된다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

variable {Φ : state → List instr → Prop}

theorem WP.progress {z : state} {l : List instr} (h : WP Φ z l) (hn : ¬ Φ z l) (ht : ¬ Trapped l) :
    ∃ z' l', Step (.«%;%» z l) (.«%;%» z' l') := by
  cases h with
  | done h => exact absurd h hn
  | trap _ _ _ h => exact absurd h ht
  | step _ _ _ _ hp _ _ => obtain ⟨z', l', hs, -⟩ := hp; exact ⟨z', l', hs⟩

theorem WP.preserve {z z' : state} {l l' : List instr} (h : WP Φ z l) (hn : ¬ Φ z l) (ht : ¬ Trapped l)
    (hs : Step (.«%;%» z l) (.«%;%» z' l')) : WP Φ z' l' := by
  cases h with
  | done h => exact absurd h hn
  | trap _ _ _ h => exact absurd h ht
  | step _ _ _ _ _ _ hk => exact hk z' l' hs

/-- `Φ`에도 trap에도 닿지 않고 끝없이 가는 실행은 없다. -/
theorem WP.terminates {z : state} {l : List instr} (h : WP Φ z l) :
    ¬ ∃ r : Nat → state × List instr, r 0 = (z, l) ∧
      ∀ i, (¬ Φ (r i).1 (r i).2 ∧ ¬ Trapped (r i).2) ∧ Step (.«%;%» (r i).1 (r i).2) (.«%;%» (r (i + 1)).1 (r (i + 1)).2) := by
  induction h with
  | done hΦ =>
    rintro ⟨r, h0, hr⟩
    have := (hr 0).1.1; rw [h0] at this; exact this hΦ
  | trap _ _ _ ht =>
    rintro ⟨r, h0, hr⟩
    have := (hr 0).1.2; rw [h0] at this; exact this ht
  | @step z l _ _ _ _ _ _ _ ih =>
    rintro ⟨r, h0, hr⟩
    have hs := (hr 0).2; rw [h0] at hs
    exact ih _ _ hs ⟨fun i => r (i + 1), rfl, fun i => hr (i + 1)⟩

end

/-! ## 최상위 의미론의 스레드 -/

/-- 스레드 `t`의 맨 위 활성 레코드가 `Φ`까지 가는 WP를 갖는다. -/
def ThreadWP (I : Impl) (c : Cfg) (t : Nat) (Φ : state → List instr → Prop) : Prop :=
  ∃ a, (c.stacks t).head? = some a ∧
    @WP I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
      I.laneselect I.rtrunc noHost Φ (.«%;%» c.st a.frame) a.instrs

/-- 스레드의 `tau` 스텝(맨 위 활성 레코드의 IL 스텝, 호스트 없음)은 trap에 이르지 않은 한 WP를 보존한다. -/
theorem tau_preserves {I : Impl} {c : Cfg} {t : Nat} {a : Activation} {s' : store} {f' : frame}
    {is' : List instr} {Φ : state → List instr → Prop} (ha : (c.stacks t).head? = some a)
    (hs : IStep I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is'))
    (hw : @WP I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
      I.laneselect I.rtrunc noHost Φ (.«%;%» c.st a.frame) a.instrs)
    (hn : ¬ Φ (.«%;%» c.st a.frame) a.instrs) (ht : ¬ Trapped a.instrs) :
    ThreadWP I (c.setTop t s' { a with frame := f', instrs := is' }) t Φ :=
  ⟨{ a with frame := f', instrs := is' }, by simp [Cfg.setTop, upd],
    @WP.preserve I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
      I.laneselect I.rtrunc noHost Φ _ _ _ _ hw hn ht hs⟩

/-- `Φ`도 trap도 아직 아니면 맨 위 활성 레코드는 IL 스텝을 갈 수 있다. 최상위에서 이것이 `tau`
(또는 깊이 한도의 `exhaust`)가 된다. -/
theorem thread_progress {I : Impl} {c : Cfg} {t : Nat} {a : Activation} {Φ : state → List instr → Prop}
    (hw : @WP I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
      I.laneselect I.rtrunc noHost Φ (.«%;%» c.st a.frame) a.instrs)
    (hn : ¬ Φ (.«%;%» c.st a.frame) a.instrs) (ht : ¬ Trapped a.instrs) :
    ∃ z' l', IStep I noHost (mkConfig c.st a.frame a.instrs) (.«%;%» z' l') :=
  @WP.progress I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
    I.laneselect I.rtrunc noHost Φ _ _ hw hn ht

end Jeongbon.Logic
