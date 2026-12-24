import Jeongbon.Logic.Escape
import Jeongbon.Logic.Virt

/-!
# 문맥 깊은 곳의 한 스텝 (무신뢰, design.md 8.6)

`OneS S g l Ψ`: `(S; g) l`이 한 스텝 갈 수 있고, 모든 다음 상태는 같은 프레임에서 `Ψ`를 만족한다.
`one_focus`: redex 자리에서 보인 것을 바깥 문맥(레이블, 핸들러, 프레임)까지 올린다. 원자 명령은
redex 자리의 규칙 하나만 증명하면 전체 설정의 스레드 스텝이 된다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

structure OneS (S : store) (g : frame) (l : List instr) (Ψ : store → List instr → Prop) : Prop where
  act : Active l
  prog : ∃ S' r, Step (.«%;%» (.«%;%» S g) l) (.«%;%» (.«%;%» S' g) r) ∧ store.wf S' ∧ WfL r
  next : ∀ z' r, Step (.«%;%» (.«%;%» S g) l) (.«%;%» z' r) → ∃ S', z' = .«%;%» S' g ∧ Ψ S' r

theorem OneS.mono {S : store} {g : frame} {l : List instr} {Ψ Ψ' : store → List instr → Prop} (h : OneS S g l Ψ)
    (hk : ∀ S' r, Ψ S' r → Ψ' S' r) : OneS S g l Ψ' :=
  ⟨h.act, h.prog, fun z' r hs => by obtain ⟨S', e, h1⟩ := h.next z' r hs; exact ⟨S', e, hk _ _ h1⟩⟩

theorem one_app {S : store} {g : frame} {l rest : List instr} {Ψ : store → List instr → Prop} (hS : store.wf S) (hg : frame.wf g)
    (hl : WfL l) (hr : WfL rest) (h : OneS S g l Ψ) : OneS S g (l ++ rest) (fun S' r => ∃ r0, r = r0 ++ rest ∧ Ψ S' r0) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  refine ⟨active_append h.act, ?_, fun z' r hs => ?_⟩
  · obtain ⟨S', r, hs, hS', hr'⟩ := h.prog
    refine ⟨S', r ++ rest, ?_, hS', wfL_append.mpr ⟨hr', hr⟩⟩
    have := step_ctxt (vals := []) hz (by simp) hl hr (.«%;%» hS' hg) hr' hs
    simpa using this
  · obtain ⟨A', hs', rfl⟩ := step_app hs h.act
    obtain ⟨S', e, h1⟩ := h.next _ _ hs'
    exact ⟨S', e, A', rfl, h1⟩

theorem wf_one {i : instr} (h : instr.wf i) : WfL [i] := by
  intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact h

theorem one_label {S : store} {g : frame} {V b c : List instr} {n : n} {Ψ : store → List instr → Prop} (hS : store.wf S) (hg : frame.wf g)
    (hVa : AllVal V) (hV : WfL V) (hc : WfL c) (hb : WfL b) (h : OneS S g b Ψ) :
    OneS S g (V ++ [.«LABEL_%{%}%» n c b]) (fun S' r => ∃ r0, r = V ++ [.«LABEL_%{%}%» n c r0] ∧ Ψ S' r0) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨S', r, hs0, hS', hr'⟩ := h.prog
  refine ⟨⟨V, _, [], rfl, hVa, rfl, by simp, by simp⟩, ?_, fun z' r hs => ?_⟩
  · obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
    refine ⟨S', vals.map val.to_instr ++ [.«LABEL_%{%}%» n c r], ?_, hS', wfL_append.mpr ⟨hV, wf_one (.«LABEL_%{%}%» hc hr')⟩⟩
    have h1 := Step.«ctxt-label» (n' := n) («instr_0*» := c) hz hc hb (.«%;%» hS' hg) hr' hs0
    have := step_ctxt (is1 := []) hz hvals (wf_one (.«LABEL_%{%}%» hc hb)) (by simp) (.«%;%» hS' hg) (wf_one (.«LABEL_%{%}%» hc hr')) h1
    simpa using this
  · obtain ⟨W, V2, l'', hVe, rfl, hbs⟩ := step_inv hVa rfl (by simp) (by simp) hs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» (.«%;%» S g) (V2 ++ [instr.«LABEL_%{%}%» n c b]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | «s_ctxt-label» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨S1, e, h7⟩ := h.next _ _ h6
      exact ⟨S1, e, _, rfl, h7⟩
    | «p_label-vals» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (not_active_vals _ h.act).elim
    | «p_trap-label» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (not_active_esc (vs := []) (by simp [AllVal]) (.inl rfl) h.act).elim
    | «r_throw_ref-label» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) h.act).elim
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exfalso
      have hv : ∀ (a b : List val), AllVal (a.map val.to_instr ++ b.map val.to_instr) := fun a b =>
        allVal_append.mpr ⟨allVal_map _, allVal_map _⟩
      (first
        | exact no_step_stuck (j := .BR _) (hv _ _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)
        | exact no_step_stuck (j := .BR _) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)
        | exact no_step_stuck (j := .RETURN) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)
        | exact no_step_stuck (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0))

theorem one_handler {S : store} {g : frame} {V b : List instr} {c : List «catch»} {n : n} {Ψ : store → List instr → Prop} (hS : store.wf S) (hg : frame.wf g)
    (hVa : AllVal V) (hV : WfL V) (hc : ∀ v ∈ c, «catch».wf v) (hb : WfL b) (h : OneS S g b Ψ) :
    OneS S g (V ++ [.«HANDLER_%{%}%» n c b]) (fun S' r => ∃ r0, r = V ++ [.«HANDLER_%{%}%» n c r0] ∧ Ψ S' r0) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨S', r, hs0, hS', hr'⟩ := h.prog
  refine ⟨⟨V, _, [], rfl, hVa, rfl, by simp, by simp⟩, ?_, fun z' r hs => ?_⟩
  · obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
    refine ⟨S', vals.map val.to_instr ++ [.«HANDLER_%{%}%» n c r], ?_, hS', wfL_append.mpr ⟨hV, wf_one (.«HANDLER_%{%}%» hc hr')⟩⟩
    have h1 := Step.«ctxt-handler» (n' := n) («catch*» := c) hz hc hb (.«%;%» hS' hg) hr' hs0
    have := step_ctxt (is1 := []) hz hvals (wf_one (.«HANDLER_%{%}%» hc hb)) (by simp) (.«%;%» hS' hg) (wf_one (.«HANDLER_%{%}%» hc hr')) h1
    simpa using this
  · obtain ⟨W, V2, l'', hVe, rfl, hbs⟩ := step_inv hVa rfl (by simp) (by simp) hs
    change «Base.HANDLER_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» (.«%;%» S g) (V2 ++ [instr.«HANDLER_%{%}%» n c b]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | «s_ctxt-handler» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := handler_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨S1, e, h7⟩ := h.next _ _ h6
      exact ⟨S1, e, _, rfl, h7⟩
    | «p_handler-vals» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
      exact (not_active_vals _ h.act).elim
    | «p_trap-handler» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
      exact (not_active_esc (vs := []) (by simp [AllVal]) (.inl rfl) h.act).elim
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
      exfalso
      (first
        | exact not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) h.act
        | exact no_step_stuck (j := .BR _) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)
        | exact no_step_stuck (j := .RETURN) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)
        | exact no_step_stuck (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0))

theorem one_frame {S : store} {g f : frame} {V b : List instr} {n : n} {Ψ : store → List instr → Prop} (hS : store.wf S) (hg : frame.wf g)
    (hf : frame.wf f) (hVa : AllVal V) (hV : WfL V) (hb : WfL b) (h : OneS S f b Ψ) :
    OneS S g (V ++ [.«FRAME_%{%}%» n f b]) (fun S' r => ∃ r0, r = V ++ [.«FRAME_%{%}%» n f r0] ∧ Ψ S' r0) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨S', r, hs0, hS', hr'⟩ := h.prog
  refine ⟨⟨V, _, [], rfl, hVa, rfl, by simp, by simp⟩, ?_, fun z' r hs => ?_⟩
  · obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
    refine ⟨S', vals.map val.to_instr ++ [.«FRAME_%{%}%» n f r], ?_, hS', wfL_append.mpr ⟨hV, wf_one (.«FRAME_%{%}%» hf hr')⟩⟩
    have h1 := Step.«ctxt-frame» (n' := n) (f' := g) hS hg hf hb hS' hf hr' hs0
    have := step_ctxt (is1 := []) hz hvals (wf_one (.«FRAME_%{%}%» hf hb)) (by simp) (.«%;%» hS' hg) (wf_one (.«FRAME_%{%}%» hf hr')) h1
    simpa using this
  · obtain ⟨W, V2, l'', hVe, rfl, hbs⟩ := step_inv hVa rfl (by simp) (by simp) hs
    change «Base.FRAME_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» (.«%;%» S g) (V2 ++ [instr.«FRAME_%{%}%» n f b]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«s_ctxt-frame» s1 f1 k1 f2 b1 s2 f3 b2 h1 h2 h3 h4 h5 h6 h7 h8 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_eq e4
      injection e3 with e7 e8; subst e7; subst e8; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨S1, e, h7⟩ := h.next _ _ h8
      injection e with e9 e10; subst e9; subst e10
      exact ⟨_, rfl, _, rfl, h7⟩
    | «p_frame-vals» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
      exact (not_active_vals _ h.act).elim
    | «p_trap-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
      exact (not_active_esc (vs := []) (by simp [AllVal]) (.inl rfl) h.act).elim
    | «r_throw_ref-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
      exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) h.act).elim
    | @«p_return-frame» k1 f1 ws vs ins =>
      injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
      exact (no_step_stuck (vals := (ws ++ vs).map val.to_instr) (j := .RETURN) (r := ins)
        (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)).elim
    | @«r_return_call_ref-frame-null» z0 k1 f1 ws yy ins =>
      injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
      exact (no_step_stuck (vals := ws.map val.to_instr ++ [.«REF.NULL_ADDR»]) (j := .RETURN_CALL_REF yy)
        (r := ins) (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl (by simp) (by simp)
        (fun _ _ h => h) (by simpa using hs0)).elim
    | @«r_return_call_ref-frame-addr» z0 k1 f1 ws n0 vs a yy ins =>
      injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
      exact (no_step_stuck (vals := (ws ++ vs).map val.to_instr ++ [.«REF.FUNC_ADDR» a])
        (j := .RETURN_CALL_REF yy) (r := ins) (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
        rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using hs0)).elim

/-- **redex 자리의 한 스텝을 전체 설정의 한 스텝으로**: 프레임 `g`의 redex 명령 앞 값들까지가 `vs`이다 -/
theorem one_focusAt {S : store} (hS : store.wf S) : ∀ (l : List instr) {F g : frame} {acc vs : List instr} {i : instr} {k : List instr → List instr},
    focusAt F acc l = some (g, vs, i, k) → frame.wf F → AllVal acc → WfL acc → WfL l → (∀ G b, inner g i ≠ some (G, b)) →
    AllVal vs ∧ WfL vs ∧ instr.wf i ∧ isValI i = false ∧ frame.wf g ∧
    ∀ {Ψ : store → List instr → Prop}, OneS S g (vs ++ [i]) Ψ → OneS S F (acc ++ l) (fun S' l' => ∃ r, l' = k r ∧ Ψ S' r)
  | [], F, g, acc, vs, i, k, h, _, _, _, _, _ => by rw [focusAt_allVal fun _ h => by cases h] at h; cases h
  | j :: r, F, g, acc, vs, i, k, h, hF, ha, hw, hl, hi => by
    have hj : instr.wf j := hl j (.head _)
    have hr : WfL r := fun x hx => hl x (.tail _ hx)
    cases hv : isValI j with
    | true =>
      rw [focusAt_val hv] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := one_focusAt hS r h hF (allVal_append.mpr ⟨ha, by intro x hx; simp at hx; subst hx; exact hv⟩)
        (wfL_append.mpr ⟨hw, wf_one hj⟩) hr hi
      exact ⟨h1, h2, h3, h4, h5, fun hΨ => by simpa using h6 hΨ⟩
    | false =>
      rcases focusAt_nv (F := F) (acc := acc) (r := r) hv with ⟨G, b, g1, vs1, j1, k1, h1, h2, h3⟩ | ⟨h1, h2⟩
      · have := inner_size h1
        rw [h3] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hb : WfL b ∧ frame.wf G := by
          cases j <;> simp only [inner, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> cases hj <;>
            first | exact ⟨‹_›, hF⟩ | exact ⟨‹_›, ‹_›⟩
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := one_focusAt hS b h2 hb.2 (acc := []) (by intro _ h; cases h) (by intro _ h; cases h) hb.1 hi
        refine ⟨g1, g2, g3, g4, g5, fun {Ψ} hΨ => ?_⟩
        have h4 := g6 hΨ
        rw [List.nil_append] at h4
        have h5 : OneS S F (acc ++ [j]) (fun S' l' => ∃ r0, l' = acc ++ [putIn j r0] ∧ ∃ x, r0 = k1 x ∧ Ψ S' x) := by
          cases j <;> simp only [inner, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> cases hj
          · exact one_label hS hF ha hw ‹_› ‹_› h4
          · exact one_frame hS hF ‹_› ha hw ‹_› h4
          · exact one_handler hS hF ha hw ‹_› ‹_› h4
        have h6 := one_app hS hF (wfL_append.mpr ⟨hw, wf_one hj⟩) hr h5
        rw [List.append_assoc, List.singleton_append] at h6
        refine h6.mono ?_
        rintro S' l' ⟨r0, rfl, r1, rfl, x, rfl, hx⟩
        exact ⟨x, by simp, hx⟩
      · rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨ha, hw, hj, hv, hF, fun {Ψ} hΨ => ?_⟩
        have h6 := one_app hS hF (wfL_append.mpr ⟨hw, wf_one hj⟩) hr hΨ
        rw [List.append_assoc, List.singleton_append] at h6
        refine h6.mono ?_
        rintro S' l' ⟨r0, rfl, hx⟩
        exact ⟨r0, rfl, hx⟩
termination_by l => sizeOf l

theorem one_focus {S : store} {F g : frame} {l vs : List instr} {i : instr} {k : List instr → List instr} (hS : store.wf S) (hF : frame.wf F)
    (hl : WfL l) (h : focus F l = some (g, vs, i, k)) (hi : ∀ G b, inner g i ≠ some (G, b)) :
    AllVal vs ∧ WfL vs ∧ instr.wf i ∧ isValI i = false ∧ frame.wf g ∧
    ∀ {Ψ : store → List instr → Prop}, OneS S g (vs ++ [i]) Ψ → OneS S F l (fun S' l' => ∃ r, l' = k r ∧ Ψ S' r) :=
  one_focusAt hS l h hF (by intro _ h; cases h) (by intro _ h; cases h) hl hi

end
end Jeongbon.Logic
