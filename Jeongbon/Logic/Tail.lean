import Jeongbon.Logic.Escape

/-!
# 레이블·핸들러·프레임을 벗어나는 명령 (무신뢰, design.md 6절 "호출과 종료")

`br`, `return`, `return_call_ref`는 핸들러를 그대로 벗어난다. `return_call_ref`는 레이블도 벗어나고, 프레임에서는 프레임을
버리고 보통 호출 `call_ref`가 된다(꼬리 호출).
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr} {k : n}

theorem wfL_one {i : instr} (h : instr.wf i) : WfL [i] := by
  intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact h

theorem wfL_esc {ws : List val} {j : instr} (hws : ∀ v ∈ ws, val.wf v) (hj : instr.wf j) (hi : WfL instrs) :
    WfL (ws.map val.to_instr ++ j :: instrs) := by
  have := wfL_append.mpr ⟨wfL_vals hws, wfL_append.mpr ⟨wfL_one hj, hi⟩⟩
  simpa using this

/-! ## 레이블 -/

theorem wp_rcr_label {c : List instr} {yy : typeuse}
    {ws : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : WfL c) (hws : ∀ v ∈ ws, val.wf v) (hyy : typeuse.wf yy) (hins : WfL instrs)
    (hk : WPK R Φ z (V ++ ws.map val.to_instr ++ [.RETURN_CALL_REF yy] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .RETURN_CALL_REF yy :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hj : instr.wf (.RETURN_CALL_REF yy) := instr.wf.RETURN_CALL_REF hyy
  have hbody := wfL_esc hws hj hins
  have hw := instr.wf.«LABEL_%{%}%» (n' := k) hc hbody
  have hw1 := wfL_one hw
  have hres : WfL (ws.map val.to_instr ++ [.RETURN_CALL_REF yy]) := wfL_append.mpr ⟨wfL_vals hws, wfL_one hj⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ (ws.map val.to_instr ++ [.RETURN_CALL_REF yy]), ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hres⟩⟩
    have hp : Step_read (.«%;%» z [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .RETURN_CALL_REF yy :: instrs)])
        (ws.map val.to_instr ++ [.RETURN_CALL_REF yy]) := by
      have := Step_read.«return_call_ref-label» (k := k) hz hc hws hyy hins
      simpa using this
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hres (Step.read hz hw1 hres hp)
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c (ws.map val.to_instr ++
      .RETURN_CALL_REF yy :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«r_return_call_ref-label» z0 k' c' ws' yy' ins' =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := label_eq e4
      subst e3; subst e6
      simp only [cfgS] at e5; subst e5
      simp at hVe; subst hVe
      have e8 : ws.map val.to_instr ++ .RETURN_CALL_REF yy :: instrs =
          ws'.map val.to_instr ++ .RETURN_CALL_REF yy' :: ins' := by simpa using e7
      obtain ⟨e9, e10, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      injection e10 with e10; subst e10
      cases map_to_instr_inj e9
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | @«p_return-label» k' c' ws' ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws') (j := .RETURN_CALL_REF yy) (j' := .RETURN) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | @«p_br-label-succ» k' c' ws' l ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws') (j := .RETURN_CALL_REF yy) (j' := .BR l) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | @«p_br-label-zero» k' c' ws' vs' l ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws' ++ vs') (j := .RETURN_CALL_REF yy) (j' := .BR l) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | «s_ctxt-label» g1 g2 g3 g4 g5 g6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (no_step_stuck (vals := ws.map val.to_instr) (j := .RETURN_CALL_REF yy) (r := instrs)
        (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using g6)).elim
    | @«p_label-vals» k' c' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exact (not_mem_vals (vs := ws') (j := .RETURN_CALL_REF yy) rfl (by rw [← e7]; simp)).elim
    | «p_trap-label» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := []) (j := .RETURN_CALL_REF yy) (j' := .TRAP) (r := instrs) (r' := []) rfl rfl (by simp) (by simpa using e7)
    | @«r_throw_ref-label» z0 k' c' a =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := [.«REF.EXN_ADDR» a]) (j := .RETURN_CALL_REF yy) (j' := .THROW_REF) (r := instrs) (r' := []) rfl rfl (by simp)
        (by simpa [val.to_instr] using e7)

/-! ## 핸들러 -/

/-- 핸들러를 그대로 벗어나는 명령 -/
inductive EscJ : instr → Prop
  | br {l : labelidx} : labelidx.wf l → EscJ (.BR l)
  | ret : EscJ .RETURN
  | rcr {yy : typeuse} : typeuse.wf yy → EscJ (.RETURN_CALL_REF yy)

theorem EscJ.wf {j : instr} (h : EscJ j) : instr.wf j := by
  cases h with
  | br h => exact instr.wf.BR h
  | ret => exact instr.wf.RETURN
  | rcr h => exact instr.wf.RETURN_CALL_REF h

theorem EscJ.nv {j : instr} (h : EscJ j) : isValI j = false ∧ j ≠ .TRAP ∧ j ≠ .THROW_REF := by
  cases h <;> simp [isValI]

theorem no_step_esc {z z' : state} {ws : List val} {j : instr} {l' : List instr} (hj : EscJ j)
    (h : Step (.«%;%» z (ws.map val.to_instr ++ j :: instrs)) (.«%;%» z' l')) : False := by
  cases hj with
  | br => exact no_step_stuck (j := .BR _) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using h)
  | ret => exact no_step_stuck (j := .RETURN) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using h)
  | rcr => exact no_step_stuck (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using h)

theorem wp_esc_handler {c : List «catch»} {j : instr}
    {ws : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : ∀ x ∈ c, «catch».wf x) (hws : ∀ v ∈ ws, val.wf v) (hj : EscJ j) (hins : WfL instrs)
    (hk : WPK R Φ z (V ++ ws.map val.to_instr ++ [j] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ j :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hbody := wfL_esc hws hj.wf hins
  have hw := instr.wf.«HANDLER_%{%}%» (n' := k) hc hbody
  have hw1 := wfL_one hw
  have hres : WfL (ws.map val.to_instr ++ [j]) := wfL_append.mpr ⟨wfL_vals hws, wfL_one hj.wf⟩
  have hjd : sdepth [j] = 0 := by cases hj <;> simp [sdepth]
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_ (by cases hj <;> fp_none)
  · refine ⟨z, vals.map val.to_instr ++ (ws.map val.to_instr ++ [j]), ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hres⟩⟩
    have hp : Step (.«%;%» z [.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ j :: instrs)])
        (.«%;%» z (ws.map val.to_instr ++ [j])) := by
      cases hj with
      | br hl => exact Step.pure hz hw1 hres (by simpa using Step_pure.«br-handler» (n' := k) hc hws hl hins)
      | ret => exact Step.pure hz hw1 hres (by simpa using Step_pure.«return-handler» (n' := k) hc hws hins)
      | rcr hyy => exact Step.read hz hw1 hres (by simpa using Step_read.«return_call_ref-handler» (k := k) hz hc hws hyy hins)
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hres hp
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.HANDLER_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ j :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    have key : ∀ {k' : n} {c' : List «catch»} {ws' : List val} {j' : instr} {ins' : List instr} (e4 : V2 ++ [instr.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ j :: instrs)] =
        [.«HANDLER_%{%}%» k' c' (ws'.map val.to_instr ++ j' :: ins')]) (hj' : isValI j' = false),
        V2 = [] ∧ ws = ws' ∧ j = j' := by
      intro k' c' ws' j' ins' e4 hj'
      obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
      obtain ⟨e9, e10, -⟩ := first_nv (allVal_map _) (allVal_map _) hj.nv.1 hj' e7
      exact ⟨rfl, map_to_instr_inj e9, e10⟩
    have fin : V2 = [] → z' = z → l'' = ws.map val.to_instr ++ [j] → Keep R z z' ∧
        Deep R [.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ j :: instrs)] l'' ∧ WPK R Φ z' (W ++ l'' ++ rest) := by
      rintro rfl rfl rfl
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by rw [sdepth_append, hjd, sdepth_vals]; exact Nat.zero_le _), by simpa using hk⟩
    cases hbs with
    | @«p_br-handler» k' c' ws' l ins' =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨h1, rfl, rfl⟩ := key (j' := .BR l) (ins' := ins') (ws' := ws') (by simpa using e4) rfl
      exact fin h1 (by rw [e5, e3]) (by simpa using e6)
    | @«p_return-handler» k' c' ws' ins' =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨h1, rfl, rfl⟩ := key (j' := .RETURN) (ins' := ins') (ws' := ws') (by simpa using e4) rfl
      exact fin h1 (by rw [e5, e3]) (by simpa using e6)
    | @«r_return_call_ref-handler» z0 k' c' ws' yy ins' =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨h1, rfl, rfl⟩ := key (j' := .RETURN_CALL_REF yy) (ins' := ins') (ws' := ws') (by simpa using e4) rfl
      exact fin h1 (by rw [e5, e3]; rfl) (by simpa using e6)
    | @«p_handler-vals» k' c' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws') (j := j) hj.nv.1 (by rw [← e7]; simp)).elim
    | «p_trap-handler» =>
      injection e1 with e3 e4
      exact (hj.nv.2.1 (key (j' := .TRAP) (ins' := []) (ws' := []) (by simpa using e4) rfl).2.2).elim
    | «s_ctxt-handler» g1 g2 g3 g4 g5 g6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
      exact (no_step_esc hj g6).elim
    | @«r_throw_ref-handler-empty» z0 k' a =>
      injection e1 with e3 e4
      exact (hj.nv.2.2 (key (j' := .THROW_REF) (ins' := []) (ws' := [.«REF.EXN_ADDR» a]) (by simpa [val.to_instr] using e4) rfl).2.2).elim
    | @«r_throw_ref-handler-catch» z0 k' x l c' a =>
      injection e1 with e3 e4
      exact (hj.nv.2.2 (key (j' := .THROW_REF) (ins' := []) (ws' := [.«REF.EXN_ADDR» a]) (by simpa [val.to_instr] using e4) rfl).2.2).elim
    | @«r_throw_ref-handler-catch_ref» z0 k' x l c' a =>
      injection e1 with e3 e4
      exact (hj.nv.2.2 (key (j' := .THROW_REF) (ins' := []) (ws' := [.«REF.EXN_ADDR» a]) (by simpa [val.to_instr] using e4) rfl).2.2).elim
    | @«r_throw_ref-handler-catch_all» z0 k' l c' a =>
      injection e1 with e3 e4
      exact (hj.nv.2.2 (key (j' := .THROW_REF) (ins' := []) (ws' := [.«REF.EXN_ADDR» a]) (by simpa [val.to_instr] using e4) rfl).2.2).elim
    | @«r_throw_ref-handler-catch_all_ref» z0 k' l c' a =>
      injection e1 with e3 e4
      exact (hj.nv.2.2 (key (j' := .THROW_REF) (ins' := []) (ws' := [.«REF.EXN_ADDR» a]) (by simpa [val.to_instr] using e4) rfl).2.2).elim
    | @«r_throw_ref-handler-next» z0 k' x c' a =>
      injection e1 with e3 e4
      exact (hj.nv.2.2 (key (j' := .THROW_REF) (ins' := []) (ws' := [.«REF.EXN_ADDR» a]) (by simpa [val.to_instr] using e4) rfl).2.2).elim

/-- 값만 남은 핸들러 -/
theorem wp_handler_vals {c : List «catch»} {ws : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : ∀ x ∈ c, «catch».wf x) (hws : ∀ v ∈ ws, val.wf v)
    (hk : WPK R Φ z (V ++ ws.map val.to_instr ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k c (ws.map val.to_instr)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hw := instr.wf.«HANDLER_%{%}%» (n' := k) hc (wfL_vals hws)
  have hw1 := wfL_one hw
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ ws.map val.to_instr, ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hws⟩⟩
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz (wfL_vals hws)
      (Step.pure hz hw1 (wfL_vals hws) (Step_pure.«handler-vals» (n' := k) hc hws))
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.HANDLER_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«HANDLER_%{%}%» k c (ws.map val.to_instr)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«p_handler-vals» k' c' ws' =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
      cases map_to_instr_inj e7
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth]), by simpa using hk⟩
    | «s_ctxt-handler» g1 g2 g3 g4 g5 g6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
      obtain ⟨P, j, R, e, -, hj⟩ := hasNV_of_step g6
      exact (not_mem_vals hj (by rw [e]; simp)).elim
    | @«p_br-handler» k' c' ws' l ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .BR l) rfl (by rw [e7]; simp)).elim
    | @«p_return-handler» k' c' ws' ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .RETURN) rfl (by rw [e7]; simp)).elim
    | @«r_return_call_ref-handler» z0 k' c' ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .RETURN_CALL_REF yy) rfl (by rw [e7]; simp)).elim
    | «p_trap-handler» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .TRAP) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-handler-empty» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .THROW_REF) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-handler-catch» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .THROW_REF) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-handler-catch_ref» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .THROW_REF) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-handler-catch_all» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .THROW_REF) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-handler-catch_all_ref» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .THROW_REF) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-handler-next» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exact (not_mem_vals (vs := ws) (j := .THROW_REF) rfl (by rw [e7]; simp)).elim

/-- 살아 있는 핸들러: 몸체를 `Ψ`까지 실행하고, 거기서 핸들러째로 이어 간다. -/
theorem wp_handler {Ψ : state → List instr → Prop} {c : List «catch»}
    (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ c, «catch».wf x)
    (hk : ∀ z' b', Ψ z' b' → WPK R Φ z' (V ++ [.«HANDLER_%{%}%» k c b'] ++ rest))
    {z : state} {body : List instr} (h : WPK R Ψ z body) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k c body] ++ rest) := by
  induction h with
  | done h => exact hk _ _ h
  | trap ht hz hb h =>
    exact wp_trap_handler hz hVa hV hrest hc
      (.trap ht hz (wfL_append.mpr ⟨wfL_append.mpr ⟨hV, trapL_wf⟩, hrest⟩) (trapped_mid hVa hV rest)) h hb
  | @step z body ha hz hb hfp hp hkp _ ih =>
    obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
    refine wp_base' hz hVa hV rfl (by simp) (by simp) (instr.wf.«HANDLER_%{%}%» (n' := k) hc hb) hrest ?_ ?_ hfp
    · obtain ⟨z', b', hs, hz', hb'⟩ := hp
      refine ⟨z', vals.map val.to_instr ++ [.«HANDLER_%{%}%» k c b'], ?_, hz', ?_⟩
      · have h1 := Step.«ctxt-handler» (n' := k) («catch*» := c) hz hc hb hz' hb' hs
        have := step_ctxt (is1 := []) hz hvals (wfL_one (instr.wf.«HANDLER_%{%}%» hc hb)) (by simp) hz'
          (wfL_one (instr.wf.«HANDLER_%{%}%» hc hb')) h1
        simpa using this
      · exact wfL_append.mpr ⟨wfL_vals hvals, wfL_one (instr.wf.«HANDLER_%{%}%» hc hb')⟩
    · intro W V2 z' l'' hVe hbs
      change «Base.HANDLER_%{%}%» _ _ at hbs
      generalize e1 : config.«%;%» z (V2 ++ [instr.«HANDLER_%{%}%» k c body]) = c1 at hbs
      generalize e2 : config.«%;%» z' l'' = c2 at hbs
      obtain ⟨zs, bs, hs0, -, -⟩ := hp
      cases hbs with
      | «s_ctxt-handler» h1 h2 h3 h4 h5 h6 =>
        injection e1 with e3 e4; injection e2 with e5 e6
        obtain ⟨rfl, rfl, rfl, rfl⟩ := handler_eq e4
        subst e3; subst e5; subst e6
        simp at hVe; subst hVe
        exact ⟨(hkp _ _ h6).1, (hkp _ _ h6).2.handler, by simpa using ih _ _ h6⟩
      | «p_handler-vals» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_vals _ ha).elim
      | «p_trap-handler» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := []) (by simp [AllVal]) (.inl rfl) ha).elim
      | «p_br-handler» h1 h2 h3 h4 =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (no_step_esc (.br h3) (by simpa using hs0)).elim
      | «p_return-handler» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (no_step_esc .ret (by simpa using hs0)).elim
      | «r_return_call_ref-handler» h1 h2 h3 h4 h5 =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (no_step_esc (.rcr h4) (by simpa using hs0)).elim
      | «r_throw_ref-handler-empty» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
      | «r_throw_ref-handler-catch» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
      | «r_throw_ref-handler-catch_ref» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
      | «r_throw_ref-handler-catch_all» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
      | «r_throw_ref-handler-catch_all_ref» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
      | «r_throw_ref-handler-next» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := handler_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim

/-! ## 프레임: 꼬리 호출 -/

/-- 주소 `a`의 함수가 받는 인자의 수가 `k` -/
def Arity (fs : List funcinst) (a : addr) (k : Nat) : Prop :=
  ∃ (fi : funcinst) (t1 t2 : List valtype), fs[a]? = some fi ∧ Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)) ∧
    t1.length = k ∧ (∀ t ∈ t1, valtype.wf t) ∧ (∀ t ∈ t2, valtype.wf t) ∧ t1.length < 2 ^ 32 ∧ t2.length < 2 ^ 32

theorem wp_tail_frame {f : frame} {ws args : List val} {a : addr} {yy : typeuse}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hf : frame.wf f) (hws : ∀ v ∈ ws, val.wf v) (hargs : ∀ v ∈ args, val.wf v) (hyy : typeuse.wf yy) (hins : WfL instrs)
    (ha : Arity («$s» z).FUNCS a args.length)
    (hdet : ∀ {dt : deftype} {c1 c2 : comptype}, Expand dt c1 → Expand dt c2 → c1 = c2)
    (hk : WPK R Φ z (V ++ args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest)) :
    WPK R Φ z (V ++ [.«FRAME_%{%}%» k f ((ws ++ args).map val.to_instr ++ .«REF.FUNC_ADDR» a :: .RETURN_CALL_REF yy :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨fi, t1, t2, hfi, hexp, hl, hw1', hw2', hl1, hl2⟩ := ha
  have hlenS := (List.getElem?_eq_some_iff.mp hfi).1
  have wfa : instr.wf (.«REF.FUNC_ADDR» a) := instr.wf.«REF.FUNC_ADDR»
  have hwa : ∀ v ∈ ws ++ args, val.wf v := fun v hv => by
    simp at hv; rcases hv with h | h; exact hws v h; exact hargs v h
  have hbody : WfL ((ws ++ args).map val.to_instr ++ .«REF.FUNC_ADDR» a :: .RETURN_CALL_REF yy :: instrs) := by
    have h1 : WfL (.RETURN_CALL_REF yy :: instrs) := by
      simpa using wfL_append.mpr ⟨wfL_one (instr.wf.RETURN_CALL_REF hyy), hins⟩
    exact wfL_esc hwa wfa h1
  have hw := instr.wf.«FRAME_%{%}%» (n' := k) hf hbody
  have hw1 := wfL_one hw
  have hres : WfL (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]) := by
    refine wfL_append.mpr ⟨wfL_vals hargs, ?_⟩
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact wfa
    · exact instr.wf.CALL_REF hyy
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]), ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hres⟩⟩
    have hp : Step_read (.«%;%» z [.«FRAME_%{%}%» k f ((ws ++ args).map val.to_instr ++ .«REF.FUNC_ADDR» a :: .RETURN_CALL_REF yy :: instrs)])
        (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]) := by
      have := Step_read.«return_call_ref-frame-addr» (k := k) (f' := f) («val'*» := ws) (n' := args.length) («val*» := args)
        (a := a) (yy := yy) («instr*» := instrs) («t_1*» := t1) (m' := t2.length) («t_2*» := t2)
        (by simp) (by simp) hz hf hws hargs hyy hins hw1' hw2' (by simpa using hlenS)
        (by simp [hfi, bind, Option.bind])
        (by intro v8 h8; have hl1' : args.length < 4294967296 := by rw [← hl]; exact hl1
            have hl2' : t2.length < 4294967296 := hl2
            simp [hl, list.«%».ok?, hl1', hl2', bind, Option.bind])
        (by intro v8 h8 v9 h9
            simp [hfi, bind, Option.bind] at h8; subst h8
            simp [hl, list.«%».ok?, bind, Option.bind] at h9
            have : v9 = .«FUNC%->%» (list.«%» t1) (list.«%» t2) := by
              revert h9
              by_cases b1 : args.length < 4294967296 <;> by_cases b2 : t2.length < 4294967296 <;> simp [b1, b2] <;> exact fun h => h.symm
            subst this; exact hexp)
      simpa using this
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hres (Step.read hz hw1 hres hp)
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.FRAME_%{%}%» _ _ at hbs
    have e0 : (ws ++ args).map val.to_instr ++ .«REF.FUNC_ADDR» a :: .RETURN_CALL_REF yy :: instrs =
        (ws ++ args ++ [val.«REF.FUNC_ADDR» a]).map val.to_instr ++ .RETURN_CALL_REF yy :: instrs := by simp [val.to_instr]
    rw [e0] at hbs
    generalize hB : ws ++ args ++ [val.«REF.FUNC_ADDR» a] = B at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«FRAME_%{%}%» k f (B.map val.to_instr ++ .RETURN_CALL_REF yy :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«r_return_call_ref-frame-addr» z0 k1 f1 ws' n0 vs' a' yy' ins' u1 m0 u2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := frame_eq e4
      subst e3; subst e6
      simp only [cfgS] at e5; subst e5
      simp at hVe; subst hVe
      have e8 : B.map val.to_instr ++ .RETURN_CALL_REF yy :: instrs =
          (ws' ++ vs' ++ [val.«REF.FUNC_ADDR» a']).map val.to_instr ++ .RETURN_CALL_REF yy' :: ins' :=
        (show _ = ws'.map val.to_instr ++ (vs'.map val.to_instr ++ .«REF.FUNC_ADDR» a' :: .RETURN_CALL_REF yy' :: ins') by simpa using e7).trans (by simp [val.to_instr])
      obtain ⟨e9, e10, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      injection e10 with e10; subst e10
      have e11 := map_to_instr_inj e9
      rw [← hB] at e11
      obtain ⟨e12, e13⟩ := List.append_inj' e11 rfl
      simp at e13; subst e13
      -- 인자 수: 함수 타입이 정한다
      have hu := h13 fi.TYPE (by simp [hfi, bind, Option.bind])
      have hv := h14 fi.TYPE (by simp [hfi, bind, Option.bind])
      have hn : vs'.length = args.length := by
        have h1' : vs'.length = n0 := by simpa using h1
        by_cases a1 : u1.length = n0
        · by_cases a2 : u2.length = m0
          · by_cases b1 : n0 < 4294967296 <;> by_cases b2 : m0 < 4294967296 <;>
              simp [a1, a2, b1, b2, list.«%».ok?, bind, Option.bind] at hu
            have := hdet hexp (hv (.«FUNC%->%» (list.«%» u1) (list.«%» u2)) (by simp [a1, a2, b1, b2, list.«%».ok?, bind, Option.bind]))
            simp at this
            rw [h1', ← a1, ← this.1, hl]
          · simp [a1, a2, bind, Option.bind] at hu; cases h : list.«%».ok? valtype u1 <;> simp [h] at hu
        · simp [a1, bind, Option.bind] at hu
      obtain ⟨-, rfl⟩ := List.append_inj' e12 hn.symm
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append]), by simpa using hk⟩
    | @«p_return-frame» k' f' ws' vs' ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso; exact nv_ne (a := B) (b := ws' ++ vs') (j := .RETURN_CALL_REF yy) (j' := .RETURN) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | «s_ctxt-frame» g1 g2 g3 g4 g5 g6 g7 g8 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := frame_eq e4
      exact (no_step_esc (.rcr hyy) g8).elim
    | @«p_frame-vals» k' f' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (vs := ws') (j := .RETURN_CALL_REF yy) rfl (by rw [← e7]; simp)).elim
    | «p_trap-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso; exact nv_ne (a := B) (b := []) (j := .RETURN_CALL_REF yy) (j' := .TRAP) (r := instrs) (r' := []) rfl rfl (by simp) (by simpa using e7)
    | @«r_throw_ref-frame» z0 k' f' a' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso; exact nv_ne (a := B) (b := [.«REF.EXN_ADDR» a']) (j := .RETURN_CALL_REF yy) (j' := .THROW_REF) (r := instrs) (r' := []) rfl rfl (by simp)
        (e7.trans rfl)
    | @«r_return_call_ref-frame-null» z0 k1 f1 ws' yy' ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso
      have e8 : B.map val.to_instr ++ .RETURN_CALL_REF yy :: instrs =
          (ws' ++ [val.«REF.NULL_ADDR»]).map val.to_instr ++ .RETURN_CALL_REF yy' :: ins' :=
        (show _ = ws'.map val.to_instr ++ .«REF.NULL_ADDR» :: .RETURN_CALL_REF yy' :: ins' by simpa using e7).trans (by simp [val.to_instr])
      obtain ⟨e9, -, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      have e11 := map_to_instr_inj e9
      rw [← hB] at e11
      simpa using (List.append_inj' e11 rfl).2

end
end Jeongbon.Logic
