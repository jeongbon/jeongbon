import Jeongbon.Logic.Struct

/-!
# trap·예외 전파 (무신뢰, design.md 8.8)

trap·예외 상태(첫 값 아닌 명령이 `TRAP`, 또는 `REF.EXN_ADDR a; THROW_REF`)에서의 스텝은 상태를 바꾸지 않고
더 짧은 같은 꼴로 간다(`step_trap`, `step_throw`). 이를 써서 레이블·프레임·핸들러 안의 trap과 예외가
밖으로 올라가는 WP 규칙을 세운다. 핸들러는 trap을 잡지 않고, 예외는 핸들러 규칙(잡기·넘기기)에 넘긴다.
-/
namespace Jeongbon.Logic
open Jeongbon.Wasm
open Classical

@[simp] theorem val_ne_trap (v : val) : v.to_instr ≠ .TRAP := by cases v <;> simp [val.to_instr]
@[simp] theorem ref_ne_trap (v : ref) : v.to_instr ≠ .TRAP := by cases v <;> simp [ref.to_instr]
@[simp] theorem trap_ne_ref (v : ref) : instr.TRAP ≠ v.to_instr := fun h => ref_ne_trap v h.symm
@[simp] theorem trap_ne_val (v : val) : instr.TRAP ≠ v.to_instr := fun h => val_ne_trap v h.symm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem len_trap_ne {ws : List val} {r : List instr} (h : (decide (ws ≠ []) || decide (r ≠ [])) = true) :
    2 ≤ (ws.map val.to_instr ++ [instr.TRAP] ++ r).length := by
  simp at h; simp; rcases h with h | h
  · have : 0 < ws.length := by cases ws <;> simp_all
    omega
  · have : 0 < r.length := by cases r <;> simp_all
    omega

set_option maxHeartbeats 8000000 in
theorem pure_trap {l l' : List instr} {ws : List val} {r : List instr}
    (h : Step_pure l l') (hl : ws.map val.to_instr ++ .TRAP :: r = l) : l' = [.TRAP] ∧ 2 ≤ l.length := by
  cases h
  case «trap-instrs» h1 h2 h3 => exact ⟨rfl, by simpa using len_trap_ne h3⟩
  all_goals (have hm := congrArg (instr.TRAP ∈ ·) hl; simp at hm)

set_option maxHeartbeats 8000000 in
theorem read_trap {z : state} {l l' : List instr} {ws : List val} {r : List instr}
    (h : Step_read (.«%;%» z l) l') (hl : ws.map val.to_instr ++ .TRAP :: r = l) : False := by
  generalize hc : config.«%;%» z l = c at h
  cases h
  case «throw_ref-instrs» z0 vals a ins h1 h2 h3 h4 =>
    injection hc with e1 e2; subst e2
    have e : ws.map val.to_instr ++ .TRAP :: r =
        (vals.map val.to_instr ++ [.«REF.EXN_ADDR» a]) ++ .THROW_REF :: ins := by simpa using hl
    have := (first_nv (allVal_map _) (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      rfl rfl e).2.1
    simp at this
  all_goals (injection hc with e1 e2; subst e2; have hm := congrArg (instr.TRAP ∈ ·) hl; simp at hm)

set_option maxHeartbeats 8000000 in
theorem step_trap {z z' : state} {l l' : List instr} (h : Step (.«%;%» z l) (.«%;%» z' l'))
    (ht : Trapped l) : z' = z ∧ Trapped l' ∧ l'.length < l.length ∧ sdepth l' ≤ sdepth l := by
  obtain ⟨ws, r, hws, hl⟩ := ht
  generalize hc : config.«%;%» z l = c at h
  generalize hc' : config.«%;%» z' l' = c' at h
  cases h
  case pure w1 w2 w3 hp =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1 e2 e3 e4
    obtain ⟨rfl, hlen⟩ := pure_trap hp hl.symm
    exact ⟨rfl, ⟨[], [], by simp, rfl⟩, by simp; omega, by simp [sdepth]⟩
  case read w1 w2 w3 hp =>
    injection hc with e1 e2; subst e1 e2
    exact (read_trap hp hl.symm).elim
  case «ctxt-instrs» z0 vals is is1 z0' is' g1 g2 g3 g4 g5 g6 hs hne =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1 e2 e3 e4
    have ne : vals ≠ [] ∨ is1 ≠ [] := by simpa using hne
    have hlt := ctxt_len (l := ws.map val.to_instr ++ .TRAP :: r) (by simpa using hl.symm) ne
    obtain ⟨P, j, R, rfl, hP, hj⟩ := hasNV_of_step hs
    have e : ws.map val.to_instr ++ .TRAP :: r = (vals.map val.to_instr ++ P) ++ j :: (R ++ is1) := by
      simpa using hl.symm
    obtain ⟨e5, rfl, -⟩ := first_nv (allVal_map _) (allVal_append.mpr ⟨allVal_map _, hP⟩) rfl hj e
    obtain ⟨ps, rfl, hps⟩ := vals_of_allVal hP (fun v hv => g3 v (by simp [hv]))
    obtain ⟨rfl, ⟨ws', r', hws', rfl⟩, hlt', hsd⟩ := step_trap hs ⟨ps, R, hps, rfl⟩
    refine ⟨rfl, ⟨vals ++ ws', r' ++ is1, ?_, by simp⟩, ?_, ?_⟩
    · intro v hv; simp at hv; rcases hv with hv | hv; exact g2 v hv; exact hws' v hv
    · have hL := congrArg List.length hl; simp at hL hlt' ⊢; omega
    · have hs0 := congrArg sdepth hl; simp [sdepth_append, sdepth] at hsd hs0 ⊢; omega
  all_goals (injection hc with e1 e2; subst e2; have hm := congrArg (instr.TRAP ∈ ·) hl; simp at hm)
termination_by l.length
decreasing_by
  all_goals (simp_wf; subst_vars; simp only [List.length_append, List.length_map, List.length_cons] at *; omega)

set_option maxHeartbeats 8000000 in
theorem step_trap_wf {z z' : state} {l l' : List instr} (h : Step (.«%;%» z l) (.«%;%» z' l'))
    (ht : Trapped l) : WfL l' := by
  obtain ⟨ws, r, hws, hl⟩ := ht
  generalize hc : config.«%;%» z l = c at h
  generalize hc' : config.«%;%» z' l' = c' at h
  cases h
  case pure w1 w2 w3 hp => injection hc' with e3 e4; subst e4; exact w3
  case read w1 w2 w3 hp =>
    injection hc with e1 e2; subst e1 e2
    exact (read_trap hp hl.symm).elim
  case «ctxt-instrs» z0 vals is is1 z0' is' g1 g2 g3 g4 g5 g6 hs hne =>
    injection hc' with e3 e4; subst e3 e4
    exact wfL_append.mpr ⟨wfL_vals g2, wfL_append.mpr ⟨g6, g4⟩⟩
  all_goals (injection hc with e1 e2; subst e2; have hm := congrArg (instr.TRAP ∈ ·) hl; simp at hm)

theorem handler_eq {V2 : List instr} {k k' : n} {c c' : List «catch»} {b b' : List instr}
    (h : V2 ++ [.«HANDLER_%{%}%» k c b] = [.«HANDLER_%{%}%» k' c' b']) :
    V2 = [] ∧ k = k' ∧ c = c' ∧ b = b' := by
  obtain ⟨rfl, h2⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from h)
  simp at h2; exact ⟨rfl, h2⟩

theorem trap_body_nv {ws : List val} {vs r r' : List instr} {j : instr} (hv : AllVal vs)
    (hj : isValI j = false) (hT : j ≠ .TRAP)
    (h : ws.map val.to_instr ++ .TRAP :: r = vs ++ j :: r') : False :=
  hT (first_nv (allVal_map _) hv rfl hj h).2.1.symm

theorem trap_body {ws vs : List val} {r r' : List instr} {j : instr} (hj : isValI j = false) (hT : j ≠ .TRAP)
    (h : ws.map val.to_instr ++ .TRAP :: r = vs.map val.to_instr ++ j :: r') : False :=
  hT (first_nv (allVal_map _) (allVal_map _) rfl hj h).2.1.symm

theorem trap_step_exists {z : state} {ws : List val} {r : List instr} (hz : state.wf z)
    (hws : ∀ v ∈ ws, val.wf v) (hr : WfL r) (hne : ¬ (ws = [] ∧ r = [])) :
    Step (.«%;%» z (ws.map val.to_instr ++ .TRAP :: r)) (.«%;%» z [.TRAP]) := by
  have hp := Step_pure.«trap-instrs» («val*» := ws) («instr*» := r) hws hr (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : ws = [] <;> simp_all)
  have hw : WfL (ws.map val.to_instr ++ .TRAP :: r) := by
    have := wfL_append.mpr ⟨wfL_vals hws, wfL_append.mpr ⟨(by simp [WfL]; exact instr.wf.TRAP : WfL [instr.TRAP]), hr⟩⟩
    simpa using this
  have h := Step.pure (z := z) hz (fun v hv => hw v (by simpa using hv))
    (by simp; exact instr.wf.TRAP) hp
  simpa using h

/-- 레이블 안의 trap은 레이블을 벗기고 올라간다. -/
theorem wp_trap_label {Φ : state → List instr → Prop} {z : state} {V rest c : List instr} {k : n}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (hk : WPK R Φ z (V ++ [.TRAP] ++ rest)) {body : List instr} (ht : Trapped body) (hb : WfL body) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c body] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨ws, r, hws, rfl⟩ := ht
  have hr : WfL r := fun v hv => hb v (by simp [hv])
  have hw := instr.wf.«LABEL_%{%}%» (n' := k) hc hb
  have hw1 : WfL [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .TRAP :: r)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hT1 : WfL [instr.TRAP] := by simp [WfL]; exact instr.wf.TRAP
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · by_cases h0 : ws = [] ∧ r = []
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨z, vals.map val.to_instr ++ [.TRAP], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, hT1⟩⟩
      have h1 := Step.pure hz hw1 hT1 (Step_pure.«trap-label» (n' := k) hc)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hT1 (by simpa using h1)
      simpa using this
    · have hl : WfL [.«LABEL_%{%}%» k c [.TRAP]] := by
        simp [WfL]; exact instr.wf.«LABEL_%{%}%» hc hT1
      refine ⟨z, vals.map val.to_instr ++ [.«LABEL_%{%}%» k c [.TRAP]], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hl⟩⟩
      have h1 := Step.«ctxt-label» (n' := k) («instr_0*» := c) hz hc hb hz hT1
        (trap_step_exists hz hws hr h0)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hl h1
      simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .TRAP :: r)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | «s_ctxt-label» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨rfl, ht', hlt, hsd⟩ := step_trap h6 ⟨ws, r, hws, rfl⟩
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append] at hsd ⊢; omega), wp_trap_label (V := vals.map val.to_instr) hz (allVal_map _) (wfL_vals hvals) hrest hc hk ht' h5⟩
    | «p_trap-label» =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso
      first
        | (have hm := congrArg (instr.TRAP ∈ ·) e7; simp at hm; done)
        | exact trap_body (j := .BR _) rfl (by simp) (by simpa using e7)
        | exact trap_body (vs := _ ++ _) (j := .BR _) rfl (by simp) (by simpa using e7)
        | exact trap_body (j := .RETURN) rfl (by simp) (by simpa using e7)
        | exact trap_body (vs := _ ++ _) (j := .RETURN) rfl (by simp) (by simpa using e7)
        | exact trap_body (j := .RETURN_CALL_REF _) rfl (by simp) (by simpa using e7)
termination_by body.length

/-- 핸들러는 trap을 잡지 않는다: 핸들러를 벗기고 올라간다. -/
theorem wp_trap_handler {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {c : List «catch»} {k : n}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ c, «catch».wf x)
    (hk : WPK R Φ z (V ++ [.TRAP] ++ rest)) {body : List instr} (ht : Trapped body) (hb : WfL body) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k c body] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨ws, r, hws, rfl⟩ := ht
  have hr : WfL r := fun v hv => hb v (by simp [hv])
  have hw := instr.wf.«HANDLER_%{%}%» (n' := k) hc hb
  have hw1 : WfL [.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ .TRAP :: r)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hT1 : WfL [instr.TRAP] := by simp [WfL]; exact instr.wf.TRAP
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · by_cases h0 : ws = [] ∧ r = []
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨z, vals.map val.to_instr ++ [.TRAP], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, hT1⟩⟩
      have h1 := Step.pure hz hw1 hT1 (Step_pure.«trap-handler» (n' := k) hc)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hT1 (by simpa using h1)
      simpa using this
    · have hl : WfL [.«HANDLER_%{%}%» k c [.TRAP]] := by
        simp [WfL]; exact instr.wf.«HANDLER_%{%}%» hc hT1
      refine ⟨z, vals.map val.to_instr ++ [.«HANDLER_%{%}%» k c [.TRAP]], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hl⟩⟩
      have h1 := Step.«ctxt-handler» (n' := k) («catch*» := c) hz hc hb hz hT1
        (trap_step_exists hz hws hr h0)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hl h1
      simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.HANDLER_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ .TRAP :: r)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | «s_ctxt-handler» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := handler_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨rfl, ht', hlt, hsd⟩ := step_trap h6 ⟨ws, r, hws, rfl⟩
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append] at hsd ⊢; omega), wp_trap_handler (V := vals.map val.to_instr) hz (allVal_map _) (wfL_vals hvals) hrest hc hk ht' h5⟩
    | «p_trap-handler» =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exfalso
      first
        | (have hm := congrArg (instr.TRAP ∈ ·) e7; simp at hm; done)
        | exact trap_body (j := .BR _) rfl (by simp) (by simpa using e7)
        | exact trap_body (vs := _ ++ _) (j := .BR _) rfl (by simp) (by simpa using e7)
        | exact trap_body (j := .RETURN) rfl (by simp) (by simpa using e7)
        | exact trap_body (vs := _ ++ _) (j := .RETURN) rfl (by simp) (by simpa using e7)
        | exact trap_body (j := .RETURN_CALL_REF _) rfl (by simp) (by simpa using e7)
termination_by body.length

/-- 프레임 안의 trap은 프레임을 벗기고 올라간다. -/
theorem wp_trap_frame {Φ : state → List instr → Prop} {s : store} {f0 : frame} {V rest : List instr} {c : frame} {k : n}
    (hz : state.wf (.«%;%» s f0)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : frame.wf c)
    (hk : WPK R Φ (.«%;%» s f0) (V ++ [.TRAP] ++ rest)) {body : List instr} (ht : Trapped body) (hb : WfL body) :
    WPK R Φ (.«%;%» s f0) (V ++ [.«FRAME_%{%}%» k c body] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨ws, r, hws, rfl⟩ := ht
  have hr : WfL r := fun v hv => hb v (by simp [hv])
  have hw := instr.wf.«FRAME_%{%}%» (n' := k) hc hb
  have hw1 : WfL [.«FRAME_%{%}%» k c (ws.map val.to_instr ++ .TRAP :: r)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hT1 : WfL [instr.TRAP] := by simp [WfL]; exact instr.wf.TRAP
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · by_cases h0 : ws = [] ∧ r = []
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨.«%;%» s f0, vals.map val.to_instr ++ [.TRAP], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, hT1⟩⟩
      have h1 := Step.pure hz hw1 hT1 (Step_pure.«trap-frame» (n' := k) hc)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hT1 (by simpa using h1)
      simpa using this
    · have hl : WfL [.«FRAME_%{%}%» k c [.TRAP]] := by
        simp [WfL]; exact instr.wf.«FRAME_%{%}%» hc hT1
      refine ⟨.«%;%» s f0, vals.map val.to_instr ++ [.«FRAME_%{%}%» k c [.TRAP]], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hl⟩⟩
      obtain ⟨hs, hf0⟩ := (by cases hz; constructor <;> assumption : store.wf s ∧ frame.wf f0)
      have h1 := Step.«ctxt-frame» (n' := k) hs hf0 hc hb hs hc hT1
        (trap_step_exists (state.wf.«%;%» hs hc) hws hr h0)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hl h1
      simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.FRAME_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» (.«%;%» s f0) (V2 ++ [instr.«FRAME_%{%}%» k c (ws.map val.to_instr ++ .TRAP :: r)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«s_ctxt-frame» s1 f1 k1 f2 b1 s2 f3 b2 h1 h2 h3 h4 h5 h6 h7 h8 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_eq e4
      injection e3 with e3a e3b; subst e3a; subst e3b
      subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨e8, ht', hlt, hsd⟩ := step_trap h8 ⟨ws, r, hws, rfl⟩
      injection e8 with e9 e10; subst e9; subst e10
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append] at hsd ⊢; omega), wp_trap_frame (V := vals.map val.to_instr) hz (allVal_map _) (wfL_vals hvals) hrest hc hk ht' h7⟩
    | «p_trap-frame» =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := frame_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | @«r_return_call_ref-frame-null» z0 k1 f1 ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      have e8 : ws.map val.to_instr ++ .TRAP :: r =
          (ws'.map val.to_instr ++ [.«REF.NULL_ADDR»]) ++ .RETURN_CALL_REF yy :: ins' := by simpa using e7
      exact (trap_body_nv (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl (by simp) e8).elim
    | @«r_return_call_ref-frame-addr» z0 k1 f1 ws' n0 vs' a yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      have e8 : ws.map val.to_instr ++ .TRAP :: r =
          ((ws' ++ vs').map val.to_instr ++ [.«REF.FUNC_ADDR» a]) ++ .RETURN_CALL_REF yy :: ins' := by
        simpa using e7
      exact (trap_body_nv (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl (by simp) e8).elim
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso
      first
        | (have hm := congrArg (instr.TRAP ∈ ·) e7; simp at hm; done)
        | exact trap_body (j := .BR _) rfl (by simp) (by simpa using e7)
        | exact trap_body (vs := _ ++ _) (j := .BR _) rfl (by simp) (by simpa using e7)
        | exact trap_body (j := .RETURN) rfl (by simp) (by simpa using e7)
        | exact trap_body (vs := _ ++ _) (j := .RETURN) rfl (by simp) (by simpa using e7)
        | exact trap_body (j := .RETURN_CALL_REF _) rfl (by simp) (by simpa using e7)
termination_by body.length

@[simp] theorem val_ne_throw (v : val) : v.to_instr ≠ .THROW_REF := by cases v <;> simp [val.to_instr]
@[simp] theorem throw_ne_val (v : val) : instr.THROW_REF ≠ v.to_instr := fun h => val_ne_throw v h.symm
@[simp] theorem ref_ne_throw (v : ref) : v.to_instr ≠ .THROW_REF := by cases v <;> simp [ref.to_instr]
@[simp] theorem throw_ne_ref (v : ref) : instr.THROW_REF ≠ v.to_instr := fun h => ref_ne_throw v h.symm

def Thrown (a : addr) (l : List instr) : Prop :=
  ∃ (ws : List val) (r : List instr), (∀ v ∈ ws, val.wf v) ∧
    l = ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r

theorem throw_body_nv {ws : List val} {a : addr} {vs r r' : List instr} {j : instr} (hv : AllVal vs)
    (hj : isValI j = false) (hT : j ≠ .THROW_REF)
    (h : ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r = vs ++ j :: r') : False := by
  have e : (ws.map val.to_instr ++ [.«REF.EXN_ADDR» a]) ++ .THROW_REF :: r = vs ++ j :: r' := by simpa using h
  exact hT (first_nv (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) hv rfl hj e).2.1.symm

set_option maxHeartbeats 8000000 in
theorem pure_throw {l l' : List instr} {ws : List val} {r : List instr}
    (h : Step_pure l l') (hl : ws.map val.to_instr ++ .THROW_REF :: r = l) : False := by
  cases h
  case «trap-instrs» =>
    exact (by simp : instr.TRAP ≠ .THROW_REF)
      (first_nv (allVal_map _) (allVal_map _) rfl rfl (by simpa using hl.symm)).2.1
  all_goals (have hm := congrArg (instr.THROW_REF ∈ ·) hl; simp at hm)

set_option maxHeartbeats 8000000 in
theorem read_throw0 {z : state} {l l' : List instr} {r : List instr}
    (h : Step_read (.«%;%» z l) l') (hl : .THROW_REF :: r = l) : False := by
  generalize hc : config.«%;%» z l = c at h
  cases h
  case «throw_ref-instrs» z0 vals a' ins h1 h2 h3 h4 =>
    injection hc with e1 e2; subst e2
    rcases vals with _ | ⟨v, vals⟩ <;> simp at hl
  all_goals (injection hc with e1 e2; subst e2; first
    | (have hm := congrArg (instr.THROW_REF ∈ ·) hl; simp at hm; done)
    | simp at hl)

set_option maxHeartbeats 8000000 in
theorem step_throw0 {z z' : state} {l l' : List instr} {r : List instr}
    (h : Step (.«%;%» z l) (.«%;%» z' l')) (hl : .THROW_REF :: r = l) : False := by
  generalize hc : config.«%;%» z l = c at h
  generalize hc' : config.«%;%» z' l' = c' at h
  cases h
  case pure w1 w2 w3 hp =>
    injection hc with e1 e2; subst e2
    exact pure_throw (ws := []) hp (by simpa using hl)
  case read w1 w2 w3 hp =>
    injection hc with e1 e2; subst e1 e2
    exact read_throw0 hp hl
  case «ctxt-instrs» z0 vals is is1 z0' is' g1 g2 g3 g4 g5 g6 hs hne =>
    injection hc with e1 e2; subst e1 e2
    have ne : vals ≠ [] ∨ is1 ≠ [] := by simpa using hne
    rcases vals with _ | ⟨v, vals⟩
    · obtain ⟨P, j, R, rfl, hP, hj⟩ := hasNV_of_step hs
      have hlt := ctxt_len (vals := []) (is := P ++ j :: R) (l := .THROW_REF :: r) (by simpa using hl) ne
      rcases P with _ | ⟨p, P⟩
      · simp at hl; obtain ⟨rfl, rfl⟩ := hl
        exact step_throw0 hs rfl
      · simp at hl; obtain ⟨rfl, -⟩ := hl; simp [AllVal, isValI] at hP
    · simp at hl
  all_goals (injection hc with e1 e2; subst e2; first
    | (have hm := congrArg (instr.THROW_REF ∈ ·) hl; simp at hm; done)
    | simp at hl)
termination_by l.length
decreasing_by
  all_goals (simp_wf; subst_vars; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at *; omega)

set_option maxHeartbeats 8000000 in
theorem read_throw {z : state} {l l' : List instr} {ws : List val} {a : addr} {r : List instr}
    (h : Step_read (.«%;%» z l) l') (hl : ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r = l) :
    l' = [.«REF.EXN_ADDR» a, .THROW_REF] ∧ 3 ≤ l.length := by
  generalize hc : config.«%;%» z l = c at h
  cases h
  case «throw_ref-null» =>
    injection hc with e1 e2; subst e2; exfalso
    rcases ws with _ | ⟨w, _ | ⟨w2, ws⟩⟩ <;> simp at hl
  case «throw_ref-instrs» z0 vals a' ins h1 h2 h3 h4 =>
    injection hc with e1 e2; subst e2
    have e : (ws.map val.to_instr ++ [.«REF.EXN_ADDR» a]) ++ .THROW_REF :: r =
        (vals.map val.to_instr ++ [.«REF.EXN_ADDR» a']) ++ .THROW_REF :: ins := by simpa using hl
    have hv : ∀ (x : List val) b, AllVal (x.map val.to_instr ++ [.«REF.EXN_ADDR» b]) := fun x b =>
      allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩
    obtain ⟨e3, -, -⟩ := first_nv (hv _ _) (hv _ _) rfl rfl e
    obtain ⟨-, e4⟩ := snoc_inv e3
    simp at e4; subst e4
    refine ⟨rfl, ?_⟩
    simp at h4 ⊢
    rcases h4 with h | h
    · have : 0 < vals.length := by cases vals <;> simp_all
      omega
    · have : 0 < ins.length := by cases ins <;> simp_all
      omega
  all_goals (injection hc with e1 e2; subst e2; have hm := congrArg (instr.THROW_REF ∈ ·) hl; simp at hm)


set_option maxHeartbeats 8000000 in
theorem step_throw {z z' : state} {l l' : List instr} {a : addr} (h : Step (.«%;%» z l) (.«%;%» z' l'))
    (ht : Thrown a l) : z' = z ∧ Thrown a l' ∧ l'.length < l.length ∧ sdepth l' ≤ sdepth l := by
  obtain ⟨ws, r, hws, hl⟩ := ht
  generalize hc : config.«%;%» z l = c at h
  generalize hc' : config.«%;%» z' l' = c' at h
  cases h
  case pure w1 w2 w3 hp =>
    injection hc with e1 e2; subst e1 e2
    exact (pure_throw (ws := ws ++ [.«REF.EXN_ADDR» a]) hp (by simpa [val.to_instr] using hl.symm)).elim
  case read w1 w2 w3 hp =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1 e2 e3 e4
    obtain ⟨rfl, hlen⟩ := read_throw hp hl.symm
    exact ⟨rfl, ⟨[], [], by simp, rfl⟩, by simp; omega, by simp [sdepth]⟩
  case «ctxt-instrs» z0 vals is is1 z0' is' g1 g2 g3 g4 g5 g6 hs hne =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1 e2 e3 e4
    have ne : vals ≠ [] ∨ is1 ≠ [] := by simpa using hne
    have hlt := ctxt_len (l := ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)
      (by simpa using hl.symm) ne
    obtain ⟨P, j, R, rfl, hP, hj⟩ := hasNV_of_step hs
    have e : (ws.map val.to_instr ++ [.«REF.EXN_ADDR» a]) ++ .THROW_REF :: r =
        (vals.map val.to_instr ++ P) ++ j :: (R ++ is1) := by
      simpa using hl.symm
    obtain ⟨e5, rfl, -⟩ := first_nv (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (allVal_append.mpr ⟨allVal_map _, hP⟩) rfl hj e
    -- P는 값들이고 마지막이 REF.EXN_ADDR a
    obtain ⟨ps, rfl, hps⟩ := vals_of_allVal hP (fun v hv => g3 v (by simp [hv]))
    have hpne : ps ≠ [] := by
      rintro rfl
      exact step_throw0 (r := R) hs (by simp)
    obtain ⟨ps0, p1, rfl⟩ := (List.eq_nil_or_concat ps).resolve_left hpne
    have e6 : ws.map val.to_instr ++ [.«REF.EXN_ADDR» a] =
        (vals ++ ps0).map val.to_instr ++ [p1.to_instr] := by simpa using e5
    obtain ⟨-, e7⟩ := snoc_inv e6
    have hs' : Step (.«%;%» z (ps0.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: R))
        (.«%;%» z' is') := by simpa [e7] using hs
    obtain ⟨rfl, ⟨ws', r', hws', rfl⟩, hlt', hsd⟩ :=
      step_throw hs' ⟨ps0, R, fun v hv => hps v (by simp [hv]), rfl⟩
    refine ⟨rfl, ⟨vals ++ ws', r' ++ is1, ?_, by simp⟩, ?_, ?_⟩
    · intro v hv; simp at hv; rcases hv with hv | hv; exact g2 v hv; exact hws' v hv
    · have hL := congrArg List.length hl; simp at hL hlt' ⊢; omega
    · have hs0 := congrArg sdepth hl; simp [sdepth_append, sdepth] at hsd hs0 ⊢; omega
  all_goals (injection hc with e1 e2; subst e2; have hm := congrArg (instr.THROW_REF ∈ ·) hl; simp at hm)
termination_by l.length
decreasing_by
  all_goals (simp_wf; subst_vars; simp at *; omega)


theorem throw_step_exists {z : state} {ws : List val} {a : addr} {r : List instr} (hz : state.wf z)
    (hws : ∀ v ∈ ws, val.wf v) (hr : WfL r) (hw : instr.wf (.«REF.EXN_ADDR» a)) (hne : ¬ (ws = [] ∧ r = [])) :
    Step (.«%;%» z (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r))
      (.«%;%» z [.«REF.EXN_ADDR» a, .THROW_REF]) := by
  have hp := Step_read.«throw_ref-instrs» («val*» := ws) (a := a) («instr*» := r) hz hws hr (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : ws = [] <;> simp_all)
  have hwl : WfL (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r) := by
    have := wfL_append.mpr ⟨wfL_vals hws, wfL_append.mpr
      ⟨(by simp [WfL]; exact ⟨hw, instr.wf.THROW_REF⟩ : WfL [.«REF.EXN_ADDR» a, instr.THROW_REF]), hr⟩⟩
    simpa using this
  have h := Step.read (z := z) hz (fun v hv => hwl v (by simpa using hv))
    (by simp; exact ⟨hw, instr.wf.THROW_REF⟩) hp
  simpa using h

theorem thrown_min {ws : List val} {a a' : addr} {r : List instr}
    (h : ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r = [.«REF.EXN_ADDR» a', .THROW_REF]) :
    ws = [] ∧ r = [] ∧ a = a' := by
  rcases ws with _ | ⟨w, ws⟩
  · simp at h; exact ⟨rfl, h.2, h.1⟩
  · rcases ws with _ | ⟨w2, ws⟩ <;> simp at h

/-- 레이블 안의 예외는 레이블을 벗기고 올라간다. -/
theorem wp_throw_label {Φ : state → List instr → Prop} {z : state} {V rest c : List instr} {k : n} {a : addr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (hk : WPK R Φ z (V ++ [.«REF.EXN_ADDR» a, .THROW_REF] ++ rest)) {body : List instr} (ht : Thrown a body)
    (hb : WfL body) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c body] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨ws, r, hws, rfl⟩ := ht
  have hr : WfL r := fun v hv => hb v (by simp [hv])
  have hwa : instr.wf (.«REF.EXN_ADDR» a) := hb _ (by simp)
  have hw := instr.wf.«LABEL_%{%}%» (n' := k) hc hb
  have hw1 : WfL [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hT1 : WfL [.«REF.EXN_ADDR» a, instr.THROW_REF] := by simp [WfL]; exact ⟨hwa, instr.wf.THROW_REF⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · by_cases h0 : ws = [] ∧ r = []
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨z, vals.map val.to_instr ++ [.«REF.EXN_ADDR» a, .THROW_REF], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hT1⟩⟩
      have h1 := Step.read hz hw1 hT1 (Step_read.«throw_ref-label» (n' := k) (a := a) hz hc)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hT1 (by simpa using h1)
      simpa using this
    · have hl : WfL [.«LABEL_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] := by
        simp only [WfL, List.mem_singleton, forall_eq]; exact instr.wf.«LABEL_%{%}%» hc hT1
      refine ⟨z, vals.map val.to_instr ++ [.«LABEL_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hl⟩⟩
      have h1 := Step.«ctxt-label» (n' := k) («instr_0*» := c) hz hc hb hz hT1
        (throw_step_exists hz hws hr hwa h0)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hl h1
      simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c
      (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | «s_ctxt-label» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨rfl, ht', hlt, hsd⟩ := step_throw h6 ⟨ws, r, hws, rfl⟩
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append] at hsd ⊢; omega), wp_throw_label (V := vals.map val.to_instr) hz (allVal_map _) (wfL_vals hvals) hrest hc hk ht' h5⟩
    | «r_throw_ref-label» =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := label_eq e4
      obtain ⟨rfl, rfl, rfl⟩ := thrown_min e7
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa [cfgS] using hk⟩
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso
      first
        | (have hm := congrArg (instr.THROW_REF ∈ ·) e7; simp at hm; done)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .BR _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr (_ ++ _)) (j := .BR _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .RETURN) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr (_ ++ _)) (j := .RETURN) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .TRAP) (allVal_map _) rfl (by simp) (by simpa using e7)
termination_by body.length

/-- 프레임 안의 예외는 프레임을 벗기고 올라간다. -/
theorem wp_throw_frame {Φ : state → List instr → Prop} {s : store} {f0 : frame} {V rest : List instr} {c : frame} {k : n} {a : addr}
    (hz : state.wf (.«%;%» s f0)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : frame.wf c)
    (hk : WPK R Φ (.«%;%» s f0) (V ++ [.«REF.EXN_ADDR» a, .THROW_REF] ++ rest)) {body : List instr} (ht : Thrown a body)
    (hb : WfL body) :
    WPK R Φ (.«%;%» s f0) (V ++ [.«FRAME_%{%}%» k c body] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨ws, r, hws, rfl⟩ := ht
  have hr : WfL r := fun v hv => hb v (by simp [hv])
  have hwa : instr.wf (.«REF.EXN_ADDR» a) := hb _ (by simp)
  have hw := instr.wf.«FRAME_%{%}%» (n' := k) hc hb
  have hw1 : WfL [.«FRAME_%{%}%» k c (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hT1 : WfL [.«REF.EXN_ADDR» a, instr.THROW_REF] := by simp [WfL]; exact ⟨hwa, instr.wf.THROW_REF⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · by_cases h0 : ws = [] ∧ r = []
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨.«%;%» s f0, vals.map val.to_instr ++ [.«REF.EXN_ADDR» a, .THROW_REF], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hT1⟩⟩
      have h1 := Step.read hz hw1 hT1 (Step_read.«throw_ref-frame» (n' := k) (a := a) hz hc)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hT1 (by simpa using h1)
      simpa using this
    · have hl : WfL [.«FRAME_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] := by
        simp only [WfL, List.mem_singleton, forall_eq]; exact instr.wf.«FRAME_%{%}%» hc hT1
      refine ⟨.«%;%» s f0, vals.map val.to_instr ++ [.«FRAME_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]], ?_, hz,
        wfL_append.mpr ⟨wfL_vals hvals, hl⟩⟩
      obtain ⟨hs, hf0⟩ := (by cases hz; constructor <;> assumption : store.wf s ∧ frame.wf f0)
      have h1 := Step.«ctxt-frame» (n' := k) hs hf0 hc hb hs hc hT1
        (throw_step_exists (state.wf.«%;%» hs hc) hws hr hwa h0)
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hl h1
      simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.FRAME_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» (.«%;%» s f0) (V2 ++ [instr.«FRAME_%{%}%» k c
      (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«s_ctxt-frame» s1 f1 k1 f2 b1 s2 f3 b2 h1 h2 h3 h4 h5 h6 h7 h8 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_eq e4
      injection e3 with e3a e3b; subst e3a; subst e3b
      subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨e8, ht', hlt, hsd⟩ := step_throw h8 ⟨ws, r, hws, rfl⟩
      injection e8 with e9 e10; subst e9; subst e10
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append] at hsd ⊢; omega), wp_throw_frame (V := vals.map val.to_instr) hz (allVal_map _) (wfL_vals hvals) hrest hc hk ht' h7⟩
    | «r_throw_ref-frame» =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := frame_eq e4
      obtain ⟨rfl, rfl, rfl⟩ := thrown_min e7
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa [cfgS] using hk⟩
    | @«r_return_call_ref-frame-null» z0 k1 f1 ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      have e8 : ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r =
          (ws'.map val.to_instr ++ [.«REF.NULL_ADDR»]) ++ .RETURN_CALL_REF yy :: ins' := by simpa using e7
      exact (throw_body_nv (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl (by simp) e8).elim
    | @«r_return_call_ref-frame-addr» z0 k1 f1 ws' n0 vs' a' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      have e8 : ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r =
          ((ws' ++ vs').map val.to_instr ++ [.«REF.FUNC_ADDR» a']) ++ .RETURN_CALL_REF yy :: ins' := by
        simpa using e7
      exact (throw_body_nv (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl (by simp) e8).elim
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso
      first
        | (have hm := congrArg (instr.THROW_REF ∈ ·) e7; simp at hm; done)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .BR _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr (_ ++ _)) (j := .BR _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .RETURN) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr (_ ++ _)) (j := .RETURN) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .TRAP) (allVal_map _) rfl (by simp) (by simpa using e7)
termination_by body.length

/-- 핸들러 안의 예외: 몸체가 `REF.EXN_ADDR a; THROW_REF`로 줄어든 뒤 핸들러 규칙(잡기·넘기기)이 처리한다. -/
theorem wp_throw_handler {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {c : List «catch»}
    {k : n} {a : addr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ c, «catch».wf x)
    (hk : WPK R Φ z (V ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest)) {body : List instr}
    (ht : Thrown a body) (hb : WfL body) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k c body] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  obtain ⟨ws, r, hws, rfl⟩ := ht
  by_cases h0 : ws = [] ∧ r = []
  · obtain ⟨rfl, rfl⟩ := h0; simpa using hk
  have hr : WfL r := fun v hv => hb v (by simp [hv])
  have hwa : instr.wf (.«REF.EXN_ADDR» a) := hb _ (by simp)
  have hw := instr.wf.«HANDLER_%{%}%» (n' := k) hc hb
  have hw1 : WfL [.«HANDLER_%{%}%» k c (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hT1 : WfL [.«REF.EXN_ADDR» a, instr.THROW_REF] := by simp [WfL]; exact ⟨hwa, instr.wf.THROW_REF⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · have hl : WfL [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] := by
      simp only [WfL, List.mem_singleton, forall_eq]; exact instr.wf.«HANDLER_%{%}%» hc hT1
    refine ⟨z, vals.map val.to_instr ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hl⟩⟩
    have h1 := Step.«ctxt-handler» (n' := k) («catch*» := c) hz hc hb hz hT1
      (throw_step_exists hz hws hr hwa h0)
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hl h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.HANDLER_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«HANDLER_%{%}%» k c
      (ws.map val.to_instr ++ .«REF.EXN_ADDR» a :: .THROW_REF :: r)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | «s_ctxt-handler» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, rfl⟩ := handler_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      obtain ⟨rfl, ht', hlt, hsd⟩ := step_throw h6 ⟨ws, r, hws, rfl⟩
      exact ⟨keep_refl _, deep_of_le (by simp [sdepth, sdepth_append] at hsd ⊢; omega), wp_throw_handler (V := vals.map val.to_instr) hz (allVal_map _) (wfL_vals hvals) hrest hc hk ht' h5⟩
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
      exfalso
      first
        | (obtain ⟨rfl, rfl, -⟩ := thrown_min (by simpa using e7); exact h0 ⟨rfl, rfl⟩)
        | (have hm := congrArg (instr.THROW_REF ∈ ·) e7; simp at hm; done)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .BR _) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .RETURN) (allVal_map _) rfl (by simp) (by simpa using e7)
        | exact throw_body_nv (vs := List.map val.to_instr _) (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simpa using e7)
termination_by body.length

/-! ## 몸체 실행 규칙 -/

theorem Deep.label {k : n} {c b b' : List instr} (h : Deep R b b') :
    Deep R [.«LABEL_%{%}%» k c b] [.«LABEL_%{%}%» k c b'] := by
  rcases h with h | h
  · exact .inl h
  · right; simp [sdepth] at h ⊢; omega

theorem Deep.handler {k : n} {c : List «catch»} {b b' : List instr} (h : Deep R b b') :
    Deep R [.«HANDLER_%{%}%» k c b] [.«HANDLER_%{%}%» k c b'] := by
  rcases h with h | h
  · exact .inl h
  · right; simp [sdepth] at h ⊢; omega

theorem Deep.frame {k : n} {f f' : frame} {b b' : List instr} (hd : 1 ≤ R.dep ∨ R.trap) (h : Deep R.down b b') :
    Deep R [.«FRAME_%{%}%» k f b] [.«FRAME_%{%}%» k f' b'] := by
  rcases h with h | h
  · exact .inl h
  · rcases hd with hd | hd
    · right; simp [sdepth] at h ⊢; omega
    · exact .inl hd

theorem trapL_wf : WfL [instr.TRAP] := by simp [WfL]; exact instr.wf.TRAP

theorem trapped_mid {V : List instr} (hVa : AllVal V) (hV : WfL V) (rest : List instr) :
    Trapped (V ++ [.TRAP] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  exact ⟨vals, rest, hvals, by simp⟩

/-- trap이 허락된 자리: 값들 뒤의 trap에서 끝난다 -/
theorem wp_trapped {Φ : state → List instr → Prop} {z : state} {V rest : List instr} (hz : state.wf z)
    (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (ht : R.trap) : WPK R Φ z (V ++ [.TRAP] ++ rest) :=
  .trap ht hz (wfL_append.mpr ⟨wfL_append.mpr ⟨hV, trapL_wf⟩, hrest⟩) (trapped_mid hVa hV rest)

/-- 레이블 규칙: 몸체를 `Ψ`까지 실행하고, 거기서 레이블째로 이어 간다. -/
theorem wp_label {Φ Ψ : state → List instr → Prop} {V rest : List instr} {k : n} {c : List instr}
    (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (hk : ∀ z' b', Ψ z' b' → WPK R Φ z' (V ++ [.«LABEL_%{%}%» k c b'] ++ rest))
    {z : state} {body : List instr} (h : WPK R Ψ z body) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c body] ++ rest) := by
  induction h with
  | done h => exact hk _ _ h
  | trap ht hz hb h =>
    exact wp_trap_label hz hVa hV hrest hc (.trap ht hz (wfL_append.mpr ⟨wfL_append.mpr ⟨hV, trapL_wf⟩, hrest⟩)
      (trapped_mid hVa hV rest)) h hb
  | @step z body ha hz hb hfp hp hkp _ ih =>
    obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
    refine wp_base' hz hVa hV rfl (by simp) (by simp) (instr.wf.«LABEL_%{%}%» hc hb) hrest ?_ ?_ hfp
    · obtain ⟨z', b', hs, hz', hb'⟩ := hp
      refine ⟨z', vals.map val.to_instr ++ [.«LABEL_%{%}%» k c b'], ?_, hz', ?_⟩
      · have h1 := Step.«ctxt-label» (n' := k) («instr_0*» := c) hz hc hb hz' hb' hs
        have := step_ctxt (is1 := []) hz hvals (by simp; exact instr.wf.«LABEL_%{%}%» hc hb) (by simp) hz'
          (by simp; exact instr.wf.«LABEL_%{%}%» hc hb') h1
        simpa using this
      · exact wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL]; exact instr.wf.«LABEL_%{%}%» hc hb'⟩
    · intro W V2 z' l'' hVe hbs
      change «Base.LABEL_%{%}%» _ _ at hbs
      generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c body]) = c1 at hbs
      generalize e2 : config.«%;%» z' l'' = c2 at hbs
      obtain ⟨zs, bs, hs0, -, -⟩ := hp
      cases hbs with
      | «s_ctxt-label» h1 h2 h3 h4 h5 h6 =>
        injection e1 with e3 e4; injection e2 with e5 e6
        obtain ⟨rfl, rfl, rfl, rfl⟩ := label_eq e4
        subst e3; subst e5; subst e6
        simp at hVe; subst hVe
        exact ⟨(hkp _ _ h6).1, (hkp _ _ h6).2.label, by simpa using ih _ _ h6⟩
      | «p_label-vals» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
        exact (not_active_vals _ ha).elim
      | «p_trap-label» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
        exact (not_active_esc (vs := []) (by simp [AllVal]) (.inl rfl) ha).elim
      | «r_throw_ref-label» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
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

/-- 프레임 규칙: 몸체를 안쪽 상태 `(s; fi)`에서 `Ψ`까지 실행하고, 거기서 프레임째로 이어 간다.
바깥 프레임 `fo`는 그대로다. -/
theorem wp_frame {Φ : state → List instr → Prop} {Ψ : state → List instr → Prop} {V rest : List instr}
    {k : n} {fo : frame} (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hfo : frame.wf fo)
    (hd : 1 ≤ R.dep ∨ R.trap)
    (hk : ∀ s' fi' b', Ψ (.«%;%» s' fi') b' → WPK R Φ (.«%;%» s' fo) (V ++ [.«FRAME_%{%}%» k fi' b'] ++ rest))
    {zi : state} {body : List instr} (h : WPK R.down Ψ zi body) :
    ∀ s fi, zi = .«%;%» s fi → frame.wf fi → WPK R Φ (.«%;%» s fo) (V ++ [.«FRAME_%{%}%» k fi body] ++ rest) := by
  induction h with
  | done h => intro s fi e _; subst e; exact hk _ _ _ h
  | trap ht hz hb h =>
    intro s fi e hfi; subst e
    have hs : store.wf s := by cases hz; assumption
    exact wp_trap_frame (R := R) (.«%;%» hs hfo) hVa hV hrest hfi
      (.trap ht (.«%;%» hs hfo) (wfL_append.mpr ⟨wfL_append.mpr ⟨hV, trapL_wf⟩, hrest⟩) (trapped_mid hVa hV rest)) h hb
  | @step z body ha hz hb hfp hp hkp _ ih =>
    intro s fi e hfi; subst e
    obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
    have hs : store.wf s := by cases hz; assumption
    have hzo : state.wf (.«%;%» s fo) := .«%;%» hs hfo
    refine wp_base' hzo hVa hV rfl (by simp) (by simp) (instr.wf.«FRAME_%{%}%» hfi hb) hrest ?_ ?_ hfp
    · obtain ⟨z', b', hst, hz', hb'⟩ := hp
      obtain ⟨s', fi'⟩ := z'
      have hs' : store.wf s' := by cases hz'; assumption
      have hfi' : frame.wf fi' := by cases hz'; assumption
      refine ⟨.«%;%» s' fo, vals.map val.to_instr ++ [.«FRAME_%{%}%» k fi' b'], ?_, .«%;%» hs' hfo, ?_⟩
      · have h1 := Step.«ctxt-frame» (n' := k) (f' := fo) hs hfo hfi hb hs' hfi' hb' hst
        have hw1 : WfL [instr.«FRAME_%{%}%» k fi body] := by
          intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact instr.wf.«FRAME_%{%}%» hfi hb
        have hw2 : WfL [instr.«FRAME_%{%}%» k fi' b'] := by
          intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact instr.wf.«FRAME_%{%}%» hfi' hb'
        have := step_ctxt (is1 := []) hzo hvals hw1 (by simp) (.«%;%» hs' hfo) hw2 h1
        simpa using this
      · exact wfL_append.mpr ⟨wfL_vals hvals, by
          intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact instr.wf.«FRAME_%{%}%» hfi' hb'⟩
    · intro W V2 z' l'' hVe hbs
      change «Base.FRAME_%{%}%» _ _ at hbs
      generalize e1 : config.«%;%» (.«%;%» s fo) (V2 ++ [instr.«FRAME_%{%}%» k fi body]) = c1 at hbs
      generalize e2 : config.«%;%» z' l'' = c2 at hbs
      obtain ⟨zs, bs, hs0, -, -⟩ := hp
      cases hbs with
      | @«s_ctxt-frame» s1 f1 k1 f2 b1 s2 f3 b2 h1 h2 h3 h4 h5 h6 h7 h8 =>
        injection e1 with e3 e4; injection e2 with e5 e6
        obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_eq e4
        injection e3 with e7 e8; subst e7; subst e8; subst e5; subst e6
        simp at hVe; subst hVe
        exact ⟨by simpa [Keep, «$sof», «$store»] using (hkp _ _ h8).1, (hkp _ _ h8).2.frame hd,
          by simpa using ih _ _ h8 _ _ rfl h6⟩
      | «p_frame-vals» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
        exact (not_active_vals _ ha).elim
      | «p_trap-frame» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
        exact (not_active_esc (vs := []) (by simp [AllVal]) (.inl rfl) ha).elim
      | «r_throw_ref-frame» =>
        injection e1 with e3 e4; obtain ⟨-, -, -, -, rfl⟩ := frame_eq e4
        exact (not_active_esc (vs := [_]) (by simp [AllVal, isValI]) (.inr rfl) ha).elim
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

end
end Jeongbon.Logic
