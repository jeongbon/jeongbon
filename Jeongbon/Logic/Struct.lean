import Jeongbon.Logic.Rule

/-!
# 구조 규칙 (무신뢰, design.md 8.8)

레이블·프레임처럼 몸체를 품는 명령의 규칙. 몸체가 한 스텝 가면 문맥 규칙으로 바깥도 가고,
몸체가 활성인 동안 다른 기본 스텝(레이블 빠져나가기, br, return)은 일어날 수 없다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 기본 스텝이 없는 명령(br, return 등)이 첫 값 아닌 명령이면 스텝이 없다. -/
theorem no_step_stuck {z z' : state} {vals r l' : List instr} {j : instr} (hv : AllVal vals)
    (hj : isValI j = false) (hT : j ≠ .TRAP) (hR : j ≠ .THROW_REF)
    (hb : ∀ c c', ¬ BaseOf j c c')
    (h : Step (.«%;%» z (vals ++ [j] ++ r)) (.«%;%» z' l')) : False := by
  obtain ⟨A', hs, -⟩ := step_app h ⟨vals, j, [], rfl, hv, hj, hT, hR⟩
  obtain ⟨W, V2, l'', -, -, hb'⟩ := step_inv hv hj hT hR hs
  exact hb _ _ hb'

theorem not_active_vals (vals : List val) : ¬ Active (vals.map val.to_instr) := by
  rintro ⟨ws, j, r, h, -, hj, -⟩
  have : j ∈ vals.map val.to_instr := by rw [h]; simp
  simp at this; obtain ⟨v, -, rfl⟩ := this; simp at hj

theorem not_active_esc {vs r : List instr} {j : instr} (hv : AllVal vs) (hj : j = .TRAP ∨ j = .THROW_REF)
    (h : Active (vs ++ j :: r)) : False := by
  obtain ⟨ws, k, t, e, hw, hk, hT, hR⟩ := h
  have hj' : isValI j = false := by rcases hj with rfl | rfl <;> rfl
  obtain ⟨-, rfl, -⟩ := first_nv hv hw hj' hk e
  rcases hj with rfl | rfl <;> simp_all

theorem label_eq {V2 : List instr} {k k' : n} {c c' b b' : List instr}
    (h : V2 ++ [.«LABEL_%{%}%» k c b] = [.«LABEL_%{%}%» k' c' b']) :
    V2 = [] ∧ k = k' ∧ c = c' ∧ b = b' := by
  obtain ⟨rfl, h2⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from h)
  simp at h2; exact ⟨rfl, h2⟩

theorem to_instr_inj {a b : val} (h : a.to_instr = b.to_instr) : a = b := by
  cases a <;> cases b <;> simp_all [val.to_instr]

theorem map_to_instr_inj {a b : List val} (h : a.map val.to_instr = b.map val.to_instr) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp at h; rw [to_instr_inj h.1, ih h.2]

/-- 값만 남은 레이블은 값들로 바뀐다. -/
theorem wp_label_vals {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {k : n}
    {c : List instr} {vs : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : WfL c) (hvs : ∀ v ∈ vs, val.wf v)
    (hk : WPK R Φ z (V ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c (vs.map val.to_instr)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hw : instr.wf (.«LABEL_%{%}%» k c (vs.map val.to_instr)) :=
    instr.wf.«LABEL_%{%}%» hc (wfL_vals hvs)
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ vs.map val.to_instr, ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hvs⟩⟩
    have h1 := Step.pure (z := z) hz (by simp; exact hw) (wfL_vals hvs) (Step_pure.«label-vals» (n' := k) hc hvs)
    have := step_ctxt (is1 := []) hz hvals (by simp; exact hw) (by simp) hz (wfL_vals hvs) h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c (vs.map val.to_instr)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    have nv : ∀ (L : List instr), vs.map val.to_instr = L → L.all isValI = true := by
      rintro L rfl; simp
    cases hbs with
    | «s_ctxt-label» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      obtain ⟨P, j, R, e, hP, hj⟩ := hasNV_of_step h6
      have := nv _ e; simp [hj] at this
    | @«p_label-vals» k' c' ws zB h1 h2 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, -, -, e7⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      have : ws = vs := map_to_instr_inj e7.symm
      subst this
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | _ =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      have := nv _ e7; simp [isValI] at this

theorem append_map_inj {V W : List instr} {a b : List val} (h : V ++ a.map val.to_instr = W ++ b.map val.to_instr)
    (hl : a.length = b.length) : V = W ∧ a = b := by
  have := List.append_inj h (by simpa [hl] using congrArg List.length h)
  exact ⟨this.1, map_to_instr_inj this.2⟩

/-- 블록 규칙: 블록 타입 `t1 → t2`, 매개변수 값 `vs`. -/
theorem wp_block {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr}
    {vs : List val} {bt : blocktype} {t1 t2 : List valtype}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hvs : ∀ v ∈ vs, val.wf v)
    (hbt : blocktype.wf bt) (hins : WfL instrs) (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t)
    (hty : «$blocktype_» z bt = some (instrtype.«%->_%%» (list.«%» t1) [] (list.«%» t2)))
    (hl1 : t1.length < 2^32) (hl2 : t2.length < 2^32) (hlen : vs.length = t1.length)
    (hk : WPK R Φ z (V ++ [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)] ++ rest)) :
    WPK R Φ z (V ++ vs.map val.to_instr ++ [.BLOCK bt instrs] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hwb : instr.wf (.BLOCK bt instrs) := instr.wf.BLOCK hbt hins
  have hwl : instr.wf (.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)) :=
    instr.wf.«LABEL_%{%}%» (by simp) (wfL_append.mpr ⟨wfL_vals hvs, hins⟩)
  have hVa' : AllVal (vals.map val.to_instr ++ vs.map val.to_instr) :=
    allVal_append.mpr ⟨allVal_map _, allVal_map _⟩
  have hV' : WfL (vals.map val.to_instr ++ vs.map val.to_instr) :=
    wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hvs⟩
  refine wp_base hz hVa' hV' rfl (by simp) (by simp) hwb hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)],
      ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL]; exact hwl⟩⟩
    have hr : Step_read (.«%;%» z (vs.map val.to_instr ++ [.BLOCK bt instrs]))
        [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)] := by
      refine Step_read.block (m' := t1.length) (by simp [hlen]) (by simp [hlen]) hz hvs hbt hins ht1 ht2 ?_
      simp [hty, bind, Option.bind, list.«%».ok?, hl1, hl2]
    have hwA : WfL (vs.map val.to_instr ++ [.BLOCK bt instrs]) :=
      wfL_append.mpr ⟨wfL_vals hvs, by simp [WfL]; exact hwb⟩
    have hwR : WfL [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)] := by
      simp [WfL]; exact hwl
    have h1 := Step.read hz hwA hwR hr
    have := step_ctxt (is1 := []) hz hvals hwA (by simp) hz hwR h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.BLOCK» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.BLOCK bt instrs]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @r_block z0 m0 ws bt0 ins0 n0 u1 u2 h1 h2 h3 h4 h5 h6 h7 h8 h9 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      subst e3
      obtain ⟨rfl, e7⟩ := snoc_inv e4
      simp at e7; obtain ⟨rfl, rfl⟩ := e7
      simp only [cfgS] at e5 e6; subst e5; subst e6
      simp [hty, bind, Option.bind] at h9
      have key : u1.length = m0 ∧ u2.length = n0 ∧ t1 = u1 ∧ t2 = u2 := by
        revert h9
        by_cases a1 : u1.length = m0
        · subst a1
          by_cases a2 : u2.length = n0
          · subst a2
            by_cases b1 : u1.length < 4294967296 <;> by_cases b2 : u2.length < 4294967296 <;>
              simp [b1, b2, list.«%».ok?, Option.bind]
          · simp [a2, Option.bind]; cases list.«%».ok? valtype u1 <;> simp
        · simp [a1, Option.bind]
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key
      have hw : ws.length = t1.length := by
        revert h1; by_cases a : ws.length = t1.length <;> simp [a]
      obtain ⟨rfl, rfl⟩ := append_map_inj hVe (by rw [hlen, hw])
      exact ⟨keep_refl _, by simpa using hk⟩

theorem wp_loop {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr}
    {vs : List val} {bt : blocktype} {t1 t2 : List valtype}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hvs : ∀ v ∈ vs, val.wf v)
    (hbt : blocktype.wf bt) (hins : WfL instrs) (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t)
    (hty : «$blocktype_» z bt = some (instrtype.«%->_%%» (list.«%» t1) [] (list.«%» t2)))
    (hl1 : t1.length < 2^32) (hl2 : t2.length < 2^32) (hlen : vs.length = t1.length)
    (hk : WPK R Φ z (V ++ [.«LABEL_%{%}%» t1.length [.LOOP bt instrs] (vs.map val.to_instr ++ instrs)] ++ rest)) :
    WPK R Φ z (V ++ vs.map val.to_instr ++ [.LOOP bt instrs] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hwb : instr.wf (.LOOP bt instrs) := instr.wf.LOOP hbt hins
  have hwl : instr.wf (.«LABEL_%{%}%» t1.length [.LOOP bt instrs] (vs.map val.to_instr ++ instrs)) :=
    instr.wf.«LABEL_%{%}%» (by simp [WfL]; exact hwb) (wfL_append.mpr ⟨wfL_vals hvs, hins⟩)
  have hVa' : AllVal (vals.map val.to_instr ++ vs.map val.to_instr) :=
    allVal_append.mpr ⟨allVal_map _, allVal_map _⟩
  have hV' : WfL (vals.map val.to_instr ++ vs.map val.to_instr) :=
    wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hvs⟩
  refine wp_base hz hVa' hV' rfl (by simp) (by simp) hwb hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«LABEL_%{%}%» t1.length [.LOOP bt instrs] (vs.map val.to_instr ++ instrs)],
      ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL]; exact hwl⟩⟩
    have hr : Step_read (.«%;%» z (vs.map val.to_instr ++ [.LOOP bt instrs]))
        [.«LABEL_%{%}%» t1.length [.LOOP bt instrs] (vs.map val.to_instr ++ instrs)] := by
      refine Step_read.loop (m' := t1.length) (n' := t2.length) (by simp [hlen]) (by simp [hlen]) hz hvs hbt hins ht1 ht2 ?_
      simp [hty, bind, Option.bind, list.«%».ok?, hl1, hl2]
    have hwA : WfL (vs.map val.to_instr ++ [.LOOP bt instrs]) :=
      wfL_append.mpr ⟨wfL_vals hvs, by simp [WfL]; exact hwb⟩
    have hwR : WfL [.«LABEL_%{%}%» t1.length [.LOOP bt instrs] (vs.map val.to_instr ++ instrs)] := by
      simp [WfL]; exact hwl
    have h1 := Step.read hz hwA hwR hr
    have := step_ctxt (is1 := []) hz hvals hwA (by simp) hz hwR h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LOOP» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.LOOP bt instrs]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @r_loop z0 m0 ws bt0 ins0 u1 n0 u2 h1 h2 h3 h4 h5 h6 h7 h8 h9 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      subst e3
      obtain ⟨rfl, e7⟩ := snoc_inv e4
      simp at e7; obtain ⟨rfl, rfl⟩ := e7
      simp only [cfgS] at e5 e6; subst e5; subst e6
      simp [hty, bind, Option.bind] at h9
      have key : u1.length = m0 ∧ u2.length = n0 ∧ t1 = u1 ∧ t2 = u2 := by
        revert h9
        by_cases a1 : u1.length = m0
        · subst a1
          by_cases a2 : u2.length = n0
          · subst a2
            by_cases b1 : u1.length < 4294967296 <;> by_cases b2 : u2.length < 4294967296 <;>
              simp [b1, b2, list.«%».ok?, Option.bind]
          · simp [a2, Option.bind]; cases list.«%».ok? valtype u1 <;> simp
        · simp [a1, Option.bind]
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key
      have hw : ws.length = t1.length := by
        revert h1; by_cases a : ws.length = t1.length <;> simp [a]
      obtain ⟨rfl, rfl⟩ := append_map_inj hVe (by rw [hlen, hw])
      exact ⟨keep_refl _, by simpa using hk⟩

theorem nv_split {a b : List val} {j j' : instr} {r r' : List instr} (hj : isValI j = false)
    (hj' : isValI j' = false) (h : a.map val.to_instr ++ [j] ++ r = b.map val.to_instr ++ [j'] ++ r') :
    a = b ∧ j = j' ∧ r = r' := by
  have e : a.map val.to_instr ++ j :: r = b.map val.to_instr ++ j' :: r' := by simpa using h
  obtain ⟨h1, h2, h3⟩ := first_nv (allVal_map _) (allVal_map _) hj hj' e
  exact ⟨map_to_instr_inj h1, h2, h3⟩

theorem nv_ne {a b : List val} {j j' : instr} {r r' : List instr} (hj : isValI j = false)
    (hj' : isValI j' = false) (hne : j ≠ j') (h : a.map val.to_instr ++ j :: r = b.map val.to_instr ++ j' :: r') :
    False :=
  hne (first_nv (allVal_map _) (allVal_map _) hj hj' h).2.1

/-- `br 0`: 레이블의 결과 값 `vs`(개수 = 레이블 인자 수)만 남기고 이어 간다. -/
theorem wp_br_zero {Φ : state → List instr → Prop} {z : state} {V rest c instrs : List instr} {k : n}
    {ws vs : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (hws : ∀ v ∈ ws, val.wf v) (hvs : ∀ v ∈ vs, val.wf v) (hins : WfL instrs) (hlen : vs.length = k)
    (hk : WPK R Φ z (V ++ vs.map val.to_instr ++ c ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c ((ws ++ vs).map val.to_instr ++ .BR (uN.«%» 0) :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have h0 : labelidx.wf (uN.«%» 0) := uN.wf.«%» (by simp [intToNat, Option.bind])
  have hbody : WfL ((ws ++ vs).map val.to_instr ++ .BR (uN.«%» 0) :: instrs) := by
    have := wfL_append.mpr ⟨wfL_vals (vals := ws ++ vs) (fun v hv => by simp at hv; rcases hv with h | h; exact hws v h; exact hvs v h),
      wfL_append.mpr ⟨(by simp [WfL]; exact instr.wf.BR h0 : WfL [instr.BR (uN.«%» 0)]), hins⟩⟩
    simpa using this
  have hw := instr.wf.«LABEL_%{%}%» (n' := k) hc hbody
  have hw1 : WfL [.«LABEL_%{%}%» k c ((ws ++ vs).map val.to_instr ++ .BR (uN.«%» 0) :: instrs)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hres : WfL (vs.map val.to_instr ++ c) := wfL_append.mpr ⟨wfL_vals hvs, hc⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ (vs.map val.to_instr ++ c), ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hres⟩⟩
    have hp : Step_pure [.«LABEL_%{%}%» k c ((ws ++ vs).map val.to_instr ++ .BR (uN.«%» 0) :: instrs)]
        (vs.map val.to_instr ++ c) := by
      have := Step_pure.«br-label-zero» (n' := k) («instr'*» := c) («val'*» := ws) («val*» := vs)
        (l := uN.«%» 0) («instr*» := instrs) (by simp [hlen]) (by simp [hlen]) hc hws hvs h0 hins (by simp)
      simpa using this
    have h1 := Step.pure hz hw1 hres hp
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hres h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c ((ws ++ vs).map val.to_instr ++
      .BR (uN.«%» 0) :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«p_br-label-zero» k' c' ws' vs' l ins' zB h1 h2 h3 h4 h5 h6 h7 h8 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      have e8 : (ws ++ vs).map val.to_instr ++ .BR (uN.«%» 0) :: instrs =
          (ws' ++ vs').map val.to_instr ++ .BR l :: ins' := by simpa using e7
      obtain ⟨e9, -, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      have hl' : vs'.length = k := by revert h1; by_cases a : vs'.length = k <;> simp [a]
      obtain ⟨-, rfl⟩ := List.append_inj' (map_to_instr_inj e9) (by rw [hlen, hl'])
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | @«p_br-label-succ» k' c' ws' l ins' v hv zB h1 h2 h3 h4 h5 w1 w2 w3 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      have e8 : (ws ++ vs).map val.to_instr ++ .BR (uN.«%» 0) :: instrs =
          ws'.map val.to_instr ++ .BR l :: ins' := by simpa using e7
      obtain ⟨-, e9, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      simp at e9; subst e9; simp at h5
    | «s_ctxt-label» h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (no_step_stuck (vals := (ws ++ vs).map val.to_instr) (j := .BR (uN.«%» 0)) (r := instrs)
        (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using h6)).elim
    | @«p_label-vals» k' c' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      have : instr.BR (uN.«%» 0) ∈ ws'.map val.to_instr := by rw [← e7]; simp
      simp at this; obtain ⟨v, -, hv⟩ := this; cases v <;> simp [val.to_instr] at hv
    | «p_trap-label» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws ++ vs) (b := []) (j := .BR (uN.«%» 0)) (j' := .TRAP) (r := instrs) (r' := []) rfl rfl (by simp) (by simpa using e7)
    | @«r_throw_ref-label» z0 k' c' a =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws ++ vs) (b := [.«REF.EXN_ADDR» a]) (j := .BR (uN.«%» 0)) (j' := .THROW_REF) (r := instrs) (r' := []) rfl rfl (by simp)
        (by simpa [val.to_instr] using e7)
    | @«p_return-label» k' c' ws' ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws ++ vs) (b := ws') (j := .BR (uN.«%» 0)) (j' := .RETURN) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | @«r_return_call_ref-label» z0 k' c' ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws ++ vs) (b := ws') (j := .BR (uN.«%» 0)) (j' := .RETURN_CALL_REF yy) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)

theorem frame_eq {V2 : List instr} {k k' : n} {f f' : frame} {b b' : List instr}
    (h : V2 ++ [.«FRAME_%{%}%» k f b] = [.«FRAME_%{%}%» k' f' b']) :
    V2 = [] ∧ k = k' ∧ f = f' ∧ b = b' := by
  obtain ⟨rfl, h2⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from h)
  simp at h2; exact ⟨rfl, h2⟩

/-- `br (m+1)`: 레이블 하나를 벗기고 `br m`이 된다. -/
theorem wp_br_succ {Φ : state → List instr → Prop} {z : state} {V rest c instrs : List instr} {k : n}
    {ws : List val} {m : Nat} (hm : m + 1 < 2^32) (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : WfL c) (hws : ∀ v ∈ ws, val.wf v) (hins : WfL instrs)
    (hk : WPK R Φ z (V ++ ws.map val.to_instr ++ [.BR (uN.«%» m)] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .BR (uN.«%» (m + 1)) :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hm' : m ≤ 4294967295 := by omega
  have h1 : labelidx.wf (uN.«%» (m + 1)) := uN.wf.«%» (by simp [intToNat, Option.bind]; omega)
  have h0 : labelidx.wf (uN.«%» m) := uN.wf.«%» (by simp [intToNat, Option.bind]; omega)
  have hbody : WfL (ws.map val.to_instr ++ .BR (uN.«%» (m + 1)) :: instrs) := by
    have := wfL_append.mpr ⟨wfL_vals hws,
      wfL_append.mpr ⟨(by simp [WfL]; exact instr.wf.BR h1 : WfL [instr.BR (uN.«%» (m + 1))]), hins⟩⟩
    simpa using this
  have hw := instr.wf.«LABEL_%{%}%» (n' := k) hc hbody
  have hw1 : WfL [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .BR (uN.«%» (m + 1)) :: instrs)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hres : WfL (ws.map val.to_instr ++ [.BR (uN.«%» m)]) :=
    wfL_append.mpr ⟨wfL_vals hws, by simp [WfL]; exact instr.wf.BR h0⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ (ws.map val.to_instr ++ [.BR (uN.«%» m)]), ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hres⟩⟩
    have hp : Step_pure [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .BR (uN.«%» (m + 1)) :: instrs)]
        (ws.map val.to_instr ++ [.BR (uN.«%» m)]) := by
      have := Step_pure.«br-label-succ» (n' := k) («instr'*» := c) («val*» := ws)
        (l := uN.«%» (m + 1)) («instr*» := instrs) (v12 := ws.map val.to_instr ++ [.BR (uN.«%» m)])
        (by simp [intToNat, uN.«%».ok?, Option.bind, hm']) hc hws h1 hins (by simp)
      simpa using this
    have h2 := Step.pure hz hw1 hres hp
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hres h2
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c (ws.map val.to_instr ++
      .BR (uN.«%» (m + 1)) :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«p_br-label-succ» k' c' ws' l ins' v hv zB g1 g2 g3 g4 g5 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      have e8 : ws.map val.to_instr ++ .BR (uN.«%» (m + 1)) :: instrs =
          ws'.map val.to_instr ++ .BR l :: ins' := by simpa using e7
      obtain ⟨e9, e10, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      cases map_to_instr_inj e9; simp at e10; subst e10
      simp [intToNat, uN.«%».ok?, Option.bind, hm'] at hv; subst hv
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | @«p_br-label-zero» k' c' ws' vs' l ins' zB g1 g2 g3 g4 g5 g6 g7 g8 w1 w2 w3 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      have e8 : ws.map val.to_instr ++ .BR (uN.«%» (m + 1)) :: instrs =
          (ws' ++ vs').map val.to_instr ++ .BR l :: ins' := by simpa using e7
      obtain ⟨-, e9, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      simp at e9; subst e9; simp at g8
    | «s_ctxt-label» g1 g2 g3 g4 g5 g6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (no_step_stuck (vals := ws.map val.to_instr) (j := .BR (uN.«%» (m + 1))) (r := instrs)
        (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using g6)).elim
    | @«p_label-vals» k' c' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      have : instr.BR (uN.«%» (m + 1)) ∈ ws'.map val.to_instr := by rw [← e7]; simp
      simp at this; obtain ⟨v, -, hv⟩ := this; cases v <;> simp [val.to_instr] at hv
    | «p_trap-label» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := []) (j := .BR (uN.«%» (m + 1))) (j' := .TRAP) (r := instrs) (r' := []) rfl rfl (by simp) (by simpa using e7)
    | @«r_throw_ref-label» z0 k' c' a =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := [.«REF.EXN_ADDR» a]) (j := .BR (uN.«%» (m + 1))) (j' := .THROW_REF) (r := instrs) (r' := []) rfl rfl (by simp)
        (by simpa [val.to_instr] using e7)
    | @«p_return-label» k' c' ws' ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws') (j := .BR (uN.«%» (m + 1))) (j' := .RETURN) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | @«r_return_call_ref-label» z0 k' c' ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws') (j := .BR (uN.«%» (m + 1))) (j' := .RETURN_CALL_REF yy) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)

theorem not_mem_vals {vs : List val} {j : instr} (hj : isValI j = false) (h : j ∈ vs.map val.to_instr) :
    False := by
  simp at h; obtain ⟨v, -, rfl⟩ := h; simp at hj


/-- 레이블 안의 `return`은 레이블을 벗기고 바깥으로 올라간다. -/
theorem wp_return_label {Φ : state → List instr → Prop} {z : state} {V rest c instrs : List instr} {k : n}
    {ws : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : WfL c) (hws : ∀ v ∈ ws, val.wf v) (hins : WfL instrs)
    (hk : WPK R Φ z (V ++ ws.map val.to_instr ++ [.RETURN] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .RETURN :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hbody : WfL (ws.map val.to_instr ++ .RETURN :: instrs) := by
    have := wfL_append.mpr ⟨wfL_vals hws,
      wfL_append.mpr ⟨(by simp [WfL]; exact instr.wf.RETURN : WfL [instr.RETURN]), hins⟩⟩
    simpa using this
  have hw := instr.wf.«LABEL_%{%}%» (n' := k) hc hbody
  have hw1 : WfL [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .RETURN :: instrs)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  have hres : WfL (ws.map val.to_instr ++ [.RETURN]) :=
    wfL_append.mpr ⟨wfL_vals hws, by simp [WfL]; exact instr.wf.RETURN⟩
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ (ws.map val.to_instr ++ [.RETURN]), ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hres⟩⟩
    have hp : Step_pure [.«LABEL_%{%}%» k c (ws.map val.to_instr ++ .RETURN :: instrs)]
        (ws.map val.to_instr ++ [.RETURN]) := by
      have := Step_pure.«return-label» (n' := k) («instr'*» := c) («val*» := ws) («instr*» := instrs) hc hws hins
      simpa using this
    have h2 := Step.pure hz hw1 hres hp
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hres h2
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.LABEL_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«LABEL_%{%}%» k c (ws.map val.to_instr ++
      .RETURN :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«p_return-label» k' c' ws' ins' zB g1 g2 g3 g4 w1 w2 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := label_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      have e8 : ws.map val.to_instr ++ .RETURN :: instrs =
          ws'.map val.to_instr ++ .RETURN :: ins' := by simpa using e7
      obtain ⟨e9, -, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      cases map_to_instr_inj e9
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | @«p_br-label-succ» k' c' ws' l ins' v hv zB g1 g2 g3 g4 g5 w1 w2 w3 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws') (j := .RETURN) (j' := .BR l) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | @«p_br-label-zero» k' c' ws' vs' l ins' zB g1 g2 g3 g4 g5 g6 g7 g8 w1 w2 w3 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws' ++ vs') (j := .RETURN) (j' := .BR l) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)
    | «s_ctxt-label» g1 g2 g3 g4 g5 g6 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := label_eq e4
      exact (no_step_stuck (vals := ws.map val.to_instr) (j := .RETURN) (r := instrs)
        (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using g6)).elim
    | @«p_label-vals» k' c' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exact (not_mem_vals (vs := ws') (j := .RETURN) rfl (by rw [← e7]; simp)).elim
    | «p_trap-label» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := []) (j := .RETURN) (j' := .TRAP) (r := instrs) (r' := []) rfl rfl (by simp) (by simpa using e7)
    | @«r_throw_ref-label» z0 k' c' a =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := [.«REF.EXN_ADDR» a]) (j := .RETURN) (j' := .THROW_REF) (r := instrs) (r' := []) rfl rfl (by simp)
        (by simpa [val.to_instr] using e7)
    | @«r_return_call_ref-label» z0 k' c' ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := label_eq e4
      exfalso; exact nv_ne (a := ws) (b := ws') (j := .RETURN) (j' := .RETURN_CALL_REF yy) (r := instrs) (r' := ins') rfl rfl (by simp) (by simpa using e7)

/-- 값만 남은 프레임(개수 = 프레임 인자 수)은 값들로 바뀐다 (함수 반환). -/
theorem wp_frame_vals {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {k : n}
    {f : frame} {vs : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hf : frame.wf f) (hvs : ∀ v ∈ vs, val.wf v) (hlen : vs.length = k)
    (hk : WPK R Φ z (V ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ z (V ++ [.«FRAME_%{%}%» k f (vs.map val.to_instr)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hw : instr.wf (.«FRAME_%{%}%» k f (vs.map val.to_instr)) := instr.wf.«FRAME_%{%}%» hf (wfL_vals hvs)
  have hw1 : WfL [.«FRAME_%{%}%» k f (vs.map val.to_instr)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ vs.map val.to_instr, ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hvs⟩⟩
    have h1 := Step.pure hz hw1 (wfL_vals hvs)
      (Step_pure.«frame-vals» (n' := k) (f' := f) (by simp [hlen]) (by simp [hlen]) hf hvs)
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz (wfL_vals hvs) h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.FRAME_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«FRAME_%{%}%» k f (vs.map val.to_instr)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«p_frame-vals» k' f' ws zB g1 g2 g3 g4 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, -, -, e7⟩ := frame_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      cases map_to_instr_inj e7
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | «s_ctxt-frame» g1 g2 g3 g4 g5 g6 g7 g8 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := frame_eq e4
      obtain ⟨P, j, R, e, -, hj⟩ := hasNV_of_step g8
      exact (not_mem_vals hj (by rw [e]; simp)).elim
    | «p_trap-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (j := .TRAP) rfl (by rw [e7]; simp)).elim
    | «r_throw_ref-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (j := .THROW_REF) rfl (by rw [e7]; simp)).elim
    | «p_return-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (j := .RETURN) rfl (by rw [e7]; simp)).elim
    | @«r_return_call_ref-frame-null» z0 k1 f1 ws yy =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (j := .RETURN_CALL_REF yy) rfl (by rw [e7]; simp)).elim
    | @«r_return_call_ref-frame-addr» z0 k1 f1 ws n0 vs' a yy =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (j := .RETURN_CALL_REF yy) rfl (by rw [e7]; simp)).elim

/-- `return`: 프레임의 결과 값 `vs`(개수 = 프레임 인자 수)만 남긴다. -/
theorem wp_return_frame {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr} {k : n}
    {f : frame} {ws vs : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hf : frame.wf f) (hws : ∀ v ∈ ws, val.wf v) (hvs : ∀ v ∈ vs, val.wf v) (hins : WfL instrs)
    (hlen : vs.length = k) (hk : WPK R Φ z (V ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ z (V ++ [.«FRAME_%{%}%» k f ((ws ++ vs).map val.to_instr ++ .RETURN :: instrs)] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hbody : WfL ((ws ++ vs).map val.to_instr ++ .RETURN :: instrs) := by
    have := wfL_append.mpr ⟨wfL_vals (vals := ws ++ vs)
      (fun v hv => by simp at hv; rcases hv with h | h; exact hws v h; exact hvs v h),
      wfL_append.mpr ⟨(by simp [WfL]; exact instr.wf.RETURN : WfL [instr.RETURN]), hins⟩⟩
    simpa using this
  have hw := instr.wf.«FRAME_%{%}%» (n' := k) hf hbody
  have hw1 : WfL [.«FRAME_%{%}%» k f ((ws ++ vs).map val.to_instr ++ .RETURN :: instrs)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hw
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ vs.map val.to_instr, ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hvs⟩⟩
    have hp : Step_pure [.«FRAME_%{%}%» k f ((ws ++ vs).map val.to_instr ++ .RETURN :: instrs)]
        (vs.map val.to_instr) := by
      have := Step_pure.«return-frame» (n' := k) (f' := f) («val'*» := ws) («val*» := vs) («instr*» := instrs)
        (by simp [hlen]) (by simp [hlen]) hf hws hvs hins
      simpa using this
    have h1 := Step.pure hz hw1 (wfL_vals hvs) hp
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz (wfL_vals hvs) h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.FRAME_%{%}%» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.«FRAME_%{%}%» k f ((ws ++ vs).map val.to_instr ++
      .RETURN :: instrs)]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @«p_return-frame» k' f' ws' vs' ins' zB g1 g2 g3 g4 g5 g6 w1 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      obtain ⟨rfl, rfl, rfl, e7⟩ := frame_eq e4
      subst e3; subst e5; subst e6
      simp at hVe; subst hVe
      have e8 : (ws ++ vs).map val.to_instr ++ .RETURN :: instrs =
          (ws' ++ vs').map val.to_instr ++ .RETURN :: ins' := by simpa using e7
      obtain ⟨e9, -, -⟩ := first_nv (allVal_map _) (allVal_map _) rfl rfl e8
      have hl' : vs'.length = vs.length := by have := g1; simp at this; omega
      obtain ⟨-, rfl⟩ := List.append_inj' (map_to_instr_inj e9) hl'.symm
      exact ⟨keep_refl _, deep_of_le (by first | (simp [sdepth, sdepth_append]; done) | (simp [sdepth, sdepth_append]; omega)), by simpa using hk⟩
    | «s_ctxt-frame» g1 g2 g3 g4 g5 g6 g7 g8 =>
      injection e1 with e3 e4; obtain ⟨-, -, -, rfl⟩ := frame_eq e4
      exact (no_step_stuck (vals := (ws ++ vs).map val.to_instr) (j := .RETURN) (r := instrs)
        (allVal_map _) rfl (by simp) (by simp) (fun _ _ h => h) (by simpa using g8)).elim
    | @«p_frame-vals» k' f' ws' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exact (not_mem_vals (vs := ws') (j := .RETURN) rfl (by rw [← e7]; simp)).elim
    | «p_trap-frame» =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso; exact nv_ne (a := ws ++ vs) (b := []) (j := .RETURN) (j' := .TRAP) (r := instrs) (r' := []) rfl rfl (by simp) (by simpa using e7)
    | @«r_throw_ref-frame» z0 k' f' a =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso; exact nv_ne (a := ws ++ vs) (b := [.«REF.EXN_ADDR» a]) (j := .RETURN) (j' := .THROW_REF) (r := instrs) (r' := []) rfl rfl (by simp)
        (by simpa [val.to_instr] using e7)
    | @«r_return_call_ref-frame-null» z0 k1 f1 ws' yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso
      have := (first_nv (vs := (ws ++ vs).map val.to_instr) (ws := ws'.map val.to_instr ++ [.«REF.NULL_ADDR»])
        (i := .RETURN) (j := .RETURN_CALL_REF yy) (t := instrs) (u := ins') (allVal_map _)
        (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl rfl (by simpa using e7)).2.1
      simp at this
    | @«r_return_call_ref-frame-addr» z0 k1 f1 ws' n0 vs' a yy ins' =>
      injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := frame_eq e4
      exfalso
      have := (first_nv (vs := (ws ++ vs).map val.to_instr) (ws := (ws' ++ vs').map val.to_instr ++ [.«REF.FUNC_ADDR» a])
        (i := .RETURN) (j := .RETURN_CALL_REF yy) (t := instrs) (u := ins') (allVal_map _)
        (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) rfl rfl (by simpa using e7)).2.1
      simp at this

end

end Jeongbon.Logic
