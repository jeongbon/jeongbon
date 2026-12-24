import Jeongbon.Logic.Rule
import Jeongbon.Logic.Struct

/-!
# 지역 변수 규칙 (무신뢰)
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- `local.get`의 기본 스텝은 그 지역 변수 값을 쌓는 것뿐이다. -/
theorem base_local_get {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.«LOCAL.GET» x) (.«%;%» z (V2 ++ [.«LOCAL.GET» x])) (.«%;%» z' l'')) :
    V2 = [] ∧ z' = z ∧ ∃ v, «$local» z x = some (some v) ∧ l'' = [val.to_instr v] := by
  change «Base.LOCAL.GET» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«LOCAL.GET» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «r_local.get» h1 h2 h3 h4 w1 w2 w3 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    have hl := congrArg List.length e2; simp at hl; subst hl
    simp at e2; subst e2
    refine ⟨rfl, rfl, _, ?_, rfl⟩
    revert h4
    cases «$local» _ x with
    | none => intro h4; simp at h4
    | some o =>
      intro h4
      have := ofDec (Option.some.inj h4); subst this; rfl

/-- `local.get`의 WP 규칙 -/
theorem wp_local_get {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {x : idx} {v : val} (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v) (hl : «$local» z x = some (some v))
    (hk : WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.«LOCAL.GET» x] ++ rest) := by
  have wv : instr.wf (val.to_instr v) := wfL_vals (vals := [v]) (by simpa using hv) _ (by simp)
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) (instr.wf.«LOCAL.GET» hx)
    hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [val.to_instr v], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wv]⟩⟩
    have hs : Step (.«%;%» z [.«LOCAL.GET» x]) (.«%;%» z [val.to_instr v]) :=
      «Base.LOCAL.GET.sound» (.«r_local.get» hz hx hv (by simp [hl, bind, Option.bind])
        hz (by simp [cfgL, instr.wf.«LOCAL.GET» hx]) (by simp [wv]))
    simpa using step_ctxt (is1 := []) hz hvals (by simp [instr.wf.«LOCAL.GET» hx]) (by simp) hz
      (by simp [wv]) hs
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, rfl, v', hl', rfl⟩ := base_local_get hb'
    rw [hl] at hl'; simp only [Option.some.injEq] at hl'; subst hl'
    simp at hV; subst hV
    exact ⟨keep_refl _, by simpa using hk⟩

end

theorem expand_det {dt : deftype} {c1 c2 : comptype} (h1 : Expand dt c1) (h2 : Expand dt c2) : c1 = c2 := by
  cases h1 with
  | rule0 _ _ _ e1 =>
    cases h2 with
    | rule0 _ _ _ e2 =>
      cases hu : «$unrolldt» dt <;> simp_all [bind, Option.bind]

/-- 함수 호출 한 번의 결과 틀 -/
def callFrame (fi : funcinst) (args : List val) (ds : List (Option val)) : frame :=
  { LOCALS := args.map some ++ ds, MODULE := fi.MODULE }

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 웹어셈블리 함수 `fi`를 가리키는 `call_ref`의 기본 스텝은 틀 하나를 여는 것뿐이다. -/
theorem base_call_ref {z z' : state} {V2 l'' : List instr} {a : addr} {yy : typeuse} {fi : funcinst}
    {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    (hfi : («$s» z).FUNCS[a]? = some fi) (hcode : fi.CODE = .FUNC x (ts.map .LOCAL) body)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (hlast : V2 ≠ [] → V2.getLast? = some (.«REF.FUNC_ADDR» a))
    (hb : BaseOf (.CALL_REF yy) (.«%;%» z (V2 ++ [.CALL_REF yy])) (.«%;%» z' l'')) :
    ∃ args ds, V2 = args.map val.to_instr ++ [.«REF.FUNC_ADDR» a] ∧ args.length = t1.length ∧ z' = z ∧
      ts.mapM «$default_» = some ds ∧
      l'' = [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]] := by
  change «Base.CALL_REF» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.CALL_REF yy]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «s_call_ref-null» h1 h2 =>
    injection hc with e1 e2
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
    simp at hlast
  | «s_call_ref-func» h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = (_ ++ [_]) ++ [_] by simpa using e2)
    simp at hlast; subst hlast
    rename_i n1 args a yy' m1 f1 body1 fi1 t1' t2' x1 ts1
    have hfi1 : fi1 = fi := by
      revert h13; rw [hfi]; intro h13; exact (ofDec (Option.some.inj h13)).symm
    subst hfi1
    have hn : t1'.length = n1 ∧ t2'.length = m1 ∧ list.«%».ok? valtype t1' = some (list.«%» t1') ∧
        list.«%».ok? valtype t2' = some (list.«%» t2') := by
      revert h14; unfold list.«%».ok?
      by_cases e1 : t1'.length = n1
      case neg => simp [e1, bind, Option.bind]
      subst e1
      by_cases e2 : t2'.length = m1
      case neg => by_cases e3 : t1'.length < 4294967296 <;> simp [e2, e3, bind, Option.bind]
      subst e2
      by_cases e3 : t1'.length < 4294967296 <;> by_cases e4 : t2'.length < 4294967296 <;>
        simp [e3, e4, bind, Option.bind]
    obtain ⟨rfl, rfl, hok1, hok2⟩ := hn
    have he := h15 (.«FUNC%->%» (list.«%» t1') (list.«%» t2')) (by simp [hok1, hok2, bind, Option.bind])
    have := expand_det hexp he
    simp only [comptype.«FUNC%->%».injEq, list.«%».injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hc := ofDec h16
    rw [hcode] at hc
    simp only [funccode.FUNC.injEq] at hc
    obtain ⟨rfl, hts, rfl⟩ := hc
    have hts' : ts = ts1 := (List.map_inj_right (fun _ _ h => by cases h; rfl)).mp hts
    subst hts'
    have hlen : args.length = t1.length := by simpa using h1
    cases hd : ts.mapM «$default_» with
    | none => simp [hd, hlen, bind, Option.bind] at h17
    | some ds =>
      simp [hd, hlen, bind, Option.bind] at h17
      subst h17
      exact ⟨args, ds, rfl, hlen, rfl, rfl, rfl⟩
  | «s_call_ref-hostfunc-res» h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    injection hc with e1 e2
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = (_ ++ [_]) ++ [_] by simpa using e2)
    simp at hlast; subst hlast
    rename_i fi1 _ _ _ _
    subst e1
    have hfi1 : fi1 = fi := by
      revert h12; simp only [«$s», «$store»] at hfi; rw [hfi]; intro h12; exact (ofDec (Option.some.inj h12)).symm
    subst hfi1
    have := ofDec h15; rw [hcode] at this; cases this
  | «s_call_ref-hostfunc-div» h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    injection hc with e1 e2
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = (_ ++ [_]) ++ [_] by simpa using e2)
    simp at hlast; subst hlast
    rename_i fi1 _ _ _ _
    subst e1
    have hfi1 : fi1 = fi := by
      revert h11; simp only [«$s», «$store»] at hfi; rw [hfi]; intro h11; exact (ofDec (Option.some.inj h11)).symm
    subst hfi1
    have := ofDec h14; rw [hcode] at this; cases this

@[simp] theorem to_instr_ref_func (a : addr) : val.to_instr (val.«REF.FUNC_ADDR» a) = .«REF.FUNC_ADDR» a := rfl

theorem ok32 {t : List valtype} (h : t.length < 2^32) : list.«%».ok? valtype t = some (list.«%» t) := by
  unfold list.«%».ok?; simp [h]

/-- 웹어셈블리 함수 호출(`call_ref`)의 WP 규칙: 인자를 지역 변수로 하는 틀이 열린다. -/
theorem wp_call_ref {Φ : state → List instr → Prop} {z : state} {W args : List val} {rest : List instr}
    {a : addr} {yy : typeuse} {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr}
    {t1 t2 : List valtype} {ds : List (Option val)}
    (hz : state.wf z) (hW : ∀ v ∈ W, val.wf v) (hargs : ∀ v ∈ args, val.wf v) (hrest : WfL rest)
    (hyy : typeuse.wf yy) (hfi : («$s» z).FUNCS[a]? = some fi) (hfiw : funcinst.wf fi)
    (hcode : fi.CODE = .FUNC x (ts.map .LOCAL) body)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t) (hts : ∀ t ∈ ts, valtype.wf t)
    (hx : idx.wf x) (hbody : WfL body) (hlen : args.length = t1.length)
    (h1 : t1.length < 2^32) (h2 : t2.length < 2^32)
    (hds : ts.mapM «$default_» = some ds) (hf : frame.wf (callFrame fi args ds))
    (hflat : sdepth body = 0) (hd : 1 ≤ R.dep ∨ R.trap)
    (hk : WPK R Φ z (W.map val.to_instr ++
      [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]] ++ rest)) :
    WPK R Φ z ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] ++ [.CALL_REF yy] ++ rest) := by
  have hV : (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] =
      (W ++ args ++ [val.«REF.FUNC_ADDR» a]).map val.to_instr := by simp
  have hWa : ∀ v ∈ W ++ args ++ [val.«REF.FUNC_ADDR» a], val.wf v := by
    intro v hv; simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with (hv | hv) | rfl
    · exact hW v hv
    · exact hargs v hv
    · exact val.wf.«REF.FUNC_ADDR»
  have wfr : instr.wf (.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]) :=
    instr.wf.«FRAME_%{%}%» hf (by simp; exact instr.wf.«LABEL_%{%}%» (by simp) hbody)
  rw [hV]
  refine wp_base' hz (allVal_map _) (wfL_vals hWa) rfl (by simp) (by simp) (instr.wf.CALL_REF hyy) hrest ?_ ?_
  · refine ⟨z, W.map val.to_instr ++ [.«FRAME_%{%}%» t2.length (callFrame fi args ds)
      [.«LABEL_%{%}%» t2.length [] body]], ?_, hz, wfL_append.mpr ⟨wfL_vals hW, by simp [WfL, wfr]⟩⟩
    have hs : Step (.«%;%» z (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]))
        (.«%;%» z [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]]) := by
      refine «Base.CALL_REF.sound» (.«s_call_ref-func» (n' := t1.length) (m' := t2.length) (x := x) («t*» := ts)
        (by simp [hlen]) hz hargs hyy hf hbody hfiw ht1 ht2 hx hts ?_ ?_ ?_ ?_ ?_ ?_)
      · have := List.getElem?_eq_some_iff.mp hfi; simp [this.1]
      · simp [hfi]
      · simp [ok32 h1, ok32 h2, bind, Option.bind]
      · intro v hv; simp [ok32 h1, ok32 h2, bind, Option.bind] at hv; subst hv; exact hexp
      · simp [hcode]
      · simp [hlen, hds, bind, Option.bind, callFrame]
    have := step_ctxt (is1 := []) hz hW (by
        intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with hv | rfl | rfl
        · exact wfL_vals hargs v hv
        · exact instr.wf.«REF.FUNC_ADDR»
        · exact instr.wf.CALL_REF hyy) (by simp) hz (by simp [wfr]) hs
    simpa using this
  · intro W' V2 z' l'' hV' hb'
    have hne : V2 ≠ [] → V2.getLast? = some (.«REF.FUNC_ADDR» a) := by
      intro hn
      obtain ⟨L, b, rfl⟩ := (List.eq_nil_or_concat V2).resolve_left hn
      have : (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] = (W' ++ L) ++ [b] := by
        simpa using hV'
      simp [(snoc_inv this).2]
    obtain ⟨args', ds', rfl, hl', rfl, hds', rfl⟩ := base_call_ref hfi hcode hexp hne hb'
    rw [hds] at hds'; simp only [Option.some.injEq] at hds'; subst hds'
    have hV2 : (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] =
        W' ++ (args'.map val.to_instr ++ [.«REF.FUNC_ADDR» a]) := by simpa using hV'
    rw [← List.append_assoc] at hV2
    have hV3 := (List.append_inj' hV2 rfl).1
    rw [List.map_append] at hV3
    have := List.append_inj' hV3 (by simp [hlen, hl'])
    obtain ⟨rfl, h4⟩ := this
    have := map_to_instr_inj h4; subst this
    refine ⟨keep_refl _, ?_, by simpa using hk⟩
    rcases hd with hd | hd
    · right; simp [sdepth, hflat]; omega
    · exact .inl hd

end

end Jeongbon.Rules
