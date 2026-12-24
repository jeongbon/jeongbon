import Jeongbon.Rules.Indirect
import Jeongbon.Assemble.Seq

/-!
# 상수 식의 평가 (무신뢰, design.md 단계 6 인스턴스화)

인스턴스화는 전역 초기값, 테이블 초기값, 원소 식을 IL `Eval_expr`(스텝들의 관계)로 평가한다.
상수 식 한 명령(값, `ref.null`, `ref.func`)은 결과가 하나로 정해진다(`eval_cexpr`). 증명은 WP로 한다:
WP가 서고 실행이 값들에서 끝나면 그 끝은 사후조건을 만족한다(`wpk_steps`).
-/

namespace Jeongbon.Assemble

open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem base_ref_null {z z' : state} {ht : heaptype} {V2 l'' : List instr}
    (hb : BaseOf (.«REF.NULL» ht) (.«%;%» z (V2 ++ [.«REF.NULL» ht])) (.«%;%» z' l'')) :
    V2 = [] ∧ z' = z ∧ l'' = [.«REF.NULL_ADDR»] := by
  change «Base.REF.NULL» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«REF.NULL» ht]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «r_ref.null» h1 h2 w1 w2 w3 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    have hl := congrArg List.length e2; simp at hl; subst hl
    exact ⟨rfl, rfl, rfl⟩

theorem wp_ref_null_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {ht : heaptype}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hht : heaptype.wf ht)
    (hk : WPK R Φ z (V ++ [.«REF.NULL_ADDR»] ++ rest)) :
    WPK R Φ z (V ++ [.«REF.NULL» ht] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have wv : instr.wf .«REF.NULL_ADDR» := instr.wf.«REF.NULL_ADDR»
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) (instr.wf.«REF.NULL» hht)
    hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«REF.NULL_ADDR»], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wv]⟩⟩
    have hs : Step (.«%;%» z [.«REF.NULL» ht]) (.«%;%» z [.«REF.NULL_ADDR»]) :=
      «Base.REF.NULL.sound» (.«r_ref.null» hz hht hz (by simp [cfgL, instr.wf.«REF.NULL» hht]) (by simp [wv]))
    simpa using step_ctxt (is1 := []) hz hvals (by simp [instr.wf.«REF.NULL» hht]) (by simp) hz
      (by simp [wv]) hs
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, rfl, rfl⟩ := base_ref_null hb'
    simp at hV; subst hV
    exact ⟨keep_refl _, by simpa using hk⟩

theorem base_ref_func {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.«REF.FUNC» x) (.«%;%» z (V2 ++ [.«REF.FUNC» x])) (.«%;%» z' l'')) :
    V2 = [] ∧ z' = z ∧ ∃ a, («$f» z).MODULE.FUNCS[uval x]? = some a ∧ l'' = [.«REF.FUNC_ADDR» a] := by
  change «Base.REF.FUNC» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«REF.FUNC» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «r_ref.func» h1 h2 h3 h4 w1 w2 w3 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    have hl := congrArg List.length e2; simp at hl; subst hl
    simp at e2; subst e2
    refine ⟨rfl, rfl, ?_⟩
    revert h1
    cases ha : («$f» _).MODULE.FUNCS[uval x]? with
    | none => intro h1; cases x; simp [uval] at ha; simp [ha, bind, Option.bind] at h1
    | some a =>
      intro h1; cases x; simp [uval] at ha; simp [ha, bind, Option.bind] at h1; subst h1
      exact ⟨a, by simpa [uval] using ha, rfl⟩

theorem wp_ref_func_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : idx} {a : Nat}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (ha : («$f» z).MODULE.FUNCS[uval x]? = some a)
    (hk : WPK R Φ z (V ++ [.«REF.FUNC_ADDR» a] ++ rest)) :
    WPK R Φ z (V ++ [.«REF.FUNC» x] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have wv : instr.wf (.«REF.FUNC_ADDR» a) := instr.wf.«REF.FUNC_ADDR»
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) (instr.wf.«REF.FUNC» hx)
    hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«REF.FUNC_ADDR» a], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wv]⟩⟩
    have hlt : uval x < («$f» z).MODULE.FUNCS.length := (List.getElem?_eq_some_iff.mp ha).1
    have hs : Step (.«%;%» z [.«REF.FUNC» x]) (.«%;%» z [.«REF.FUNC_ADDR» a]) := by
      refine «Base.REF.FUNC.sound» (.«r_ref.func» ?_ hz hx ?_ hz (by simp [cfgL, instr.wf.«REF.FUNC» hx])
        (by simp [wv]))
      · cases x; simp [uval] at ha; simp [ha, bind, Option.bind]
      · cases x; simp [uval] at hlt; simpa using hlt
    simpa using step_ctxt (is1 := []) hz hvals (by simp [instr.wf.«REF.FUNC» hx]) (by simp) hz
      (by simp [wv]) hs
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, rfl, a', ha', rfl⟩ := base_ref_func hb'
    rw [ha] at ha'; simp only [Option.some.injEq] at ha'; subst ha'
    simp at hV; subst hV
    exact ⟨keep_refl _, by simpa using hk⟩

omit [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] in
theorem active_vals_false {vs : List val} (h : Active (vs.map val.to_instr)) : False := by
  obtain ⟨ws, j, r, he, -, hj, -⟩ := h
  have := valsOf_all (valsOf_map vs) j (by rw [he]; simp)
  simp_all

/-- **WP의 끝**: WP가 서고 실행이 값들에서 끝나면 그 끝은 사후조건을 만족한다. -/
theorem wpk_steps {Φ : state → List instr → Prop}
    (hΦ : ∀ z l, Φ z l → ∃ vs : List val, l = vs.map val.to_instr)
    {c c' : config} (hs : Steps c c') :
    ∀ {z : state} {l : List instr} {z' : state} {vs : List val}, c = .«%;%» z l → c' = .«%;%» z' (vs.map val.to_instr) → WPK R Φ z l →
      Φ z' (vs.map val.to_instr) := by
  induction hs with
  | refl =>
    intro z l z' vs e1 e2 hw
    cases e1; injection e2 with e3 e4; subst e3; subst e4
    cases hw with
    | done h => exact h
    | trap _ _ _ h =>
      obtain ⟨ws, r, -, he⟩ := h
      have := valsOf_all (valsOf_map vs) .TRAP (by rw [he]; simp)
      simp [isValI] at this
    | step ha _ _ _ _ _ _ => exact (active_vals_false ha).elim
  | trans _ _ _ _ _ _ hst _ ih =>
    intro z l z' vs e1 e2 hw
    cases e1
    cases hw with
    | trap ht hz hl h =>
      obtain ⟨e, h', -, -⟩ := step_trap hst h
      exact ih rfl e2 (.trap ht (e ▸ hz) (step_trap_wf hst h) h')
    | done h =>
      obtain ⟨ws, rfl⟩ := hΦ _ _ h
      obtain ⟨P, i, R', he, -, hi⟩ := hasNV_of_step hst
      have := valsOf_all (valsOf_map ws) i (by rw [he]; simp)
      simp_all
    | step _ _ _ _ _ _ hw => exact ih rfl e2 (hw _ _ hst)

/-- 상수 식 한 명령의 값 (`fa`는 모듈 인스턴스의 함수 주소 표) -/
def cval (fa : List Nat) : expr → Option val
  | [i] =>
    match instrVal? i with
    | some v => some v
    | none =>
      match i with
      | .«REF.NULL» _ => some .«REF.NULL_ADDR»
      | .«REF.FUNC» x => (fa[uval x]?).map .«REF.FUNC_ADDR»
      | _ => none
  | _ => none

omit [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] in
theorem instrVal_eq {i : instr} {v : val} (h : instrVal? i = some v) : i = v.to_instr := by
  cases i <;> simp [instrVal?] at h <;> subst h <;> rfl

omit [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] in
theorem map_to_instr_inj {vs ws : List val} (h : vs.map val.to_instr = ws.map val.to_instr) : vs = ws := by
  have h1 := valsOf_map vs
  rw [h, valsOf_map] at h1
  exact (Option.some.inj h1).symm

/-- **상수 식의 평가는 하나로 정해진다** -/
theorem eval_cexpr {z z' : state} {e : expr} {vs : List val} {v : val} (h : Eval_expr z e z' vs)
    (hc : cval («$f» z).MODULE.FUNCS e = some v) : z' = z ∧ vs = [v] := by
  cases h with
  | rule0 hz hwi _ _ hst =>
    have hw : WPK Foot.top (fun z'' l => z'' = z ∧ l = [v].map val.to_instr) z e := by
      match e, hc with
      | [i], hc =>
        simp only [cval] at hc
        cases hv : instrVal? i with
        | some w =>
          rw [hv] at hc; cases hc
          exact .done ⟨rfl, by simp [instrVal_eq hv]⟩
        | none =>
          rw [hv] at hc
          have hwi' := hwi i (by simp)
          cases i <;> simp at hc
          case «REF.NULL» ht =>
            subst hc
            cases hwi'
            simpa using wp_ref_null_e (Φ := fun z'' l => z'' = z ∧ l = [val.«REF.NULL_ADDR»].map val.to_instr)
              (V := []) (rest := []) hz (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) ‹_›
              (.done ⟨rfl, by simp [val.to_instr]⟩)
          case «REF.FUNC» x =>
            obtain ⟨a, ha, rfl⟩ := hc
            cases hwi'
            simpa using wp_ref_func_e (Φ := fun z'' l => z'' = z ∧ l = [val.«REF.FUNC_ADDR» a].map val.to_instr)
              (V := []) (rest := []) hz (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) ‹_› ha
              (.done ⟨rfl, by simp [val.to_instr]⟩)
    obtain ⟨h1, h2⟩ := wpk_steps (fun z l h => ⟨[v], h.2⟩) hst rfl rfl hw
    exact ⟨h1, map_to_instr_inj h2⟩

end

end Jeongbon.Assemble
