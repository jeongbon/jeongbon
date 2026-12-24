import Jeongbon.Rules.Mem
import Jeongbon.Rules.Bits

/-!
# 엘라보레이터 꼴 규칙: 검사 연산, 메모리 (무신뢰, design.md 8.8 단계 3)

`Elab/Rules.lean`의 규약: 첫 값 아닌 명령에서 쪼갠 `V ++ [i] ++ rest`, 피연산자는
`V.drop (V.length - k) = [...]`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-! ## 검사 연산 (`eqz`) -/

theorem base_testop {t : numtype} {op : testop_ t} {z z' : state} {V2 l'' : List instr}
    (hb : BaseOf (.TESTOP t op) (.«%;%» z (V2 ++ [.TESTOP t op])) (.«%;%» z' l'')) :
    ∃ c1 c, V2 = [.CONST t c1] ∧ z' = z ∧ «$testop_» t op c1 = some c ∧ l'' = [.CONST .I32 c] := by
  change «Base.TESTOP» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.TESTOP t op]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                have hlast := congrArg List.getLast? e2; simp at hlast; obtain ⟨rfl, hop⟩ := hlast
                subst hop
                obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
                exact ⟨_, _, rfl, rfl, bind_eq1 ‹_›, rfl⟩)

theorem step_testop {t : numtype} {op : testop_ t} {c1 : num_ t} {c : num_ .I32} {z : state}
    (hz : state.wf z) (h1 : num_.wf t c1) (hr : «$testop_» t op c1 = some c) (hw : num_.wf .I32 c) :
    Step (.«%;%» z [.CONST t c1, .TESTOP t op]) (.«%;%» z [.CONST .I32 c]) := by
  have hw2 : ∀ v ∈ [instr.CONST t c1, instr.TESTOP t op], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact instr.wf.CONST h1
    · exact instr.wf.TESTOP
  have hwc : ∀ v ∈ [instr.CONST .I32 c], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.CONST hw
  cases t
  all_goals exact Step.pure hz hw2 hwc (by
    first
      | exact Step_pure.testop_I32 h1 hw (by simp [hr, bind, Option.bind])
      | exact Step_pure.testop_I64 h1 hw (by simp [hr, bind, Option.bind])
      | exact Step_pure.testop_F32 h1 hw (by simp [hr, bind, Option.bind])
      | exact Step_pure.testop_F64 h1 hw (by simp [hr, bind, Option.bind]))

theorem wp_testop {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {t : numtype} {op : testop_ t} {c1 : num_ t} {c : num_ .I32}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (h1 : num_.wf t c1) (hr : «$testop_» t op c1 = some c) (hw : num_.wf .I32 c)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 c] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST t c1] ++ [.TESTOP t op] ++ rest) := by
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST h1]⟩) rfl (by simp) (by simp)
    instr.wf.TESTOP hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.CONST .I32 c], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by
      intro v hv; simp at hv; subst hv; exact instr.wf.CONST hw⟩⟩
    have := step_ctxt (is1 := []) hz hvals
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact instr.wf.CONST h1
          · exact instr.wf.TESTOP) (by simp) hz
      (by intro v hv; simp at hv; subst hv; exact instr.wf.CONST hw) (step_testop hz h1 hr hw)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨c1', c', rfl, rfl, hr', rfl⟩ := base_testop hb'
    obtain ⟨rfl, e2⟩ := snoc_inv hV
    simp at e2; subst e2
    rw [hr] at hr'; injection hr' with hr'; subst hr'
    exact ⟨keep_refl _, by simpa using hk⟩

theorem wp_testop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {op : testop_ t} {c1 : num_ t} {c : num_ .I32}
    (hops : V.drop (V.length - 1) = [.CONST t c1])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : «$testop_» t op c1 = some c) (hw : num_.wf .I32 c)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 c] ++ rest)) :
    WPK R Φ z (V ++ [.TESTOP t op] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 1)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  have hops' : ∀ v ∈ [instr.CONST t c1], instr.wf v := by
    rw [← hops]; intro v hv; exact hV v (List.mem_of_mem_drop hv)
  have h1 : num_.wf t c1 := by have := hops' (.CONST t c1) (by simp); cases this; assumption
  rw [e, e2]
  have := wp_testop (Φ := Φ) (op := op) hz hvals hrest h1 hr hw (by rw [← e2]; exact hk)
  simpa using this


/-- 결과를 자연수로 받는 꼴: 결과의 비트 폭 표기가 산술 규칙과 같아진다(`32`가 아니라 `$sizenn I32`) -/
theorem wp_testop_n {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {op : testop_ t} {c1 : num_ t} {n : Nat}
    (hops : V.drop (V.length - 1) = [.CONST t c1])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : «$testop_» t op c1 = some (uN.«%» n)) (hw : num_.wf .I32 (uN.«%» n))
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» n)] ++ rest)) :
    WPK R Φ z (V ++ [.TESTOP t op] ++ rest) :=
  wp_testop_e (c := uN.«%» n) hops hz hVa hV hrest hr hw hk

/-! ## 메모리 -/

theorem memarg_wf (a o : Nat) (ha : a < 2 ^ 32) (ho : o < 2 ^ 64) :
    memarg.wf ⟨uN.«%» a, uN.«%» o⟩ :=
  memarg.wf.mk (uN.wf.«%» (by simp [intToNat, Option.bind]; omega))
    (uN.wf.«%» (by simp [intToNat, Option.bind]; omega))

theorem wp_load32_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {x : idx} {ao : memarg} {n : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + 4 ≤ (mbytes z x).length)
    (hA : AccOk R z x (n + uval ao.OFFSET) 4 false)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» (ld32 z x (n + uval ao.OFFSET)))] ++ rest)) :
    WPK R Φ z (V ++ [.LOAD .I32 none x ao] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 1)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  rw [e, e2]
  have := wp_load32 (R := R) (Φ := Φ) (ao := ao) hz hvals hrest hn hx hao hb hA (by rw [← e2]; exact hk)
  simpa using this

theorem wp_store32_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {x : idx} {ao : memarg} {n v : Nat}
    (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» n), .CONST .I32 (uN.«%» v)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32) (hv : v < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + 4 ≤ (mbytes z x).length)
    (hA : AccOk R z x (n + uval ao.OFFSET) 4 true)
    (hR : Keep R z (memSet z x (n + uval ao.OFFSET) (leb 4 v)))
    (hk : state.wf (memSet z x (n + uval ao.OFFSET) (leb 4 v)) →
      WPK R Φ (memSet z x (n + uval ao.OFFSET) (leb 4 v)) (V.take (V.length - 2) ++ rest)) :
    WPK R Φ z (V ++ [.STORE .I32 none x ao] ++ rest) := by
  have hz' := memSet_wf hz (bytes_wf_leb 4 v) (ea := n + uval ao.OFFSET) (x := x)
    (by rw [leb_length]; exact hb)
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 2)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  rw [e, e2]
  have := wp_store32 (R := R) (Φ := Φ) (ao := ao) hz hvals hrest hn hv hx hao hb hA hR (by rw [← e2]; exact hk hz')
  simpa using this

end
end Jeongbon.Rules
