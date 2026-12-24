import Jeongbon.Elab.Rules
import Jeongbon.Rules.Local

/-!
# 명령 족 단위 일반 규칙 (무신뢰, design.md 8.8)

명령 하나가 아니라 명령 족(모든 수 타입의 `binop`, `relop` 등)마다 규칙 하나를 둔다. 결과는 의미론 함수
(`$binop_`, `$relop_` …)가 정하는 그대로이고, 엘라보레이터가 그 함수를 기호 값에서 계산해 넘긴다.
그래서 연산마다 규칙을 따로 쓰지 않는다. 연산의 뜻은 의미론 함수의 계산 보조정리(simp)가 맡는다.

모양은 `Elab/Rules.lean`의 규약을 따른다: 첫 값 아닌 명령에서 쪼갠 `V ++ [i] ++ rest`,
피연산자는 `V.drop (V.length - k) = [...]`.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem bind_mem {α : Type} {o : Option (List α)} {c : α} {d : ∀ v : List α, Decidable (c ∈ v)}
    (h : (o >>= fun v => some (@decide (c ∈ v) (d v))) = some true) : ∃ rs, o = some rs ∧ c ∈ rs := by
  cases o with
  | none => simp [bind, Option.bind] at h
  | some rs => simp only [bind, Option.bind, Option.some.injEq] at h; exact ⟨rs, rfl, of_decide_eq_true h⟩

theorem bind_nil {α : Type} {o : Option (List α)} {d : ∀ v : List α, Decidable (v = [])}
    (h : (o >>= fun v => some (@decide (v = []) (d v))) = some true) : o = some [] := by
  cases o with
  | none => simp [bind, Option.bind] at h
  | some rs => simp only [bind, Option.bind, Option.some.injEq] at h; rw [of_decide_eq_true h]

/-- 이항 연산의 기본 스텝: 피연산자 두 상수, 결과는 `$binop_`의 원소 하나이거나 (결과가 없으면) trap. -/
theorem base_binop {t : numtype} {op : binop_ t} {z z' : state} {V2 l'' : List instr}
    (hb : BaseOf (.BINOP t op) (.«%;%» z (V2 ++ [.BINOP t op])) (.«%;%» z' l'')) :
    ∃ c1 c2 rs, V2 = [.CONST t c1, .CONST t c2] ∧ z' = z ∧ «$binop_» t op c1 c2 = some rs ∧
      ((∃ c, c ∈ rs ∧ l'' = [.CONST t c]) ∨ (rs = [] ∧ l'' = [.TRAP])) := by
  change «Base.BINOP» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.BINOP t op]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                have hlast := congrArg List.getLast? e2; simp at hlast; obtain ⟨rfl, hop⟩ := hlast
                subst hop
                obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2))
  all_goals first
    | (obtain ⟨rs, hr, hm⟩ := bind_mem ‹_›
       exact ⟨_, _, rs, rfl, rfl, hr, Or.inl ⟨_, hm, rfl⟩⟩)
    | exact ⟨_, _, [], rfl, rfl, bind_nil ‹_›, Or.inr ⟨rfl, rfl⟩⟩

theorem wf3 {t : numtype} {c1 c2 : num_ t} {j : instr} (h1 : num_.wf t c1) (h2 : num_.wf t c2) (hj : instr.wf j) :
    ∀ v ∈ [instr.CONST t c1, instr.CONST t c2, j], instr.wf v := by
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact instr.wf.CONST h1
  · exact instr.wf.CONST h2
  · exact hj

/-- 이항 연산의 스텝 (값 결과와 trap) -/
theorem step_binop {t : numtype} {op : binop_ t} {c1 c2 : num_ t} {rs : List (num_ t)} {z : state}
    (hz : state.wf z) (h1 : num_.wf t c1) (h2 : num_.wf t c2) (hr : «$binop_» t op c1 c2 = some rs) :
    (∀ c ∈ rs, num_.wf t c → Step (.«%;%» z [.CONST t c1, .CONST t c2, .BINOP t op]) (.«%;%» z [.CONST t c])) ∧
    (rs = [] → Step (.«%;%» z [.CONST t c1, .CONST t c2, .BINOP t op]) (.«%;%» z [.TRAP])) := by
  have hw := wf3 (j := .BINOP t op) h1 h2 instr.wf.BINOP
  constructor
  · intro c hc hcw
    have hlen : rs.length > 0 := List.length_pos_of_mem hc
    have hwc : ∀ v ∈ [instr.CONST t c], instr.wf v := by
      intro v hv; simp at hv; subst hv; exact instr.wf.CONST hcw
    cases t
    all_goals exact Step.pure hz hw hwc (by
      first
        | exact Step_pure.«binop-val_I32» h1 h2 hcw (by simp [hr, bind, Option.bind, hlen]) (by simp [hr, bind, Option.bind, hc])
        | exact Step_pure.«binop-val_I64» h1 h2 hcw (by simp [hr, bind, Option.bind, hlen]) (by simp [hr, bind, Option.bind, hc])
        | exact Step_pure.«binop-val_F32» h1 h2 hcw (by simp [hr, bind, Option.bind, hlen]) (by simp [hr, bind, Option.bind, hc])
        | exact Step_pure.«binop-val_F64» h1 h2 hcw (by simp [hr, bind, Option.bind, hlen]) (by simp [hr, bind, Option.bind, hc]))
  · intro hn; subst hn
    have hwc : ∀ v ∈ [instr.TRAP], instr.wf v := by
      intro v hv; simp at hv; subst hv; exact instr.wf.TRAP
    cases t
    all_goals exact Step.pure hz hw hwc (by
      first
        | exact Step_pure.«binop-trap_I32» h1 h2 (by simp [hr, bind, Option.bind])
        | exact Step_pure.«binop-trap_I64» h1 h2 (by simp [hr, bind, Option.bind])
        | exact Step_pure.«binop-trap_F32» h1 h2 (by simp [hr, bind, Option.bind])
        | exact Step_pure.«binop-trap_F64» h1 h2 (by simp [hr, bind, Option.bind]))

/-- 이항 연산 (값 목록 꼴) -/
theorem wp_binop {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {t : numtype} {op : binop_ t} {c1 c2 : num_ t} {rs : List (num_ t)}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (h1 : num_.wf t c1) (h2 : num_.wf t c2) (hr : «$binop_» t op c1 c2 = some rs)
    (hw : ∀ c ∈ rs, num_.wf t c)
    (hk : ∀ c ∈ rs, WPK R Φ z (vals.map val.to_instr ++ [.CONST t c] ++ rest))
    (ht : rs = [] → WPK R Φ z (vals.map val.to_instr ++ [.TRAP] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST t c1, .CONST t c2] ++ [.BINOP t op] ++ rest) := by
  obtain ⟨hsv, hst⟩ := step_binop (op := op) hz h1 h2 hr
  have hw3 := wf3 (j := .BINOP t op) h1 h2 instr.wf.BINOP
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact instr.wf.CONST h1
      · exact instr.wf.CONST h2⟩) rfl (by simp) (by simp)
    instr.wf.BINOP hrest ?_ ?_
  · cases hrs : rs with
    | nil =>
      refine ⟨z, vals.map val.to_instr ++ [.TRAP], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by
        intro v hv; simp at hv; subst hv; exact instr.wf.TRAP⟩⟩
      have := step_ctxt (is1 := []) hz hvals hw3 (by simp) hz (by intro v hv; simp at hv; subst hv; exact instr.wf.TRAP)
        (hst hrs)
      simpa using this
    | cons c cs =>
      have hc : c ∈ rs := by simp [hrs]
      refine ⟨z, vals.map val.to_instr ++ [.CONST t c], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by
        intro v hv; simp at hv; subst hv; exact instr.wf.CONST (hw c hc)⟩⟩
      have := step_ctxt (is1 := []) hz hvals hw3 (by simp) hz
        (by intro v hv; simp at hv; subst hv; exact instr.wf.CONST (hw c hc)) (hsv c hc (hw c hc))
      simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨c1', c2', rs', rfl, rfl, hr', hres⟩ := base_binop hb'
    obtain ⟨rfl, e2, e3⟩ := snoc2_inv hV
    simp at e2 e3; subst e2; subst e3
    rw [hr] at hr'; injection hr' with hr'; subst hr'
    refine ⟨keep_refl _, ?_⟩
    rcases hres with ⟨c, hc, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hk c hc
    · simpa using ht rfl

/-- 이항 연산 (엘라보레이터 꼴) -/
theorem wp_binop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {op : binop_ t} {c1 c2 : num_ t} {rs : List (num_ t)}
    (hops : V.drop (V.length - 2) = [.CONST t c1, .CONST t c2])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : «$binop_» t op c1 c2 = some rs) (hw : ∀ c ∈ rs, num_.wf t c)
    (hk : ∀ c ∈ rs, WPK R Φ z (V.take (V.length - 2) ++ [.CONST t c] ++ rest))
    (ht : rs = [] → WPK R Φ z (V.take (V.length - 2) ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.BINOP t op] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 2)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  have hops' : ∀ v ∈ [instr.CONST t c1, instr.CONST t c2], instr.wf v := by
    rw [← hops]; intro v hv; exact hV v (List.mem_of_mem_drop hv)
  have h1 : num_.wf t c1 := by have := hops' (.CONST t c1) (by simp); cases this; assumption
  have h2 : num_.wf t c2 := by have := hops' (.CONST t c2) (by simp); cases this; assumption
  rw [e, e2]
  have := wp_binop (Φ := Φ) (op := op) hz hvals hrest h1 h2 hr hw (by rw [← e2]; exact hk) (by rw [← e2]; exact ht)
  simpa using this

theorem bind_eq1 {α : Type} {o : Option α} {c : α} {d : ∀ v : α, Decidable (c = v)}
    (h : ((o >>= fun v1 => some v1) >>= fun v => some (@decide (c = v) (d v))) = some true) : o = some c := by
  cases o with
  | none => simp [bind, Option.bind] at h
  | some r => simp only [bind, Option.bind, Option.some.injEq] at h; rw [of_decide_eq_true h]

/-- 비교의 기본 스텝: 결과는 `$relop_`가 정하는 `i32` 하나. -/
theorem base_relop {t : numtype} {op : relop_ t} {z z' : state} {V2 l'' : List instr}
    (hb : BaseOf (.RELOP t op) (.«%;%» z (V2 ++ [.RELOP t op])) (.«%;%» z' l'')) :
    ∃ c1 c2 c, V2 = [.CONST t c1, .CONST t c2] ∧ z' = z ∧ «$relop_» t op c1 c2 = some c ∧
      l'' = [.CONST .I32 c] := by
  change «Base.RELOP» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.RELOP t op]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                have hlast := congrArg List.getLast? e2; simp at hlast; obtain ⟨rfl, hop⟩ := hlast
                subst hop
                obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
                exact ⟨_, _, _, rfl, rfl, bind_eq1 ‹_›, rfl⟩)

theorem step_relop {t : numtype} {op : relop_ t} {c1 c2 : num_ t} {c : num_ .I32} {z : state}
    (hz : state.wf z) (h1 : num_.wf t c1) (h2 : num_.wf t c2) (hr : «$relop_» t op c1 c2 = some c)
    (hw : num_.wf .I32 c) :
    Step (.«%;%» z [.CONST t c1, .CONST t c2, .RELOP t op]) (.«%;%» z [.CONST .I32 c]) := by
  have hw3 := wf3 (j := .RELOP t op) h1 h2 instr.wf.RELOP
  have hwc : ∀ v ∈ [instr.CONST .I32 c], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.CONST hw
  cases t
  all_goals exact Step.pure hz hw3 hwc (by
    first
      | exact Step_pure.relop_I32 h1 h2 hw (by simp [hr, bind, Option.bind])
      | exact Step_pure.relop_I64 h1 h2 hw (by simp [hr, bind, Option.bind])
      | exact Step_pure.relop_F32 h1 h2 hw (by simp [hr, bind, Option.bind])
      | exact Step_pure.relop_F64 h1 h2 hw (by simp [hr, bind, Option.bind]))

theorem wp_relop {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {t : numtype} {op : relop_ t} {c1 c2 : num_ t} {c : num_ .I32}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (h1 : num_.wf t c1) (h2 : num_.wf t c2) (hr : «$relop_» t op c1 c2 = some c) (hw : num_.wf .I32 c)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 c] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST t c1, .CONST t c2] ++ [.RELOP t op] ++ rest) := by
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact instr.wf.CONST h1
      · exact instr.wf.CONST h2⟩) rfl (by simp) (by simp)
    instr.wf.RELOP hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.CONST .I32 c], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by
      intro v hv; simp at hv; subst hv; exact instr.wf.CONST hw⟩⟩
    have := step_ctxt (is1 := []) hz hvals (wf3 (j := .RELOP t op) h1 h2 instr.wf.RELOP) (by simp) hz
      (by intro v hv; simp at hv; subst hv; exact instr.wf.CONST hw) (step_relop hz h1 h2 hr hw)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨c1', c2', c', rfl, rfl, hr', rfl⟩ := base_relop hb'
    obtain ⟨rfl, e2, e3⟩ := snoc2_inv hV
    simp at e2 e3; subst e2; subst e3
    rw [hr] at hr'; injection hr' with hr'; subst hr'
    exact ⟨keep_refl _, by simpa using hk⟩

theorem wp_relop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {op : relop_ t} {c1 c2 : num_ t} {c : num_ .I32}
    (hops : V.drop (V.length - 2) = [.CONST t c1, .CONST t c2])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : «$relop_» t op c1 c2 = some c) (hw : num_.wf .I32 c)
    (hk : WPK R Φ z (V.take (V.length - 2) ++ [.CONST .I32 c] ++ rest)) :
    WPK R Φ z (V ++ [.RELOP t op] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 2)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  have hops' : ∀ v ∈ [instr.CONST t c1, instr.CONST t c2], instr.wf v := by
    rw [← hops]; intro v hv; exact hV v (List.mem_of_mem_drop hv)
  have h1 : num_.wf t c1 := by have := hops' (.CONST t c1) (by simp); cases this; assumption
  have h2 : num_.wf t c2 := by have := hops' (.CONST t c2) (by simp); cases this; assumption
  rw [e, e2]
  have := wp_relop (Φ := Φ) (op := op) hz hvals hrest h1 h2 hr hw (by rw [← e2]; exact hk)
  simpa using this


/-- 결과를 자연수로 받는 꼴: 결과의 비트 폭 표기가 산술 규칙과 같아진다(`32`가 아니라 `$sizenn I32`) -/
theorem wp_relop_n {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {op : relop_ t} {c1 c2 : num_ t} {n : Nat}
    (hops : V.drop (V.length - 2) = [.CONST t c1, .CONST t c2])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : «$relop_» t op c1 c2 = some (uN.«%» n)) (hw : num_.wf .I32 (uN.«%» n))
    (hk : WPK R Φ z (V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» n)] ++ rest)) :
    WPK R Φ z (V ++ [.RELOP t op] ++ rest) :=
  wp_relop_e (c := uN.«%» n) hops hz hVa hV hrest hr hw hk

/-! ## 지역 변수 -/

theorem with_local_eq {z z' : state} {x : idx} {v : val} (h : «$with_local» z x v = some z') :
    ∃ ls, listModify («$fof» z).LOCALS (match x with | uN.«%» x0 => x0) (fun _ => some (some v)) = some ls ∧
      z' = .«%;%» («$sof» z) { «$fof» z with LOCALS := ls } := by
  unfold «$with_local» at h
  cases hm : listModify («$fof» z).LOCALS (match x with | uN.«%» x0 => x0) (fun _ => some (some v)) with
  | none => simp [hm, bind, Option.bind] at h
  | some ls =>
    simp [hm, bind, Option.bind] at h
    exact ⟨ls, rfl, h.symm⟩

theorem with_local_sof {z z' : state} {x : idx} {v : val} (h : «$with_local» z x v = some z') :
    «$sof» z' = «$sof» z := by
  obtain ⟨ls, -, rfl⟩ := with_local_eq h; rfl

theorem with_local_wf {z z' : state} {x : idx} {v : val} (hz : state.wf z) (hv : val.wf v)
    (h : «$with_local» z x v = some z') : state.wf z' := by
  obtain ⟨ls, hm, rfl⟩ := with_local_eq h
  cases hz with
  | «%;%» hs hf =>
    rename_i S F
    refine state.wf.«%;%» hs ?_
    cases hf with
    | mk hl hmod =>
      refine frame.wf.mk ?_ hmod
      unfold listModify at hm
      split at hm
      · cases hm
      · simp at hm; subst hm
        intro o ho w hw; subst hw
        rcases List.mem_or_eq_of_mem_set ho with ho | ho
        · exact hl _ ho w rfl
        · simp at ho; subst ho; exact hv

theorem base_local_set {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.«LOCAL.SET» x) (.«%;%» z (V2 ++ [.«LOCAL.SET» x])) (.«%;%» z' l'')) :
    ∃ v, V2 = [val.to_instr v] ∧ «$with_local» z x v = some z' ∧ l'' = [] := by
  change «Base.LOCAL.SET» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«LOCAL.SET» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | @«s_local.set» z0 v x0 v4 h1 h2 h3 h4 =>
    injection hc with e1 e2; subst e1; subst hc'
    obtain ⟨rfl, e3⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
    simp at e3; subst e3
    revert h1
    cases hw : «$with_local» z x v with
    | none => simp [bind, Option.bind]
    | some zz =>
      intro h1
      simp [bind, Option.bind] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨v, rfl, hw, rfl⟩

theorem wp_local_set {Φ : state → List instr → Prop} {z z' : state} {vals : List val} {rest : List instr}
    {x : idx} {v : val} (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v) (hl : «$with_local» z x v = some z')
    (hk : WPK R Φ z' (vals.map val.to_instr ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v] ++ [.«LOCAL.SET» x] ++ rest) := by
  have wv : instr.wf (val.to_instr v) := wfL_vals (vals := [v]) (by simpa using hv) _ (by simp)
  have hz' := with_local_wf hz hv hl
  have e : vals.map val.to_instr ++ [val.to_instr v] = (vals ++ [v]).map val.to_instr := by simp
  rw [e]
  have hvals' : ∀ w ∈ vals ++ [v], val.wf w := by
    intro w hw; simp at hw; rcases hw with hw | rfl
    · exact hvals w hw
    · exact hv
  refine wp_base hz (allVal_map _) (wfL_vals hvals') rfl (by simp) (by simp) (instr.wf.«LOCAL.SET» hx) hrest ?_ ?_
  · refine ⟨z', vals.map val.to_instr, ?_, hz', wfL_vals hvals⟩
    have hs : Step (.«%;%» z [val.to_instr v, .«LOCAL.SET» x]) (.«%;%» z' []) :=
      «Base.LOCAL.SET.sound» (.«s_local.set» (by simp [hl, bind, Option.bind]) hz hv hx)
    have := step_ctxt (is1 := []) hz hvals (by simp [wv, instr.wf.«LOCAL.SET» hx]) (by simp) hz' (by simp) hs
    simpa using this
  · intro W V2 z'' l'' hV hb'
    obtain ⟨v', rfl, hl', rfl⟩ := base_local_set hb'
    have e2 : W ++ [val.to_instr v'] = vals.map val.to_instr ++ [val.to_instr v] := by simpa using hV.symm
    obtain ⟨rfl, e3⟩ := snoc_inv e2
    obtain rfl := to_instr_inj e3
    rw [hl] at hl'; injection hl' with hl'; subst hl'
    exact ⟨Or.inl (with_local_sof hl), by simpa using hk⟩

theorem base_local_tee {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.«LOCAL.TEE» x) (.«%;%» z (V2 ++ [.«LOCAL.TEE» x])) (.«%;%» z' l'')) :
    ∃ v, V2 = [val.to_instr v] ∧ z' = z ∧ l'' = [val.to_instr v, val.to_instr v, .«LOCAL.SET» x] := by
  change «Base.LOCAL.TEE» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«LOCAL.TEE» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | @«p_local.tee» v x0 zB h1 h2 h3 w1 w2 =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
    obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
    simp at e5; subst e5
    exact ⟨v, rfl, rfl, rfl⟩

theorem wp_local_tee {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {x : idx} {v : val} (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v, val.to_instr v, .«LOCAL.SET» x] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v] ++ [.«LOCAL.TEE» x] ++ rest) := by
  have wv : instr.wf (val.to_instr v) := wfL_vals (vals := [v]) (by simpa using hv) _ (by simp)
  have e : vals.map val.to_instr ++ [val.to_instr v] = (vals ++ [v]).map val.to_instr := by simp
  have hvals' : ∀ w ∈ vals ++ [v], val.wf w := by
    intro w hw; simp at hw; rcases hw with hw | rfl
    · exact hvals w hw
    · exact hv
  have hw2 : ∀ w ∈ [val.to_instr v, val.to_instr v, instr.«LOCAL.SET» x], instr.wf w := by
    intro w hw; simp at hw; rcases hw with rfl | rfl
    · exact wv
    · exact instr.wf.«LOCAL.SET» hx
  rw [e]
  refine wp_base hz (allVal_map _) (wfL_vals hvals') rfl (by simp) (by simp) (instr.wf.«LOCAL.TEE» hx) hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [val.to_instr v, val.to_instr v, .«LOCAL.SET» x], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hw2⟩⟩
    have hs : Step (.«%;%» z [val.to_instr v, .«LOCAL.TEE» x])
        (.«%;%» z [val.to_instr v, val.to_instr v, .«LOCAL.SET» x]) :=
      «Base.LOCAL.TEE.sound» (.«p_local.tee» hv hx hz (by simp [wv, instr.wf.«LOCAL.TEE» hx]) hw2)
    have := step_ctxt (is1 := []) hz hvals (by simp [wv, instr.wf.«LOCAL.TEE» hx]) (by simp) hz hw2 hs
    simpa using this
  · intro W V2 z'' l'' hV hb'
    obtain ⟨v', rfl, rfl, rfl⟩ := base_local_tee hb'
    have e2 : W ++ [val.to_instr v'] = vals.map val.to_instr ++ [val.to_instr v] := by simpa using hV.symm
    obtain ⟨rfl, e3⟩ := snoc_inv e2
    obtain rfl := to_instr_inj e3
    exact ⟨keep_refl _, by simpa using hk⟩

/-- `select`: 조건 `n`이 0이 아니면 첫째, 0이면 둘째 값 -/
theorem base_select {z z' : state} {a : Option (List valtype)} {V2 l'' : List instr}
    (hb : BaseOf (.SELECT a) (.«%;%» z (V2 ++ [.SELECT a])) (.«%;%» z' l'')) :
    ∃ v1 v2 n, V2 = [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)] ∧ z' = z ∧
      ((n ≠ 0 ∧ l'' = [val.to_instr v1]) ∨ (n = 0 ∧ l'' = [val.to_instr v2])) := by
  change «Base.SELECT» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.SELECT a]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | @«p_select-true» v1 v2 c tq zB h1 h2 h3 h4 h5 h6 w1 w2 =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2)
    obtain ⟨n⟩ := c
    exact ⟨v1, v2, n, rfl, rfl, Or.inl ⟨by simpa using h5, rfl⟩⟩
  | @«p_select-false» v1 v2 c tq zB h1 h2 h3 h4 h5 h6 w1 w2 =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2)
    obtain ⟨n⟩ := c
    exact ⟨v1, v2, n, rfl, rfl, Or.inr ⟨by simpa using h5, rfl⟩⟩

theorem wp_select {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {a : Option (List valtype)} {v1 v2 : val} {n : Nat}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hv1 : val.wf v1) (hv2 : val.wf v2) (hn : n < 2^32)
    (hk1 : n ≠ 0 → WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v1] ++ rest))
    (hk2 : n = 0 → WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v2] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)] ++
      [.SELECT a] ++ rest) := by
  have wv1 : instr.wf (val.to_instr v1) := wfL_vals (vals := [v1]) (by simpa using hv1) _ (by simp)
  have wv2 : instr.wf (val.to_instr v2) := wfL_vals (vals := [v2]) (by simpa using hv2) _ (by simp)
  have hc : num_.wf .I32 (uN.«%» n) := u32wf n hn
  have hvc : val.wf (.CONST .I32 (uN.«%» n)) := val.wf.CONST hc
  have e : vals.map val.to_instr ++ [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)] =
      (vals ++ [v1, v2, .CONST .I32 (uN.«%» n)]).map val.to_instr := by simp [val.to_instr]
  have hvals' : ∀ w ∈ vals ++ [v1, v2, .CONST .I32 (uN.«%» n)], val.wf w := by
    intro w hw; simp at hw; rcases hw with hw | rfl | rfl | rfl
    · exact hvals w hw
    · exact hv1
    · exact hv2
    · exact hvc
  have hw4 : ∀ w ∈ [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n), instr.SELECT a], instr.wf w := by
    intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl
    · exact wv1
    · exact wv2
    · exact instr.wf.CONST hc
    · exact ha
  have hta : ∀ v1, a = some v1 → ∀ v2 ∈ v1, valtype.wf v2 := by cases ha; assumption
  have hsel : instr.SELECT a = instr.SELECT (Option.map (fun t => t) a) := by simp
  rw [e]
  refine wp_base hz (allVal_map _) (wfL_vals hvals') rfl (by simp) (by simp) ha hrest ?_ ?_
  · by_cases h0 : n = 0
    · refine ⟨z, vals.map val.to_instr ++ [val.to_instr v2], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wv2]⟩⟩
      have hs : Step (.«%;%» z [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n), .SELECT a])
          (.«%;%» z [val.to_instr v2]) := by
        rw [hsel]
        exact «Base.SELECT.sound» (.«p_select-false» hv1 hv2 hc hta (by simp [h0]) hz (by rw [← hsel]; exact hw4) (by simp [wv2]))
      have := step_ctxt (is1 := []) hz hvals hw4 (by simp) hz (by simp [wv2]) hs
      simpa [val.to_instr] using this
    · refine ⟨z, vals.map val.to_instr ++ [val.to_instr v1], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wv1]⟩⟩
      have hs : Step (.«%;%» z [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n), .SELECT a])
          (.«%;%» z [val.to_instr v1]) := by
        rw [hsel]
        exact «Base.SELECT.sound» (.«p_select-true» hv1 hv2 hc hta (by simp [h0]) hz (by rw [← hsel]; exact hw4) (by simp [wv1]))
      have := step_ctxt (is1 := []) hz hvals hw4 (by simp) hz (by simp [wv1]) hs
      simpa [val.to_instr] using this
  · intro W V2 z'' l'' hV hb'
    obtain ⟨v1', v2', n', rfl, rfl, hres⟩ := base_select hb'
    have e2 : W ++ [val.to_instr v1', val.to_instr v2', .CONST .I32 (uN.«%» n')] =
        vals.map val.to_instr ++ [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)] := by
      simpa [val.to_instr] using hV.symm
    obtain ⟨rfl, e3⟩ := List.append_inj' e2 (by simp)
    simp only [List.cons.injEq, instr.CONST.injEq, heq_eq_eq, uN.«%».injEq, and_true, true_and] at e3
    obtain ⟨e4, e5, rfl⟩ := e3
    obtain rfl := to_instr_inj e4; obtain rfl := to_instr_inj e5
    refine ⟨keep_refl _, ?_⟩
    rcases hres with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · simpa using hk1 h0
    · simpa using hk2 h0

/-! ## 엘라보레이터 꼴 -/

/-- 값 목록 꼴 규칙을 엘라보레이터 꼴로 올린다: `V`의 끝 `k`개가 `ops`이면 나머지는 값 목록이다. -/
theorem e_lift {P : List instr → Prop} {V ops : List instr} {k : Nat}
    (hops : V.drop (V.length - k) = ops) (hVa : AllVal V) (hV : WfL V)
    (h : ∀ vals : List val, (∀ v ∈ vals, val.wf v) → V.take (V.length - k) = vals.map val.to_instr →
      P (vals.map val.to_instr ++ ops)) : P V := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - k)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  rw [e, e2]; exact h vals hvals e2

theorem wp_local_get_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : idx} {v : val}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v) (hl : «$local» z x = some (some v))
    (hk : WPK R Φ z (V ++ [val.to_instr v] ++ rest)) :
    WPK R Φ z (V ++ [.«LOCAL.GET» x] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  exact wp_local_get (R := R) (Φ := Φ) hz hvals hrest hx hv hl hk

theorem wp_local_set_e {Φ : state → List instr → Prop} {z z' : state} {V rest : List instr} {x : idx} {v : val}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v) (hl : «$with_local» z x v = some z')
    (hk : WPK R Φ z' (V.take (V.length - 1) ++ rest)) :
    WPK R Φ z (V ++ [.«LOCAL.SET» x] ++ rest) := by
  have := e_lift (P := fun W => W.take (W.length - 1) = V.take (V.length - 1) → WPK R Φ z (W ++ [.«LOCAL.SET» x] ++ rest))
    hops hVa hV (fun vals hvals e he => by
      have hk' : WPK R Φ z' (vals.map val.to_instr ++ rest) := by
        have : (vals.map val.to_instr ++ [val.to_instr v]).take ((vals.map val.to_instr ++ [val.to_instr v]).length - 1) =
            vals.map val.to_instr := by simp
        rw [← this, he]; exact hk
      simpa using wp_local_set (R := R) (Φ := Φ) hz hvals hrest hx hv hl hk')
  exact this rfl

theorem wp_local_tee_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : idx} {v : val}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [val.to_instr v, val.to_instr v, .«LOCAL.SET» x] ++ rest)) :
    WPK R Φ z (V ++ [.«LOCAL.TEE» x] ++ rest) := by
  have := e_lift (P := fun W => W.take (W.length - 1) = V.take (V.length - 1) → WPK R Φ z (W ++ [.«LOCAL.TEE» x] ++ rest))
    hops hVa hV (fun vals hvals e he => by
      have hk' : WPK R Φ z (vals.map val.to_instr ++ [val.to_instr v, val.to_instr v, .«LOCAL.SET» x] ++ rest) := by
        have : (vals.map val.to_instr ++ [val.to_instr v]).take ((vals.map val.to_instr ++ [val.to_instr v]).length - 1) =
            vals.map val.to_instr := by simp
        rw [← this, he]; exact hk
      simpa using wp_local_tee (R := R) (Φ := Φ) hz hvals hrest hx hv hk')
  exact this rfl

theorem wp_select_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {a : Option (List valtype)} {v1 v2 : val} {n : Nat}
    (hops : V.drop (V.length - 3) = [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hv1 : val.wf v1) (hv2 : val.wf v2) (hn : n < 2^32)
    (hk1 : n ≠ 0 → WPK R Φ z (V.take (V.length - 3) ++ [val.to_instr v1] ++ rest))
    (hk2 : n = 0 → WPK R Φ z (V.take (V.length - 3) ++ [val.to_instr v2] ++ rest)) :
    WPK R Φ z (V ++ [.SELECT a] ++ rest) := by
  have := e_lift (P := fun W => W.take (W.length - 3) = V.take (V.length - 3) → WPK R Φ z (W ++ [.SELECT a] ++ rest))
    hops hVa hV (fun vals hvals e he => by
      have ht : (vals.map val.to_instr ++ [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)]).take
          ((vals.map val.to_instr ++ [val.to_instr v1, val.to_instr v2, .CONST .I32 (uN.«%» n)]).length - 3) =
          vals.map val.to_instr := by simp
      rw [ht] at he
      simpa using wp_select (R := R) (Φ := Φ) hz hvals hrest ha hv1 hv2 hn
        (fun h => by rw [he]; exact hk1 h) (fun h => by rw [he]; exact hk2 h))
  exact this rfl

/-- 틀이 리터럴일 때 `local.set`의 결과 -/
theorem with_local_lit {S : store} {ls : List (Option val)} {m : moduleinst} {k : Nat} {v : val}
    (hk : k < ls.length) :
    «$with_local» (.«%;%» S ⟨ls, m⟩) (uN.«%» k) v = some (.«%;%» S ⟨ls.set k (some v), m⟩) := by
  simp [«$with_local», listModify, «$fof», «$sof», «$frame», «$store», bind, Option.bind,
    List.getElem?_eq_getElem hk]

/-- `local.set` (틀이 리터럴인 엘라보레이터 꼴): 다음 상태의 적격성을 넘겨준다. -/
theorem wp_local_set_l {Φ : state → List instr → Prop} {S : store} {ls : List (Option val)} {m : moduleinst}
    {V rest : List instr} {k : Nat} {v : val}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf (uN.«%» k)) (hv : val.wf v) (hlt : k < ls.length)
    (hk : state.wf (.«%;%» S ⟨ls.set k (some v), m⟩) →
      WPK R Φ (.«%;%» S ⟨ls.set k (some v), m⟩) (V.take (V.length - 1) ++ rest)) :
    WPK R Φ (.«%;%» S ⟨ls, m⟩) (V ++ [.«LOCAL.SET» (uN.«%» k)] ++ rest) :=
  wp_local_set_e hops hz hVa hV hrest hx hv (with_local_lit hlt)
    (hk (with_local_wf hz hv (with_local_lit hlt)))

/-- `select` (두 i32 값): 갈래를 나누지 않고 값 안의 조건식으로 둔다(SSA의 φ). -/
theorem wp_select_i32_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {a : Option (List valtype)} {p q n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» q), .CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hp : p < 2^32) (hq : q < 2^32) (hn : n < 2^32)
    (hk : WPK R Φ z (V.take (V.length - 3) ++ [.CONST .I32 (uN.«%» (if n ≠ 0 then p else q))] ++ rest)) :
    WPK R Φ z (V ++ [.SELECT a] ++ rest) :=
  wp_select_e (v1 := .CONST .I32 (uN.«%» p)) (v2 := .CONST .I32 (uN.«%» q)) hops hz hVa hV hrest ha
    (val.wf.CONST (u32wf p hp)) (val.wf.CONST (u32wf q hq)) hn
    (fun h => by simpa [h, val.to_instr] using hk) (fun h => by simpa [h, val.to_instr] using hk)

theorem wp_select_n_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {a : Option (List valtype)} {t : numtype} {p q : num_ t} {n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST t p, .CONST t q, .CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hp : num_.wf t p) (hq : num_.wf t q) (hn : n < 2^32)
    (hk : num_.wf t (if n ≠ 0 then p else q) → WPK R Φ z (V.take (V.length - 3) ++ [.CONST t (if n ≠ 0 then p else q)] ++ rest)) :
    WPK R Φ z (V ++ [.SELECT a] ++ rest) :=
  wp_select_e (v1 := .CONST t p) (v2 := .CONST t q) hops hz hVa hV hrest ha
    (val.wf.CONST hp) (val.wf.CONST hq) hn
    (fun h => by have hk := hk (by simpa [h] using hp); simpa [h, val.to_instr] using hk) (fun h => by have hk := hk (by simpa [h] using hq); simpa [h, val.to_instr] using hk)

theorem wp_select_v_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {a : Option (List valtype)} {p q : vec_ .V128} {n : Nat}
    (hops : V.drop (V.length - 3) = [.VCONST .V128 p, .VCONST .V128 q, .CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hp : vec_.wf .V128 p) (hq : vec_.wf .V128 q) (hn : n < 2^32)
    (hk : vec_.wf .V128 (if n ≠ 0 then p else q) → WPK R Φ z (V.take (V.length - 3) ++ [.VCONST .V128 (if n ≠ 0 then p else q)] ++ rest)) :
    WPK R Φ z (V ++ [.SELECT a] ++ rest) :=
  wp_select_e (v1 := .VCONST .V128 p) (v2 := .VCONST .V128 q) hops hz hVa hV hrest ha
    (val.wf.VCONST hp) (val.wf.VCONST hq) hn
    (fun h => by have hk := hk (by simpa [h] using hp); simpa [h, val.to_instr] using hk) (fun h => by have hk := hk (by simpa [h] using hq); simpa [h, val.to_instr] using hk)

theorem ref_to_val_instr' (r : ref) : (ref.to_val r).to_instr = ref.to_instr r := by cases r <;> rfl
theorem ref_val_wf' {r : ref} (h : ref.wf r) : val.wf (ref.to_val r) := by
  cases h <;> first | (constructor; assumption) | constructor

theorem wp_select_r_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {a : Option (List valtype)} {p q : ref} {n : Nat}
    (hops : V.drop (V.length - 3) = [ref.to_instr p, ref.to_instr q, .CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hp : ref.wf p) (hq : ref.wf q) (hn : n < 2^32)
    (hk : ref.wf (if n ≠ 0 then p else q) → WPK R Φ z (V.take (V.length - 3) ++ [ref.to_instr (if n ≠ 0 then p else q)] ++ rest)) :
    WPK R Φ z (V ++ [.SELECT a] ++ rest) :=
  wp_select_e (v1 := ref.to_val p) (v2 := ref.to_val q) (by rw [hops]; simp only [ref_to_val_instr']) hz hVa hV hrest ha
    (ref_val_wf' hp) (ref_val_wf' hq) hn
    (fun h => by have hk := hk (by simpa [h] using hp); simpa [h, ref_to_val_instr'] using hk) (fun h => by have hk := hk (by simpa [h] using hq); simpa [h, ref_to_val_instr'] using hk)

end
end Jeongbon.Rules
