import Jeongbon.Logic.Escape
import Jeongbon.Rules.Num

/-!
# 엘라보레이터용 규칙 모양 (무신뢰, design.md 8.8)

엘라보레이터는 구체적인 명령 목록 위에서 규칙을 `apply`로 고른다. 목록 패턴(`ws.map val.to_instr ++ …`)은
구체 목록과 단일화되지 않으므로, 엘라보레이터용 규칙은 목록을 계산 가능한 함수로 가리킨다.
- 첫 값 아닌 명령: `splitNV l = some (V, i, r)` (가정은 `rfl` 한 번으로 메타변수가 채워진다)
- 피연산자 `k`개: `V.drop (V.length - k) = [...]`, 남은 값은 `V.take (V.length - k)`
- 값들: 명령 목록 `W`와 `W.all isValI = true`
-/

namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

def splitNV : List instr → Option (List instr × instr × List instr)
  | [] => none
  | i :: r => if isValI i then (splitNV r).map (fun p => (i :: p.1, p.2.1, p.2.2)) else some ([], i, r)

theorem splitNV_spec : ∀ {l W r : List instr} {j : instr}, splitNV l = some (W, j, r) →
    l = W ++ j :: r ∧ AllVal W ∧ isValI j = false
  | [], _, _, _, h => by simp [splitNV] at h
  | i :: l, W, r, j, h => by
    unfold splitNV at h
    by_cases hi : isValI i
    · simp only [hi, ite_true, Option.map_eq_some_iff] at h
      obtain ⟨⟨W', j', r'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      obtain ⟨rfl, h3, h4⟩ := splitNV_spec h1
      refine ⟨rfl, ?_, h4⟩
      intro v hv; simp at hv; rcases hv with rfl | hv; exact hi; exact h3 v hv
    · simp only [hi, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, by simp [AllVal], by simpa using hi⟩

theorem allVal_of_all {W : List instr} (h : W.all isValI = true) : AllVal W := by
  intro v hv; exact List.all_eq_true.mp h v hv

theorem take_drop_eq {V ops : List instr} {k : Nat} (h : V.drop (V.length - k) = ops) :
    V = V.take (V.length - k) ++ ops := by rw [← h]; simp

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 첫 값 아닌 명령에서 목록을 쪼갠다. -/
theorem wp_split {Φ : state → List instr → Prop} {z : state} {l V rest : List instr} {i : instr}
    (hs : splitNV l = some (V, i, rest)) (hk : WPK R Φ z (V ++ [i] ++ rest)) : WPK R Φ z l := by
  obtain ⟨rfl, -, -⟩ := splitNV_spec hs; simpa using hk

theorem wfL_take {V : List instr} (h : WfL V) (k : Nat) : WfL (V.take k) :=
  fun v hv => h v (List.mem_of_mem_take hv)

theorem wp_add32_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {a b : Nat}
    (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» a), .CONST .I32 (uN.«%» b)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (ha : a < 2^32) (hb : b < 2^32)
    (hk : WPK R Φ z (V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» ((a + b) % 2^32))] ++ rest)) :
    WPK R Φ z (V ++ [.BINOP .I32 binop_.inst0.ADD] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 2)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  rw [e, e2]
  have := wp_add32 (Φ := Φ) hz hvals hrest ha hb (by rw [← e2]; exact hk)
  simpa using this

/-- 블록: 블록 타입 `t1 → t2`, 매개변수는 `V`의 끝 `|t1|`개 -/
theorem wp_block_e {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr}
    {bt : blocktype} {t1 t2 : List valtype}
    (hty : «$blocktype_» z bt = some (instrtype.«%->_%%» (list.«%» t1) [] (list.«%» t2)))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hbt : blocktype.wf bt) (hins : WfL instrs) (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t)
    (hl1 : t1.length < 2^32) (hl2 : t2.length < 2^32) (hlen : t1.length ≤ V.length)
    (hk : WPK R Φ z (V.take (V.length - t1.length) ++
      [.«LABEL_%{%}%» t2.length [] (V.drop (V.length - t1.length) ++ instrs)] ++ rest)) :
    WPK R Φ z (V ++ [.BLOCK bt instrs] ++ rest) := by
  have e : V = V.take (V.length - t1.length) ++ V.drop (V.length - t1.length) := by simp
  have hVa1 : AllVal (V.take (V.length - t1.length)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  have hVa2 : AllVal (V.drop (V.length - t1.length)) := fun v hv => hVa v (List.mem_of_mem_drop hv)
  have hV2 : WfL (V.drop (V.length - t1.length)) := fun v hv => hV v (List.mem_of_mem_drop hv)
  obtain ⟨vs, e2, hvs⟩ := vals_of_allVal hVa2 hV2
  have hl : vs.length = t1.length := by
    have := congrArg List.length e2; simp at this; omega
  rw [e, e2]
  rw [e2] at hk
  exact wp_block hz hVa1 (wfL_take hV _) hrest hvs hbt hins ht1 ht2 hty hl1 hl2 hl hk

theorem wp_loop_e {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr}
    {bt : blocktype} {t1 t2 : List valtype}
    (hty : «$blocktype_» z bt = some (instrtype.«%->_%%» (list.«%» t1) [] (list.«%» t2)))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hbt : blocktype.wf bt) (hins : WfL instrs) (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t)
    (hl1 : t1.length < 2^32) (hl2 : t2.length < 2^32) (hlen : t1.length ≤ V.length)
    (hk : WPK R Φ z (V.take (V.length - t1.length) ++
      [.«LABEL_%{%}%» t1.length [.LOOP bt instrs] (V.drop (V.length - t1.length) ++ instrs)] ++ rest)) :
    WPK R Φ z (V ++ [.LOOP bt instrs] ++ rest) := by
  have e : V = V.take (V.length - t1.length) ++ V.drop (V.length - t1.length) := by simp
  have hVa1 : AllVal (V.take (V.length - t1.length)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  have hVa2 : AllVal (V.drop (V.length - t1.length)) := fun v hv => hVa v (List.mem_of_mem_drop hv)
  have hV2 : WfL (V.drop (V.length - t1.length)) := fun v hv => hV v (List.mem_of_mem_drop hv)
  obtain ⟨vs, e2, hvs⟩ := vals_of_allVal hVa2 hV2
  have hl : vs.length = t1.length := by
    have := congrArg List.length e2; simp at this; omega
  rw [e, e2]
  rw [e2] at hk
  exact wp_loop hz hVa1 (wfL_take hV _) hrest hvs hbt hins ht1 ht2 hty hl1 hl2 hl hk

/-- 바깥으로 벗어나는 명령 -/
def isEsc : instr → Bool
  | .BR _ | .RETURN | .RETURN_CALL_REF _ | .TRAP | .THROW_REF => true
  | _ => false

/-- 아직 갈 수 있는 몸체: 값 아닌 명령이 있고, 그것이 벗어나는 명령이 아니다. -/
def liveB (l : List instr) : Bool :=
  match splitNV l with
  | some (_, j, _) => !isEsc j
  | none => false

/-- 레이블(연속 전달형): 몸체를 실행하고, 그 결과에서 바깥 목표로 이어 간다.
`hlive`는 엘라보레이터의 길잡이일 뿐이다(끝난 몸체에 다시 쓰지 않게). -/
theorem wp_label_e {Φ : state → List instr → Prop} {z : state} {V rest c body : List instr} {k : n}
    (_hlive : liveB body = true) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (h : WPK R (fun z' b' => WPK R Φ z' (V ++ [.«LABEL_%{%}%» k c b'] ++ rest)) z body) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c body] ++ rest) :=
  wp_label hVa hV hrest hc (fun _ _ h => h) h

theorem wp_label_vals_e {Φ : state → List instr → Prop} {z : state} {V rest c B : List instr} {k : n}
    (hB : B.all isValI = true) (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : WfL c) (hBw : WfL B) (hk : WPK R Φ z (V ++ B ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) := by
  obtain ⟨vs, rfl, hvs⟩ := vals_of_allVal (allVal_of_all hB) hBw
  exact wp_label_vals hz hVa hV hrest hc hvs hk

/-- 몸체가 계약 결과 `vs.map val.to_instr` 그대로 끝난 레이블 -/
theorem wp_label_map_e {Φ : state → List instr → Prop} {z : state} {V rest c : List instr} {k : n}
    {vs : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : WfL c) (hvs : ∀ v ∈ vs, val.wf v)
    (hk : WPK R Φ z (V ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c (vs.map val.to_instr)] ++ rest) :=
  wp_label_vals hz hVa hV hrest hc hvs hk

theorem wp_br_zero_e {Φ : state → List instr → Prop} {z : state} {V rest c B W r : List instr} {k : Nat}
    (hs : splitNV B = some (W, .BR (uN.«%» 0), r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (hB : WfL B) (hkW : k ≤ W.length)
    (hk : WPK R Φ z (V ++ W.drop (W.length - k) ++ c ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  have hW : WfL W := fun v hv => hB v (by simp [hv])
  have hr : WfL r := fun v hv => hB v (by simp [hv])
  obtain ⟨ws, e1, hws⟩ := vals_of_allVal (fun v hv => hWa v (List.mem_of_mem_take hv) :
    AllVal (W.take (W.length - k))) (wfL_take hW _)
  obtain ⟨vs, e2, hvs⟩ := vals_of_allVal (fun v hv => hWa v (List.mem_of_mem_drop hv) :
    AllVal (W.drop (W.length - k))) (fun v hv => hW v (List.mem_of_mem_drop hv))
  have e : W = (ws ++ vs).map val.to_instr := by
    rw [List.map_append, ← e1, ← e2]; simp
  have hl : vs.length = k := by
    have hk' : (k : Nat) ≤ W.length := hkW
    have := congrArg List.length e2; simp at this; omega
  rw [e2] at hk
  rw [e]
  exact wp_br_zero hz hVa hV hrest hc hws hvs hr hl hk

theorem wp_br_succ_e {Φ : state → List instr → Prop} {z : state} {V rest c B W r : List instr} {k : n}
    {m : Nat} (hs : splitNV B = some (W, .BR (uN.«%» (m + 1)), r)) (hm : m + 1 < 2^32)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [.BR (uN.«%» m)] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  have hW : WfL W := fun v hv => hB v (by simp [hv])
  have hr : WfL r := fun v hv => hB v (by simp [hv])
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal hWa hW
  exact wp_br_succ hm hz hVa hV hrest hc hws hr hk

theorem wp_return_label_e {Φ : state → List instr → Prop} {z : state} {V rest c B W r : List instr}
    {k : n} (hs : splitNV B = some (W, .RETURN, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [.RETURN] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  have hW : WfL W := fun v hv => hB v (by simp [hv])
  have hr : WfL r := fun v hv => hB v (by simp [hv])
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal hWa hW
  exact wp_return_label hz hVa hV hrest hc hws hr hk

theorem wp_trap_label_e {Φ : state → List instr → Prop} {z : state} {V rest c B W r : List instr}
    {k : n} (hs : splitNV B = some (W, .TRAP, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c) (hB : WfL B)
    (hk : WPK R Φ z (V ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  have hW : WfL W := fun v hv => hB v (by simp [hv])
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal hWa hW
  exact wp_trap_label hz hVa hV hrest hc hk ⟨ws, r, hws, rfl⟩ hB

/-- 피연산자 없이 결과가 정해진 순수 명령의 일반 규칙. 명령별로는 `Base` 뒤집기 `hinv`만 증명한다. -/
theorem wp_fixed0 {Φ : state → List instr → Prop} {z : state} {V rest r : List instr} {i : instr}
    (hp : Step_pure [i] r) (hwi : instr.wf i) (hwr : WfL r) (hi : isValI i = false) (hT : i ≠ .TRAP)
    (hR : i ≠ .THROW_REF)
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') → V2 = [] ∧ z' = z ∧ l'' = r)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hk : WPK R Φ z (V ++ r ++ rest)) (hpl : plainB i = true := by rfl)
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) : WPK R Φ z (V ++ [i] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hw1 : WfL [i] := by simp [WfL]; exact hwi
  refine wp_base hz hVa hV hi hT hR hwi hrest ?_ ?_ hpl hf
  · refine ⟨z, vals.map val.to_instr ++ r, ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, hwr⟩⟩
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hwr (Step.pure hz hw1 hwr hp)
    simpa using this
  · intro W V2 z' l'' hVe hb
    obtain ⟨rfl, rfl, rfl⟩ := hinv V2 z' l'' hb
    simp at hVe; subst hVe; exact ⟨keep_refl _, hk⟩

theorem wp_unreachable_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hk : WPK R Φ z (V ++ [.TRAP] ++ rest)) : WPK R Φ z (V ++ [.UNREACHABLE] ++ rest) := by
  refine wp_fixed0 Step_pure.unreachable instr.wf.UNREACHABLE (by simp [WfL]; exact instr.wf.TRAP)
    rfl (by simp) (by simp) ?_ hz hVa hV hrest hk
  intro V2 z' l'' hb
  change «Base.UNREACHABLE» _ _ at hb
  generalize e1 : config.«%;%» z (V2 ++ [instr.UNREACHABLE]) = c1 at hb
  generalize e2 : config.«%;%» z' l'' = c2 at hb
  cases hb with
  | p_unreachable w1 w2 w3 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3 e5 e6
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e4); exact ⟨rfl, rfl, rfl⟩

theorem wp_nop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hk : WPK R Φ z (V ++ rest)) : WPK R Φ z (V ++ [.NOP] ++ rest) := by
  refine wp_fixed0 (r := []) Step_pure.nop instr.wf.NOP (by simp [WfL])
    rfl (by simp) (by simp) ?_ hz hVa hV hrest (by simpa using hk)
  intro V2 z' l'' hb
  change «Base.NOP» _ _ at hb
  generalize e1 : config.«%;%» z (V2 ++ [instr.NOP]) = c1 at hb
  generalize e2 : config.«%;%» z' l'' = c2 at hb
  cases hb with
  | p_nop w1 w2 w3 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3 e5 e6
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e4); exact ⟨rfl, rfl, rfl⟩

theorem wp_drop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : instr}
    (hops : V.drop (V.length - 1) = [x])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ rest)) : WPK R Φ z (V ++ [.DROP] ++ rest) := by
  have e := take_drop_eq hops
  have hx : x ∈ V := by rw [e]; simp
  obtain ⟨vs, hvs, hwvs⟩ := vals_of_allVal (W := [x]) (by simp [AllVal]; exact hVa x hx)
    (by simp [WfL]; exact hV x hx)
  obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
    cases vs with
    | nil => simp at hvs
    | cons v t => cases t with
      | nil => exact ⟨v, rfl⟩
      | cons _ _ => simp at hvs
  simp at hvs; subst hvs
  have hwv : val.wf v := hwvs v (by simp)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun y hy => hVa y (List.mem_of_mem_take hy) :
    AllVal (V.take (V.length - 1))) (wfL_take hV _)
  have hw1 : WfL [v.to_instr, .DROP] := by simp [WfL]; exact ⟨wf_to_instr hwv, instr.wf.DROP⟩
  rw [e]
  have hVa' : AllVal (V.take (V.length - 1)) := by rw [e2]; exact allVal_map _
  refine wp_base (V := V.take (V.length - 1) ++ [v.to_instr]) hz
    (allVal_append.mpr ⟨hVa', by simp [AllVal]⟩)
    (wfL_append.mpr ⟨wfL_take hV _, by simp [WfL]; exact wf_to_instr hwv⟩) rfl (by simp) (by simp)
    instr.wf.DROP hrest ?_ ?_
  · refine ⟨z, V.take (V.length - 1), ?_, hz, wfL_take hV _⟩
    have h1 := Step.pure hz hw1 (by simp [WfL]) (Step_pure.drop hwv)
    rw [e2]
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz (by simp [WfL]) h1
    simpa using this
  · intro W V2 z' l'' hVe hb
    change «Base.DROP» _ _ at hb
    generalize e3 : config.«%;%» z (V2 ++ [instr.DROP]) = c1 at hb
    generalize e4 : config.«%;%» z' l'' = c2 at hb
    cases hb with
    | @p_drop v' zB w0 w1 w2 w3 =>
      injection e3 with e5 e6; injection e4 with e7 e8; subst e5 e7 e8
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e6)
      obtain ⟨rfl, -⟩ := snoc_inv (show _ = W ++ _ from hVe)
      exact ⟨keep_refl _, by simpa using hk⟩

/-- `br_if`: 조건 값이 기호여도 된다. 두 갈래가 따로 목표로 남는다. -/
theorem wp_br_if_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {c : Nat}
    {l : labelidx} (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» c)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hcw : c < 2^32)
    (hl : labelidx.wf l)
    (hk1 : c ≠ 0 → WPK R Φ z (V.take (V.length - 1) ++ [.BR l] ++ rest))
    (hk0 : c = 0 → WPK R Φ z (V.take (V.length - 1) ++ rest)) :
    WPK R Φ z (V ++ [.BR_IF l] ++ rest) := by
  have e := take_drop_eq hops
  have hwc : num_.wf .I32 (uN.«%» c) := Jeongbon.Rules.u32wf c hcw
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun y hy => hVa y (List.mem_of_mem_take hy) :
    AllVal (V.take (V.length - 1))) (wfL_take hV _)
  have hw1 : WfL [.CONST .I32 (uN.«%» c), .BR_IF l] := by
    simp [WfL]; exact ⟨instr.wf.CONST hwc, instr.wf.BR_IF hl⟩
  have hVa' : AllVal (V.take (V.length - 1)) := by rw [e2]; exact allVal_map _
  rw [e]
  refine wp_base (V := V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» c)]) hz
    (allVal_append.mpr ⟨hVa', by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_take hV _, by simp [WfL]; exact instr.wf.CONST hwc⟩) rfl (by simp) (by simp)
    (instr.wf.BR_IF hl) hrest ?_ ?_
  · by_cases h0 : c = 0
    · refine ⟨z, V.take (V.length - 1), ?_, hz, wfL_take hV _⟩
      have h1 := Step.pure hz hw1 (by simp [WfL]) (Step_pure.«br_if-false» (c := uN.«%» c) hwc hl
        (by simp [h0]))
      rw [e2]
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz (by simp [WfL]) h1
      simpa using this
    · have hb : WfL [instr.BR l] := by simp [WfL]; exact instr.wf.BR hl
      refine ⟨z, V.take (V.length - 1) ++ [.BR l], ?_, hz, wfL_append.mpr ⟨wfL_take hV _, hb⟩⟩
      have h1 := Step.pure hz hw1 hb (Step_pure.«br_if-true» (c := uN.«%» c) hwc hl (by simp [h0]))
      rw [e2]
      have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hb h1
      simpa using this
  · intro W V2 z' l'' hVe hb
    change «Base.BR_IF» _ _ at hb
    generalize e3 : config.«%;%» z (V2 ++ [instr.BR_IF l]) = c1 at hb
    generalize e4 : config.«%;%» z' l'' = c2 at hb
    cases hb with
    | @«p_br_if-true» c' l' zB w0 w1 w2 w3 w4 w5 =>
      injection e3 with e5 e6; injection e4 with e7 e8; subst e5 e7 e8
      obtain ⟨rfl, e9⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e6)
      simp at e9; subst e9
      obtain ⟨rfl, e10⟩ := snoc_inv (show _ = W ++ _ from hVe)
      simp at e10; subst e10
      have := ofDec w2; simp at this
      exact ⟨keep_refl _, by simpa using hk1 this⟩
    | @«p_br_if-false» c' l' zB w0 w1 w2 w3 w4 w5 =>
      injection e3 with e5 e6; injection e4 with e7 e8; subst e5 e7 e8
      obtain ⟨rfl, e9⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e6)
      simp at e9; subst e9
      obtain ⟨rfl, e10⟩ := snoc_inv (show _ = W ++ _ from hVe)
      simp at e10; subst e10
      have := ofDec w2; simp at this
      exact ⟨keep_refl _, by simpa using hk0 this⟩

/-- 절단점 규칙: 척도 `μ`가 줄어드는 불변식 `P`. 엘라보레이터는 한 바퀴를 기호 실행하고,
같은 자리로 돌아오면 귀납 가정으로 닫는다(`wp_ih`). -/
theorem wp_cut {Φ : state → List instr → Prop} {P : state → List instr → Prop}
    {G : state → List instr → List instr} (μ : state → List instr → Nat)
    (step : ∀ z W, P z W → (∀ z' W', P z' W' → μ z' W' < μ z W → WPK R Φ z' (G z' W')) → WPK R Φ z (G z W)) :
    ∀ z W, P z W → WPK R Φ z (G z W) := by
  intro z W hP
  induction h : μ z W using Nat.strongRecOn generalizing z W with
  | ind m ih =>
    subst h
    exact step z W hP (fun z' W' hP' hlt => ih _ hlt z' W' hP' rfl)

end

end Jeongbon.Elab
