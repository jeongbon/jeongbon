import Jeongbon.Rules.Out
import Jeongbon.Rules.Contract

/-!
# 참조 명령 규칙 (무신뢰)

- 상태가 바뀌지 않는 명령(`ref.is_null`, `ref.as_non_null`, `br_on_null`, `br_on_non_null`)은
  `wp_out_e`로 바로 쓴다: 결과 목록 술어 `Out`과, 기본 스텝을 뒤집은 모양(`hinv`)만 보인다.
- 모듈을 읽는 명령(`ref.null`, `ref.func`)은 `cfgS`가 제자리라서 상태가 그대로다.
- `call_ref`는 `call_indirect`와 같은 꼴이다: 스택 위 참조가 함수 주소 `a`이고
  `a`의 계약이 있으면 그 계약으로 건넌다. 전제는 시험 쪽이 맡는다
  (참조가 어떤 `a`를 가리키는지, 그 함수의 계약).
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr}

/-- `[x, i] ∈ elseN`의 뒤집기: 명령 이름이나 길이가 다른 생성자를 모두 버리고 남는 것만 둔다 -/
macro "else_inv" h:ident hx:ident x:term:max i:term:max : tactic => `(tactic| (
  generalize hc : [$x, $i] = cf at $h:ident
  cases $h:ident
  all_goals (first
    | (exfalso; have h' := congrArg (fun l => instr.TRAP ∈ l) hc
       simp [($hx).1, ($hx).1.symm] at h'; done)
    | (exfalso; have h' := congrArg List.length hc; simp at h'; done)
    | (exfalso; have h' := congrArg List.getLast? hc; simp at h'; done)
    | (exfalso; have h' := congrArg List.head? hc; simp [($hx).2.1, ($hx).2.2] at h'; done)
    | skip)))

theorem vti_ne3 (v : val) : val.to_instr v ≠ .TRAP ∧ val.to_instr v ≠ .UNREACHABLE ∧ val.to_instr v ≠ .NOP := by
  cases v <;> simp [val.to_instr]
theorem rti_ne3 (r : ref) : ref.to_instr r ≠ .TRAP ∧ ref.to_instr r ≠ .UNREACHABLE ∧ ref.to_instr r ≠ .NOP := by
  cases r <;> simp [ref.to_instr]

theorem not_else34 {r : ref} (hr : r ≠ .«REF.NULL_ADDR») : ¬ «Step_pure.else34» [ref.to_instr r, .«REF.IS_NULL»] := by
  intro h
  have hx := rti_ne3 r
  else_inv h hx (ref.to_instr r) (instr.«REF.IS_NULL»)
  rename_i hd hc
  exact hr ((ref_to_instr_inj (List.cons.inj hc).1).trans (by simpa using hd))
theorem not_else36 {r : ref} (hr : r ≠ .«REF.NULL_ADDR») : ¬ «Step_pure.else36» [ref.to_instr r, .«REF.AS_NON_NULL»] := by
  intro h
  have hx := rti_ne3 r
  else_inv h hx (ref.to_instr r) (instr.«REF.AS_NON_NULL»)
  rename_i hd hc
  exact hr ((ref_to_instr_inj (List.cons.inj hc).1).trans (by simpa using hd))
theorem not_else16 {v : val} {l : labelidx} (hr : v ≠ .«REF.NULL_ADDR») : ¬ «Step_pure.else16» [val.to_instr v, .BR_ON_NULL l] := by
  intro h
  have hx := vti_ne3 v
  else_inv h hx (val.to_instr v) (instr.BR_ON_NULL l)
  rename_i hd hc
  exact hr ((to_instr_inj (List.cons.inj hc).1).trans (by simpa using hd))
theorem not_else18 {v : val} {l : labelidx} (hr : v ≠ .«REF.NULL_ADDR») : ¬ «Step_pure.else18» [val.to_instr v, .BR_ON_NON_NULL l] := by
  intro h
  have hx := vti_ne3 v
  else_inv h hx (val.to_instr v) (instr.BR_ON_NON_NULL l)
  rename_i hd hc
  exact hr ((to_instr_inj (List.cons.inj hc).1).trans (by simpa using hd))

theorem uN1_ok : ((uN.«%».ok? 32 1)).isSome = true := by decide
theorem uN0_ok : ((uN.«%».ok? 32 0)).isSome = true := by decide

/-! ## ref.is_null -/

theorem wp_ref_is_null_e {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r)
    (hk : r = .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [instr.CONST .I32 (uN.«%» 1)] ++ rest))
    (hk' : r ≠ .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [instr.CONST .I32 (uN.«%» 0)] ++ rest)) :
    WPK R Φ z (V ++ [.«REF.IS_NULL»] ++ rest) := by
  have hw1 : ∀ v ∈ [ref.to_instr r, instr.«REF.IS_NULL»], instr.wf v := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.«REF.IS_NULL»
  have hw1' : ∀ v ∈ [instr.CONST .I32 (uN.«%» 1 : u32)], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.CONST (u32wf _ (by decide))
  have hw0' : ∀ v ∈ [instr.CONST .I32 (uN.«%» 0 : u32)], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.CONST (u32wf _ (by decide))
  refine wp_out_e (fun o => (r = .«REF.NULL_ADDR» ∧ o = [instr.CONST .I32 (uN.«%» 1)]) ∨
      (r ≠ .«REF.NULL_ADDR» ∧ o = [instr.CONST .I32 (uN.«%» 0)]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«REF.IS_NULL» ?_ ?_ ?_ ?_
  · rintro o (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact hw1'
    · exact hw0'
  · by_cases h : r = .«REF.NULL_ADDR»
    · exact ⟨_, .inl ⟨h, rfl⟩, Step.pure hz hw1 hw1' (Step_pure.«ref.is_null-true» uN1_ok hr (by simpa using h))⟩
    · refine ⟨_, .inr ⟨h, rfl⟩, Step.pure hz hw1 hw0' (Step_pure.«ref.is_null-false» uN0_ok hr (not_else34 h))⟩
  · intro V2 z' l'' hb
    change «Base.REF.IS_NULL» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«REF.IS_NULL»]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_ref.is_null-true» r' _ h1 h2 h3 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      have hrr : r' = r := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact ref_to_instr_inj he
      exact ⟨rfl, .inl ⟨by rw [hrr] at h3; simpa using h3, rfl⟩⟩
    | @«p_ref.is_null-false» r' _ h1 h2 h3 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      have hrr : r' = r := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact ref_to_instr_inj he
      refine ⟨rfl, .inr ⟨?_, rfl⟩⟩
      intro hnull
      apply h3
      rw [hrr, hnull]; exact «Step_pure.else34».«ref.is_null-true» (hnull ▸ hr) (by simp)
  · rintro o (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk h
    · exact hk' h

/-! ## ref.as_non_null -/

theorem wp_ref_as_non_null_e {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r)
    (hk : r ≠ .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest))
    (ht : r = .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.«REF.AS_NON_NULL»] ++ rest) := by
  have hw1 : ∀ v ∈ [ref.to_instr r, instr.«REF.AS_NON_NULL»], instr.wf v := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.«REF.AS_NON_NULL»
  have hwt : ∀ v ∈ [instr.TRAP], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.TRAP
  have hwr : ∀ v ∈ [ref.to_instr r], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact ref_instr_wf hr
  refine wp_out_e (fun o => (r = .«REF.NULL_ADDR» ∧ o = [.TRAP]) ∨
      (r ≠ .«REF.NULL_ADDR» ∧ o = [ref.to_instr r]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«REF.AS_NON_NULL» ?_ ?_ ?_ ?_
  · rintro o (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact hwt
    · exact hwr
  · by_cases h : r = .«REF.NULL_ADDR»
    · exact ⟨_, .inl ⟨h, rfl⟩, Step.pure hz hw1 hwt (Step_pure.«ref.as_non_null-null» hr (by simpa using h))⟩
    · refine ⟨_, .inr ⟨h, rfl⟩, Step.pure hz hw1 hwr (Step_pure.«ref.as_non_null-addr» hr (not_else36 h))⟩
  · intro V2 z' l'' hb
    change «Base.REF.AS_NON_NULL» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«REF.AS_NON_NULL»]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_ref.as_non_null-null» r' _ h1 h2 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      have hrr : r' = r := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact ref_to_instr_inj he
      exact ⟨rfl, .inl ⟨by rw [hrr] at h2; simpa using h2, rfl⟩⟩
    | @«p_ref.as_non_null-addr» r' _ h1 h2 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      have hrr : r' = r := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact ref_to_instr_inj he
      refine ⟨rfl, .inr ⟨?_, by rw [hrr]⟩⟩
      intro hnull
      apply h2
      rw [hrr, hnull]; exact «Step_pure.else36».«ref.as_non_null-null» (hnull ▸ hr) (by simp)
  · rintro o (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ht h
    · exact hk h

/-! ## br_on_null -/

theorem wp_br_on_null_e {v : val} {l : labelidx}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hv : val.wf v) (hl : labelidx.wf l)
    (hk : v = .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [.BR l] ++ rest))
    (hk' : v ≠ .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [val.to_instr v] ++ rest)) :
    WPK R Φ z (V ++ [.BR_ON_NULL l] ++ rest) := by
  have hw1 : ∀ x ∈ [val.to_instr v, instr.BR_ON_NULL l], instr.wf x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact wf_to_instr hv
    · exact instr.wf.BR_ON_NULL hl
  have hwbr : ∀ x ∈ [instr.BR l], instr.wf x := by
    intro x hx; simp at hx; subst hx; exact instr.wf.BR hl
  have hwv : ∀ x ∈ [val.to_instr v], instr.wf x := by
    intro x hx; simp at hx; subst hx; exact wf_to_instr hv
  refine wp_out_e (fun o => (v = .«REF.NULL_ADDR» ∧ o = [.BR l]) ∨
      (v ≠ .«REF.NULL_ADDR» ∧ o = [val.to_instr v]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) (instr.wf.BR_ON_NULL hl) ?_ ?_ ?_ ?_
  · rintro o (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact hwbr
    · exact hwv
  · by_cases h : v = .«REF.NULL_ADDR»
    · exact ⟨_, .inl ⟨h, rfl⟩, Step.pure hz hw1 hwbr (Step_pure.«br_on_null-null» hv hl (by simpa using h))⟩
    · refine ⟨_, .inr ⟨h, rfl⟩, Step.pure hz hw1 hwv (Step_pure.«br_on_null-addr» hv hl (not_else16 h))⟩
  · intro V2 z' l'' hb
    change «Base.BR_ON_NULL» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.BR_ON_NULL l]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_br_on_null-null» v' l' _ h1 h2 h3 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      have hll : l' = l := by injection e5 with e5; exact e5.symm
      refine ⟨rfl, fun he => ?_⟩
      have hvv : v' = v := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact to_instr_inj he
      exact ⟨rfl, .inl ⟨by rw [hvv] at h3; simpa using h3, by rw [hll]⟩⟩
    | @«p_br_on_null-addr» v' l' _ h1 h2 h3 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      have hll : l' = l := by injection e5 with e5; exact e5.symm
      refine ⟨rfl, fun he => ?_⟩
      have hvv : v' = v := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact to_instr_inj he
      refine ⟨rfl, .inr ⟨?_, by rw [hvv]⟩⟩
      intro hnull
      apply h3
      rw [hvv, hnull]; exact «Step_pure.else16».«br_on_null-null» (hnull ▸ hv) h2 (by simp)
  · rintro o (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk h
    · exact hk' h

/-! ## br_on_non_null -/

theorem wp_br_on_non_null_e {v : val} {l : labelidx}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hv : val.wf v) (hl : labelidx.wf l)
    (hk : v ≠ .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ [val.to_instr v, .BR l] ++ rest))
    (hk' : v = .«REF.NULL_ADDR» → WPK R Φ z (V.take (V.length - 1) ++ rest)) :
    WPK R Φ z (V ++ [.BR_ON_NON_NULL l] ++ rest) := by
  have hw1 : ∀ x ∈ [val.to_instr v, instr.BR_ON_NON_NULL l], instr.wf x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact wf_to_instr hv
    · exact instr.wf.BR_ON_NON_NULL hl
  have hwbr : ∀ x ∈ [val.to_instr v, instr.BR l], instr.wf x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact wf_to_instr hv
    · exact instr.wf.BR hl
  refine wp_out_e (fun o => (v = .«REF.NULL_ADDR» ∧ o = []) ∨
      (v ≠ .«REF.NULL_ADDR» ∧ o = [val.to_instr v, .BR l]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) (instr.wf.BR_ON_NON_NULL hl) ?_ ?_ ?_ ?_
  · rintro o (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · intro x hx; simp at hx
    · exact hwbr
  · by_cases h : v = .«REF.NULL_ADDR»
    · exact ⟨_, .inl ⟨h, rfl⟩, Step.pure hz hw1 (by intro x hx; simp at hx)
        (Step_pure.«br_on_non_null-null» hv hl (by simpa using h))⟩
    · refine ⟨_, .inr ⟨h, rfl⟩, Step.pure hz hw1 hwbr (Step_pure.«br_on_non_null-addr» hv hl (not_else18 h))⟩
  · intro V2 z' l'' hb
    change «Base.BR_ON_NON_NULL» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.BR_ON_NON_NULL l]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_br_on_non_null-null» v' l' _ h1 h2 h3 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      have hll : l' = l := by injection e5 with e5; exact e5.symm
      refine ⟨rfl, fun he => ?_⟩
      have hvv : v' = v := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact to_instr_inj he
      exact ⟨rfl, .inl ⟨by rw [hvv] at h3; simpa using h3, rfl⟩⟩
    | @«p_br_on_non_null-addr» v' l' _ h1 h2 h3 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      have hll : l' = l := by injection e5 with e5; exact e5.symm
      refine ⟨rfl, fun he => ?_⟩
      have hvv : v' = v := by
        simp only [List.cons.injEq, heq_eq_eq] at he
        obtain ⟨he, -⟩ := he
        exact to_instr_inj he
      refine ⟨rfl, .inr ⟨?_, by rw [hll, hvv]⟩⟩
      intro hnull
      apply h3
      rw [hvv, hnull]; exact «Step_pure.else18».«br_on_non_null-null» (hnull ▸ hv) h2 (by simp)
  · rintro o (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · simpa using hk' h
    · exact hk h

/-! ## ref.null, ref.func: 모듈 읽기 -/

/-- `ref.null` -/
theorem wp_ref_null_e {ht : heaptype}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hht : heaptype.wf ht)
    (hk : WPK R Φ z (V ++ [.«REF.NULL_ADDR»] ++ rest)) :
    WPK R Φ z (V ++ [.«REF.NULL» ht] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hw1 : ∀ v ∈ [instr.«REF.NULL» ht], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.«REF.NULL» hht
  have hw2 : ∀ v ∈ [instr.«REF.NULL_ADDR»], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.«REF.NULL_ADDR»
  have hw2' : WfL [instr.«REF.NULL_ADDR»] := hw2
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp)
    (instr.wf.«REF.NULL» hht) hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«REF.NULL_ADDR»], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hw2'⟩⟩
    have hs : Step (.«%;%» z [.«REF.NULL» ht]) (.«%;%» z [.«REF.NULL_ADDR»]) :=
      «Base.REF.NULL.sound» (.«r_ref.null» hz hht hz hw1 hw2)
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hw2 hs
    simpa using this
  · intro W V2 z' l'' hVe hb
    change «Base.REF.NULL» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«REF.NULL» ht]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | «r_ref.null» h1 h2 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e2)
      simp only [List.append_nil] at hVe; subst hVe
      exact ⟨keep_refl _, by simpa using hk⟩

/-- `ref.func x`: 모듈 함수 목록 `x`번이 주소 `a` -/
theorem wp_ref_func_e {x : idx} {a : addr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x)
    (hfa : («$f» z).MODULE.FUNCS[uval x]? = some a)
    (hk : WPK R Φ z (V ++ [.«REF.FUNC_ADDR» a] ++ rest)) :
    WPK R Φ z (V ++ [.«REF.FUNC» x] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hlen : uval x < («$f» z).MODULE.FUNCS.length := (List.getElem?_eq_some_iff.mp hfa).1
  have hw1 : ∀ v ∈ [instr.«REF.FUNC» x], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.«REF.FUNC» hx
  have hw2 : ∀ v ∈ [instr.«REF.FUNC_ADDR» a], instr.wf v := by
    intro v hv; simp at hv; subst hv; exact instr.wf.«REF.FUNC_ADDR»
  have hw2' : WfL [instr.«REF.FUNC_ADDR» a] := hw2
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp)
    (instr.wf.«REF.FUNC» hx) hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«REF.FUNC_ADDR» a], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hw2'⟩⟩
    have hs : Step (.«%;%» z [.«REF.FUNC» x]) (.«%;%» z [.«REF.FUNC_ADDR» a]) := by
      refine «Base.REF.FUNC.sound» (.«r_ref.func» (v5 := [.«REF.FUNC_ADDR» a]) ?_ hz hx ?_ hz ?_ ?_)
      · cases x with
        | «%» n =>
          simp only [uval] at hfa; simp [hfa]
      · cases x with
        | «%» n =>
          simp only [uval] at hlen; simpa using hlen
      · intro v hv; simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
        subst hv; exact instr.wf.«REF.FUNC» hx
      · intro v hv; simp at hv; subst hv; exact instr.wf.«REF.FUNC_ADDR»
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz hw2 hs
    simpa using this
  · intro W V2 z' l'' hVe hb
    change «Base.REF.FUNC» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«REF.FUNC» x]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | «r_ref.func» h1 h2 h3 h4 w1 w2 w3 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e2)
      injection e5 with e5; subst e5
      simp only [List.append_nil] at hVe; subst hVe
      cases x with
      | «%» n =>
        simp only [uval] at hfa; simp [hfa] at h1; subst h1
        exact ⟨keep_refl _, by simpa using hk⟩

/-! ## call_ref -/

/-- `call_ref` (엘라보레이터 꼴): 스택 끝 참조가 함수 주소 `a`이고 그 계약이 있다. -/
theorem wp_call_ref_x_e {S : store} {F : frame}
    {yy : typeuse} {a : addr} {k n : Nat} {args : List val}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop} {T : store → List val → store → addr → Prop}
    (hops : V.drop (V.length - (k + 1)) = args.map val.to_instr ++ [.«REF.FUNC_ADDR» a])
    (hk_len : args.length = k)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hyy : typeuse.wf yy)
    (hC : ContractX R a k n Pre Post T) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - (k + 1)) ++ vs.map val.to_instr ++ rest))
    (hth : ∀ S' x', T S args S' x' → state.wf (.«%;%» S' F) →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - (k + 1)) ++ [.«REF.EXN_ADDR» x', .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.CALL_REF yy] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have hd : vals.drop (vals.length - (k + 1)) = args ++ [val.«REF.FUNC_ADDR» a] := by
    apply map_to_instr_inj
    have := hops; simp only [List.length_map, ← List.map_drop] at this
    simpa using this
  have hsplit : vals = vals.take (vals.length - (k + 1)) ++ (args ++ [val.«REF.FUNC_ADDR» a]) := by
    have e := List.take_append_drop (vals.length - (k + 1)) vals
    rw [hd] at e; exact e.symm
  have hW : ∀ v ∈ vals.take (vals.length - (k + 1)), val.wf v := fun v hv => hvals v (List.mem_of_mem_take hv)
  have hargs : ∀ v ∈ args, val.wf v := by
    intro v hv; rw [hsplit] at hvals; exact hvals v (by simp [hv])
  generalize hWv : vals.take (vals.length - (k + 1)) = Wv at hW hsplit hk hth
  have hk' : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (Wv.map val.to_instr ++ vs.map val.to_instr ++ rest) := by
    intro S' vs h1 h2 h3 h4
    have := hk S' vs h1 h2 h3 h4
    rw [← List.map_take, List.length_map, hWv] at this
    exact this
  rw [hsplit]
  have hcall := hC S args hk_len hpre hS hargs Φ F Wv rest yy hF hyy hW hrest
    (fun S' vs hP hS' hvs hl => hk' S' vs hP (state.wf.«%;%» hS' hF) hvs hl)
    (fun S' x' hP hS' => by
      have := hth S' x' hP (state.wf.«%;%» hS' hF)
      rw [← List.map_take, List.length_map, hWv] at this
      exact this)
  simpa using hcall


theorem wp_call_ref_e {S : store} {F : frame}
    {yy : typeuse} {a : addr} {k n : Nat} {args : List val}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop}
    (hops : V.drop (V.length - (k + 1)) = args.map val.to_instr ++ [.«REF.FUNC_ADDR» a])
    (hk_len : args.length = k)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hyy : typeuse.wf yy)
    (hC : Contract R a k n Pre Post) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - (k + 1)) ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.CALL_REF yy] ++ rest) :=
  wp_call_ref_x_e hops hk_len hz hVa hV hrest hyy hC.toX hpre hk (fun _ _ h => h.elim)

end

end Jeongbon.Rules
