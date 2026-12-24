import Jeongbon.Logic.Depth

/-!
# 명령 하나의 WP 규칙 (무신뢰, design.md 8.8)

스택 `V`(값들) 뒤 명령 `i`, 그 뒤 나머지 `rest`. `(z; V ++ [i])`의 스텝은 일반 뒤집기
`step_inv`로 앞 값 `W`를 벗긴 기본 스텝(`BaseOf i`)뿐이므로, WP의 조건은 `BaseOf i`만 본다.
`BaseOf i`는 그 명령의 규칙 몇 개짜리 inductive라 경우 나누기가 싸다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 값 명령 하나는 값 하나다. -/
theorem val_of_instr {x : instr} (h : isValI x = true) (hw : instr.wf x) :
    ∃ v : val, x = v.to_instr ∧ val.wf v := by
  cases x <;> simp [isValI] at h <;> cases hw
  all_goals first
    | exact ⟨.CONST _ _, rfl, .CONST ‹_›⟩
    | exact ⟨.VCONST _ _, rfl, .VCONST ‹_›⟩
    | exact ⟨.«REF.I31_NUM» _, rfl, .«REF.I31_NUM» ‹_›⟩
    | exact ⟨.«REF.EXTERN» _, rfl, .«REF.EXTERN» ‹_›⟩
    | exact ⟨.«REF.NULL_ADDR», rfl, .«REF.NULL_ADDR»⟩
    | exact ⟨.«REF.STRUCT_ADDR» _, rfl, .«REF.STRUCT_ADDR»⟩
    | exact ⟨.«REF.ARRAY_ADDR» _, rfl, .«REF.ARRAY_ADDR»⟩
    | exact ⟨.«REF.FUNC_ADDR» _, rfl, .«REF.FUNC_ADDR»⟩
    | exact ⟨.«REF.EXN_ADDR» _, rfl, .«REF.EXN_ADDR»⟩
    | exact ⟨.«REF.HOST_ADDR» _, rfl, .«REF.HOST_ADDR»⟩

/-- 적격한 값 명령 목록은 값 목록이다. -/
theorem vals_of_allVal {W : List instr} (h : AllVal W) (hw : WfL W) :
    ∃ vals : List val, W = vals.map val.to_instr ∧ ∀ v ∈ vals, val.wf v := by
  induction W with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x W ih =>
    obtain ⟨v, rfl, hv⟩ := val_of_instr (h x (by simp)) (hw x (by simp))
    obtain ⟨vals, rfl, hvals⟩ :=
      ih (fun y hy => h y (by simp [hy])) (fun y hy => hw y (by simp [hy]))
    exact ⟨v :: vals, rfl, by simp [hv]; exact hvals⟩

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 명령 하나의 WP 규칙(깊이가 바뀔 수 있는 명령까지): 한 스텝 갈 수 있고, 모든 기본 스텝 뒤에서 `Φ`에 닿는다. -/
theorem wp_base' {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {i : instr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hi : isValI i = false) (hT : i ≠ .TRAP)
    (hR : i ≠ .THROW_REF) (hwi : instr.wf i) (hrest : WfL rest)
    (hprog : ∃ z' l', Step (.«%;%» z (V ++ [i])) (.«%;%» z' l') ∧ state.wf z' ∧ WfL l')
    (hk : ∀ W V2 z' l'', V = W ++ V2 → BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') →
      Keep R z z' ∧ Deep R [i] l'' ∧ WPK R Φ z' (W ++ l'' ++ rest))
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  refine wp_instr hz hVa hV hi hT hR hwi hrest hprog ?_ hf
  intro z' l' hs
  obtain ⟨W, V2, l'', rfl, rfl, hb⟩ := step_inv hVa hi hT hR hs
  obtain ⟨h1, h2, h3⟩ := hk W V2 z' l'' rfl hb
  refine ⟨h1, ?_, by simpa using h3⟩
  rcases h2 with h2 | h2
  · exact .inl h2
  · right; simp only [sdepth_append]; omega

/-- 명령 하나의 WP 규칙 -/
theorem wp_base {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {i : instr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hi : isValI i = false) (hT : i ≠ .TRAP)
    (hR : i ≠ .THROW_REF) (hwi : instr.wf i) (hrest : WfL rest)
    (hprog : ∃ z' l', Step (.«%;%» z (V ++ [i])) (.«%;%» z' l') ∧ state.wf z' ∧ WfL l')
    (hk : ∀ W V2 z' l'', V = W ++ V2 → BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') →
      Keep R z z' ∧ WPK R Φ z' (W ++ l'' ++ rest)) (hp : plainB i = true := by rfl)
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  refine wp_instr hz hVa hV hi hT hR hwi hrest hprog ?_ hf
  intro z' l' hs
  obtain ⟨W, V2, l'', rfl, rfl, hb⟩ := step_inv hVa hi hT hR hs
  obtain ⟨h1, h3⟩ := hk W V2 z' l'' rfl hb
  refine ⟨h1, deep_of_le ?_, by simpa using h3⟩
  have := base_sdepth hp hb
  simp only [sdepth_append] at this ⊢; omega

end

end Jeongbon.Logic
