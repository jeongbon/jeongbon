import Jeongbon.Rules.I64

/-! # 단항 연산과 형 변환의 WP 규칙 (무신뢰, design.md 8.8) -/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem mem_intro {α : Type} {o : Option (List α)} {c : α} {d : ∀ v : List α, Decidable (c ∈ v)} {rs : List α}
    (h : o = some rs) (hc : c ∈ rs) : (o >>= fun v => some (@decide (c ∈ v) (d v))) = some true := by
  subst h; simp [bind, Option.bind, hc]

theorem len_intro {α : Type} {o : Option (List α)} {c : α} {rs : List α} (h : o = some rs) (hc : c ∈ rs) :
    ((o >>= fun v => some (List.length v)) >>= fun v => some (decide (v > 0))) = some true := by
  subst h; simp [bind, Option.bind, List.length_pos_of_mem hc]

theorem base_unop {t : numtype} {op : unop_ t} {z z' : state} {V2 l'' : List instr}
    (hb : BaseOf (.UNOP t op) (.«%;%» z (V2 ++ [.UNOP t op])) (.«%;%» z' l'')) :
    ∃ c1 rs, V2 = [.CONST t c1] ∧ z' = z ∧ «$unop_» t op c1 = some rs ∧
      ((∃ c, c ∈ rs ∧ l'' = [.CONST t c]) ∨ rs = []) := by
  change «Base.UNOP» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.UNOP t op]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                have hlast := congrArg List.getLast? e2; simp at hlast; obtain ⟨rfl, hop⟩ := hlast
                subst hop
                obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
                first
                | (obtain ⟨rs, h1, h2⟩ := bind_mem ‹_›; exact ⟨_, rs, rfl, rfl, h1, .inl ⟨_, h2, rfl⟩⟩)
                | exact ⟨_, [], rfl, rfl, bind_nil ‹_›, .inr rfl⟩)

theorem wp_unop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {op : unop_ t} {c1 c : num_ t}
    (hops : V.drop (V.length - 1) = [.CONST t c1])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hwo : instr.wf (.UNOP t op))
    (hr : «$unop_» t op c1 = some [c]) (hw : num_.wf t c)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST t c] ++ rest)) :
    WPK R Φ z (V ++ [.UNOP t op] ++ rest) := by
  have hc : num_.wf t c1 := by
    have h : instr.wf (.CONST t c1) := hV _ (List.mem_of_mem_drop (by rw [hops]; simp))
    cases h; assumption
  have huo : unop_.wf t op := by cases hwo; assumption
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_
  · refine ⟨z, [.CONST t c], ?_, hz, constwf hw⟩
    refine Step.pure hz ?_ (constwf hw) ?_
    · intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact instr.wf.CONST hc
      · exact hwo
    · cases t
      · exact Step_pure.«unop-val_I32» hc huo hw (len_intro hr (List.mem_singleton_self c)) (mem_intro hr (List.mem_singleton_self c))
      · exact Step_pure.«unop-val_I64» hc huo hw (len_intro hr (List.mem_singleton_self c)) (mem_intro hr (List.mem_singleton_self c))
      · exact Step_pure.«unop-val_F32» hc huo hw (len_intro hr (List.mem_singleton_self c)) (mem_intro hr (List.mem_singleton_self c))
      · exact Step_pure.«unop-val_F64» hc huo hw (len_intro hr (List.mem_singleton_self c)) (mem_intro hr (List.mem_singleton_self c))
  · intro V2 z' l'' hb
    obtain ⟨c1', rs, rfl, rfl, h1, h2⟩ := base_unop hb
    refine ⟨rfl, fun he => ?_⟩
    simp at he; subst he
    rw [hr] at h1; cases h1
    rcases h2 with ⟨c', hc', rfl⟩ | h2
    · simp at hc'; subst hc'; exact ⟨keep_refl _, hk⟩
    · cases h2

theorem base_cvtop {t1 t2 : numtype} {op : cvtop__ t1 t2} {z z' : state} {V2 l'' : List instr}
    (hb : BaseOf (.CVTOP t2 t1 op) (.«%;%» z (V2 ++ [.CVTOP t2 t1 op])) (.«%;%» z' l'')) :
    ∃ c1 rs, V2 = [.CONST t1 c1] ∧ z' = z ∧ «$cvtop__» t1 t2 op c1 = some rs ∧
      ((∃ c, c ∈ rs ∧ l'' = [.CONST t2 c]) ∨ (rs = [] ∧ l'' = [.TRAP])) := by
  change «Base.CVTOP» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.CVTOP t2 t1 op]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                have hlast := congrArg List.getLast? e2; simp at hlast; obtain ⟨rfl, rfl, hop⟩ := hlast
                subst hop
                obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
                first
                | (obtain ⟨rs, h1, h2⟩ := bind_mem ‹_›; exact ⟨_, rs, rfl, rfl, h1, .inl ⟨_, h2, rfl⟩⟩)
                | exact ⟨_, [], rfl, rfl, bind_nil ‹_›, .inr ⟨rfl, rfl⟩⟩)

/-- 형 변환: 결과가 하나로 정해지는 경우 -/
theorem wp_cvtop_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t1 t2 : numtype} {op : cvtop__ t1 t2} {c1 : num_ t1} {c : num_ t2}
    (hops : V.drop (V.length - 1) = [.CONST t1 c1])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hwo : instr.wf (.CVTOP t2 t1 op))
    (hr : «$cvtop__» t1 t2 op c1 = some [c]) (hw : num_.wf t2 c)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST t2 c] ++ rest)) :
    WPK R Φ z (V ++ [.CVTOP t2 t1 op] ++ rest) := by
  have hc : num_.wf t1 c1 := by
    have h : instr.wf (.CONST t1 c1) := hV _ (List.mem_of_mem_drop (by rw [hops]; simp))
    cases h; assumption
  have huo : cvtop__.wf t1 t2 op := by cases hwo; assumption
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_
  · refine ⟨z, [.CONST t2 c], ?_, hz, constwf hw⟩
    have h0 : ∀ v ∈ [instr.CONST t1 c1, .CVTOP t2 t1 op], instr.wf v := by
      intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact instr.wf.CONST hc
      · exact hwo
    have h1 := len_intro hr (List.mem_singleton_self c)
    have h2 := fun d => mem_intro (d := d) hr (List.mem_singleton_self c)
    refine Step.pure hz h0 (constwf hw) ?_
    cases t1 <;> cases t2
    all_goals first
      | exact Step_pure.«cvtop-val_I32_I32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I32_I64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I32_F32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I32_F64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I64_I32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I64_I64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I64_F32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_I64_F64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F32_I32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F32_I64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F32_F32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F32_F64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F64_I32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F64_I64» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F64_F32» hc huo hw h1 (h2 _)
      | exact Step_pure.«cvtop-val_F64_F64» hc huo hw h1 (h2 _)
  · intro V2 z' l'' hb
    obtain ⟨c1', rs, rfl, rfl, h1, h2⟩ := base_cvtop hb
    refine ⟨rfl, fun he => ?_⟩
    simp at he; subst he
    rw [hr] at h1; cases h1
    rcases h2 with ⟨c', hc', rfl⟩ | ⟨h2, -⟩
    · simp at hc'; subst hc'; exact ⟨keep_refl _, hk⟩
    · cases h2
end
end Jeongbon.Rules
