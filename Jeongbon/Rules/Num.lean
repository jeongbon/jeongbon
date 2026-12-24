import Jeongbon.Logic.Rule

/-!
# 수치 명령 규칙 (무신뢰, design.md 8.8)

생성된 IL 의미론(`Step`)에 대해 직접 증명한 명령어 규칙.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

/-- 32비트 범위 안의 수는 적격한 `i32` 값이다. -/
theorem u32wf (a : Nat) (h : a < 2^32) : num_.wf .I32 (uN.«%» a) := by
  show uN.wf _ _
  exact uN.wf.«%» (by simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind]; omega)

/-- `i32.add` 한 스텝 -/
theorem add32 [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
    (z : state) (hz : state.wf z) (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» a), .CONST .I32 (uN.«%» b), .BINOP .I32 binop_.inst0.ADD])
         (.«%;%» z [.CONST .I32 (uN.«%» ((a + b) % 2^32))]) := by
  have hc : (a + b) % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  refine Step.pure hz ?_ ?_ ?_
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact instr.wf.CONST (u32wf a ha)
    · exact instr.wf.CONST (u32wf b hb)
    · exact instr.wf.BINOP
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact instr.wf.CONST (u32wf _ hc)
  · refine Step_pure.«binop-val_I32» (u32wf a ha) (u32wf b hb) (u32wf _ hc) ?_ ?_
    · have h : (a + b) % 4294967296 ≤ 4294967295 := by omega
      simp [h, Option.bind, «$binop_», «$iadd_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
      exact Nat.succ_pos _
    · have h : (a + b) % 4294967296 ≤ 4294967295 := by omega
      simp [h, Option.bind, «$binop_», «$iadd_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
      refine @decide_eq_true _ ?_ ?_; exact List.mem_singleton_self _


section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem binop_add32 (a b : Nat) :
    «$binop_» .I32 binop_.inst0.ADD (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a + b) % 2^32)] := by
  have h : (a + b) % 4294967296 ≤ 4294967295 := by omega
  simp [h, Option.bind, «$binop_», «$iadd_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
  rfl

/-- `i32.add`의 기본 스텝은 이것뿐이다. -/
theorem base_add32 {z z' : state} {V2 l'' : List instr}
    (hb : BaseOf (.BINOP .I32 binop_.inst0.ADD) (.«%;%» z (V2 ++ [.BINOP .I32 binop_.inst0.ADD]))
      (.«%;%» z' l'')) :
    ∃ a b, V2 = [.CONST .I32 (uN.«%» a), .CONST .I32 (uN.«%» b)] ∧ z' = z ∧
      l'' = [.CONST .I32 (uN.«%» ((a + b) % 2^32))] := by
  change «Base.BINOP» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.BINOP .I32 binop_.inst0.ADD]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | @«p_binop-val_I32» c1 c2 bop c zB h1 h2 h3 h4 h5 w1 w2 w3 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    have hlast := congrArg List.getLast? e2; simp at hlast; subst hlast
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
    cases c1; cases c2
    simp only [binop_add32, bind, Option.bind, Option.some.injEq] at h5
    have := ofDec h5; simp at this; subst this
    exact ⟨_, _, rfl, rfl, rfl⟩
  | @«p_binop-trap_I32» c1 c2 bop zB h1 h2 h3 w1 w2 w3 =>
    injection hc with e1 e2
    have hlast := congrArg List.getLast? e2; simp at hlast; subst hlast
    cases c1; cases c2
    simp only [binop_add32, bind, Option.bind, Option.some.injEq] at h3
    have := ofDec h3; simp at this
  | _ =>
    injection hc with e1 e2
    have hlast := congrArg List.getLast? e2; simp at hlast

/-- `i32.add`의 WP 규칙 (일반 규칙 `wp_base`에서) -/
theorem wp_add32 {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {a b : Nat} (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (ha : a < 2^32) (hb : b < 2^32)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» ((a + b) % 2^32))] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» a), .CONST .I32 (uN.«%» b)] ++
      [.BINOP .I32 binop_.inst0.ADD] ++ rest) := by
  have hc : (a + b) % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have wa : instr.wf (.CONST .I32 (uN.«%» a)) := instr.wf.CONST (u32wf a ha)
  have wb : instr.wf (.CONST .I32 (uN.«%» b)) := instr.wf.CONST (u32wf b hb)
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wa, wb]⟩) rfl (by simp) (by simp) instr.wf.BINOP
    hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.CONST .I32 (uN.«%» ((a + b) % 2^32))], ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, by intro v hv; simp at hv; subst hv; exact instr.wf.CONST (u32wf _ hc)⟩⟩
    have := step_ctxt (is1 := []) hz hvals (by simp [wa, wb, instr.wf.BINOP]) (by simp) hz
      (by intro v hv; simp at hv; subst hv; exact instr.wf.CONST (u32wf _ hc)) (add32 z hz a b ha hb)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨a', b', rfl, rfl, rfl⟩ := base_add32 hb'
    obtain ⟨rfl, h2, h3⟩ := snoc2_inv hV
    simp at h2 h3; subst h2; subst h3
    exact ⟨keep_refl _, by simpa using hk⟩

end

end Jeongbon.Rules
