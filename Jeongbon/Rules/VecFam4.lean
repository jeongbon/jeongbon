import Jeongbon.Rules.VecFam3

/-!
# SIMD 레인 변환 `vcvtop` (무신뢰, design.md 8.13)
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode Lean Elab Tactic Meta
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
attribute [local instance low] Classical.propDecidable
attribute [local irreducible] «$lanes_» «$inv_lanes_»

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]
  {v v1 v2 v3 : vec_ .V128} {M1 M2 : dim}

theorem mne {M1 M2 : dim} (h : dimv M1 ≠ dimv M2) : ¬ M1 = M2 := fun e => h (e ▸ rfl)
theorem meq {M1 M2 : dim} (h : dimv M1 = dimv M2) : M1 = M2 := by cases M1; cases M2; exact congrArg _ h
theorem tsat_ok {M N : Nat} {s : sx} {z : fN M} : AllP (uN.wf N) (Option.toList («$trunc_sat__» M N s z)) := by
  unfold «$trunc_sat__»; exact .one (by repeat' (first | exact mkuN_wf | split))
theorem rtr_ok {M N : Nat} {s : sx} {z : fN M} : AllP (uN.wf N) (Option.toList («$relaxed_trunc__» M N s z)) := by
  have key : ∃ c, «$relaxed_trunc__» M N s z = some c ∧ uN.wf N c := by
    have fin : ∀ x ∈ [«$trunc_sat__» M N s z, some (mkuN N («$relaxed_trunc_R».Impl.val M N s z))], ∃ c, x = some c ∧ uN.wf N c := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨_, rfl, ?_⟩; repeat' (first | exact mkuN_wf | split)
      · exact ⟨_, rfl, mkuN_wf⟩
    unfold «$relaxed_trunc__»; dsimp only
    cases s <;> dsimp only <;> split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3⟩ := h
      unfold «$trunc__»; dsimp only
      rw [ite_eq_right (by simp [h1]), ite_eq_left (by omega)]
      exact ⟨_, rfl, mkuN_wf⟩
    · exact rlx_in (P := fun o => ∃ c, o = some c ∧ uN.wf N c) fin (r2_lt «$R_trunc_u.Impl».wf)
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨h1, h2, h3⟩ := h
      unfold «$trunc__»; dsimp only
      rw [ite_eq_right (by simp [h1]), ite_eq_left (by omega)]
      exact ⟨_, rfl, mkuN_wf⟩
    · exact rlx_in (P := fun o => ∃ c, o = some c ∧ uN.wf N c) fin (r2_lt «$R_trunc_s.Impl».wf)
  obtain ⟨c, h1, h2⟩ := key; rw [h1]; exact .one h2
/-- 크기가 다른 두 갈래에서 첫 갈래(레인 수가 같은 것)를 지나친다 -/
macro "cv_ne" : tactic => `(tactic| (fn_open; fn_step; refine ex_trans (dite_eq_right (mne (by simp only [dimv]; omega))) ?_; fn_step))
macro "cv_go_half " hs1:ident hs2:ident h:term ", " q:term : tactic => `(tactic| (
  obtain ⟨cs, ls, rs, a1, b1, c1, c2⟩ := $q
  cv_ne; fn_guess
  refine guess_mem c2 (fun g => ⟨inferInstance, ?_⟩)
  mstep (bind_ok (bind_ok $hs1 (bind_ok $hs2 (show _ = some (some $h) from rfl))) rfl)
  mstep (bind_ok (bind_ok $hs1 a1) rfl)
  mstep (bind_ok (bind_ok (bind_ok b1 rfl) rfl) rfl)
  mstep (bind_ok c1 rfl)
  rfl))
macro "cv_go_zero " hs1:ident hs2:ident q:term : tactic => `(tactic| (
  obtain ⟨z, ls, rs, z1, b1, c1, c2⟩ := $q
  cv_ne
  fn_none (guess_none _ v0wf (fun g => by
    mstep (bind_ok (bind_ok $hs1 (bind_ok $hs2 (show _ = some none from rfl))) rfl)
    rfl))
  fn_step; fn_guess
  refine guess_mem c2 (fun g => ⟨inferInstance, ?_⟩)
  mstep (bind_ok (bind_ok $hs1 (bind_ok $hs2 (show _ = some (some zero.ZERO) from rfl))) (congrArg some (decide_eq_true rfl)))
  rw [ite_eq_left rfl]
  mstep (bind_ok $hs1 rfl)
  mstep (bind_ok (bind_ok (bind_ok (bind_ok (bind_ok b1 rfl) (bind_ok (bind_ok (bind_ok (bind_ok z1 rfl) rfl) rfl) rfl)) rfl) rfl) rfl)
  mstep (bind_ok c1 rfl)
  rfl))
macro "cv_go_plain " hs1:ident hs2:ident q:term : tactic => `(tactic| (
  obtain ⟨ls, rs, b1, c1, c2⟩ := $q
  fn_open; fn_step; refine ex_trans (dite_eq_left rfl) ?_; fn_step; fn_guess
  refine guess_mem c2 (fun g => ⟨inferInstance, ?_⟩)
  mstep (bind_ok (bind_ok (bind_ok $hs1 (bind_ok $hs2 (show _ = some none from rfl))) (congrArg some (decide_eq_true rfl))) (bind_ok (bind_ok (bind_ok $hs1 (bind_ok $hs2 (show _ = some none from rfl))) (congrArg some (decide_eq_true rfl))) rfl))
  rw [ite_eq_left (show (true && true) = true from rfl)]
  mstep (bind_ok $hs1 rfl)
  mstep (bind_ok (bind_ok (bind_ok b1 rfl) rfl) rfl)
  mstep (bind_ok c1 rfl)
  rfl))

theorem zF32 : Tot (lane_.wf .F32) («$zero» .F32) := ⟨(.POS (.SUBNORM 0) : fN 32), bind_ok (bind_ok (show fNmag.SUBNORM.ok? («$size» Fnn.F32.to_numtype) 0 = some (.SUBNORM 0) from by unfold fNmag.SUBNORM.ok?; exact ite_eq_left ⟨-126, by rfl⟩) rfl) rfl, (.POS (.SUBNORM ⟨-126, by decide⟩) : fN.wf 32 (.POS (.SUBNORM 0)))⟩
macro "cvsz" : tactic => `(tactic| simp [«$sizenn1», «$sizenn2», «$lsizenn1», «$lsizenn2», «$sizenn», «$lsizenn», «$size», «$lsize», «$psize», «$isize», Fnn.to_numtype, Jnn.to_lanetype, Inn.to_lanetype, Fnn.to_lanetype])
theorem vcvtop_tot {sh1 sh2 : shape} (hsh1 : shape.wf sh1) (hsh2 : shape.wf sh2) {op : vcvtop__ sh1 sh2} (hw : vcvtop__.wf sh1 sh2 op) :
    ∃ c, «$vcvtop__» sh1 sh2 op v = some c ∧ vec_.wf .V128 c := by
  rcases sh1 with ⟨t1, ⟨M1⟩⟩; rcases sh2 with ⟨t2, ⟨M2⟩⟩
  have h1 := shOk_of hsh1; have h2 := shOk_of hsh2
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have d1 : lw t1 * M1 = 16 := h1
  have d2 : lw t2 * M2 = 16 := h2
  cases t1 <;> cases t2
  case I8.I16 =>
    simp only [lw] at d1 d2
    cases op with | EXTEND hf s => ?_
    cv_go_half hs1 hs2 hf, (cv_half (v := v) (t1 := .I8) (t2 := .I16) (op := .EXTEND hf s) h1 h2 hf (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) (fun c hc => ⟨_, rfl, .one extend_wf⟩))
  case I16.I32 =>
    simp only [lw] at d1 d2
    cases op with | EXTEND hf s => ?_
    cv_go_half hs1 hs2 hf, (cv_half (v := v) (t1 := .I16) (t2 := .I32) (op := .EXTEND hf s) h1 h2 hf (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) (fun c hc => ⟨_, rfl, .one extend_wf⟩))
  case I32.I64 =>
    simp only [lw] at d1 d2
    cases op with | EXTEND hf s => ?_
    cv_go_half hs1 hs2 hf, (cv_half (v := v) (t1 := .I32) (t2 := .I64) (op := .EXTEND hf s) h1 h2 hf (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) (fun c hc => ⟨_, rfl, .one extend_wf⟩))
  case I16.F32 =>
    simp only [lw] at d1 d2
    cases op with | CONVERT hf s => ?_
    have e : hf = some .LOW := by cases hw; rename_i h; revert h; rcases hf with _ | ⟨_ | _⟩ <;> cvsz
    subst e
    cv_go_half hs1 hs2 .LOW, (cv_half (v := v) (t1 := .I16) (t2 := .F32) (op := .CONVERT (some .LOW) s) h1 h2 .LOW (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) (fun c hc => ⟨_, rfl, convert_ok fw32⟩))
  case I32.F64 =>
    simp only [lw] at d1 d2
    cases op with | CONVERT hf s => ?_
    have e : hf = some .LOW := by cases hw; rename_i h; revert h; rcases hf with _ | ⟨_ | _⟩ <;> cvsz
    subst e
    cv_go_half hs1 hs2 .LOW, (cv_half (v := v) (t1 := .I32) (t2 := .F64) (op := .CONVERT (some .LOW) s) h1 h2 .LOW (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) (fun c hc => ⟨_, rfl, convert_ok fw64⟩))
  case F32.F64 =>
    simp only [lw] at d1 d2
    cases op with
    | DEMOTE z => cases hw; rename_i h; exact absurd h (by decide)
    | PROMOTELOW =>
      cv_go_half hs1 hs2 .LOW, (cv_half (v := v) (t1 := .F32) (t2 := .F64) (op := .PROMOTELOW) h1 h2 .LOW (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) (fun c hc => ⟨_, rfl, promote_ok fw64⟩))
  case F64.F32 =>
    simp only [lw] at d1 d2
    cases op with
    | PROMOTELOW => cases hw; rename_i h; exact absurd h (by decide)
    | DEMOTE z =>
      cases z
      cv_go_zero hs1 hs2 (cv_zero (v := v) (t1 := .F64) (t2 := .F32) (op := .DEMOTE .ZERO) h1 h2 (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) zF32 (fun c hc => ⟨_, rfl, demote_ok fw32⟩))
  case I32.F32 =>
    simp only [lw] at d1 d2
    obtain rfl : M1 = M2 := by omega
    cases op with | CONVERT hf s => ?_
    have e : hf = none := by cases hw; rename_i h; revert h; rcases hf with _ | ⟨_ | _⟩ <;> cvsz
    subst e
    cv_go_plain hs1 hs2 (cv_plain (v := v) (t1 := .I32) (t2 := .F32) (op := .CONVERT none s) h1 h2 rfl (fun c hc => ⟨_, rfl, convert_ok fw32⟩))
  case F32.I32 =>
    simp only [lw] at d1 d2
    obtain rfl : M1 = M2 := by omega
    cases op with
    | TRUNC_SAT s z =>
      have e : z = none := by cases hw; rename_i h; revert h; rcases z with _ | ⟨_⟩ <;> cvsz
      subst e
      cv_go_plain hs1 hs2 (cv_plain (v := v) (t1 := .F32) (t2 := .I32) (op := .TRUNC_SAT s none) h1 h2 rfl (fun c hc => ⟨_, rfl, tsat_ok⟩))
    | RELAXED_TRUNC s z =>
      have e : z = none := by cases hw; rename_i h; revert h; rcases z with _ | ⟨_⟩ <;> cvsz
      subst e
      cv_go_plain hs1 hs2 (cv_plain (v := v) (t1 := .F32) (t2 := .I32) (op := .RELAXED_TRUNC s none) h1 h2 rfl (fun c hc => ⟨_, rfl, rtr_ok⟩))
  case F64.I32 =>
    simp only [lw] at d1 d2
    cases op with
    | TRUNC_SAT s z =>
      have e : z = some .ZERO := by cases hw; rename_i h; revert h; rcases z with _ | ⟨_⟩ <;> cvsz
      subst e
      cv_go_zero hs1 hs2 (cv_zero (v := v) (t1 := .F64) (t2 := .I32) (op := .TRUNC_SAT s (some .ZERO)) h1 h2 (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) ⟨_, rfl, uNwf (by decide)⟩ (fun c hc => ⟨_, rfl, tsat_ok⟩))
    | RELAXED_TRUNC s z =>
      have e : z = some .ZERO := by cases hw; rename_i h; revert h; rcases z with _ | ⟨_⟩ <;> cvsz
      subst e
      cv_go_zero hs1 hs2 (cv_zero (v := v) (t1 := .F64) (t2 := .I32) (op := .RELAXED_TRUNC s (some .ZERO)) h1 h2 (by show (_ : Nat) = 2 * _; simp only [dimv]; omega) ⟨_, rfl, uNwf (by decide)⟩ (fun c hc => ⟨_, rfl, rtr_ok⟩))
  all_goals first
    | (cases op; done)
    | (cases op <;> cases hw <;> (rename_i h; first | exact absurd h (by decide) | (revert h; cvsz)))
end
end Jeongbon.Rules
