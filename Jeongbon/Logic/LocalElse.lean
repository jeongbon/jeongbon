import Jeongbon.Logic.LocalBase

/-! 생성: `_build`가 아니라 여기서 한 줄씩 같은 전술이다. "앞 규칙이 안 맞음" 조건마다 하나 (무신뢰, LocalBase 참조). -/

namespace Jeongbon.Logic
open Jeongbon.Wasm
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option hygiene false in
/-- 가지마다 같은 생성자를 다시 쓰고, 남은 전제(메모리의 길이·타입·읽은 바이트·값 타입·"앞 규칙이 안 맞음")를 채운다 -/
macro "moves" : tactic => `(tactic| (
  intro s f l M hr hS hs1 hz1 hs2 hz2 hL hA
  have mark : True := trivial
  cases hr
  all_goals (first | (exfalso; refine hA .wild ?_; simp [fpF, foc, isValI, fpP]; done) | skip)
  all_goals same_ctor s (pm M s) with mark hs2 hz2
  all_goals first
   | else_mv hS hs1 hz1 hs2 hz2 hL hA
   | (intro h; simp only [mem_ty hS, bt_pm]; exact h; done)
   | (simp only [lnF, foc_val, foc, isValI, isValI_to_instr, lnP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append] at hL
      first
        | (intro h; simp only [mem_len hS _ _ (hL _ (List.Mem.head _))]; exact h; done)
        | (intro h; simp only [mem_len hS _ _ (hL _ (List.Mem.head _)), mem_len hS _ _ (hL _ (.tail _ (.head _)))]
           exact h; done))
   | (intro h v e; first | (have q := ref_ok_pm hs2 (h v e); exact q) | fail "값 타입")
   | (simp only [lnF, foc_val, foc, isValI, isValI_to_instr, lnP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append] at hL
      simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append] at hA
      have hl := hL _ (List.Mem.head _)
      have hh := hA _ (List.Mem.head _)
      intro h
      first
        | (have q := mem_slice hS f _ _ _ _ rfl hl hh; first | exact rd1 q h | exact rd2 q h)
        | (have hN := of_decide_eq_true ‹decide (_ = «$atomsize» _ _) = true›
           rw [← hN] at hh
           have q := mem_slice hS f _ _ _ _ rfl hl hh; exact rd1 q h))))

theorem mv_else3 : Moves «Step_read.else3» := by moves
theorem mv_else5 : Moves «Step_read.else5» := by moves
theorem mv_else21 : Moves «Step_read.else21» := by moves
theorem mv_else33 : Moves «Step_read.else33» := by moves
theorem mv_else34 : Moves «Step_read.else34» := by moves
theorem mv_else35 : Moves «Step_read.else35» := by moves
theorem mv_else36 : Moves «Step_read.else36» := by moves
theorem mv_else45 : Moves «Step_read.else45» := by moves
theorem mv_else46 : Moves «Step_read.else46» := by moves
theorem mv_else47 : Moves «Step_read.else47» := by moves
theorem mv_else48 : Moves «Step_read.else48» := by moves
theorem mv_else49 : Moves «Step_read.else49» := by moves
theorem mv_else50 : Moves «Step_read.else50» := by moves
theorem mv_else51 : Moves «Step_read.else51» := by moves
theorem mv_else52 : Moves «Step_read.else52» := by moves
theorem mv_else53 : Moves «Step_read.else53» := by moves
theorem mv_else54 : Moves «Step_read.else54» := by moves
theorem mv_else55 : Moves «Step_read.else55» := by moves
theorem mv_else56 : Moves «Step_read.else56» := by moves
theorem mv_else57 : Moves «Step_read.else57» := by moves
theorem mv_else58 : Moves «Step_read.else58» := by moves
theorem mv_else59 : Moves «Step_read.else59» := by moves
theorem mv_else60 : Moves «Step_read.else60» := by moves
theorem mv_else61 : Moves «Step_read.else61» := by moves
theorem mv_else62 : Moves «Step_read.else62» := by moves
theorem mv_else63 : Moves «Step_read.else63» := by moves
theorem mv_else64 : Moves «Step_read.else64» := by moves
theorem mv_else65 : Moves «Step_read.else65» := by moves
theorem mv_else66 : Moves «Step_read.else66» := by moves
theorem mv_else67 : Moves «Step_read.else67» := by moves
theorem mv_else68 : Moves «Step_read.else68» := by moves
theorem mv_else71 : Moves «Step_read.else71» := by moves
theorem mv_else72 : Moves «Step_read.else72» := by moves
theorem mv_else73 : Moves «Step_read.else73» := by moves
theorem mv_else74 : Moves «Step_read.else74» := by moves
theorem mv_else155 : Moves «Step_read.else155» := by moves
theorem mv_else156 : Moves «Step_read.else156» := by moves
theorem mv_else157 : Moves «Step_read.else157» := by moves
theorem mv_else158 : Moves «Step_read.else158» := by moves
theorem mv_else167 : Moves «Step_read.else167» := by moves
theorem mv_else168 : Moves «Step_read.else168» := by moves
theorem mv_else169 : Moves «Step_read.else169» := by moves
theorem mv_else170 : Moves «Step_read.else170» := by moves
theorem mv_else171 : Moves «Step_read.else171» := by moves
theorem mv_else172 : Moves «Step_read.else172» := by moves
theorem mv_else173 : Moves «Step_read.else173» := by moves
theorem mv_else174 : Moves «Step_read.else174» := by moves
theorem mv_else175 : Moves «Step_read.else175» := by moves
theorem mv_else176 : Moves «Step_read.else176» := by moves
theorem mv_else177 : Moves «Step_read.else177» := by moves
theorem mv_else178 : Moves «Step_read.else178» := by moves
theorem mv_else179 : Moves «Step_read.else179» := by moves
theorem mv_else180 : Moves «Step_read.else180» := by moves
theorem mv_else181 : Moves «Step_read.else181» := by moves
theorem mv_else182 : Moves «Step_read.else182» := by moves
theorem mv_else183 : Moves «Step_read.else183» := by moves
theorem mv_else184 : Moves «Step_read.else184» := by moves
theorem mv_else185 : Moves «Step_read.else185» := by moves
theorem mv_else186 : Moves «Step_read.else186» := by moves
theorem mv_else187 : Moves «Step_read.else187» := by moves
theorem mv_else188 : Moves «Step_read.else188» := by moves
theorem mv_else189 : Moves «Step_read.else189» := by moves
theorem mv_else190 : Moves «Step_read.else190» := by moves
theorem mv_else193 : Moves «Step_read.else193» := by moves
theorem mv_else194 : Moves «Step_read.else194» := by moves
theorem mv_else195 : Moves «Step_read.else195» := by moves
theorem mv_else196 : Moves «Step_read.else196» := by moves
theorem mv_else200 : Moves «Step_read.else200» := by moves
theorem mv_else202 : Moves «Step_read.else202» := by moves
theorem mv_else218 : Moves «Step_read.else218» := by moves
theorem mv_else219 : Moves «Step_read.else219» := by moves
theorem mv_else224 : Moves «Step_read.else224» := by moves
theorem mv_else225 : Moves «Step_read.else225» := by moves
theorem mv_else226 : Moves «Step_read.else226» := by moves
theorem mv_else230 : Moves «Step_read.else230» := by moves
theorem mv_else231 : Moves «Step_read.else231» := by moves
theorem mv_else235 : Moves «Step_read.else235» := by moves
theorem mv_else236 : Moves «Step_read.else236» := by moves

end
end Jeongbon.Logic
