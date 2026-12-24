import Jeongbon.Logic.SeesBase

/-! "앞 규칙이 안 맞음" 조건마다 하나씩, 인스턴스 하나의 국소성 (무신뢰, SeesBase 참조). -/

namespace Jeongbon.Logic
open Jeongbon.Wasm
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem own_idx {mi : moduleinst} {f : frame} {i a : Nat} (hf : OwnF mi f) {_ : ∀ v : Nat, Decidable (v = a)}
    (h : (f.MODULE.FUNCS[i]? >>= fun v => some (decide (v = a))) = some true) : a ∈ mi.FUNCS := by
  cases hx : f.MODULE.FUNCS[i]? with
  | none => simp [hx] at h
  | some b =>
    simp only [hx, bind, Option.bind_some, Option.some.injEq, decide_eq_true_eq] at h
    subst h; exact hf.1.funcs _ (List.mem_of_getElem? hx)

set_option hygiene false in
/-- 가지마다 같은 생성자를 다시 쓰고, 남은 전제를 접근자 등식으로 옮긴다 -/
macro "moveso" : tactic => `(tactic| (
  intro mi s f l s2 hr hos hf hl hS hs1 hs2 hz1 hz2
  have mark : True := trivial
  cases hr
  all_goals (first | (exfalso; simp [ownI, ownR] at hl; done) | skip)
  all_goals same_ctor s s2 with mark hs2 hz2
  all_goals first
   | else_mo hos hf hl hS hs1 hs2 hz1 hz2
   | (intro h; exact h)
   | (intro h; simp only [hS.global hf.1, hS.table hf.1, hS.elem hf.1, hS.data hf.1, hS.tag hf.1, hS.mem, bt_sees (s := s) (s2 := s2)]; exact h; done)
   | (simp only [List.append_eq, ownB_append, ownB_cons, ownI_ref] at hl
      intro h v e
      first | exact ref_ok_own hS hs2 hl.1 (h v e) | exact ref_ok_own hS hs2 hl.2.1 (h v e))
   | (have ha := own_idx hf (by assumption)
      intro h
      first
        | exact lt_iff_get (hS.funcs _ ha) h
        | (rw [hS.func ha]; exact h)
        | (simp only [hS.func ha]; exact h))
   | (have ha := hl; simp only [List.append_eq, ownB_append, ownB_cons, ownB_nil, ownI, and_true] at ha
      first | replace ha := ha.2.1.2 | replace ha := ha.2
      intro h
      first
        | exact lt_iff_get (hS.funcs _ ha) h
        | (rw [hS.func ha]; exact h)
        | (simp only [hS.func ha]; exact h))
   | skip))

theorem mo_else3 : MovesO «Step_read.else3» := by moveso
theorem mo_else5 : MovesO «Step_read.else5» := by moveso
theorem mo_else21 : MovesO «Step_read.else21» := by moveso
theorem mo_else33 : MovesO «Step_read.else33» := by moveso
theorem mo_else34 : MovesO «Step_read.else34» := by moveso
theorem mo_else35 : MovesO «Step_read.else35» := by moveso
theorem mo_else36 : MovesO «Step_read.else36» := by moveso
theorem mo_else45 : MovesO «Step_read.else45» := by moveso
theorem mo_else46 : MovesO «Step_read.else46» := by moveso
theorem mo_else47 : MovesO «Step_read.else47» := by moveso
theorem mo_else48 : MovesO «Step_read.else48» := by moveso
theorem mo_else49 : MovesO «Step_read.else49» := by moveso
theorem mo_else50 : MovesO «Step_read.else50» := by moveso
theorem mo_else51 : MovesO «Step_read.else51» := by moveso
theorem mo_else52 : MovesO «Step_read.else52» := by moveso
theorem mo_else53 : MovesO «Step_read.else53» := by moveso
theorem mo_else54 : MovesO «Step_read.else54» := by moveso
theorem mo_else55 : MovesO «Step_read.else55» := by moveso
theorem mo_else56 : MovesO «Step_read.else56» := by moveso
theorem mo_else57 : MovesO «Step_read.else57» := by moveso
theorem mo_else58 : MovesO «Step_read.else58» := by moveso
theorem mo_else59 : MovesO «Step_read.else59» := by moveso
theorem mo_else60 : MovesO «Step_read.else60» := by moveso
theorem mo_else61 : MovesO «Step_read.else61» := by moveso
theorem mo_else62 : MovesO «Step_read.else62» := by moveso
theorem mo_else63 : MovesO «Step_read.else63» := by moveso
theorem mo_else64 : MovesO «Step_read.else64» := by moveso
theorem mo_else65 : MovesO «Step_read.else65» := by moveso
theorem mo_else66 : MovesO «Step_read.else66» := by moveso
theorem mo_else67 : MovesO «Step_read.else67» := by moveso
theorem mo_else68 : MovesO «Step_read.else68» := by moveso
theorem mo_else71 : MovesO «Step_read.else71» := by moveso
theorem mo_else72 : MovesO «Step_read.else72» := by moveso
theorem mo_else73 : MovesO «Step_read.else73» := by moveso
theorem mo_else74 : MovesO «Step_read.else74» := by moveso
theorem mo_else155 : MovesO «Step_read.else155» := by moveso
theorem mo_else156 : MovesO «Step_read.else156» := by moveso
theorem mo_else157 : MovesO «Step_read.else157» := by moveso
theorem mo_else158 : MovesO «Step_read.else158» := by moveso
theorem mo_else167 : MovesO «Step_read.else167» := by moveso
theorem mo_else168 : MovesO «Step_read.else168» := by moveso
theorem mo_else169 : MovesO «Step_read.else169» := by moveso
theorem mo_else170 : MovesO «Step_read.else170» := by moveso
theorem mo_else171 : MovesO «Step_read.else171» := by moveso
theorem mo_else172 : MovesO «Step_read.else172» := by moveso
theorem mo_else173 : MovesO «Step_read.else173» := by moveso
theorem mo_else174 : MovesO «Step_read.else174» := by moveso
theorem mo_else175 : MovesO «Step_read.else175» := by moveso
theorem mo_else176 : MovesO «Step_read.else176» := by moveso
theorem mo_else177 : MovesO «Step_read.else177» := by moveso
theorem mo_else178 : MovesO «Step_read.else178» := by moveso
theorem mo_else179 : MovesO «Step_read.else179» := by moveso
theorem mo_else180 : MovesO «Step_read.else180» := by moveso
theorem mo_else181 : MovesO «Step_read.else181» := by moveso
theorem mo_else182 : MovesO «Step_read.else182» := by moveso
theorem mo_else183 : MovesO «Step_read.else183» := by moveso
theorem mo_else184 : MovesO «Step_read.else184» := by moveso
theorem mo_else185 : MovesO «Step_read.else185» := by moveso
theorem mo_else186 : MovesO «Step_read.else186» := by moveso
theorem mo_else187 : MovesO «Step_read.else187» := by moveso
theorem mo_else188 : MovesO «Step_read.else188» := by moveso
theorem mo_else189 : MovesO «Step_read.else189» := by moveso
theorem mo_else190 : MovesO «Step_read.else190» := by moveso
theorem mo_else193 : MovesO «Step_read.else193» := by moveso
theorem mo_else194 : MovesO «Step_read.else194» := by moveso
theorem mo_else195 : MovesO «Step_read.else195» := by moveso
theorem mo_else196 : MovesO «Step_read.else196» := by moveso
theorem mo_else200 : MovesO «Step_read.else200» := by moveso
theorem mo_else202 : MovesO «Step_read.else202» := by moveso
theorem mo_else218 : MovesO «Step_read.else218» := by moveso
theorem mo_else219 : MovesO «Step_read.else219» := by moveso
theorem mo_else224 : MovesO «Step_read.else224» := by moveso
theorem mo_else225 : MovesO «Step_read.else225» := by moveso
theorem mo_else226 : MovesO «Step_read.else226» := by moveso
theorem mo_else230 : MovesO «Step_read.else230» := by moveso
theorem mo_else231 : MovesO «Step_read.else231» := by moveso
theorem mo_else235 : MovesO «Step_read.else235» := by moveso
theorem mo_else236 : MovesO «Step_read.else236» := by moveso

/-- 읽기 규칙의 국소성 -/
theorem read_moveso (l' : List instr) : MovesO (fun c => Step_read c l') := by moveso

end
end Jeongbon.Logic
