import Jeongbon.Rules.VecFam3

/-!
# SIMD 느슨한 내적 더하기 `vextternop` (무신뢰, design.md 8.13)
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

theorem vextternop_tot {sh1 sh2 : ishape} (hsh1 : ishape.wf sh1) (hsh2 : ishape.wf sh2) {op : vextternop__ sh1 sh2} (hw : vextternop__.wf sh1 sh2 op) :
    ∃ c, «$vextternop__» sh1 sh2 op v1 v2 v3 = some c ∧ vec_.wf .V128 c := by
  rcases sh1 with ⟨⟨t1, M1⟩⟩; rcases sh2 with ⟨⟨t2, M2⟩⟩
  have h1 := shOk_of (ish_wf hsh1); have hs1 := sh_ok h1
  have h2 := shOk_of (ish_wf hsh2); have hs2 := sh_ok h2
  have d1 : lw t1 * dimv M1 = 16 := h1
  have d2 : lw t2 * dimv M2 = 16 := h2
  cases t1 <;> cases t2
  case I8.I32 =>
    simp only [lw] at d1 d2
    cases op
    obtain ⟨N', n1, n2⟩ := relaxed2_tot («$R_idot_add.Impl».wf) (P := fun n : Nat => 0 < n) (x := 2 * 8) (y := 32) (by decide) (by decide)
    obtain ⟨s2, r1, -⟩ := relaxed2_tot («$R_idot.Impl».wf) (P := fun _ : sx => True) (x := .S) (y := .U) trivial trivial
    have l1 := (lanes_ok (t := .I8) (M := M1) (v := v1)).1
    have l2 := (lanes_ok (t := .I8) (M := M1) (v := v2)).1
    obtain ⟨c2, a1, a2, -⟩ := mapM_tot (cs := «$lanes_» (.«%X%» .I8 M1) v2) (P := fun _ => True) (Q := fun _ => True)
      (f := fun c : iN 8 => (((«$relaxed2» («$R_idot») (sx) (@sx.S) (@sx.U)) >>= fun v => some v) >>= fun s => some («$extend__» 8 N' s c)))
      (fun _ _ => trivial) (fun c _ => ⟨_, bind_ok (bind_ok r1 rfl) rfl, trivial⟩)
    obtain ⟨ci, b1, b2, b3⟩ := ivrdot_tot n2 (is1 := («$lanes_» (.«%X%» .I8 M1) v1).map («$extend__» 8 N' .S)) (is2 := c2) (m := 2 * dimv M2)
      ((List.length_map ..).trans (l1.trans (by omega))) (a2.trans (l2.trans (by omega)))
    obtain ⟨cj, e1, e2, e3⟩ := ivadd_pairwise_tot (N := 32) (is := ci.map («$extend__» N' 32 .S)) ((List.length_map ..).trans b2) map_wf
    obtain ⟨c', f1, f2, -⟩ := inv_lanes_ok (t := .I32) (M := M2) (cs := cj) h2 ⟨e2, e3⟩
    obtain ⟨rs, g1, g2⟩ := vbinop_tot (v1 := c') (v2 := v3) (sh := .«%X%» .I32 M2) (ish_wf hsh2) (op := .ADD)
    fn_open; fn_step; fn_guess
    refine guess_mem g2 (fun g => ⟨inferInstance, ?_⟩)
    mstep (bind_ok n1 rfl)
    mstep (bind_ok hs1 rfl)
    mstep (bind_ok hs1 rfl)
    mstep (bind_ok a1 rfl)
    mstep (bind_ok b1 rfl)
    mstep (bind_ok (bind_ok hs2 (bind_ok (bind_ok e1 rfl) f1)) rfl)
    mstep (bind_ok (bind_ok hs2 g1) rfl)
    rfl
  all_goals first
    | (cases op; done)
    | (cases op <;> cases hw <;> (rename_i h; exact absurd h (by decide)))

end
end Jeongbon.Rules
