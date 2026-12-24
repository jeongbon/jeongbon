import Jeongbon.Elab.Go
import Jeongbon.Rules.VecRun2
import Jeongbon.Rules.VecFam4
import Jeongbon.Rules.VecFam5

/-!
# SIMD 명령을 증명 엔진에 잇기 (무신뢰, design.md 8.13)

명령마다 규칙(`Rules/VecRun*.lean`)을 부르는 한 줄이다. 결과는 명세의 함수로 적힌다:
`h : «$vbinop_» … = some rs`, `c ∈ rs`, `vec_.wf .V128 c`.
-/
namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Logic

section
variable {sh sh1 sh2 : shape} {ih ih1 ih2 : ishape} {bh : bshape}
theorem wfs1 {op : vunop_ sh} (h : instr.wf (.VUNOP sh op)) : shape.wf sh := by cases h; assumption
theorem wfs2 {op : vbinop_ sh} (h : instr.wf (.VBINOP sh op)) : shape.wf sh := by cases h; assumption
theorem wfs3 {op : vternop_ sh} (h : instr.wf (.VTERNOP sh op)) : shape.wf sh := by cases h; assumption
theorem wfsr {op : vrelop_ sh} (h : instr.wf (.VRELOP sh op)) : shape.wf sh := by cases h; assumption
theorem wfss {op : vshiftop_ ih} (h : instr.wf (.VSHIFTOP ih op)) : ishape.wf ih := by cases h; assumption
theorem wfsb (h : instr.wf (.VBITMASK ih)) : ishape.wf ih := by cases h; assumption
theorem wfsz {op : vswizzlop_ bh} (h : instr.wf (.VSWIZZLOP bh op)) : bshape.wf bh := by cases h; assumption
theorem wfx1 {op : vextunop__ ih1 ih2} (h : instr.wf (.VEXTUNOP ih2 ih1 op)) : ishape.wf ih1 ∧ ishape.wf ih2 ∧ vextunop__.wf ih1 ih2 op := by
  cases h; exact ⟨by assumption, by assumption, by assumption⟩
theorem wfx2 {op : vextbinop__ ih1 ih2} (h : instr.wf (.VEXTBINOP ih2 ih1 op)) : ishape.wf ih1 ∧ ishape.wf ih2 ∧ vextbinop__.wf ih1 ih2 op := by
  cases h; exact ⟨by assumption, by assumption, by assumption⟩
theorem wfx3 {op : vextternop__ ih1 ih2} (h : instr.wf (.VEXTTERNOP ih2 ih1 op)) : ishape.wf ih1 ∧ ishape.wf ih2 ∧ vextternop__.wf ih1 ih2 op := by
  cases h; exact ⟨by assumption, by assumption, by assumption⟩
theorem wfcv {op : vcvtop__ sh1 sh2} (h : instr.wf (.VCVTOP sh2 sh1 op)) : shape.wf sh1 ∧ shape.wf sh2 ∧ vcvtop__.wf sh1 sh2 op := by
  cases h; exact ⟨by assumption, by assumption, by assumption⟩
end

/-! ## 명세 함수의 전체성: 명령의 적격성에서 바로 -/
section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]
  {v1 v2 v3 : vec_ .V128} {sh sh1 sh2 : shape} {ih ih1 ih2 : ishape} {bh : bshape}
theorem to1 {op : vunop_ sh} (h : instr.wf (.VUNOP sh op)) : ∃ rs, «$vunop_» sh op v1 = some rs ∧ AllP (vec_.wf .V128) rs := vunop_tot (wfs1 h)
theorem to2 {op : vbinop_ sh} (h : instr.wf (.VBINOP sh op)) : ∃ rs, «$vbinop_» sh op v1 v2 = some rs ∧ AllP (vec_.wf .V128) rs := vbinop_tot (wfs2 h)
theorem to3 {op : vternop_ sh} (h : instr.wf (.VTERNOP sh op)) : ∃ rs, «$vternop_» sh op v1 v2 v3 = some rs ∧ AllP (vec_.wf .V128) rs := vternop_tot (wfs3 h)
theorem tor {op : vrelop_ sh} (h : instr.wf (.VRELOP sh op)) : type_of% (vrelop_tot (v1 := v1) (v2 := v2) (wfsr h) (op := op)) := vrelop_tot (wfsr h)
theorem tos {op : vshiftop_ ih} {k : u32} (h : instr.wf (.VSHIFTOP ih op)) : ∃ c, «$vshiftop_» ih op v1 k = some c ∧ vec_.wf .V128 c := vshiftop_tot (wfss h)
theorem toz {op : vswizzlop_ bh} (h : instr.wf (.VSWIZZLOP bh op)) : ∃ c, «$vswizzlop_» bh op v1 v2 = some c ∧ vec_.wf .V128 c := vswizzlop_tot (wfsz h)
theorem tox1 {op : vextunop__ ih1 ih2} (h : instr.wf (.VEXTUNOP ih2 ih1 op)) : ∃ c, «$vextunop__» ih1 ih2 op v1 = some c ∧ vec_.wf .V128 c := vextunop_tot (wfx1 h).1 (wfx1 h).2.1 (wfx1 h).2.2
theorem tox2 {op : vextbinop__ ih1 ih2} (h : instr.wf (.VEXTBINOP ih2 ih1 op)) : ∃ c, «$vextbinop__» ih1 ih2 op v1 v2 = some c ∧ vec_.wf .V128 c := vextbinop_tot (wfx2 h).1 (wfx2 h).2.1 (wfx2 h).2.2
theorem tox3 {op : vextternop__ ih1 ih2} (h : instr.wf (.VEXTTERNOP ih2 ih1 op)) : ∃ c, «$vextternop__» ih1 ih2 op v1 v2 v3 = some c ∧ vec_.wf .V128 c := vextternop_tot (wfx3 h).1 (wfx3 h).2.1 (wfx3 h).2.2
theorem tocv {op : vcvtop__ sh1 sh2} (h : instr.wf (.VCVTOP sh2 sh1 op)) : ∃ c, «$vcvtop__» sh1 sh2 op v1 = some c ∧ vec_.wf .V128 c := vcvtop_tot (wfcv h).1 (wfcv h).2.1 (wfcv h).2.2
end

/-- 명령 자신의 적격성: 본문의 사실에서 -/
macro "wpe_iwf" : tactic => `(tactic| first | (wpe_wfl; done) | with_reducible assumption | (wpe_wf; done))

/-! ## 명령마다 한 줄 -/
macro_rules
  | `(tactic| wpe_ext VUNOP) => `(tactic| (refine wp_vunop (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact to1 (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VBINOP) => `(tactic| (refine wp_vbinop (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact to2 (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VTERNOP) => `(tactic| (refine wp_vternop (v1 := ?v1) (v2 := ?v2) (v3 := ?v3) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact to3 (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VRELOP) => `(tactic| (refine wp_vrelop (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact tor (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VSHIFTOP) => `(tactic| (refine wp_vshiftop (v1 := ?v1) (k := ?k) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact tos (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VBITMASK) => `(tactic| (refine wp_vbitmask (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact vbitmaskop_tot (wfsb (by wpe_iwf)) (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl)))); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VSWIZZLOP) => `(tactic| (refine wp_vswizzlop (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact toz (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VEXTUNOP) => `(tactic| (refine wp_vextunop (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact tox1 (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VEXTBINOP) => `(tactic| (refine wp_vextbinop (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact tox2 (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VEXTTERNOP) => `(tactic| (refine wp_vextternop (v1 := ?v1) (v2 := ?v2) (v3 := ?v3) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact tox3 (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VCVTOP) => `(tactic| (refine wp_vcvtop (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (ht := ?ht) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case ht => exact tocv (by wpe_iwf)); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VVUNOP) => `(tactic| (refine wp_vvunop (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VVBINOP) => `(tactic| (refine wp_vvbinop (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VVTERNOP) => `(tactic| (refine wp_vvternop (v1 := ?v1) (v2 := ?v2) (v3 := ?v3) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VNARROW) => `(tactic| (refine wp_vnarrow (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VSPLAT) => `(tactic| (refine wp_vsplat (k := ?k) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VTESTOP) => `(tactic| (refine wp_vtestop (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VVTESTOP) => `(tactic| (refine wp_vvtestop (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VSHUFFLE) => `(tactic| (refine wp_vshuffle (v1 := ?v1) (v2 := ?v2) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hi => decide); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VREPLACE_LANE) => `(tactic| (refine wp_vreplace_lane (v1 := ?v1) (k := ?k) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hi => decide); (case hwo => wpe_iwf)))
  | `(tactic| wpe_ext VEXTRACT_LANE) => `(tactic| first
    | (refine wp_vextract_I8 (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hi => decide); (case hwo => wpe_iwf))
    | (refine wp_vextract_I16 (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hi => decide); (case hwo => wpe_iwf))
    | (refine wp_vextract_num (v1 := ?v1) (ht := ?ht) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) ?_ ?_ ?_ ?_ ?_; (case ht => (first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl)))); (case hops => wpe_ops); (case hi => decide); (case hwo => wpe_iwf)))

end Jeongbon.Elab
