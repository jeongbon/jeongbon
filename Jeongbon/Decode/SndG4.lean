import Jeongbon.Decode.Gen4
import Jeongbon.Decode.SndH3

/-! # 생성된 파서 건전성 정리 (gen/sndgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

macro_rules | `(tactic| ok_rw) => `(tactic| simp only [okc_bit___ok__eq, okc_byte___ok__eq, okc_char___ok__eq, okc_cvtop___inst0_EXTEND_ok__eq, okc_cvtop___inst0_WRAP_ok__eq, okc_cvtop___inst1_REINTERPRET_ok__eq, okc_cvtop___inst2_REINTERPRET_ok__eq, okc_cvtop___inst3_DEMOTE_ok__eq, okc_cvtop___inst3_PROMOTE_ok__eq, okc_dim___ok__eq, okc_fNmag_NAN_ok__eq, okc_fNmag_NORM_ok__eq, okc_instr_VNARROW_ok__eq, okc_list___ok__eq, okc_loadop__inst0_____ok__eq, okc_name___ok__eq, okc_relaxed2___ok__eq, okc_relaxed4___ok__eq, okc_sN___ok__eq, okc_shape__X__ok__eq, okc_storeop__inst0___ok__eq, okc_sz___ok__eq, okc_uN___ok__eq, okc_unop__inst0_EXTEND_ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq, okc_vbinop__inst0_AVGRU_ok__eq, okc_vbinop__inst0_MAX_ok__eq, okc_vbinop__inst0_MIN_ok__eq, okc_vbinop__inst0_MUL_ok__eq, okc_vbinop__inst0_Q15MULR_SATS_ok__eq, okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq, okc_vcvtop___inst3_DEMOTE_ok__eq, okc_vcvtop___inst3_PROMOTELOW_ok__eq, okc_vextbinop___inst0_DOTS_ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq, okc_vextbinop___inst0_RELAXED_DOTS_ok__eq, okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq, okc_vloadop__ZERO_ok__eq, okc_vloadop__SHAPE_X____ok__eq, okc_vrelop__inst0_GE_ok__eq, okc_vrelop__inst0_GT_ok__eq, okc_vrelop__inst0_LE_ok__eq, okc_vrelop__inst0_LT_ok__eq, okc_vunop__inst0_POPCNT_ok__eq, ishape_ok_eq, bshape_ok_eq, vextract_ok_eq, vshuffle_ok_eq, inv_fbytes_eq, inv_ibytes_eq])

/-! ## Bimport -/

theorem snd_pimport.b0 {f : Nat} {s : List Nat} {v : («import»)} {r : List Nat} (h : pimport.b0 f s = some (v, r)) (hs : AllB s) :
    «import».wf v ∧ ∃ b, s = b ++ r ∧ Bimport b v := by
  unfold pimport.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bname e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bname e2 (by allb)
  obtain ⟨wf2, b2, rfl, d2⟩ := snd_Bexterntype e3 (by allb)
  refine ⟨?_, (b0 ++ b1 ++ b2), by simp, ?_⟩
  rotate_left
  refine Bimport.prod0 (v1 := (b0 ++ b1 ++ b2)) (v2 := b0) (v3 := b1) (v4 := b2) (v5 := b0) (v6 := b1) (v7 := b2)  ?_ ?_ ?_ rfl rfl d0 rfl d1 rfl d2
  · wfa
  · wfa
  · wfa
  wf_build

theorem snd_Bimport {f : Nat} {s : List Nat} {v : («import»)} {r : List Nat} (h : pimport f s = some (v, r)) (hs : AllB s) :
    «import».wf v ∧ ∃ b, s = b ++ r ∧ Bimport b v := by
  unfold pimport at h
  snd_disp

/-! ## Bexport -/

theorem snd_pexport.b0 {f : Nat} {s : List Nat} {v : («export»)} {r : List Nat} (h : pexport.b0 f s = some (v, r)) (hs : AllB s) :
    «export».wf v ∧ ∃ b, s = b ++ r ∧ Bexport b v := by
  unfold pexport.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bname e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bexternidx e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bexport.prod0 (v1 := (b0 ++ b1)) (v2 := b0) (v3 := b1) (v4 := b0) (v5 := b1)  ?_ ?_ rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_Bexport {f : Nat} {s : List Nat} {v : («export»)} {r : List Nat} (h : pexport f s = some (v, r)) (hs : AllB s) :
    «export».wf v ∧ ∃ b, s = b ++ r ∧ Bexport b v := by
  unfold pexport at h
  snd_disp

/-! ## Bfunc -/

theorem snd_pfunc.b0 {f : Nat} {s : List Nat} {v : (code)} {r : List Nat} (h : pfunc.b0 f s = some (v, r)) (hs : AllB s) :
    code.wf v ∧ ∃ b, s = b ++ r ∧ Bfunc b v := by
  unfold pfunc.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Blocals h hs)) e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bexpr e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  conv => arg 2; simp only [← concat_eq]
  unhide_at e1 «loc**»
  unhide «loc**»
  refine Bfunc.prod0 (v3 := (b0 ++ b1)) (v4 := b0) (v5 := b1) (v6 := b0) (v7 := b1) («loc**» := «loc**») ?_ ?_ rfl rfl ?_ rfl d1 ?_
  · wfa
  · wfa
  · simpa only [List.map_id'] using d0
  · conda
  wf_build

theorem snd_Bfunc {f : Nat} {s : List Nat} {v : (code)} {r : List Nat} (h : pfunc f s = some (v, r)) (hs : AllB s) :
    code.wf v ∧ ∃ b, s = b ++ r ∧ Bfunc b v := by
  unfold pfunc at h
  snd_disp

/-! ## Bstart -/

theorem snd_pstart.b0 {f : Nat} {s : List Nat} {v : (List (start))} {r : List Nat} (h : pstart.b0 f s = some (v, r)) (hs : AllB s) :
    (∀ x ∈ v, start.wf x) ∧ ∃ b, s = b ++ r ∧ Bstart b v := by
  unfold pstart.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bfuncidx e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bstart.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bstart {f : Nat} {s : List Nat} {v : (List (start))} {r : List Nat} (h : pstart f s = some (v, r)) (hs : AllB s) :
    (∀ x ∈ v, start.wf x) ∧ ∃ b, s = b ++ r ∧ Bstart b v := by
  unfold pstart at h
  snd_disp

/-! ## Bdatacnt -/

theorem snd_pdatacnt.b0 {f : Nat} {s : List Nat} {v : (List (u32))} {r : List Nat} (h : pdatacnt.b0 f s = some (v, r)) (hs : AllB s) :
    (∀ x ∈ v, u32.wf x) ∧ ∃ b, s = b ++ r ∧ Bdatacnt b v := by
  unfold pdatacnt.b0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  unhide_at e1 n'
  unhide n'
  refine Bdatacnt.prod0 (v1 := b0) (n' := n') ?_ ?_ d0
  · compa
  · compa
  wf_build

theorem snd_Bdatacnt {f : Nat} {s : List Nat} {v : (List (u32))} {r : List Nat} (h : pdatacnt f s = some (v, r)) (hs : AllB s) :
    (∀ x ∈ v, u32.wf x) ∧ ∃ b, s = b ++ r ∧ Bdatacnt b v := by
  unfold pdatacnt at h
  snd_disp

/-! ## Bmagic -/

theorem snd_pmagic.b0 {f : Nat} {s : List Nat} {v : (Unit)} {r : List Nat} (h : pmagic.b0 f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bmagic b v := by
  unfold pmagic.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨([0] ++ [97] ++ [115] ++ [109]), by simp, ?_⟩
  refine Bmagic.prod0 (v1 := ([0] ++ [97] ++ [115] ++ [109])) (v2 := [0]) (v3 := [97]) (v4 := [115]) (v5 := [109]) (v6 := [0]) (v7 := [97]) (v8 := [115]) (v9 := [109])  rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem snd_Bmagic {f : Nat} {s : List Nat} {v : (Unit)} {r : List Nat} (h : pmagic f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bmagic b v := by
  unfold pmagic at h
  snd_disp

/-! ## Bversion -/

theorem snd_pversion.b0 {f : Nat} {s : List Nat} {v : (Unit)} {r : List Nat} (h : pversion.b0 f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bversion b v := by
  unfold pversion.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨([1] ++ [0] ++ [0] ++ [0]), by simp, ?_⟩
  refine Bversion.prod0 (v1 := ([1] ++ [0] ++ [0] ++ [0])) (v2 := [1]) (v3 := [0]) (v4 := [0]) (v5 := [0]) (v6 := [1]) (v7 := [0]) (v8 := [0]) (v9 := [0])  rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem snd_Bversion {f : Nat} {s : List Nat} {v : (Unit)} {r : List Nat} (h : pversion f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bversion b v := by
  unfold pversion at h
  snd_disp

end Jeongbon.Decode
