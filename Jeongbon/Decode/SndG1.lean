import Jeongbon.Decode.Gen1
import Jeongbon.Decode.Snd0

/-! # 생성된 파서 건전성 정리 (gen/sndgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

macro_rules | `(tactic| ok_rw) => `(tactic| simp only [okc_bit___ok__eq, okc_byte___ok__eq, okc_char___ok__eq, okc_cvtop___inst0_EXTEND_ok__eq, okc_cvtop___inst0_WRAP_ok__eq, okc_cvtop___inst1_REINTERPRET_ok__eq, okc_cvtop___inst2_REINTERPRET_ok__eq, okc_cvtop___inst3_DEMOTE_ok__eq, okc_cvtop___inst3_PROMOTE_ok__eq, okc_dim___ok__eq, okc_fNmag_NAN_ok__eq, okc_fNmag_NORM_ok__eq, okc_instr_VNARROW_ok__eq, okc_list___ok__eq, okc_loadop__inst0_____ok__eq, okc_name___ok__eq, okc_relaxed2___ok__eq, okc_relaxed4___ok__eq, okc_sN___ok__eq, okc_shape__X__ok__eq, okc_storeop__inst0___ok__eq, okc_sz___ok__eq, okc_uN___ok__eq, okc_unop__inst0_EXTEND_ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq, okc_vbinop__inst0_AVGRU_ok__eq, okc_vbinop__inst0_MAX_ok__eq, okc_vbinop__inst0_MIN_ok__eq, okc_vbinop__inst0_MUL_ok__eq, okc_vbinop__inst0_Q15MULR_SATS_ok__eq, okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq, okc_vcvtop___inst3_DEMOTE_ok__eq, okc_vcvtop___inst3_PROMOTELOW_ok__eq, okc_vextbinop___inst0_DOTS_ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq, okc_vextbinop___inst0_RELAXED_DOTS_ok__eq, okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq, okc_vloadop__ZERO_ok__eq, okc_vloadop__SHAPE_X____ok__eq, okc_vrelop__inst0_GE_ok__eq, okc_vrelop__inst0_GT_ok__eq, okc_vrelop__inst0_LE_ok__eq, okc_vrelop__inst0_LT_ok__eq, okc_vunop__inst0_POPCNT_ok__eq, ishape_ok_eq, bshape_ok_eq, vextract_ok_eq, vshuffle_ok_eq, inv_fbytes_eq, inv_ibytes_eq])

/-! ## Btypeidx -/

theorem snd_ptypeidx.b0 {f : Nat} {s : List Nat} {v : typeidx} {r : List Nat} (h : ptypeidx.b0 f s = some (v, r)) (hs : AllB s) :
    typeidx.wf v ∧ ∃ b, s = b ++ r ∧ Btypeidx b v := by
  unfold ptypeidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Btypeidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Btypeidx {f : Nat} {s : List Nat} {v : typeidx} {r : List Nat} (h : ptypeidx f s = some (v, r)) (hs : AllB s) :
    typeidx.wf v ∧ ∃ b, s = b ++ r ∧ Btypeidx b v := by
  unfold ptypeidx at h
  snd_disp

/-! ## Btagidx -/

theorem snd_ptagidx.b0 {f : Nat} {s : List Nat} {v : tagidx} {r : List Nat} (h : ptagidx.b0 f s = some (v, r)) (hs : AllB s) :
    tagidx.wf v ∧ ∃ b, s = b ++ r ∧ Btagidx b v := by
  unfold ptagidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Btagidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Btagidx {f : Nat} {s : List Nat} {v : tagidx} {r : List Nat} (h : ptagidx f s = some (v, r)) (hs : AllB s) :
    tagidx.wf v ∧ ∃ b, s = b ++ r ∧ Btagidx b v := by
  unfold ptagidx at h
  snd_disp

/-! ## Bglobalidx -/

theorem snd_pglobalidx.b0 {f : Nat} {s : List Nat} {v : globalidx} {r : List Nat} (h : pglobalidx.b0 f s = some (v, r)) (hs : AllB s) :
    globalidx.wf v ∧ ∃ b, s = b ++ r ∧ Bglobalidx b v := by
  unfold pglobalidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bglobalidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bglobalidx {f : Nat} {s : List Nat} {v : globalidx} {r : List Nat} (h : pglobalidx f s = some (v, r)) (hs : AllB s) :
    globalidx.wf v ∧ ∃ b, s = b ++ r ∧ Bglobalidx b v := by
  unfold pglobalidx at h
  snd_disp

/-! ## Bmemidx -/

theorem snd_pmemidx.b0 {f : Nat} {s : List Nat} {v : memidx} {r : List Nat} (h : pmemidx.b0 f s = some (v, r)) (hs : AllB s) :
    memidx.wf v ∧ ∃ b, s = b ++ r ∧ Bmemidx b v := by
  unfold pmemidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bmemidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bmemidx {f : Nat} {s : List Nat} {v : memidx} {r : List Nat} (h : pmemidx f s = some (v, r)) (hs : AllB s) :
    memidx.wf v ∧ ∃ b, s = b ++ r ∧ Bmemidx b v := by
  unfold pmemidx at h
  snd_disp

/-! ## Btableidx -/

theorem snd_ptableidx.b0 {f : Nat} {s : List Nat} {v : tableidx} {r : List Nat} (h : ptableidx.b0 f s = some (v, r)) (hs : AllB s) :
    tableidx.wf v ∧ ∃ b, s = b ++ r ∧ Btableidx b v := by
  unfold ptableidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Btableidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Btableidx {f : Nat} {s : List Nat} {v : tableidx} {r : List Nat} (h : ptableidx f s = some (v, r)) (hs : AllB s) :
    tableidx.wf v ∧ ∃ b, s = b ++ r ∧ Btableidx b v := by
  unfold ptableidx at h
  snd_disp

/-! ## Bfuncidx -/

theorem snd_pfuncidx.b0 {f : Nat} {s : List Nat} {v : funcidx} {r : List Nat} (h : pfuncidx.b0 f s = some (v, r)) (hs : AllB s) :
    funcidx.wf v ∧ ∃ b, s = b ++ r ∧ Bfuncidx b v := by
  unfold pfuncidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bfuncidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bfuncidx {f : Nat} {s : List Nat} {v : funcidx} {r : List Nat} (h : pfuncidx f s = some (v, r)) (hs : AllB s) :
    funcidx.wf v ∧ ∃ b, s = b ++ r ∧ Bfuncidx b v := by
  unfold pfuncidx at h
  snd_disp

/-! ## Bdataidx -/

theorem snd_pdataidx.b0 {f : Nat} {s : List Nat} {v : dataidx} {r : List Nat} (h : pdataidx.b0 f s = some (v, r)) (hs : AllB s) :
    dataidx.wf v ∧ ∃ b, s = b ++ r ∧ Bdataidx b v := by
  unfold pdataidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bdataidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bdataidx {f : Nat} {s : List Nat} {v : dataidx} {r : List Nat} (h : pdataidx f s = some (v, r)) (hs : AllB s) :
    dataidx.wf v ∧ ∃ b, s = b ++ r ∧ Bdataidx b v := by
  unfold pdataidx at h
  snd_disp

/-! ## Belemidx -/

theorem snd_pelemidx.b0 {f : Nat} {s : List Nat} {v : elemidx} {r : List Nat} (h : pelemidx.b0 f s = some (v, r)) (hs : AllB s) :
    elemidx.wf v ∧ ∃ b, s = b ++ r ∧ Belemidx b v := by
  unfold pelemidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Belemidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Belemidx {f : Nat} {s : List Nat} {v : elemidx} {r : List Nat} (h : pelemidx f s = some (v, r)) (hs : AllB s) :
    elemidx.wf v ∧ ∃ b, s = b ++ r ∧ Belemidx b v := by
  unfold pelemidx at h
  snd_disp

/-! ## Blocalidx -/

theorem snd_plocalidx.b0 {f : Nat} {s : List Nat} {v : localidx} {r : List Nat} (h : plocalidx.b0 f s = some (v, r)) (hs : AllB s) :
    localidx.wf v ∧ ∃ b, s = b ++ r ∧ Blocalidx b v := by
  unfold plocalidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Blocalidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Blocalidx {f : Nat} {s : List Nat} {v : localidx} {r : List Nat} (h : plocalidx f s = some (v, r)) (hs : AllB s) :
    localidx.wf v ∧ ∃ b, s = b ++ r ∧ Blocalidx b v := by
  unfold plocalidx at h
  snd_disp

/-! ## Bfieldidx -/

theorem snd_pfieldidx.b0 {f : Nat} {s : List Nat} {v : fieldidx} {r : List Nat} (h : pfieldidx.b0 f s = some (v, r)) (hs : AllB s) :
    fieldidx.wf v ∧ ∃ b, s = b ++ r ∧ Bfieldidx b v := by
  unfold pfieldidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bfieldidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bfieldidx {f : Nat} {s : List Nat} {v : fieldidx} {r : List Nat} (h : pfieldidx f s = some (v, r)) (hs : AllB s) :
    fieldidx.wf v ∧ ∃ b, s = b ++ r ∧ Bfieldidx b v := by
  unfold pfieldidx at h
  snd_disp

/-! ## Blabelidx -/

theorem snd_plabelidx.b0 {f : Nat} {s : List Nat} {v : labelidx} {r : List Nat} (h : plabelidx.b0 f s = some (v, r)) (hs : AllB s) :
    labelidx.wf v ∧ ∃ b, s = b ++ r ∧ Blabelidx b v := by
  unfold plabelidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Blabelidx.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Blabelidx {f : Nat} {s : List Nat} {v : labelidx} {r : List Nat} (h : plabelidx f s = some (v, r)) (hs : AllB s) :
    labelidx.wf v ∧ ∃ b, s = b ++ r ∧ Blabelidx b v := by
  unfold plabelidx at h
  snd_disp

/-! ## Bs33 -/

theorem snd_ps33.b0 {f : Nat} {s : List Nat} {v : s33} {r : List Nat} (h : ps33.b0 f s = some (v, r)) (hs : AllB s) :
    s33.wf v ∧ ∃ b, s = b ++ r ∧ Bs33 b v := by
  unfold ps33.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_sN' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bs33.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bs33 {f : Nat} {s : List Nat} {v : s33} {r : List Nat} (h : ps33 f s = some (v, r)) (hs : AllB s) :
    s33.wf v ∧ ∃ b, s = b ++ r ∧ Bs33 b v := by
  unfold ps33 at h
  snd_disp

/-! ## Bi32 -/

theorem snd_pi32.b0 {f : Nat} {s : List Nat} {v : i32} {r : List Nat} (h : pi32.b0 f s = some (v, r)) (hs : AllB s) :
    i32.wf v ∧ ∃ b, s = b ++ r ∧ Bi32 b v := by
  unfold pi32.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_iN' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bi32.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bi32 {f : Nat} {s : List Nat} {v : i32} {r : List Nat} (h : pi32 f s = some (v, r)) (hs : AllB s) :
    i32.wf v ∧ ∃ b, s = b ++ r ∧ Bi32 b v := by
  unfold pi32 at h
  snd_disp

/-! ## Bi64 -/

theorem snd_pi64.b0 {f : Nat} {s : List Nat} {v : i64} {r : List Nat} (h : pi64.b0 f s = some (v, r)) (hs : AllB s) :
    i64.wf v ∧ ∃ b, s = b ++ r ∧ Bi64 b v := by
  unfold pi64.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_iN' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bi64.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bi64 {f : Nat} {s : List Nat} {v : i64} {r : List Nat} (h : pi64 f s = some (v, r)) (hs : AllB s) :
    i64.wf v ∧ ∃ b, s = b ++ r ∧ Bi64 b v := by
  unfold pi64 at h
  snd_disp

/-! ## Bf32 -/

theorem snd_pf32.b0 {f : Nat} {s : List Nat} {v : f32} {r : List Nat} (h : pf32.b0 f s = some (v, r)) (hs : AllB s) :
    f32.wf v ∧ ∃ b, s = b ++ r ∧ Bf32 b v := by
  unfold pf32.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_fN' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bf32.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bf32 {f : Nat} {s : List Nat} {v : f32} {r : List Nat} (h : pf32 f s = some (v, r)) (hs : AllB s) :
    f32.wf v ∧ ∃ b, s = b ++ r ∧ Bf32 b v := by
  unfold pf32 at h
  snd_disp

/-! ## Bf64 -/

theorem snd_pf64.b0 {f : Nat} {s : List Nat} {v : f64} {r : List Nat} (h : pf64.b0 f s = some (v, r)) (hs : AllB s) :
    f64.wf v ∧ ∃ b, s = b ++ r ∧ Bf64 b v := by
  unfold pf64.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_fN' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bf64.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bf64 {f : Nat} {s : List Nat} {v : f64} {r : List Nat} (h : pf64 f s = some (v, r)) (hs : AllB s) :
    f64.wf v ∧ ∃ b, s = b ++ r ∧ Bf64 b v := by
  unfold pf64 at h
  snd_disp

/-! ## Babsheaptype -/

theorem snd_pabsheaptype.b105 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b105 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 105 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b105 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [105], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod0 (v1 := [105])  rfl
  wf_build

theorem snd_pabsheaptype.b106 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b106 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 106 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b106 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [106], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod1 (v1 := [106])  rfl
  wf_build

theorem snd_pabsheaptype.b107 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b107 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 107 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b107 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [107], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod2 (v1 := [107])  rfl
  wf_build

theorem snd_pabsheaptype.b108 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b108 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 108 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b108 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [108], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod3 (v1 := [108])  rfl
  wf_build

theorem snd_pabsheaptype.b109 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b109 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 109 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b109 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [109], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod4 (v1 := [109])  rfl
  wf_build

theorem snd_pabsheaptype.b110 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b110 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 110 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b110 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [110], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod5 (v1 := [110])  rfl
  wf_build

theorem snd_pabsheaptype.b111 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b111 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 111 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b111 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [111], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod6 (v1 := [111])  rfl
  wf_build

theorem snd_pabsheaptype.b112 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b112 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 112 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b112 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [112], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod7 (v1 := [112])  rfl
  wf_build

theorem snd_pabsheaptype.b113 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b113 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 113 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b113 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [113], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod8 (v1 := [113])  rfl
  wf_build

theorem snd_pabsheaptype.b114 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b114 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 114 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b114 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [114], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod9 (v1 := [114])  rfl
  wf_build

theorem snd_pabsheaptype.b115 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b115 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 115 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b115 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [115], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod10 (v1 := [115])  rfl
  wf_build

theorem snd_pabsheaptype.b116 {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype.b116 f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, 116 :: s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype.b116 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [116], by simp, ?_⟩
  rotate_left
  refine Babsheaptype.prod11 (v1 := [116])  rfl
  wf_build

theorem snd_Babsheaptype {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pabsheaptype f s = some (v, r)) (hs : AllB s) :
    heaptype.wf v ∧ ∃ b, s = b ++ r ∧ Babsheaptype b v := by
  unfold pabsheaptype at h
  snd_disp

/-! ## Bvectype -/

theorem snd_pvectype.b0 {f : Nat} {s : List Nat} {v : vectype} {r : List Nat} (h : pvectype.b0 f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bvectype b v := by
  unfold pvectype.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[123], by simp, ?_⟩
  refine Bvectype.prod0 (v1 := [123])  rfl

theorem snd_Bvectype {f : Nat} {s : List Nat} {v : vectype} {r : List Nat} (h : pvectype f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bvectype b v := by
  unfold pvectype at h
  snd_disp

/-! ## Bcastop -/

theorem snd_pcastop.b0 {f : Nat} {s : List Nat} {v : castop} {r : List Nat} (h : pcastop.b0 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 0 :: s = b ++ r ∧ Bcastop b v := by
  unfold pcastop.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[0], by simp, ?_⟩
  refine Bcastop.prod0 (v1 := [0])  rfl

theorem snd_pcastop.b1 {f : Nat} {s : List Nat} {v : castop} {r : List Nat} (h : pcastop.b1 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 1 :: s = b ++ r ∧ Bcastop b v := by
  unfold pcastop.b1 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[1], by simp, ?_⟩
  refine Bcastop.prod1 (v1 := [1])  rfl

theorem snd_pcastop.b2 {f : Nat} {s : List Nat} {v : castop} {r : List Nat} (h : pcastop.b2 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 2 :: s = b ++ r ∧ Bcastop b v := by
  unfold pcastop.b2 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[2], by simp, ?_⟩
  refine Bcastop.prod2 (v1 := [2])  rfl

theorem snd_pcastop.b3 {f : Nat} {s : List Nat} {v : castop} {r : List Nat} (h : pcastop.b3 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 3 :: s = b ++ r ∧ Bcastop b v := by
  unfold pcastop.b3 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[3], by simp, ?_⟩
  refine Bcastop.prod3 (v1 := [3])  rfl

theorem snd_Bcastop {f : Nat} {s : List Nat} {v : castop} {r : List Nat} (h : pcastop f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bcastop b v := by
  unfold pcastop at h
  snd_disp

end Jeongbon.Decode
