import Jeongbon.Decode.Gen3
import Jeongbon.Decode.SndG2

/-! # 생성된 파서 건전성 정리 (gen/sndgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

macro_rules | `(tactic| ok_rw) => `(tactic| simp only [okc_bit___ok__eq, okc_byte___ok__eq, okc_char___ok__eq, okc_cvtop___inst0_EXTEND_ok__eq, okc_cvtop___inst0_WRAP_ok__eq, okc_cvtop___inst1_REINTERPRET_ok__eq, okc_cvtop___inst2_REINTERPRET_ok__eq, okc_cvtop___inst3_DEMOTE_ok__eq, okc_cvtop___inst3_PROMOTE_ok__eq, okc_dim___ok__eq, okc_fNmag_NAN_ok__eq, okc_fNmag_NORM_ok__eq, okc_instr_VNARROW_ok__eq, okc_list___ok__eq, okc_loadop__inst0_____ok__eq, okc_name___ok__eq, okc_relaxed2___ok__eq, okc_relaxed4___ok__eq, okc_sN___ok__eq, okc_shape__X__ok__eq, okc_storeop__inst0___ok__eq, okc_sz___ok__eq, okc_uN___ok__eq, okc_unop__inst0_EXTEND_ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq, okc_vbinop__inst0_AVGRU_ok__eq, okc_vbinop__inst0_MAX_ok__eq, okc_vbinop__inst0_MIN_ok__eq, okc_vbinop__inst0_MUL_ok__eq, okc_vbinop__inst0_Q15MULR_SATS_ok__eq, okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq, okc_vcvtop___inst3_DEMOTE_ok__eq, okc_vcvtop___inst3_PROMOTELOW_ok__eq, okc_vextbinop___inst0_DOTS_ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq, okc_vextbinop___inst0_RELAXED_DOTS_ok__eq, okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq, okc_vloadop__ZERO_ok__eq, okc_vloadop__SHAPE_X____ok__eq, okc_vrelop__inst0_GE_ok__eq, okc_vrelop__inst0_GT_ok__eq, okc_vrelop__inst0_LE_ok__eq, okc_vrelop__inst0_LT_ok__eq, okc_vunop__inst0_POPCNT_ok__eq, ishape_ok_eq, bshape_ok_eq, vextract_ok_eq, vshuffle_ok_eq, inv_fbytes_eq, inv_ibytes_eq])

/-! ## Bexternidx -/

theorem snd_pexternidx.b0 {f : Nat} {s : List Nat} {v : (externidx)} {r : List Nat} (h : pexternidx.b0 f s = some (v, r)) (hs : AllB s) :
    externidx.wf v ∧ ∃ b, 0 :: s = b ++ r ∧ Bexternidx b v := by
  unfold pexternidx.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bfuncidx e1 (by allb)
  refine ⟨?_, ([0] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexternidx.prod0 (v1 := ([0] ++ b0)) (v2 := [0]) (v3 := b0) (v4 := [0]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexternidx.b1 {f : Nat} {s : List Nat} {v : (externidx)} {r : List Nat} (h : pexternidx.b1 f s = some (v, r)) (hs : AllB s) :
    externidx.wf v ∧ ∃ b, 1 :: s = b ++ r ∧ Bexternidx b v := by
  unfold pexternidx.b1 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  refine ⟨?_, ([1] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexternidx.prod1 (v1 := ([1] ++ b0)) (v2 := [1]) (v3 := b0) (v4 := [1]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexternidx.b2 {f : Nat} {s : List Nat} {v : (externidx)} {r : List Nat} (h : pexternidx.b2 f s = some (v, r)) (hs : AllB s) :
    externidx.wf v ∧ ∃ b, 2 :: s = b ++ r ∧ Bexternidx b v := by
  unfold pexternidx.b2 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemidx e1 (by allb)
  refine ⟨?_, ([2] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexternidx.prod2 (v1 := ([2] ++ b0)) (v2 := [2]) (v3 := b0) (v4 := [2]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexternidx.b3 {f : Nat} {s : List Nat} {v : (externidx)} {r : List Nat} (h : pexternidx.b3 f s = some (v, r)) (hs : AllB s) :
    externidx.wf v ∧ ∃ b, 3 :: s = b ++ r ∧ Bexternidx b v := by
  unfold pexternidx.b3 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bglobalidx e1 (by allb)
  refine ⟨?_, ([3] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexternidx.prod3 (v1 := ([3] ++ b0)) (v2 := [3]) (v3 := b0) (v4 := [3]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexternidx.b4 {f : Nat} {s : List Nat} {v : (externidx)} {r : List Nat} (h : pexternidx.b4 f s = some (v, r)) (hs : AllB s) :
    externidx.wf v ∧ ∃ b, 4 :: s = b ++ r ∧ Bexternidx b v := by
  unfold pexternidx.b4 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btagidx e1 (by allb)
  refine ⟨?_, ([4] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexternidx.prod4 (v1 := ([4] ++ b0)) (v2 := [4]) (v3 := b0) (v4 := [4]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_Bexternidx {f : Nat} {s : List Nat} {v : (externidx)} {r : List Nat} (h : pexternidx f s = some (v, r)) (hs : AllB s) :
    externidx.wf v ∧ ∃ b, s = b ++ r ∧ Bexternidx b v := by
  unfold pexternidx at h
  snd_disp

/-! ## Bresulttype -/

theorem snd_presulttype.b0 {f : Nat} {s : List Nat} {v : (resulttype)} {r : List Nat} (h : presulttype.b0 f s = some (v, r)) (hs : AllB s) :
    (resulttype.wf v ∧ ∀ x ∈ lelems v, valtype.wf x) ∧ ∃ b, s = b ++ r ∧ Bresulttype b v := by
  unfold presulttype.b0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Bvaltype h hs)) e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bresulttype.prod0 (v2 := b0)  ?_ ?_ d0
  · compa
  · wfa
  wf_build

theorem snd_Bresulttype {f : Nat} {s : List Nat} {v : (resulttype)} {r : List Nat} (h : presulttype f s = some (v, r)) (hs : AllB s) :
    (resulttype.wf v ∧ ∀ x ∈ lelems v, valtype.wf x) ∧ ∃ b, s = b ++ r ∧ Bresulttype b v := by
  unfold presulttype at h
  snd_disp

/-! ## Bmut -/

theorem snd_pmut.b0 {f : Nat} {s : List Nat} {v : (Option («mut»))} {r : List Nat} (h : pmut.b0 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 0 :: s = b ++ r ∧ Bmut b v := by
  unfold pmut.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[0], by simp, ?_⟩
  refine Bmut.prod0 (v1 := [0])  rfl

theorem snd_pmut.b1 {f : Nat} {s : List Nat} {v : (Option («mut»))} {r : List Nat} (h : pmut.b1 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 1 :: s = b ++ r ∧ Bmut b v := by
  unfold pmut.b1 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[1], by simp, ?_⟩
  refine Bmut.prod1 (v1 := [1])  rfl

theorem snd_Bmut {f : Nat} {s : List Nat} {v : (Option («mut»))} {r : List Nat} (h : pmut f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bmut b v := by
  unfold pmut at h
  snd_disp

/-! ## Bpacktype -/

theorem snd_ppacktype.b119 {f : Nat} {s : List Nat} {v : (packtype)} {r : List Nat} (h : ppacktype.b119 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 119 :: s = b ++ r ∧ Bpacktype b v := by
  unfold ppacktype.b119 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[119], by simp, ?_⟩
  refine Bpacktype.prod0 (v1 := [119])  rfl

theorem snd_ppacktype.b120 {f : Nat} {s : List Nat} {v : (packtype)} {r : List Nat} (h : ppacktype.b120 f s = some (v, r)) (hs : AllB s) :
    ∃ b, 120 :: s = b ++ r ∧ Bpacktype b v := by
  unfold ppacktype.b120 at h
  split_ok
  name_eqs
  cases h
  refine ⟨[120], by simp, ?_⟩
  refine Bpacktype.prod1 (v1 := [120])  rfl

theorem snd_Bpacktype {f : Nat} {s : List Nat} {v : (packtype)} {r : List Nat} (h : ppacktype f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bpacktype b v := by
  unfold ppacktype at h
  snd_disp

/-! ## Bstoragetype -/

theorem snd_pstoragetype.bFBvaltype {f : Nat} {s : List Nat} {v : (storagetype)} {r : List Nat} (h : pstoragetype.bFBvaltype f s = some (v, r)) (hs : AllB s) :
    storagetype.wf v ∧ ∃ b, s = b ++ r ∧ Bstoragetype b v := by
  unfold pstoragetype.bFBvaltype at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bvaltype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bstoragetype.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_pstoragetype.bFBpacktype {f : Nat} {s : List Nat} {v : (storagetype)} {r : List Nat} (h : pstoragetype.bFBpacktype f s = some (v, r)) (hs : AllB s) :
    storagetype.wf v ∧ ∃ b, s = b ++ r ∧ Bstoragetype b v := by
  unfold pstoragetype.bFBpacktype at h
  split_ok
  name_eqs
  cases h
  obtain ⟨b0, rfl, d0⟩ := snd_Bpacktype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bstoragetype.prod1 (v1 := b0)  d0
  wf_build

theorem snd_Bstoragetype {f : Nat} {s : List Nat} {v : (storagetype)} {r : List Nat} (h : pstoragetype f s = some (v, r)) (hs : AllB s) :
    storagetype.wf v ∧ ∃ b, s = b ++ r ∧ Bstoragetype b v := by
  unfold pstoragetype at h
  snd_disp

/-! ## Bfieldtype -/

theorem snd_pfieldtype.b0 {f : Nat} {s : List Nat} {v : (fieldtype)} {r : List Nat} (h : pfieldtype.b0 f s = some (v, r)) (hs : AllB s) :
    fieldtype.wf v ∧ ∃ b, s = b ++ r ∧ Bfieldtype b v := by
  unfold pfieldtype.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bstoragetype e1 (by allb)
  obtain ⟨b1, rfl, d1⟩ := snd_Bmut e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bfieldtype.prod0 (v1 := (b0 ++ b1)) (v2 := b0) (v3 := b1) (v4 := b0) (v5 := b1)  ?_ rfl rfl d0 rfl d1
  · wfa
  wf_build

theorem snd_Bfieldtype {f : Nat} {s : List Nat} {v : (fieldtype)} {r : List Nat} (h : pfieldtype f s = some (v, r)) (hs : AllB s) :
    fieldtype.wf v ∧ ∃ b, s = b ++ r ∧ Bfieldtype b v := by
  unfold pfieldtype at h
  snd_disp

/-! ## Bcomptype -/

theorem snd_pcomptype.b94 {f : Nat} {s : List Nat} {v : (comptype)} {r : List Nat} (h : pcomptype.b94 f s = some (v, r)) (hs : AllB s) :
    comptype.wf v ∧ ∃ b, 94 :: s = b ++ r ∧ Bcomptype b v := by
  unfold pcomptype.b94 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bfieldtype e1 (by allb)
  refine ⟨?_, ([94] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bcomptype.prod0 (v1 := ([94] ++ b0)) (v2 := [94]) (v3 := b0) (v4 := [94]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pcomptype.b95 {f : Nat} {s : List Nat} {v : (comptype)} {r : List Nat} (h : pcomptype.b95 f s = some (v, r)) (hs : AllB s) :
    comptype.wf v ∧ ∃ b, 95 :: s = b ++ r ∧ Bcomptype b v := by
  unfold pcomptype.b95 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Bfieldtype h hs)) e1 (by allb)
  refine ⟨?_, ([95] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bcomptype.prod1 (v2 := ([95] ++ b0)) (v3 := [95]) (v4 := b0) (v5 := [95]) (v6 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  wf_build

theorem snd_pcomptype.b96 {f : Nat} {s : List Nat} {v : (comptype)} {r : List Nat} (h : pcomptype.b96 f s = some (v, r)) (hs : AllB s) :
    comptype.wf v ∧ ∃ b, 96 :: s = b ++ r ∧ Bcomptype b v := by
  unfold pcomptype.b96 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨⟨wf0, ew0⟩, b0, rfl, d0⟩ := snd_Bresulttype e1 (by allb)
  obtain ⟨⟨wf1, ew1⟩, b1, rfl, d1⟩ := snd_Bresulttype e2 (by allb)
  refine ⟨?_, ([96] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  unhide_at e1 «t_1*»
  unhide_at e2 «t_2*»
  unhide «t_1*» «t_2*»
  refine Bcomptype.prod2 (v3 := ([96] ++ b0 ++ b1)) (v4 := [96]) (v5 := b0) (v6 := b1) (v7 := [96]) (v8 := b0) (v10 := b1) («t_1*» := «t_1*») («t_2*» := «t_2*») ?_ ?_ ?_ rfl rfl rfl rfl ?_ d0 rfl ?_ d1
  · compa
  · wfa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_Bcomptype {f : Nat} {s : List Nat} {v : (comptype)} {r : List Nat} (h : pcomptype f s = some (v, r)) (hs : AllB s) :
    comptype.wf v ∧ ∃ b, s = b ++ r ∧ Bcomptype b v := by
  unfold pcomptype at h
  snd_disp

/-! ## Bsubtype -/

theorem snd_psubtype.bL79 {f : Nat} {s : List Nat} {v : (subtype)} {r : List Nat} (h : psubtype.bL79 f s = some (v, r)) (hs : AllB s) :
    subtype.wf v ∧ ∃ b, 79 :: s = b ++ r ∧ Bsubtype b v := by
  unfold psubtype.bL79 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Btypeidx h hs)) e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bcomptype e2 (by allb)
  refine ⟨?_, ([79] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bsubtype.prod0 (v2 := ([79] ++ b0 ++ b1)) (v3 := [79]) (v4 := b0) (v5 := b1) (v6 := [79]) (v7 := b0) (v8 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_psubtype.bL80 {f : Nat} {s : List Nat} {v : (subtype)} {r : List Nat} (h : psubtype.bL80 f s = some (v, r)) (hs : AllB s) :
    subtype.wf v ∧ ∃ b, 80 :: s = b ++ r ∧ Bsubtype b v := by
  unfold psubtype.bL80 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Btypeidx h hs)) e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bcomptype e2 (by allb)
  refine ⟨?_, ([80] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bsubtype.prod1 (v2 := ([80] ++ b0 ++ b1)) (v3 := [80]) (v4 := b0) (v5 := b1) (v6 := [80]) (v7 := b0) (v8 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_psubtype.bFBcomptype {f : Nat} {s : List Nat} {v : (subtype)} {r : List Nat} (h : psubtype.bFBcomptype f s = some (v, r)) (hs : AllB s) :
    subtype.wf v ∧ ∃ b, s = b ++ r ∧ Bsubtype b v := by
  unfold psubtype.bFBcomptype at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bcomptype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bsubtype.prod2 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bsubtype {f : Nat} {s : List Nat} {v : (subtype)} {r : List Nat} (h : psubtype f s = some (v, r)) (hs : AllB s) :
    subtype.wf v ∧ ∃ b, s = b ++ r ∧ Bsubtype b v := by
  unfold psubtype at h
  snd_disp

/-! ## Brectype -/

theorem snd_prectype.bL78 {f : Nat} {s : List Nat} {v : (rectype)} {r : List Nat} (h : prectype.bL78 f s = some (v, r)) (hs : AllB s) :
    rectype.wf v ∧ ∃ b, 78 :: s = b ++ r ∧ Brectype b v := by
  unfold prectype.bL78 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Bsubtype h hs)) e1 (by allb)
  refine ⟨?_, ([78] ++ b0), by simp, ?_⟩
  rotate_left
  refine Brectype.prod0 (v2 := ([78] ++ b0)) (v3 := [78]) (v4 := b0) (v5 := [78]) (v6 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  wf_build

theorem snd_prectype.bFBsubtype {f : Nat} {s : List Nat} {v : (rectype)} {r : List Nat} (h : prectype.bFBsubtype f s = some (v, r)) (hs : AllB s) :
    rectype.wf v ∧ ∃ b, s = b ++ r ∧ Brectype b v := by
  unfold prectype.bFBsubtype at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bsubtype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Brectype.prod1 (v1 := b0)  ?_ ?_ d0
  · compa
  · wfa
  wf_build

theorem snd_Brectype {f : Nat} {s : List Nat} {v : (rectype)} {r : List Nat} (h : prectype f s = some (v, r)) (hs : AllB s) :
    rectype.wf v ∧ ∃ b, s = b ++ r ∧ Brectype b v := by
  unfold prectype at h
  snd_disp

/-! ## Btagtype -/

theorem snd_ptagtype.b0 {f : Nat} {s : List Nat} {v : (tagtype)} {r : List Nat} (h : ptagtype.b0 f s = some (v, r)) (hs : AllB s) :
    tagtype.wf v ∧ ∃ b, s = b ++ r ∧ Btagtype b v := by
  unfold ptagtype.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([0] ++ b1), by simp, ?_⟩
  rotate_left
  refine Btagtype.prod0 (v1 := ([0] ++ b1)) (v2 := [0]) (v3 := b1) (v4 := [0]) (v5 := b1)  ?_ rfl rfl rfl rfl d1
  · wfa
  wf_build

theorem snd_Btagtype {f : Nat} {s : List Nat} {v : (tagtype)} {r : List Nat} (h : ptagtype f s = some (v, r)) (hs : AllB s) :
    tagtype.wf v ∧ ∃ b, s = b ++ r ∧ Btagtype b v := by
  unfold ptagtype at h
  snd_disp

/-! ## Bglobaltype -/

theorem snd_pglobaltype.b0 {f : Nat} {s : List Nat} {v : (globaltype)} {r : List Nat} (h : pglobaltype.b0 f s = some (v, r)) (hs : AllB s) :
    globaltype.wf v ∧ ∃ b, s = b ++ r ∧ Bglobaltype b v := by
  unfold pglobaltype.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bvaltype e1 (by allb)
  obtain ⟨b1, rfl, d1⟩ := snd_Bmut e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bglobaltype.prod0 (v1 := (b0 ++ b1)) (v2 := b0) (v3 := b1) (v4 := b0) (v5 := b1)  ?_ rfl rfl d0 rfl d1
  · wfa
  wf_build

theorem snd_Bglobaltype {f : Nat} {s : List Nat} {v : (globaltype)} {r : List Nat} (h : pglobaltype f s = some (v, r)) (hs : AllB s) :
    globaltype.wf v ∧ ∃ b, s = b ++ r ∧ Bglobaltype b v := by
  unfold pglobaltype at h
  snd_disp

/-! ## Bmemtype -/

theorem snd_pmemtype.bFBlimits {f : Nat} {s : List Nat} {v : (memtype)} {r : List Nat} (h : pmemtype.bFBlimits f s = some (v, r)) (hs : AllB s) :
    memtype.wf v ∧ ∃ b, s = b ++ r ∧ Bmemtype b v := by
  unfold pmemtype.bFBlimits at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_limits' e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bmemtype.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_pmemtype.bL3 {f : Nat} {s : List Nat} {v : (memtype)} {r : List Nat} (h : pmemtype.bL3 f s = some (v, r)) (hs : AllB s) :
    memtype.wf v ∧ ∃ b, 3 :: s = b ++ r ∧ Bmemtype b v := by
  unfold pmemtype.bL3 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u64' e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_u64' e2 (by allb)
  refine ⟨?_, ([3] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  unhide_at e1 n'
  unhide_at e2 m'
  unhide n' m'
  refine Bmemtype.prod1 (v1 := ([3] ++ b0 ++ b1)) (v2 := [3]) (v3 := b0) (v4 := b1) (v5 := [3]) (v6 := b0) (v8 := b1) (n' := n') (m' := m') ?_ rfl rfl rfl rfl ?_ d0 rfl ?_ d1
  · compa
  · compa
  · compa
  wf_build

theorem snd_pmemtype.bL7 {f : Nat} {s : List Nat} {v : (memtype)} {r : List Nat} (h : pmemtype.bL7 f s = some (v, r)) (hs : AllB s) :
    memtype.wf v ∧ ∃ b, 7 :: s = b ++ r ∧ Bmemtype b v := by
  unfold pmemtype.bL7 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u64' e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_u64' e2 (by allb)
  refine ⟨?_, ([7] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  unhide_at e1 n'
  unhide_at e2 m'
  unhide n' m'
  refine Bmemtype.prod2 (v1 := ([7] ++ b0 ++ b1)) (v2 := [7]) (v3 := b0) (v4 := b1) (v5 := [7]) (v6 := b0) (v8 := b1) (n' := n') (m' := m') ?_ rfl rfl rfl rfl ?_ d0 rfl ?_ d1
  · compa
  · compa
  · compa
  wf_build

theorem snd_Bmemtype {f : Nat} {s : List Nat} {v : (memtype)} {r : List Nat} (h : pmemtype f s = some (v, r)) (hs : AllB s) :
    memtype.wf v ∧ ∃ b, s = b ++ r ∧ Bmemtype b v := by
  unfold pmemtype at h
  snd_disp

/-! ## Btabletype -/

theorem snd_ptabletype.b0 {f : Nat} {s : List Nat} {v : (tabletype)} {r : List Nat} (h : ptabletype.b0 f s = some (v, r)) (hs : AllB s) :
    tabletype.wf v ∧ ∃ b, s = b ++ r ∧ Btabletype b v := by
  unfold ptabletype.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Breftype e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_limits' e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Btabletype.prod0 (v1 := (b0 ++ b1)) (v2 := b0) (v3 := b1) (v4 := b0) (v5 := b1)  ?_ ?_ rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_Btabletype {f : Nat} {s : List Nat} {v : (tabletype)} {r : List Nat} (h : ptabletype f s = some (v, r)) (hs : AllB s) :
    tabletype.wf v ∧ ∃ b, s = b ++ r ∧ Btabletype b v := by
  unfold ptabletype at h
  snd_disp

/-! ## Bexterntype -/

theorem snd_pexterntype.b0 {f : Nat} {s : List Nat} {v : (externtype)} {r : List Nat} (h : pexterntype.b0 f s = some (v, r)) (hs : AllB s) :
    externtype.wf v ∧ ∃ b, 0 :: s = b ++ r ∧ Bexterntype b v := by
  unfold pexterntype.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([0] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexterntype.prod0 (v1 := ([0] ++ b0)) (v2 := [0]) (v3 := b0) (v4 := [0]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexterntype.b1 {f : Nat} {s : List Nat} {v : (externtype)} {r : List Nat} (h : pexterntype.b1 f s = some (v, r)) (hs : AllB s) :
    externtype.wf v ∧ ∃ b, 1 :: s = b ++ r ∧ Bexterntype b v := by
  unfold pexterntype.b1 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btabletype e1 (by allb)
  refine ⟨?_, ([1] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexterntype.prod1 (v1 := ([1] ++ b0)) (v2 := [1]) (v3 := b0) (v4 := [1]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexterntype.b2 {f : Nat} {s : List Nat} {v : (externtype)} {r : List Nat} (h : pexterntype.b2 f s = some (v, r)) (hs : AllB s) :
    externtype.wf v ∧ ∃ b, 2 :: s = b ++ r ∧ Bexterntype b v := by
  unfold pexterntype.b2 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemtype e1 (by allb)
  refine ⟨?_, ([2] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexterntype.prod2 (v1 := ([2] ++ b0)) (v2 := [2]) (v3 := b0) (v4 := [2]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexterntype.b3 {f : Nat} {s : List Nat} {v : (externtype)} {r : List Nat} (h : pexterntype.b3 f s = some (v, r)) (hs : AllB s) :
    externtype.wf v ∧ ∃ b, 3 :: s = b ++ r ∧ Bexterntype b v := by
  unfold pexterntype.b3 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bglobaltype e1 (by allb)
  refine ⟨?_, ([3] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexterntype.prod3 (v1 := ([3] ++ b0)) (v2 := [3]) (v3 := b0) (v4 := [3]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pexterntype.b4 {f : Nat} {s : List Nat} {v : (externtype)} {r : List Nat} (h : pexterntype.b4 f s = some (v, r)) (hs : AllB s) :
    externtype.wf v ∧ ∃ b, 4 :: s = b ++ r ∧ Bexterntype b v := by
  unfold pexterntype.b4 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btagtype e1 (by allb)
  refine ⟨?_, ([4] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bexterntype.prod4 (v1 := ([4] ++ b0)) (v2 := [4]) (v3 := b0) (v4 := [4]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_Bexterntype {f : Nat} {s : List Nat} {v : (externtype)} {r : List Nat} (h : pexterntype f s = some (v, r)) (hs : AllB s) :
    externtype.wf v ∧ ∃ b, s = b ++ r ∧ Bexterntype b v := by
  unfold pexterntype at h
  snd_disp

/-! ## Bexpr -/

theorem snd_pexpr.b0 {f : Nat} {s : List Nat} {v : (expr)} {r : List Nat} (h : pexpr.b0 f s = some (v, r)) (hs : AllB s) :
    expr.wf v ∧ ∃ b, s = b ++ r ∧ Bexpr b v := by
  unfold pexpr.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, ws0, rfl, E0, -⟩ := snd_star' (fun h hs => snd_Binstr h hs) _ _ _ _ e1 (by allb)
  have EL0 := E0.1
  refine ⟨?_, ((List.flatten ws0) ++ [11]), by simp, ?_⟩
  rotate_left
  refine Bexpr.prod0 (v2 := ((List.flatten ws0) ++ [11])) (v3 := (List.flatten ws0)) (v4 := [11]) (v5 := (List.flatten ws0)) (v9 := [11]) (v6 := ws0)  ?_ rfl rfl rfl ?_ E0.2 rfl rfl
  · wfa
  · lena
  wf_build

theorem snd_Bexpr {f : Nat} {s : List Nat} {v : (expr)} {r : List Nat} (h : pexpr f s = some (v, r)) (hs : AllB s) :
    expr.wf v ∧ ∃ b, s = b ++ r ∧ Bexpr b v := by
  unfold pexpr at h
  snd_disp

/-! ## Belemkind -/

theorem snd_pelemkind.b0 {f : Nat} {s : List Nat} {v : (reftype)} {r : List Nat} (h : pelemkind.b0 f s = some (v, r)) (hs : AllB s) :
    reftype.wf v ∧ ∃ b, s = b ++ r ∧ Belemkind b v := by
  unfold pelemkind.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [0], by simp, ?_⟩
  rotate_left
  refine Belemkind.prod0 (v1 := [0])  rfl
  wf_build

theorem snd_Belemkind {f : Nat} {s : List Nat} {v : (reftype)} {r : List Nat} (h : pelemkind f s = some (v, r)) (hs : AllB s) :
    reftype.wf v ∧ ∃ b, s = b ++ r ∧ Belemkind b v := by
  unfold pelemkind at h
  snd_disp

/-! ## Belem -/

theorem snd_pelem.bU0 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 0)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU0 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bexpr e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bfuncidx h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Belem.prod0 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU1 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 1)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU1 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU1 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Belemkind e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bfuncidx h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Belem.prod1 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU2 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 2)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU2 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU2 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bexpr e2 (by allb)
  obtain ⟨wf2, b2, rfl, d2⟩ := snd_Belemkind e3 (by allb)
  obtain ⟨wf3, b3, rfl, d3⟩ := (snd_list' (fun h hs => snd_Bfuncidx h hs)) e4 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1 ++ b2 ++ b3), by simp, ?_⟩
  rotate_left
  refine Belem.prod2 (v2 := (bu ++ b0 ++ b1 ++ b2 ++ b3)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := b2) (v7 := b3) (v8 := bu) (v10 := b0) (v11 := b1) (v12 := b2) (v13 := b3)  ?_ ?_ ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1 rfl d2 rfl d3
  · wfa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU3 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 3)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU3 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU3 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Belemkind e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bfuncidx h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Belem.prod3 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU4 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 4)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU4 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU4 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bexpr e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bexpr h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Belem.prod4 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU5 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 5)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU5 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU5 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Breftype e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bexpr h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Belem.prod5 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU6 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 6)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU6 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU6 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bexpr e2 (by allb)
  obtain ⟨wf2, b2, rfl, d2⟩ := snd_Breftype e3 (by allb)
  obtain ⟨wf3, b3, rfl, d3⟩ := (snd_list' (fun h hs => snd_Bexpr h hs)) e4 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1 ++ b2 ++ b3), by simp, ?_⟩
  rotate_left
  refine Belem.prod6 (v2 := (bu ++ b0 ++ b1 ++ b2 ++ b3)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := b2) (v7 := b3) (v8 := bu) (v10 := b0) (v11 := b1) (v12 := b2) (v13 := b3)  ?_ ?_ ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1 rfl d2 rfl d3
  · wfa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.bU7 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 7)) {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem.bU7 f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.bU7 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Breftype e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bexpr h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Belem.prod7 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pelem.d {f : Nat} {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%» c)) {s : List Nat} {v : (elem)} {r : List Nat}
    (h : pelem.d f c s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Belem b v := by
  unfold pelem.d at h
  snd_disp
theorem snd_Belem {f : Nat} {s : List Nat} {v : (elem)} {r : List Nat} (h : pelem f s = some (v, r)) (hs : AllB s) :
    elem.wf v ∧ ∃ b, s = b ++ r ∧ Belem b v := by
  unfold pelem at h
  snd_disp

/-! ## Blocals -/

theorem snd_plocals.b0 {f : Nat} {s : List Nat} {v : (List («local»))} {r : List Nat} (h : plocals.b0 f s = some (v, r)) (hs : AllB s) :
    (∀ x ∈ v, «local».wf x) ∧ ∃ b, s = b ++ r ∧ Blocals b v := by
  unfold plocals.b0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_u32' e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bvaltype e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  unhide_at e1 n'
  unhide n'
  refine Blocals.prod0 (v1 := (b0 ++ b1)) (v2 := b0) (v3 := b1) (v4 := b0) (v6 := b1) (n' := n') ?_ rfl rfl ?_ d0 rfl d1
  · wfa
  · compa
  wf_build

theorem snd_Blocals {f : Nat} {s : List Nat} {v : (List («local»))} {r : List Nat} (h : plocals f s = some (v, r)) (hs : AllB s) :
    (∀ x ∈ v, «local».wf x) ∧ ∃ b, s = b ++ r ∧ Blocals b v := by
  unfold plocals at h
  snd_disp

/-! ## Bdata -/

theorem snd_pdata.bU0 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 0)) {s : List Nat} {v : (data)} {r : List Nat} (h : pdata.bU0 f s = some (v, r)) (hs : AllB s) :
    data.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Bdata b v := by
  unfold pdata.bU0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bexpr e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_byteF' h hs)) e2 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bdata.prod0 (v2 := (bu ++ b0 ++ b1)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := bu) (v8 := b0) (v9 := b1)  ?_ ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pdata.bU1 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 1)) {s : List Nat} {v : (data)} {r : List Nat} (h : pdata.bU1 f s = some (v, r)) (hs : AllB s) :
    data.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Bdata b v := by
  unfold pdata.bU1 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_byteF' h hs)) e1 (by allb)
  refine ⟨?_, (bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Bdata.prod1 (v2 := (bu ++ b0)) (v3 := bu) (v4 := b0) (v5 := bu) (v7 := b0)  ?_ rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pdata.bU2 {f : Nat} {bu : List Nat} (du : Bu32 bu (.«%» 2)) {s : List Nat} {v : (data)} {r : List Nat} (h : pdata.bU2 f s = some (v, r)) (hs : AllB s) :
    data.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Bdata b v := by
  unfold pdata.bU2 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bexpr e2 (by allb)
  obtain ⟨wf2, b2, rfl, d2⟩ := (snd_list' (fun h hs => snd_byteF' h hs)) e3 (by allb)
  refine ⟨?_, (bu ++ b0 ++ b1 ++ b2), by simp, ?_⟩
  rotate_left
  refine Bdata.prod2 (v2 := (bu ++ b0 ++ b1 ++ b2)) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := b2) (v7 := bu) (v9 := b0) (v10 := b1) (v11 := b2)  ?_ ?_ ?_ rfl rfl ?_ du rfl d0 rfl d1 rfl d2
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pdata.d {f : Nat} {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%» c)) {s : List Nat} {v : (data)} {r : List Nat}
    (h : pdata.d f c s = some (v, r)) (hs : AllB s) :
    data.wf v ∧ ∃ b, bu ++ s = b ++ r ∧ Bdata b v := by
  unfold pdata.d at h
  snd_disp
theorem snd_Bdata {f : Nat} {s : List Nat} {v : (data)} {r : List Nat} (h : pdata f s = some (v, r)) (hs : AllB s) :
    data.wf v ∧ ∃ b, s = b ++ r ∧ Bdata b v := by
  unfold pdata at h
  snd_disp

/-! ## Btype -/

theorem snd_ptype.b0 {f : Nat} {s : List Nat} {v : (type)} {r : List Nat} (h : ptype.b0 f s = some (v, r)) (hs : AllB s) :
    type.wf v ∧ ∃ b, s = b ++ r ∧ Btype b v := by
  unfold ptype.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Brectype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Btype.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Btype {f : Nat} {s : List Nat} {v : (type)} {r : List Nat} (h : ptype f s = some (v, r)) (hs : AllB s) :
    type.wf v ∧ ∃ b, s = b ++ r ∧ Btype b v := by
  unfold ptype at h
  snd_disp

/-! ## Bmem -/

theorem snd_pmem.b0 {f : Nat} {s : List Nat} {v : (mem)} {r : List Nat} (h : pmem.b0 f s = some (v, r)) (hs : AllB s) :
    mem.wf v ∧ ∃ b, s = b ++ r ∧ Bmem b v := by
  unfold pmem.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemtype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Bmem.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Bmem {f : Nat} {s : List Nat} {v : (mem)} {r : List Nat} (h : pmem f s = some (v, r)) (hs : AllB s) :
    mem.wf v ∧ ∃ b, s = b ++ r ∧ Bmem b v := by
  unfold pmem at h
  snd_disp

/-! ## Btag -/

theorem snd_ptag.b0 {f : Nat} {s : List Nat} {v : (tag)} {r : List Nat} (h : ptag.b0 f s = some (v, r)) (hs : AllB s) :
    tag.wf v ∧ ∃ b, s = b ++ r ∧ Btag b v := by
  unfold ptag.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btagtype e1 (by allb)
  refine ⟨?_, b0, by simp, ?_⟩
  rotate_left
  refine Btag.prod0 (v1 := b0)  ?_ d0
  · wfa
  wf_build

theorem snd_Btag {f : Nat} {s : List Nat} {v : (tag)} {r : List Nat} (h : ptag f s = some (v, r)) (hs : AllB s) :
    tag.wf v ∧ ∃ b, s = b ++ r ∧ Btag b v := by
  unfold ptag at h
  snd_disp

/-! ## Bglobal -/

theorem snd_pglobal.b0 {f : Nat} {s : List Nat} {v : (global)} {r : List Nat} (h : pglobal.b0 f s = some (v, r)) (hs : AllB s) :
    global.wf v ∧ ∃ b, s = b ++ r ∧ Bglobal b v := by
  unfold pglobal.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bglobaltype e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bexpr e2 (by allb)
  refine ⟨?_, (b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bglobal.prod0 (v1 := (b0 ++ b1)) (v2 := b0) (v3 := b1) (v4 := b0) (v5 := b1)  ?_ ?_ rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_Bglobal {f : Nat} {s : List Nat} {v : (global)} {r : List Nat} (h : pglobal f s = some (v, r)) (hs : AllB s) :
    global.wf v ∧ ∃ b, s = b ++ r ∧ Bglobal b v := by
  unfold pglobal at h
  snd_disp

end Jeongbon.Decode
