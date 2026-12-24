import Jeongbon.Decode.SndInstrH

/-! # 생성된 파서 건전성 정리 (gen/sndgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

macro_rules | `(tactic| ok_rw) => `(tactic| simp only [okc_bit___ok__eq, okc_byte___ok__eq, okc_char___ok__eq, okc_cvtop___inst0_EXTEND_ok__eq, okc_cvtop___inst0_WRAP_ok__eq, okc_cvtop___inst1_REINTERPRET_ok__eq, okc_cvtop___inst2_REINTERPRET_ok__eq, okc_cvtop___inst3_DEMOTE_ok__eq, okc_cvtop___inst3_PROMOTE_ok__eq, okc_dim___ok__eq, okc_fNmag_NAN_ok__eq, okc_fNmag_NORM_ok__eq, okc_instr_VNARROW_ok__eq, okc_list___ok__eq, okc_loadop__inst0_____ok__eq, okc_name___ok__eq, okc_relaxed2___ok__eq, okc_relaxed4___ok__eq, okc_sN___ok__eq, okc_shape__X__ok__eq, okc_storeop__inst0___ok__eq, okc_sz___ok__eq, okc_uN___ok__eq, okc_unop__inst0_EXTEND_ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq, okc_vbinop__inst0_AVGRU_ok__eq, okc_vbinop__inst0_MAX_ok__eq, okc_vbinop__inst0_MIN_ok__eq, okc_vbinop__inst0_MUL_ok__eq, okc_vbinop__inst0_Q15MULR_SATS_ok__eq, okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq, okc_vcvtop___inst3_DEMOTE_ok__eq, okc_vcvtop___inst3_PROMOTELOW_ok__eq, okc_vextbinop___inst0_DOTS_ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq, okc_vextbinop___inst0_RELAXED_DOTS_ok__eq, okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq, okc_vloadop__ZERO_ok__eq, okc_vloadop__SHAPE_X____ok__eq, okc_vrelop__inst0_GE_ok__eq, okc_vrelop__inst0_GT_ok__eq, okc_vrelop__inst0_LE_ok__eq, okc_vrelop__inst0_LT_ok__eq, okc_vunop__inst0_POPCNT_ok__eq, ishape_ok_eq, bshape_ok_eq, vextract_ok_eq, vshuffle_ok_eq, inv_fbytes_eq, inv_ibytes_eq])

/-! ## Bcatch -/

theorem snd_pcatch.b0 {f : Nat} {s : List Nat} {v : «catch»} {r : List Nat} (h : pcatch.b0 f s = some (v, r)) (hs : AllB s) :
    «catch».wf v ∧ ∃ b, 0 :: s = b ++ r ∧ Bcatch b v := by
  unfold pcatch.b0 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btagidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blabelidx e2 (by allb)
  refine ⟨?_, ([0] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bcatch.prod0 (v1 := ([0] ++ b0 ++ b1)) (v2 := [0]) (v3 := b0) (v4 := b1) (v5 := [0]) (v6 := b0) (v7 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_pcatch.b1 {f : Nat} {s : List Nat} {v : «catch»} {r : List Nat} (h : pcatch.b1 f s = some (v, r)) (hs : AllB s) :
    «catch».wf v ∧ ∃ b, 1 :: s = b ++ r ∧ Bcatch b v := by
  unfold pcatch.b1 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btagidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blabelidx e2 (by allb)
  refine ⟨?_, ([1] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Bcatch.prod1 (v1 := ([1] ++ b0 ++ b1)) (v2 := [1]) (v3 := b0) (v4 := b1) (v5 := [1]) (v6 := b0) (v7 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_pcatch.b2 {f : Nat} {s : List Nat} {v : «catch»} {r : List Nat} (h : pcatch.b2 f s = some (v, r)) (hs : AllB s) :
    «catch».wf v ∧ ∃ b, 2 :: s = b ++ r ∧ Bcatch b v := by
  unfold pcatch.b2 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blabelidx e1 (by allb)
  refine ⟨?_, ([2] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bcatch.prod2 (v1 := ([2] ++ b0)) (v2 := [2]) (v3 := b0) (v4 := [2]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pcatch.b3 {f : Nat} {s : List Nat} {v : «catch»} {r : List Nat} (h : pcatch.b3 f s = some (v, r)) (hs : AllB s) :
    «catch».wf v ∧ ∃ b, 3 :: s = b ++ r ∧ Bcatch b v := by
  unfold pcatch.b3 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blabelidx e1 (by allb)
  refine ⟨?_, ([3] ++ b0), by simp, ?_⟩
  rotate_left
  refine Bcatch.prod3 (v1 := ([3] ++ b0)) (v2 := [3]) (v3 := b0) (v4 := [3]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_Bcatch {f : Nat} {s : List Nat} {v : «catch»} {r : List Nat} (h : pcatch f s = some (v, r)) (hs : AllB s) :
    «catch».wf v ∧ ∃ b, s = b ++ r ∧ Bcatch b v := by
  unfold pcatch at h
  snd_disp

/-! ## Binstr -/

theorem snd_pinstr.b0 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b0 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 0 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b0 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [0], by simp, ?_⟩
  rotate_left
  refine Binstr.prod0 (v1 := [0])  rfl
  wf_build

theorem snd_pinstr.b1 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b1 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 1 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b1 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [1], by simp, ?_⟩
  rotate_left
  refine Binstr.prod1 (v1 := [1])  rfl
  wf_build

theorem snd_pinstr.b26 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b26 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 26 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b26 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [26], by simp, ?_⟩
  rotate_left
  refine Binstr.prod2 (v1 := [26])  rfl
  wf_build

theorem snd_pinstr.b27 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b27 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 27 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b27 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [27], by simp, ?_⟩
  rotate_left
  refine Binstr.prod3 (v1 := [27])  rfl
  wf_build

theorem snd_pinstr.b28 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b28 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 28 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b28 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Bvaltype h hs)) e1 (by allb)
  refine ⟨?_, ([28] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod4 (v2 := ([28] ++ b0)) (v3 := [28]) (v4 := b0) (v5 := [28]) (v6 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b2 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b2 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 2 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b2 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bblocktype e1 (by allb)
  obtain ⟨wf1, ws1, rfl, E1, -⟩ := snd_star' hpi _ _ _ _ e2 (by allb)
  have EL1 := E1.1
  refine ⟨?_, ([2] ++ b0 ++ (List.flatten ws1) ++ [11]), by simp, ?_⟩
  rotate_left
  refine Binstr.prod5 (v2 := ([2] ++ b0 ++ (List.flatten ws1) ++ [11])) (v3 := [2]) (v4 := b0) (v5 := (List.flatten ws1)) (v6 := [11]) (v7 := [2]) (v8 := b0) (v9 := (List.flatten ws1)) (v13 := [11]) (v10 := ws1)  ?_ ?_ rfl rfl rfl rfl d0 rfl rfl ?_ E1.2 rfl rfl
  · wfa
  · wfa
  · lena
  wf_build

theorem snd_pinstr.b3 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b3 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 3 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b3 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bblocktype e1 (by allb)
  obtain ⟨wf1, ws1, rfl, E1, -⟩ := snd_star' hpi _ _ _ _ e2 (by allb)
  have EL1 := E1.1
  refine ⟨?_, ([3] ++ b0 ++ (List.flatten ws1) ++ [11]), by simp, ?_⟩
  rotate_left
  refine Binstr.prod6 (v2 := ([3] ++ b0 ++ (List.flatten ws1) ++ [11])) (v3 := [3]) (v4 := b0) (v5 := (List.flatten ws1)) (v6 := [11]) (v7 := [3]) (v8 := b0) (v9 := (List.flatten ws1)) (v13 := [11]) (v10 := ws1)  ?_ ?_ rfl rfl rfl rfl d0 rfl rfl ?_ E1.2 rfl rfl
  · wfa
  · wfa
  · lena
  wf_build

theorem snd_pinstr.b8 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b8 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 8 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b8 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btagidx e1 (by allb)
  refine ⟨?_, ([8] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod9 (v1 := ([8] ++ b0)) (v2 := [8]) (v3 := b0) (v4 := [8]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b10 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b10 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 10 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b10 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [10], by simp, ?_⟩
  rotate_left
  refine Binstr.prod10 (v1 := [10])  rfl
  wf_build

theorem snd_pinstr.b12 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b12 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 12 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b12 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blabelidx e1 (by allb)
  refine ⟨?_, ([12] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod11 (v1 := ([12] ++ b0)) (v2 := [12]) (v3 := b0) (v4 := [12]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b13 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b13 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 13 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b13 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blabelidx e1 (by allb)
  refine ⟨?_, ([13] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod12 (v1 := ([13] ++ b0)) (v2 := [13]) (v3 := b0) (v4 := [13]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b14 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b14 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 14 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b14 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := (snd_list' (fun h hs => snd_Blabelidx h hs)) e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blabelidx e2 (by allb)
  refine ⟨?_, ([14] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod13 (v2 := ([14] ++ b0 ++ b1)) (v3 := [14]) (v4 := b0) (v5 := b1) (v6 := [14]) (v7 := b0) (v8 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b15 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b15 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 15 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b15 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [15], by simp, ?_⟩
  rotate_left
  refine Binstr.prod14 (v1 := [15])  rfl
  wf_build

theorem snd_pinstr.b16 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b16 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 16 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b16 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bfuncidx e1 (by allb)
  refine ⟨?_, ([16] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod15 (v1 := ([16] ++ b0)) (v2 := [16]) (v3 := b0) (v4 := [16]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b17 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b17 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 17 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b17 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Btableidx e2 (by allb)
  refine ⟨?_, ([17] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod16 (v1 := ([17] ++ b0 ++ b1)) (v2 := [17]) (v3 := b0) (v4 := b1) (v5 := [17]) (v6 := b0) (v7 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b18 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b18 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 18 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b18 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bfuncidx e1 (by allb)
  refine ⟨?_, ([18] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod17 (v1 := ([18] ++ b0)) (v2 := [18]) (v3 := b0) (v4 := [18]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b19 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b19 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 19 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b19 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Btableidx e2 (by allb)
  refine ⟨?_, ([19] ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod18 (v1 := ([19] ++ b0 ++ b1)) (v2 := [19]) (v3 := b0) (v4 := b1) (v5 := [19]) (v6 := b0) (v7 := b1)  ?_ ?_ rfl rfl rfl rfl d0 rfl d1
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b20 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b20 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 20 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b20 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([20] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod19 (v1 := ([20] ++ b0)) (v2 := [20]) (v3 := b0) (v4 := [20]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b21 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b21 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 21 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b21 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([21] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod20 (v1 := ([21] ++ b0)) (v2 := [21]) (v3 := b0) (v4 := [21]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b31 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b31 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 31 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b31 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bblocktype e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := (snd_list' (fun h hs => snd_Bcatch h hs)) e2 (by allb)
  obtain ⟨wf2, ws2, rfl, E2, -⟩ := snd_star' hpi _ _ _ _ e3 (by allb)
  have EL2 := E2.1
  refine ⟨?_, ([31] ++ b0 ++ b1 ++ (List.flatten ws2) ++ [11]), by simp, ?_⟩
  rotate_left
  refine Binstr.prod21 (v3 := ([31] ++ b0 ++ b1 ++ (List.flatten ws2) ++ [11])) (v4 := [31]) (v5 := b0) (v6 := b1) (v7 := (List.flatten ws2)) (v8 := [11]) (v9 := [31]) (v10 := b0) (v11 := b1) (v12 := (List.flatten ws2)) (v16 := [11]) (v13 := ws2)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl d0 rfl d1 rfl rfl ?_ E2.2 rfl rfl
  · compa
  · wfa
  · wfa
  · wfa
  · lena
  wf_build

theorem snd_pinstr.b213 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b213 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 213 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b213 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blabelidx e1 (by allb)
  refine ⟨?_, ([213] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod22 (v1 := ([213] ++ b0)) (v2 := [213]) (v3 := b0) (v4 := [213]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b214 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b214 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 214 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b214 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blabelidx e1 (by allb)
  refine ⟨?_, ([214] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod23 (v1 := ([214] ++ b0)) (v2 := [214]) (v3 := b0) (v4 := [214]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b251_24 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 24)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_24 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_24 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨b0, rfl, d0⟩ := snd_Bcastop e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blabelidx e2 (by allb)
  obtain ⟨wf2, b2, rfl, d2⟩ := snd_Bheaptype e3 (by allb)
  obtain ⟨wf3, b3, rfl, d3⟩ := snd_Bheaptype e4 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1 ++ b2 ++ b3), by simp, ?_⟩
  rotate_left
  refine Binstr.prod24 (v1 := ([251] ++ bu ++ b0 ++ b1 ++ b2 ++ b3)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := b2) (v7 := b3) (v8 := [251]) (v9 := bu) (v11 := b0) (v12 := b1) (v13 := b2) (v14 := b3)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1 rfl d2 rfl d3
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_25 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 25)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_25 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_25 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨b0, rfl, d0⟩ := snd_Bcastop e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blabelidx e2 (by allb)
  obtain ⟨wf2, b2, rfl, d2⟩ := snd_Bheaptype e3 (by allb)
  obtain ⟨wf3, b3, rfl, d3⟩ := snd_Bheaptype e4 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1 ++ b2 ++ b3), by simp, ?_⟩
  rotate_left
  refine Binstr.prod25 (v1 := ([251] ++ bu ++ b0 ++ b1 ++ b2 ++ b3)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := b2) (v7 := b3) (v8 := [251]) (v9 := bu) (v11 := b0) (v12 := b1) (v13 := b2) (v14 := b3)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1 rfl d2 rfl d3
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b32 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b32 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 32 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b32 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blocalidx e1 (by allb)
  refine ⟨?_, ([32] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod26 (v1 := ([32] ++ b0)) (v2 := [32]) (v3 := b0) (v4 := [32]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b33 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b33 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 33 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b33 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blocalidx e1 (by allb)
  refine ⟨?_, ([33] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod27 (v1 := ([33] ++ b0)) (v2 := [33]) (v3 := b0) (v4 := [33]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b34 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b34 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 34 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b34 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blocalidx e1 (by allb)
  refine ⟨?_, ([34] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod28 (v1 := ([34] ++ b0)) (v2 := [34]) (v3 := b0) (v4 := [34]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b35 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b35 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 35 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b35 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bglobalidx e1 (by allb)
  refine ⟨?_, ([35] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod29 (v1 := ([35] ++ b0)) (v2 := [35]) (v3 := b0) (v4 := [35]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b36 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b36 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 36 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b36 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bglobalidx e1 (by allb)
  refine ⟨?_, ([36] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod30 (v1 := ([36] ++ b0)) (v2 := [36]) (v3 := b0) (v4 := [36]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b37 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b37 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 37 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b37 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  refine ⟨?_, ([37] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod31 (v1 := ([37] ++ b0)) (v2 := [37]) (v3 := b0) (v4 := [37]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b38 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b38 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 38 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b38 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  refine ⟨?_, ([38] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod32 (v1 := ([38] ++ b0)) (v2 := [38]) (v3 := b0) (v4 := [38]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b252_12 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 12)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_12 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_12 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Belemidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Btableidx e2 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod33 (v1 := ([252] ++ bu ++ b0 ++ b1)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [252]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_13 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 13)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_13 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_13 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Belemidx e1 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod34 (v1 := ([252] ++ bu ++ b0)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := [252]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_14 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 14)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_14 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_14 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Btableidx e2 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod35 (v1 := ([252] ++ bu ++ b0 ++ b1)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [252]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_15 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 15)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_15 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_15 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod36 (v1 := ([252] ++ bu ++ b0)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := [252]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_16 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 16)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_16 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_16 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod37 (v1 := ([252] ++ bu ++ b0)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := [252]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_17 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 17)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_17 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_17 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btableidx e1 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod38 (v1 := ([252] ++ bu ++ b0)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := [252]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b40 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b40 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 40 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b40 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([40] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod39 (v1 := ([40] ++ b0)) (v2 := [40]) (v3 := b0) (v4 := [40]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b41 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b41 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 41 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b41 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([41] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod40 (v1 := ([41] ++ b0)) (v2 := [41]) (v3 := b0) (v4 := [41]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b42 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b42 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 42 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b42 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([42] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod41 (v1 := ([42] ++ b0)) (v2 := [42]) (v3 := b0) (v4 := [42]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b43 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b43 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 43 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b43 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([43] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod42 (v1 := ([43] ++ b0)) (v2 := [43]) (v3 := b0) (v4 := [43]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b44 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b44 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 44 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b44 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([44] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod43 (v1 := ([44] ++ b0)) (v2 := [44]) (v3 := b0) (v4 := [44]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b45 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b45 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 45 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b45 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([45] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod44 (v1 := ([45] ++ b0)) (v2 := [45]) (v3 := b0) (v4 := [45]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b46 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b46 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 46 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b46 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([46] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod45 (v1 := ([46] ++ b0)) (v2 := [46]) (v3 := b0) (v4 := [46]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b47 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b47 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 47 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b47 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([47] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod46 (v1 := ([47] ++ b0)) (v2 := [47]) (v3 := b0) (v4 := [47]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b48 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b48 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 48 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b48 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([48] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod47 (v1 := ([48] ++ b0)) (v2 := [48]) (v3 := b0) (v4 := [48]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b49 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b49 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 49 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b49 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([49] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod48 (v1 := ([49] ++ b0)) (v2 := [49]) (v3 := b0) (v4 := [49]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b50 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b50 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 50 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b50 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([50] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod49 (v1 := ([50] ++ b0)) (v2 := [50]) (v3 := b0) (v4 := [50]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b51 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b51 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 51 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b51 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([51] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod50 (v1 := ([51] ++ b0)) (v2 := [51]) (v3 := b0) (v4 := [51]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b52 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b52 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 52 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b52 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([52] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod51 (v1 := ([52] ++ b0)) (v2 := [52]) (v3 := b0) (v4 := [52]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b53 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b53 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 53 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b53 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([53] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod52 (v1 := ([53] ++ b0)) (v2 := [53]) (v3 := b0) (v4 := [53]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b54 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b54 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 54 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b54 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([54] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod53 (v1 := ([54] ++ b0)) (v2 := [54]) (v3 := b0) (v4 := [54]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b55 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b55 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 55 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b55 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([55] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod54 (v1 := ([55] ++ b0)) (v2 := [55]) (v3 := b0) (v4 := [55]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b56 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b56 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 56 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b56 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([56] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod55 (v1 := ([56] ++ b0)) (v2 := [56]) (v3 := b0) (v4 := [56]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b57 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b57 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 57 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b57 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([57] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod56 (v1 := ([57] ++ b0)) (v2 := [57]) (v3 := b0) (v4 := [57]) (v5 := b0)  ?_ ?_ rfl rfl rfl rfl d0
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b58 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b58 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 58 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b58 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([58] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod57 (v1 := ([58] ++ b0)) (v2 := [58]) (v3 := b0) (v4 := [58]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b59 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b59 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 59 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b59 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([59] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod58 (v1 := ([59] ++ b0)) (v2 := [59]) (v3 := b0) (v4 := [59]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b60 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b60 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 60 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b60 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([60] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod59 (v1 := ([60] ++ b0)) (v2 := [60]) (v3 := b0) (v4 := [60]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b61 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b61 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 61 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b61 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([61] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod60 (v1 := ([61] ++ b0)) (v2 := [61]) (v3 := b0) (v4 := [61]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b62 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b62 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 62 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b62 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([62] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod61 (v1 := ([62] ++ b0)) (v2 := [62]) (v3 := b0) (v4 := [62]) (v5 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl d0
  · compa
  · wfa
  · wfa
  wf_build

theorem snd_pinstr.b63 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b63 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 63 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b63 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemidx e1 (by allb)
  refine ⟨?_, ([63] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod62 (v1 := ([63] ++ b0)) (v2 := [63]) (v3 := b0) (v4 := [63]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b64 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b64 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 64 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b64 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemidx e1 (by allb)
  refine ⟨?_, ([64] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod63 (v1 := ([64] ++ b0)) (v2 := [64]) (v3 := b0) (v4 := [64]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b252_8 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 8)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_8 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_8 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bdataidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bmemidx e2 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod64 (v1 := ([252] ++ bu ++ b0 ++ b1)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [252]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_9 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 9)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_9 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_9 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bdataidx e1 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod65 (v1 := ([252] ++ bu ++ b0)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := [252]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_10 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 10)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_10 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_10 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bmemidx e2 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod66 (v1 := ([252] ++ bu ++ b0 ++ b1)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [252]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b252_11 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 11)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_11 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_11 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemidx e1 (by allb)
  refine ⟨?_, ([252] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod67 (v1 := ([252] ++ bu ++ b0)) (v2 := [252]) (v3 := bu) (v4 := b0) (v5 := [252]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_0 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 0)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_0 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod68 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_1 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 1)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_1 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_1 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod69 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_2 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 2)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_2 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_2 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod70 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_3 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 3)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_3 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_3 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([254] ++ bu ++ [0]), by simp, ?_⟩
  rotate_left
  refine Binstr.prod71 (v1 := ([254] ++ bu ++ [0])) (v2 := [254]) (v3 := bu) (v4 := [0]) (v5 := [254]) (v6 := bu) (v8 := [0])  rfl rfl rfl rfl ?_ du rfl rfl
  · compa
  wf_build

theorem snd_pinstr.b254_16 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 16)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_16 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_16 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod72 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_17 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 17)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_17 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_17 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod73 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_18 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 18)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_18 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_18 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod74 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_19 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 19)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_19 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_19 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod75 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_20 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 20)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_20 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_20 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod76 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_21 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 21)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_21 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_21 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod77 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_22 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 22)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_22 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_22 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod78 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_23 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 23)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_23 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_23 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod79 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_24 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 24)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_24 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_24 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod80 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_25 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 25)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_25 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_25 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod81 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_26 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 26)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_26 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_26 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod82 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_27 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 27)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_27 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_27 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod83 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_28 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 28)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_28 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_28 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod84 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_29 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 29)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_29 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_29 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod85 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_30 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 30)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_30 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_30 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod86 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_31 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 31)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_31 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_31 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod87 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_32 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 32)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_32 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_32 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod88 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_33 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 33)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_33 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_33 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod89 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_34 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 34)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_34 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_34 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod90 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_35 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 35)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_35 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_35 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod91 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_36 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 36)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_36 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_36 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod92 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_37 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 37)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_37 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_37 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod93 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_38 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 38)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_38 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_38 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod94 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_39 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 39)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_39 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_39 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod95 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_40 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 40)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_40 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_40 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod96 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_41 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 41)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_41 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_41 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod97 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_42 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 42)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_42 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_42 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod98 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_43 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 43)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_43 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_43 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod99 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_44 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 44)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_44 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_44 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod100 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_45 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 45)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_45 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_45 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod101 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_46 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 46)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_46 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_46 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod102 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_47 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 47)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_47 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_47 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod103 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_48 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 48)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_48 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_48 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod104 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_49 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 49)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_49 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_49 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod105 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_50 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 50)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_50 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_50 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod106 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_51 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 51)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_51 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_51 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod107 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_52 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 52)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_52 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_52 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod108 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_53 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 53)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_53 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_53 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod109 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_54 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 54)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_54 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_54 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod110 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_55 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 55)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_55 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_55 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod111 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_56 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 56)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_56 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_56 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod112 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_57 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 57)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_57 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_57 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod113 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_58 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 58)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_58 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_58 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod114 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_59 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 59)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_59 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_59 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod115 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_60 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 60)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_60 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_60 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod116 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_61 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 61)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_61 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_61 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod117 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_62 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 62)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_62 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_62 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod118 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_63 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 63)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_63 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_63 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod119 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_64 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 64)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_64 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_64 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod120 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_65 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 65)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_65 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_65 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod121 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_66 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 66)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_66 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_66 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod122 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_67 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 67)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_67 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_67 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod123 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_68 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 68)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_68 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_68 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod124 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_69 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 69)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_69 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_69 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod125 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_70 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 70)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_70 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_70 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod126 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_71 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 71)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_71 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_71 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod127 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_72 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 72)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_72 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_72 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod128 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_73 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 73)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_73 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_73 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod129 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_74 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 74)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_74 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_74 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod130 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_75 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 75)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_75 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_75 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod131 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_76 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 76)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_76 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_76 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod132 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_77 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 77)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_77 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_77 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod133 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b254_78 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 78)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b254_78 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b254_78 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([254] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod134 (v1 := ([254] ++ bu ++ b0)) (v2 := [254]) (v3 := bu) (v4 := b0) (v5 := [254]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b208 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b208 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 208 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b208 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bheaptype e1 (by allb)
  refine ⟨?_, ([208] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod135 (v1 := ([208] ++ b0)) (v2 := [208]) (v3 := b0) (v4 := [208]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b209 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b209 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 209 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b209 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [209], by simp, ?_⟩
  rotate_left
  refine Binstr.prod136 (v1 := [209])  rfl
  wf_build

theorem snd_pinstr.b210 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b210 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 210 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b210 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bfuncidx e1 (by allb)
  refine ⟨?_, ([210] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod137 (v1 := ([210] ++ b0)) (v2 := [210]) (v3 := b0) (v4 := [210]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b211 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b211 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 211 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b211 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [211], by simp, ?_⟩
  rotate_left
  refine Binstr.prod138 (v1 := [211])  rfl
  wf_build

theorem snd_pinstr.b212 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b212 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 212 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b212 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [212], by simp, ?_⟩
  rotate_left
  refine Binstr.prod139 (v1 := [212])  rfl
  wf_build

theorem snd_pinstr.b251_20 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 20)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_20 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_20 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bheaptype e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod140 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_21 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 21)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_21 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_21 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bheaptype e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod141 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_22 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 22)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_22 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_22 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bheaptype e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod142 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_23 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 23)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_23 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_23 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bheaptype e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod143 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_0 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 0)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_0 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod144 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_1 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 1)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_1 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_1 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod145 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_2 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 2)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_2 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_2 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bfieldidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod146 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_3 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 3)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_3 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_3 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bfieldidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod147 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_4 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 4)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_4 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_4 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bfieldidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod148 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_5 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 5)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_5 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_5 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bfieldidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod149 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_6 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 6)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_6 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_6 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod150 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_7 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 7)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_7 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_7 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod151 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_8 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 8)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_8 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_8 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_u32' e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  unhide_at e2 n'
  unhide n'
  refine Binstr.prod152 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1) (n' := n') ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl ?_ d1
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b251_9 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 9)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_9 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_9 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bdataidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod153 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_10 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 10)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_10 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_10 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Belemidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod154 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_11 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 11)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_11 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_11 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod155 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_12 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 12)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_12 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_12 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod156 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_13 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 13)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_13 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_13 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod157 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_14 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 14)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_14 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_14 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod158 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_15 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 15)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_15 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_15 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([251] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod159 (v1 := ([251] ++ bu)) (v2 := [251]) (v3 := bu) (v4 := [251]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b251_16 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 16)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_16 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_16 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod160 (v1 := ([251] ++ bu ++ b0)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := [251]) (v6 := bu) (v8 := b0)  ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_17 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 17)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_17 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_17 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Btypeidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod161 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_18 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 18)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_18 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_18 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Bdataidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod162 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_19 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 19)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_19 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_19 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Btypeidx e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Belemidx e2 (by allb)
  refine ⟨?_, ([251] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod163 (v1 := ([251] ++ bu ++ b0 ++ b1)) (v2 := [251]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [251]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b251_26 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 26)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_26 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_26 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([251] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod164 (v1 := ([251] ++ bu)) (v2 := [251]) (v3 := bu) (v4 := [251]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b251_27 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 27)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_27 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_27 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([251] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod165 (v1 := ([251] ++ bu)) (v2 := [251]) (v3 := bu) (v4 := [251]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b251_28 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 28)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_28 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_28 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([251] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod166 (v1 := ([251] ++ bu)) (v2 := [251]) (v3 := bu) (v4 := [251]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b251_29 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 29)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_29 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_29 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([251] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod167 (v1 := ([251] ++ bu)) (v2 := [251]) (v3 := bu) (v4 := [251]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b251_30 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 30)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b251_30 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b251_30 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([251] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod168 (v1 := ([251] ++ bu)) (v2 := [251]) (v3 := bu) (v4 := [251]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b65 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b65 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 65 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b65 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bi32 e1 (by allb)
  refine ⟨?_, ([65] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod169 (v1 := ([65] ++ b0)) (v2 := [65]) (v3 := b0) (v4 := [65]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b66 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b66 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 66 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b66 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bi64 e1 (by allb)
  refine ⟨?_, ([66] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod170 (v1 := ([66] ++ b0)) (v2 := [66]) (v3 := b0) (v4 := [66]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b67 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b67 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 67 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b67 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bf32 e1 (by allb)
  refine ⟨?_, ([67] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod171 (v1 := ([67] ++ b0)) (v2 := [67]) (v3 := b0) (v4 := [67]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b68 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b68 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 68 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b68 at h
  split_ok
  name_eqs
  cases h
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bf64 e1 (by allb)
  refine ⟨?_, ([68] ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod172 (v1 := ([68] ++ b0)) (v2 := [68]) (v3 := b0) (v4 := [68]) (v5 := b0)  ?_ rfl rfl rfl rfl d0
  · wfa
  wf_build

theorem snd_pinstr.b69 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b69 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 69 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b69 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [69], by simp, ?_⟩
  rotate_left
  refine Binstr.prod173 (v1 := [69])  rfl
  wf_build

theorem snd_pinstr.b70 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b70 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 70 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b70 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [70], by simp, ?_⟩
  rotate_left
  refine Binstr.prod174 (v1 := [70])  rfl
  wf_build

theorem snd_pinstr.b71 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b71 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 71 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b71 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [71], by simp, ?_⟩
  rotate_left
  refine Binstr.prod175 (v1 := [71])  rfl
  wf_build

theorem snd_pinstr.b72 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b72 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 72 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b72 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [72], by simp, ?_⟩
  rotate_left
  refine Binstr.prod176 (v1 := [72])  rfl
  wf_build

theorem snd_pinstr.b73 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b73 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 73 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b73 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [73], by simp, ?_⟩
  rotate_left
  refine Binstr.prod177 (v1 := [73])  rfl
  wf_build

theorem snd_pinstr.b74 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b74 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 74 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b74 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [74], by simp, ?_⟩
  rotate_left
  refine Binstr.prod178 (v1 := [74])  rfl
  wf_build

theorem snd_pinstr.b75 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b75 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 75 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b75 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [75], by simp, ?_⟩
  rotate_left
  refine Binstr.prod179 (v1 := [75])  rfl
  wf_build

theorem snd_pinstr.b76 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b76 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 76 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b76 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [76], by simp, ?_⟩
  rotate_left
  refine Binstr.prod180 (v1 := [76])  rfl
  wf_build

theorem snd_pinstr.b77 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b77 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 77 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b77 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [77], by simp, ?_⟩
  rotate_left
  refine Binstr.prod181 (v1 := [77])  rfl
  wf_build

theorem snd_pinstr.b78 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b78 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 78 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b78 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [78], by simp, ?_⟩
  rotate_left
  refine Binstr.prod182 (v1 := [78])  rfl
  wf_build

theorem snd_pinstr.b79 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b79 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 79 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b79 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [79], by simp, ?_⟩
  rotate_left
  refine Binstr.prod183 (v1 := [79])  rfl
  wf_build

theorem snd_pinstr.b80 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b80 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 80 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b80 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [80], by simp, ?_⟩
  rotate_left
  refine Binstr.prod184 (v1 := [80])  rfl
  wf_build

theorem snd_pinstr.b81 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b81 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 81 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b81 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [81], by simp, ?_⟩
  rotate_left
  refine Binstr.prod185 (v1 := [81])  rfl
  wf_build

theorem snd_pinstr.b82 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b82 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 82 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b82 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [82], by simp, ?_⟩
  rotate_left
  refine Binstr.prod186 (v1 := [82])  rfl
  wf_build

theorem snd_pinstr.b83 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b83 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 83 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b83 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [83], by simp, ?_⟩
  rotate_left
  refine Binstr.prod187 (v1 := [83])  rfl
  wf_build

theorem snd_pinstr.b84 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b84 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 84 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b84 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [84], by simp, ?_⟩
  rotate_left
  refine Binstr.prod188 (v1 := [84])  rfl
  wf_build

theorem snd_pinstr.b85 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b85 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 85 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b85 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [85], by simp, ?_⟩
  rotate_left
  refine Binstr.prod189 (v1 := [85])  rfl
  wf_build

theorem snd_pinstr.b86 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b86 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 86 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b86 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [86], by simp, ?_⟩
  rotate_left
  refine Binstr.prod190 (v1 := [86])  rfl
  wf_build

theorem snd_pinstr.b87 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b87 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 87 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b87 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [87], by simp, ?_⟩
  rotate_left
  refine Binstr.prod191 (v1 := [87])  rfl
  wf_build

theorem snd_pinstr.b88 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b88 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 88 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b88 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [88], by simp, ?_⟩
  rotate_left
  refine Binstr.prod192 (v1 := [88])  rfl
  wf_build

theorem snd_pinstr.b89 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b89 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 89 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b89 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [89], by simp, ?_⟩
  rotate_left
  refine Binstr.prod193 (v1 := [89])  rfl
  wf_build

theorem snd_pinstr.b90 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b90 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 90 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b90 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [90], by simp, ?_⟩
  rotate_left
  refine Binstr.prod194 (v1 := [90])  rfl
  wf_build

theorem snd_pinstr.b91 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b91 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 91 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b91 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [91], by simp, ?_⟩
  rotate_left
  refine Binstr.prod195 (v1 := [91])  rfl
  wf_build

theorem snd_pinstr.b92 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b92 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 92 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b92 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [92], by simp, ?_⟩
  rotate_left
  refine Binstr.prod196 (v1 := [92])  rfl
  wf_build

theorem snd_pinstr.b93 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b93 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 93 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b93 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [93], by simp, ?_⟩
  rotate_left
  refine Binstr.prod197 (v1 := [93])  rfl
  wf_build

theorem snd_pinstr.b94 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b94 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 94 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b94 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [94], by simp, ?_⟩
  rotate_left
  refine Binstr.prod198 (v1 := [94])  rfl
  wf_build

theorem snd_pinstr.b95 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b95 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 95 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b95 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [95], by simp, ?_⟩
  rotate_left
  refine Binstr.prod199 (v1 := [95])  rfl
  wf_build

theorem snd_pinstr.b96 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b96 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 96 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b96 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [96], by simp, ?_⟩
  rotate_left
  refine Binstr.prod200 (v1 := [96])  rfl
  wf_build

theorem snd_pinstr.b97 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b97 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 97 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b97 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [97], by simp, ?_⟩
  rotate_left
  refine Binstr.prod201 (v1 := [97])  rfl
  wf_build

theorem snd_pinstr.b98 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b98 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 98 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b98 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [98], by simp, ?_⟩
  rotate_left
  refine Binstr.prod202 (v1 := [98])  rfl
  wf_build

theorem snd_pinstr.b99 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b99 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 99 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b99 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [99], by simp, ?_⟩
  rotate_left
  refine Binstr.prod203 (v1 := [99])  rfl
  wf_build

theorem snd_pinstr.b100 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b100 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 100 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b100 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [100], by simp, ?_⟩
  rotate_left
  refine Binstr.prod204 (v1 := [100])  rfl
  wf_build

theorem snd_pinstr.b101 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b101 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 101 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b101 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [101], by simp, ?_⟩
  rotate_left
  refine Binstr.prod205 (v1 := [101])  rfl
  wf_build

theorem snd_pinstr.b102 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b102 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 102 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b102 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [102], by simp, ?_⟩
  rotate_left
  refine Binstr.prod206 (v1 := [102])  rfl
  wf_build

theorem snd_pinstr.b103 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b103 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 103 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b103 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [103], by simp, ?_⟩
  rotate_left
  refine Binstr.prod207 (v1 := [103])  rfl
  wf_build

theorem snd_pinstr.b104 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b104 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 104 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b104 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [104], by simp, ?_⟩
  rotate_left
  refine Binstr.prod208 (v1 := [104])  rfl
  wf_build

theorem snd_pinstr.b105 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b105 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 105 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b105 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [105], by simp, ?_⟩
  rotate_left
  refine Binstr.prod209 (v1 := [105])  rfl
  wf_build

theorem snd_pinstr.b106 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b106 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 106 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b106 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [106], by simp, ?_⟩
  rotate_left
  refine Binstr.prod210 (v1 := [106])  rfl
  wf_build

theorem snd_pinstr.b107 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b107 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 107 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b107 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [107], by simp, ?_⟩
  rotate_left
  refine Binstr.prod211 (v1 := [107])  rfl
  wf_build

theorem snd_pinstr.b108 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b108 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 108 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b108 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [108], by simp, ?_⟩
  rotate_left
  refine Binstr.prod212 (v1 := [108])  rfl
  wf_build

theorem snd_pinstr.b109 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b109 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 109 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b109 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [109], by simp, ?_⟩
  rotate_left
  refine Binstr.prod213 (v1 := [109])  rfl
  wf_build

theorem snd_pinstr.b110 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b110 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 110 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b110 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [110], by simp, ?_⟩
  rotate_left
  refine Binstr.prod214 (v1 := [110])  rfl
  wf_build

theorem snd_pinstr.b111 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b111 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 111 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b111 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [111], by simp, ?_⟩
  rotate_left
  refine Binstr.prod215 (v1 := [111])  rfl
  wf_build

theorem snd_pinstr.b112 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b112 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 112 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b112 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [112], by simp, ?_⟩
  rotate_left
  refine Binstr.prod216 (v1 := [112])  rfl
  wf_build

theorem snd_pinstr.b113 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b113 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 113 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b113 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [113], by simp, ?_⟩
  rotate_left
  refine Binstr.prod217 (v1 := [113])  rfl
  wf_build

theorem snd_pinstr.b114 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b114 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 114 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b114 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [114], by simp, ?_⟩
  rotate_left
  refine Binstr.prod218 (v1 := [114])  rfl
  wf_build

theorem snd_pinstr.b115 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b115 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 115 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b115 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [115], by simp, ?_⟩
  rotate_left
  refine Binstr.prod219 (v1 := [115])  rfl
  wf_build

theorem snd_pinstr.b116 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b116 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 116 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b116 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [116], by simp, ?_⟩
  rotate_left
  refine Binstr.prod220 (v1 := [116])  rfl
  wf_build

theorem snd_pinstr.b117 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b117 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 117 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b117 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [117], by simp, ?_⟩
  rotate_left
  refine Binstr.prod221 (v1 := [117])  rfl
  wf_build

theorem snd_pinstr.b118 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b118 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 118 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b118 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [118], by simp, ?_⟩
  rotate_left
  refine Binstr.prod222 (v1 := [118])  rfl
  wf_build

theorem snd_pinstr.b119 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b119 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 119 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b119 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [119], by simp, ?_⟩
  rotate_left
  refine Binstr.prod223 (v1 := [119])  rfl
  wf_build

theorem snd_pinstr.b120 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b120 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 120 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b120 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [120], by simp, ?_⟩
  rotate_left
  refine Binstr.prod224 (v1 := [120])  rfl
  wf_build

theorem snd_pinstr.b121 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b121 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 121 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b121 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [121], by simp, ?_⟩
  rotate_left
  refine Binstr.prod225 (v1 := [121])  rfl
  wf_build

theorem snd_pinstr.b122 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b122 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 122 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b122 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [122], by simp, ?_⟩
  rotate_left
  refine Binstr.prod226 (v1 := [122])  rfl
  wf_build

theorem snd_pinstr.b123 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b123 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 123 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b123 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [123], by simp, ?_⟩
  rotate_left
  refine Binstr.prod227 (v1 := [123])  rfl
  wf_build

theorem snd_pinstr.b192 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b192 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 192 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b192 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [192], by simp, ?_⟩
  rotate_left
  refine Binstr.prod228 (v1 := [192])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b193 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b193 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 193 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b193 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [193], by simp, ?_⟩
  rotate_left
  refine Binstr.prod229 (v1 := [193])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b194 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b194 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 194 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b194 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [194], by simp, ?_⟩
  rotate_left
  refine Binstr.prod230 (v1 := [194])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b195 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b195 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 195 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b195 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [195], by simp, ?_⟩
  rotate_left
  refine Binstr.prod231 (v1 := [195])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b196 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b196 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 196 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b196 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [196], by simp, ?_⟩
  rotate_left
  refine Binstr.prod232 (v1 := [196])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b124 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b124 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 124 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b124 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [124], by simp, ?_⟩
  rotate_left
  refine Binstr.prod233 (v1 := [124])  rfl
  wf_build

theorem snd_pinstr.b125 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b125 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 125 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b125 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [125], by simp, ?_⟩
  rotate_left
  refine Binstr.prod234 (v1 := [125])  rfl
  wf_build

theorem snd_pinstr.b126 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b126 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 126 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b126 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [126], by simp, ?_⟩
  rotate_left
  refine Binstr.prod235 (v1 := [126])  rfl
  wf_build

theorem snd_pinstr.b127 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b127 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 127 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b127 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [127], by simp, ?_⟩
  rotate_left
  refine Binstr.prod236 (v1 := [127])  rfl
  wf_build

theorem snd_pinstr.b128 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b128 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 128 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b128 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [128], by simp, ?_⟩
  rotate_left
  refine Binstr.prod237 (v1 := [128])  rfl
  wf_build

theorem snd_pinstr.b129 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b129 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 129 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b129 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [129], by simp, ?_⟩
  rotate_left
  refine Binstr.prod238 (v1 := [129])  rfl
  wf_build

theorem snd_pinstr.b130 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b130 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 130 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b130 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [130], by simp, ?_⟩
  rotate_left
  refine Binstr.prod239 (v1 := [130])  rfl
  wf_build

theorem snd_pinstr.b131 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b131 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 131 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b131 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [131], by simp, ?_⟩
  rotate_left
  refine Binstr.prod240 (v1 := [131])  rfl
  wf_build

theorem snd_pinstr.b132 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b132 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 132 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b132 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [132], by simp, ?_⟩
  rotate_left
  refine Binstr.prod241 (v1 := [132])  rfl
  wf_build

theorem snd_pinstr.b133 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b133 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 133 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b133 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [133], by simp, ?_⟩
  rotate_left
  refine Binstr.prod242 (v1 := [133])  rfl
  wf_build

theorem snd_pinstr.b134 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b134 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 134 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b134 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [134], by simp, ?_⟩
  rotate_left
  refine Binstr.prod243 (v1 := [134])  rfl
  wf_build

theorem snd_pinstr.b135 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b135 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 135 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b135 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [135], by simp, ?_⟩
  rotate_left
  refine Binstr.prod244 (v1 := [135])  rfl
  wf_build

theorem snd_pinstr.b136 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b136 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 136 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b136 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [136], by simp, ?_⟩
  rotate_left
  refine Binstr.prod245 (v1 := [136])  rfl
  wf_build

theorem snd_pinstr.b137 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b137 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 137 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b137 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [137], by simp, ?_⟩
  rotate_left
  refine Binstr.prod246 (v1 := [137])  rfl
  wf_build

theorem snd_pinstr.b138 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b138 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 138 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b138 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [138], by simp, ?_⟩
  rotate_left
  refine Binstr.prod247 (v1 := [138])  rfl
  wf_build

theorem snd_pinstr.b139 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b139 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 139 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b139 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [139], by simp, ?_⟩
  rotate_left
  refine Binstr.prod248 (v1 := [139])  rfl
  wf_build

theorem snd_pinstr.b140 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b140 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 140 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b140 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [140], by simp, ?_⟩
  rotate_left
  refine Binstr.prod249 (v1 := [140])  rfl
  wf_build

theorem snd_pinstr.b141 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b141 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 141 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b141 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [141], by simp, ?_⟩
  rotate_left
  refine Binstr.prod250 (v1 := [141])  rfl
  wf_build

theorem snd_pinstr.b142 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b142 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 142 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b142 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [142], by simp, ?_⟩
  rotate_left
  refine Binstr.prod251 (v1 := [142])  rfl
  wf_build

theorem snd_pinstr.b143 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b143 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 143 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b143 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [143], by simp, ?_⟩
  rotate_left
  refine Binstr.prod252 (v1 := [143])  rfl
  wf_build

theorem snd_pinstr.b144 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b144 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 144 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b144 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [144], by simp, ?_⟩
  rotate_left
  refine Binstr.prod253 (v1 := [144])  rfl
  wf_build

theorem snd_pinstr.b145 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b145 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 145 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b145 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [145], by simp, ?_⟩
  rotate_left
  refine Binstr.prod254 (v1 := [145])  rfl
  wf_build

theorem snd_pinstr.b146 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b146 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 146 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b146 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [146], by simp, ?_⟩
  rotate_left
  refine Binstr.prod255 (v1 := [146])  rfl
  wf_build

theorem snd_pinstr.b147 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b147 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 147 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b147 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [147], by simp, ?_⟩
  rotate_left
  refine Binstr.prod256 (v1 := [147])  rfl
  wf_build

theorem snd_pinstr.b148 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b148 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 148 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b148 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [148], by simp, ?_⟩
  rotate_left
  refine Binstr.prod257 (v1 := [148])  rfl
  wf_build

theorem snd_pinstr.b149 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b149 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 149 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b149 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [149], by simp, ?_⟩
  rotate_left
  refine Binstr.prod258 (v1 := [149])  rfl
  wf_build

theorem snd_pinstr.b150 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b150 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 150 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b150 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [150], by simp, ?_⟩
  rotate_left
  refine Binstr.prod259 (v1 := [150])  rfl
  wf_build

theorem snd_pinstr.b151 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b151 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 151 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b151 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [151], by simp, ?_⟩
  rotate_left
  refine Binstr.prod260 (v1 := [151])  rfl
  wf_build

theorem snd_pinstr.b152 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b152 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 152 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b152 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [152], by simp, ?_⟩
  rotate_left
  refine Binstr.prod261 (v1 := [152])  rfl
  wf_build

theorem snd_pinstr.b153 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b153 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 153 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b153 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [153], by simp, ?_⟩
  rotate_left
  refine Binstr.prod262 (v1 := [153])  rfl
  wf_build

theorem snd_pinstr.b154 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b154 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 154 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b154 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [154], by simp, ?_⟩
  rotate_left
  refine Binstr.prod263 (v1 := [154])  rfl
  wf_build

theorem snd_pinstr.b155 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b155 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 155 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b155 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [155], by simp, ?_⟩
  rotate_left
  refine Binstr.prod264 (v1 := [155])  rfl
  wf_build

theorem snd_pinstr.b156 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b156 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 156 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b156 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [156], by simp, ?_⟩
  rotate_left
  refine Binstr.prod265 (v1 := [156])  rfl
  wf_build

theorem snd_pinstr.b157 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b157 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 157 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b157 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [157], by simp, ?_⟩
  rotate_left
  refine Binstr.prod266 (v1 := [157])  rfl
  wf_build

theorem snd_pinstr.b158 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b158 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 158 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b158 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [158], by simp, ?_⟩
  rotate_left
  refine Binstr.prod267 (v1 := [158])  rfl
  wf_build

theorem snd_pinstr.b159 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b159 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 159 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b159 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [159], by simp, ?_⟩
  rotate_left
  refine Binstr.prod268 (v1 := [159])  rfl
  wf_build

theorem snd_pinstr.b160 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b160 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 160 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b160 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [160], by simp, ?_⟩
  rotate_left
  refine Binstr.prod269 (v1 := [160])  rfl
  wf_build

theorem snd_pinstr.b161 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b161 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 161 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b161 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [161], by simp, ?_⟩
  rotate_left
  refine Binstr.prod270 (v1 := [161])  rfl
  wf_build

theorem snd_pinstr.b162 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b162 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 162 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b162 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [162], by simp, ?_⟩
  rotate_left
  refine Binstr.prod271 (v1 := [162])  rfl
  wf_build

theorem snd_pinstr.b163 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b163 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 163 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b163 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [163], by simp, ?_⟩
  rotate_left
  refine Binstr.prod272 (v1 := [163])  rfl
  wf_build

theorem snd_pinstr.b164 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b164 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 164 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b164 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [164], by simp, ?_⟩
  rotate_left
  refine Binstr.prod273 (v1 := [164])  rfl
  wf_build

theorem snd_pinstr.b165 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b165 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 165 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b165 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [165], by simp, ?_⟩
  rotate_left
  refine Binstr.prod274 (v1 := [165])  rfl
  wf_build

theorem snd_pinstr.b166 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b166 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 166 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b166 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [166], by simp, ?_⟩
  rotate_left
  refine Binstr.prod275 (v1 := [166])  rfl
  wf_build

theorem snd_pinstr.b167 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b167 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 167 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b167 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [167], by simp, ?_⟩
  rotate_left
  refine Binstr.prod276 (v1 := [167])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b168 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b168 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 168 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b168 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [168], by simp, ?_⟩
  rotate_left
  refine Binstr.prod277 (v1 := [168])  rfl
  wf_build

theorem snd_pinstr.b169 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b169 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 169 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b169 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [169], by simp, ?_⟩
  rotate_left
  refine Binstr.prod278 (v1 := [169])  rfl
  wf_build

theorem snd_pinstr.b170 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b170 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 170 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b170 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [170], by simp, ?_⟩
  rotate_left
  refine Binstr.prod279 (v1 := [170])  rfl
  wf_build

theorem snd_pinstr.b171 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b171 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 171 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b171 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [171], by simp, ?_⟩
  rotate_left
  refine Binstr.prod280 (v1 := [171])  rfl
  wf_build

theorem snd_pinstr.b172 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b172 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 172 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b172 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [172], by simp, ?_⟩
  rotate_left
  refine Binstr.prod281 (v1 := [172])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b173 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b173 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 173 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b173 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [173], by simp, ?_⟩
  rotate_left
  refine Binstr.prod282 (v1 := [173])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b174 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b174 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 174 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b174 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [174], by simp, ?_⟩
  rotate_left
  refine Binstr.prod283 (v1 := [174])  rfl
  wf_build

theorem snd_pinstr.b175 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b175 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 175 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b175 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [175], by simp, ?_⟩
  rotate_left
  refine Binstr.prod284 (v1 := [175])  rfl
  wf_build

theorem snd_pinstr.b176 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b176 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 176 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b176 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [176], by simp, ?_⟩
  rotate_left
  refine Binstr.prod285 (v1 := [176])  rfl
  wf_build

theorem snd_pinstr.b177 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b177 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 177 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b177 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [177], by simp, ?_⟩
  rotate_left
  refine Binstr.prod286 (v1 := [177])  rfl
  wf_build

theorem snd_pinstr.b178 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b178 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 178 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b178 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [178], by simp, ?_⟩
  rotate_left
  refine Binstr.prod287 (v1 := [178])  rfl
  wf_build

theorem snd_pinstr.b179 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b179 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 179 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b179 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [179], by simp, ?_⟩
  rotate_left
  refine Binstr.prod288 (v1 := [179])  rfl
  wf_build

theorem snd_pinstr.b180 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b180 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 180 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b180 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [180], by simp, ?_⟩
  rotate_left
  refine Binstr.prod289 (v1 := [180])  rfl
  wf_build

theorem snd_pinstr.b181 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b181 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 181 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b181 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [181], by simp, ?_⟩
  rotate_left
  refine Binstr.prod290 (v1 := [181])  rfl
  wf_build

theorem snd_pinstr.b182 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b182 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 182 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b182 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [182], by simp, ?_⟩
  rotate_left
  refine Binstr.prod291 (v1 := [182])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b183 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b183 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 183 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b183 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [183], by simp, ?_⟩
  rotate_left
  refine Binstr.prod292 (v1 := [183])  rfl
  wf_build

theorem snd_pinstr.b184 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b184 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 184 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b184 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [184], by simp, ?_⟩
  rotate_left
  refine Binstr.prod293 (v1 := [184])  rfl
  wf_build

theorem snd_pinstr.b185 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b185 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 185 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b185 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [185], by simp, ?_⟩
  rotate_left
  refine Binstr.prod294 (v1 := [185])  rfl
  wf_build

theorem snd_pinstr.b186 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b186 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 186 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b186 at h
  split_ok
  name_eqs
  cases h
  refine ⟨?_, [186], by simp, ?_⟩
  rotate_left
  refine Binstr.prod295 (v1 := [186])  rfl
  wf_build

theorem snd_pinstr.b187 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b187 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 187 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b187 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [187], by simp, ?_⟩
  rotate_left
  refine Binstr.prod296 (v1 := [187])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b188 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b188 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 188 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b188 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [188], by simp, ?_⟩
  rotate_left
  refine Binstr.prod297 (v1 := [188])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b189 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b189 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 189 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b189 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [189], by simp, ?_⟩
  rotate_left
  refine Binstr.prod298 (v1 := [189])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b190 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b190 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 190 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b190 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [190], by simp, ?_⟩
  rotate_left
  refine Binstr.prod299 (v1 := [190])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b191 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b191 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 191 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b191 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, [191], by simp, ?_⟩
  rotate_left
  refine Binstr.prod300 (v1 := [191])  ?_ rfl
  · compa
  wf_build

theorem snd_pinstr.b252_0 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 0)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_0 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod301 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_1 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 1)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_1 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_1 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod302 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_2 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 2)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_2 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_2 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod303 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_3 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 3)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_3 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_3 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod304 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_4 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 4)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_4 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_4 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod305 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_5 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 5)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_5 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_5 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod306 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_6 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 6)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_6 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_6 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod307 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b252_7 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 7)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b252_7 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b252_7 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([252] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod308 (v1 := ([252] ++ bu)) (v2 := [252]) (v3 := bu) (v4 := [252]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_0 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 0)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_0 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_0 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod309 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_1 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 1)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_1 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_1 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod310 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_2 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 2)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_2 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_2 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod311 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_3 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 3)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_3 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_3 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod312 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_4 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 4)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_4 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_4 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod313 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_5 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 5)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_5 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_5 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod314 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_6 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 6)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_6 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_6 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod315 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_7 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 7)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_7 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_7 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod316 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_8 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 8)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_8 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_8 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod317 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_9 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 9)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_9 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_9 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod318 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_10 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 10)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_10 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_10 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod319 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_11 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 11)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_11 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_11 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod320 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_84 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 84)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_84 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_84 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod321 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_85 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 85)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_85 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_85 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod322 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_86 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 86)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_86 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_86 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod323 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_87 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 87)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_87 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_87 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod324 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_88 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 88)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_88 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_88 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod325 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_89 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 89)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_89 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_89 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod326 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_90 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 90)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_90 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_90 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod327 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_91 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 91)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_91 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_91 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  obtain ⟨wf1, b1, rfl, d1⟩ := snd_Blaneidx e2 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0 ++ b1), by simp, ?_⟩
  rotate_left
  refine Binstr.prod328 (v1 := ([253] ++ bu ++ b0 ++ b1)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := b1) (v6 := [253]) (v7 := bu) (v9 := b0) (v10 := b1)  ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0 rfl d1
  · compa
  · wfa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_92 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 92)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_92 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_92 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod329 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_93 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 93)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_93 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_93 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Bmemarg e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  refine Binstr.prod330 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0)  ?_ ?_ ?_ rfl rfl rfl rfl ?_ du rfl d0
  · compa
  · wfa
  · wfa
  · compa
  wf_build

theorem snd_pinstr.b253_12 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 12)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_12 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_12 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, ws0, rfl, L0, E0⟩ := snd_rep' (fun h hs => snd_byteF' h hs) _ _ _ _ e1 (by allb)
  have EL0 := E0.1
  refine ⟨?_, ([253] ++ bu ++ (List.flatten ws0)), by simp, ?_⟩
  rotate_left
  refine Binstr.prod331 (v2 := ([253] ++ bu ++ (List.flatten ws0))) (v3 := [253]) (v4 := bu) (v5 := (List.flatten ws0)) (v6 := [253]) (v7 := bu) (v9 := (List.flatten ws0)) (v10 := ws0)  ?_ ?_ rfl rfl rfl rfl ?_ du rfl rfl ?_ ?_ E0.2
  · compa
  · wfa
  · compa
  · lena
  · lena
  wf_build

theorem snd_pinstr.b253_14 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 14)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_14 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_14 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod333 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_256 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 256)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_256 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_256 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod334 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_15 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 15)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_15 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_15 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod335 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_16 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 16)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_16 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_16 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod336 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_17 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 17)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_17 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_17 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod337 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_18 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 18)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_18 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_18 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod338 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_19 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 19)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_19 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_19 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod339 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_20 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 20)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_20 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_20 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod340 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_21 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 21)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_21 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_21 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod341 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_22 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 22)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_22 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_22 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod342 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_23 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 23)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_23 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_23 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod343 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_24 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 24)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_24 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_24 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod344 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_25 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 25)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_25 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_25 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod345 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_26 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 26)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_26 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_26 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod346 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_27 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 27)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_27 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_27 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod347 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_28 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 28)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_28 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_28 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod348 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_29 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 29)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_29 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_29 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod349 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_30 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 30)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_30 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_30 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod350 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_31 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 31)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_31 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_31 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod351 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_32 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 32)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_32 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_32 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod352 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_33 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 33)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_33 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_33 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod353 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_34 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 34)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_34 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_34 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  obtain ⟨wf0, b0, rfl, d0⟩ := snd_Blaneidx e1 (by allb)
  refine ⟨?_, ([253] ++ bu ++ b0), by simp, ?_⟩
  rotate_left
  unhide
  refine Binstr.prod354 (v1 := ([253] ++ bu ++ b0)) (v2 := [253]) (v3 := bu) (v4 := b0) (v5 := [253]) (v6 := bu) (v8 := b0) (l := .«%» t_l) ?_ ?_ rfl rfl rfl rfl ?_ du rfl ?_ d0
  · compa
  · wfa
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_35 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 35)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_35 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_35 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod355 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_36 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 36)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_36 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_36 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod356 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_37 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 37)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_37 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_37 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod357 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_38 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 38)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_38 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_38 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod358 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_39 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 39)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_39 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_39 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod359 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_40 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 40)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_40 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_40 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod360 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_41 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 41)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_41 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_41 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod361 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_42 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 42)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_42 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_42 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod362 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_43 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 43)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_43 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_43 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod363 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_44 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 44)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_44 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_44 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod364 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_45 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 45)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_45 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_45 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod365 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_46 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 46)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_46 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_46 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod366 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_47 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 47)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_47 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_47 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod367 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_48 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 48)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_48 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_48 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod368 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_49 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 49)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_49 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_49 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod369 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_50 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 50)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_50 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_50 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod370 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_51 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 51)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_51 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_51 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod371 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_52 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 52)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_52 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_52 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod372 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_53 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 53)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_53 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_53 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod373 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_54 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 54)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_54 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_54 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod374 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_55 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 55)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_55 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_55 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod375 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_56 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 56)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_56 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_56 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod376 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_57 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 57)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_57 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_57 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod377 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_58 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 58)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_58 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_58 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod378 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_59 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 59)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_59 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_59 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod379 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_60 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 60)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_60 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_60 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod380 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_61 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 61)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_61 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_61 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod381 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_62 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 62)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_62 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_62 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod382 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_63 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 63)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_63 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_63 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod383 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_64 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 64)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_64 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_64 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod384 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_65 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 65)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_65 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_65 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod385 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_66 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 66)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_66 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_66 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod386 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_67 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 67)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_67 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_67 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod387 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_68 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 68)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_68 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_68 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod388 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_69 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 69)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_69 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_69 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod389 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_70 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 70)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_70 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_70 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod390 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_71 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 71)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_71 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_71 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod391 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_72 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 72)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_72 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_72 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod392 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_73 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 73)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_73 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_73 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod393 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_74 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 74)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_74 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_74 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod394 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_75 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 75)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_75 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_75 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod395 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_76 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 76)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_76 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_76 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod396 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_77 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 77)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_77 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_77 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod397 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_78 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 78)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_78 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_78 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod398 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_79 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 79)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_79 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_79 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod399 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_80 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 80)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_80 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_80 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod400 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_81 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 81)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_81 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_81 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod401 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_82 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 82)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_82 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_82 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod402 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_83 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 83)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_83 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_83 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod403 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  rfl rfl rfl rfl ?_ du
  · compa
  wf_build

theorem snd_pinstr.b253_96 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 96)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_96 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_96 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod404 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_97 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 97)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_97 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_97 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod405 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_98 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 98)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_98 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_98 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod406 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_99 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 99)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_99 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_99 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod407 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_100 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 100)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_100 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_100 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod408 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_101 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 101)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_101 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_101 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod409 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_102 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 102)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_102 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_102 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod410 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_107 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 107)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_107 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_107 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod411 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_108 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 108)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_108 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_108 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod412 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_109 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 109)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_109 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_109 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod413 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_110 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 110)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_110 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_110 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod414 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_111 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 111)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_111 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_111 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod415 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_112 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 112)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_112 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_112 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod416 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_113 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 113)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_113 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_113 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod417 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_114 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 114)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_114 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_114 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod418 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_115 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 115)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_115 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_115 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod419 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_118 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 118)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_118 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_118 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod420 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_119 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 119)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_119 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_119 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod421 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_120 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 120)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_120 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_120 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod422 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_121 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 121)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_121 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_121 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod423 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_123 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 123)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_123 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_123 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod424 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_124 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 124)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_124 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_124 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod425 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_125 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 125)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_125 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_125 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod426 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_128 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 128)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_128 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_128 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod427 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_129 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 129)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_129 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_129 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod428 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_130 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 130)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_130 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_130 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod429 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_142 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 142)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_142 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_142 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod430 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_143 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 143)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_143 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_143 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod431 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_144 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 144)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_144 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_144 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod432 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_145 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 145)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_145 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_145 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod433 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_146 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 146)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_146 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_146 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod434 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_147 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 147)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_147 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_147 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod435 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_149 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 149)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_149 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_149 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod436 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_150 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 150)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_150 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_150 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod437 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_151 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 151)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_151 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_151 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod438 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_152 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 152)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_152 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_152 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod439 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_153 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 153)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_153 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_153 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod440 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_155 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 155)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_155 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_155 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod441 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_273 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 273)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_273 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_273 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod442 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_131 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 131)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_131 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_131 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod443 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_132 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 132)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_132 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_132 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod444 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_133 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 133)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_133 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_133 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod445 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_134 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 134)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_134 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_134 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod446 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_135 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 135)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_135 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_135 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod447 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_136 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 136)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_136 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_136 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod448 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_137 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 137)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_137 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_137 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod449 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_138 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 138)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_138 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_138 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod450 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_139 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 139)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_139 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_139 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod451 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_140 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 140)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_140 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_140 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod452 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_141 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 141)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_141 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_141 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod453 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_156 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 156)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_156 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_156 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod454 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_157 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 157)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_157 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_157 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod455 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_158 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 158)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_158 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_158 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod456 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_159 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 159)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_159 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_159 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod457 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_274 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 274)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_274 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_274 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod458 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_126 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 126)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_126 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_126 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod459 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_127 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 127)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_127 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_127 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod460 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_160 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 160)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_160 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_160 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod461 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_161 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 161)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_161 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_161 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod462 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_163 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 163)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_163 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_163 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod463 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_164 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 164)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_164 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_164 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod464 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_167 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 167)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_167 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_167 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod465 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_168 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 168)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_168 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_168 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod466 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_169 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 169)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_169 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_169 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod467 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_170 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 170)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_170 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_170 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod468 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_171 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 171)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_171 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_171 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod469 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_172 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 172)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_172 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_172 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod470 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_173 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 173)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_173 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_173 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod471 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_174 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 174)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_174 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_174 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod472 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_177 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 177)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_177 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_177 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod473 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_181 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 181)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_181 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_181 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod474 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_182 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 182)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_182 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_182 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod475 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_183 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 183)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_183 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_183 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod476 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_184 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 184)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_184 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_184 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod477 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_185 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 185)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_185 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_185 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod478 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_186 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 186)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_186 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_186 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod479 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_188 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 188)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_188 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_188 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod480 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_189 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 189)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_189 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_189 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod481 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_190 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 190)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_190 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_190 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod482 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_191 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 191)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_191 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_191 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod483 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_275 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 275)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_275 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_275 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod484 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_192 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 192)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_192 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_192 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod485 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_193 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 193)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_193 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_193 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod486 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_195 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 195)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_195 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_195 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod487 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_196 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 196)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_196 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_196 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod488 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_199 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 199)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_199 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_199 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod489 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_200 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 200)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_200 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_200 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod490 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_201 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 201)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_201 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_201 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod491 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_202 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 202)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_202 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_202 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod492 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_203 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 203)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_203 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_203 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod493 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_204 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 204)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_204 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_204 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod494 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_205 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 205)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_205 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_205 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod495 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_206 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 206)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_206 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_206 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod496 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_209 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 209)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_209 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_209 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod497 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_213 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 213)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_213 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_213 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod498 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_214 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 214)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_214 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_214 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod499 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_215 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 215)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_215 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_215 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod500 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_216 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 216)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_216 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_216 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod501 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_217 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 217)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_217 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_217 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod502 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_218 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 218)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_218 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_218 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod503 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_219 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 219)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_219 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_219 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod504 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_220 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 220)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_220 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_220 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod505 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_221 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 221)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_221 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_221 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod506 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_222 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 222)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_222 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_222 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod507 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_223 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 223)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_223 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_223 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod508 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_103 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 103)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_103 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_103 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod509 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_104 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 104)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_104 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_104 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod510 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_105 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 105)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_105 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_105 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod511 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_106 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 106)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_106 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_106 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod512 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_224 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 224)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_224 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_224 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod513 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_225 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 225)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_225 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_225 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod514 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_227 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 227)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_227 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_227 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod515 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_228 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 228)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_228 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_228 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod516 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_229 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 229)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_229 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_229 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod517 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_230 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 230)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_230 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_230 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod518 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_231 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 231)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_231 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_231 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod519 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_232 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 232)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_232 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_232 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod520 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_233 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 233)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_233 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_233 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod521 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_234 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 234)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_234 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_234 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod522 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_235 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 235)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_235 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_235 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod523 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_269 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 269)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_269 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_269 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod524 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_270 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 270)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_270 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_270 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod525 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_261 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 261)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_261 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_261 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod526 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_262 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 262)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_262 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_262 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod527 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_116 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 116)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_116 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_116 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod528 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_117 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 117)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_117 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_117 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod529 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_122 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 122)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_122 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_122 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod530 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_148 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 148)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_148 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_148 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod531 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_236 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 236)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_236 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_236 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod532 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_237 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 237)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_237 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_237 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod533 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_239 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 239)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_239 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_239 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod534 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_240 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 240)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_240 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_240 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod535 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_241 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 241)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_241 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_241 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod536 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_242 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 242)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_242 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_242 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod537 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_243 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 243)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_243 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_243 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod538 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_244 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 244)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_244 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_244 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod539 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_245 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 245)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_245 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_245 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod540 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_246 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 246)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_246 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_246 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod541 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_247 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 247)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_247 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_247 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod542 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_271 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 271)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_271 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_271 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod543 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_272 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 272)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_272 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_272 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod544 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_263 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 263)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_263 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_263 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod545 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_264 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 264)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_264 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_264 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod546 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_265 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 265)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_265 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_265 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod547 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_266 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 266)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_266 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_266 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod548 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_267 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 267)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_267 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_267 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod549 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_268 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 268)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_268 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_268 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod550 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_94 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 94)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_94 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_94 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod551 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_95 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 95)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_95 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_95 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod552 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_248 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 248)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_248 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_248 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod553 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_249 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 249)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_249 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_249 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod554 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_250 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 250)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_250 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_250 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod555 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_251 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 251)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_251 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_251 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod556 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_252 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 252)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_252 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_252 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod557 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_253 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 253)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_253 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_253 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod558 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_254 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 254)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_254 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_254 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod559 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_255 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 255)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_255 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_255 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod560 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_257 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 257)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_257 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_257 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod561 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_258 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 258)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_258 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_258 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod562 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_259 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 259)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_259 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_259 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod563 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.b253_260 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {bu : List Nat} (du : Bu32 bu (.«%» 260)) {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_260 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_260 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  refine ⟨?_, ([253] ++ bu), by simp, ?_⟩
  rotate_left
  refine Binstr.prod564 (v1 := ([253] ++ bu)) (v2 := [253]) (v3 := bu) (v4 := [253]) (v5 := bu)  ?_ rfl rfl rfl rfl ?_ du
  · compa
  · compa
  wf_build

theorem snd_pinstr.d251 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%» c)) {s : List Nat} {v : instr} {r : List Nat}
    (h : pinstr.d251 pi g c s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 251 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.d251 at h
  snd_disp

theorem snd_pinstr.d252 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%» c)) {s : List Nat} {v : instr} {r : List Nat}
    (h : pinstr.d252 pi g c s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 252 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.d252 at h
  snd_disp

theorem snd_pinstr.d253 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%» c)) {s : List Nat} {v : instr} {r : List Nat}
    (h : pinstr.d253 pi g c s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.d253 at h
  snd_disp

theorem snd_pinstr.d254 {pi : P instr} {g : Nat} (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v) {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%» c)) {s : List Nat} {v : instr} {r : List Nat}
    (h : pinstr.d254 pi g c s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 254 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.d254 at h
  snd_disp
theorem snd_Binstr_aux : ∀ (g : Nat) {s : List Nat} {v : instr} {r : List Nat}, pinstr g s = some (v, r) → AllB s →
    instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v := by
  intro g
  induction g with
  | zero => intro s v r h; simp [pinstr] at h
  | succ g ih =>
    intro s v r h hs
    unfold pinstr at h
    snd_disp

theorem snd_Binstr {f : Nat} {s : List Nat} {v : instr} {r : List Nat} (h : pinstr f s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v := snd_Binstr_aux f h hs

end Jeongbon.Decode
