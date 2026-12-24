import Jeongbon.Rules.VecOps

/-!
# SIMD 명령 족마다: 잘 형성된 명령은 막히지 않는다 (무신뢰, design.md 8.13)

명세의 연산 함수(`$vunop_` 등)를 모양과 연산마다 나누어 도우미 정리(`VecOps`)와 레인 연산(`LaneOps`)을 잇는다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]

theorem r2_lt {r : relaxed2} (h : relaxed2.wf r) : r2 r < 2 := by
  cases h with | @«%» i h => simp at h; show i < 2; omega
theorem r4_lt {r : relaxed4} (h : relaxed4.wf r) : r4 r < 4 := by
  cases h with | @«%» i h => simp at h; show i < 4; omega
/-- 고르는 번호가 목록 안이면 고른 것도 `P` -/
theorem rlx_in {α : Type} {P : α → Prop} {r : Nat} {xs : List α} {d : α} (h : ∀ x ∈ xs, P x) (hr : r < xs.length) :
    P (rlx r xs d) := by
  have key : ∀ i, i < xs.length → P (xs.getD i d) := by
    intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  unfold rlx; split
  · exact key _ hr
  · exact key _ (by omega)
theorem relaxed2_tot {α : Type} {P : α → Prop} {r : relaxed2} (hr : relaxed2.wf r) {x y : α} (hx : P x) (hy : P y) :
    Tot P («$relaxed2» r α x y) := by
  have h := r2_lt hr
  cases r with | «%» r => ?_
  have h : r < 2 := h
  simp only [«$relaxed2»]
  split
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact .mk hx
    · exact .mk hy
  · exact .mk hx

section
variable {N : Nat}
theorem irq15_ok {s : sx} {a b : iN N} : AllP (uN.wf N) («$irelaxed_q15mulr_» N s a b) := by
  unfold «$irelaxed_q15mulr_»; dsimp only
  split
  · split
    · exact .one (rlx_mem (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact mkuN_wf) mkuN_wf)
    · exact .one iq15_wf
  · exact .one iq15_wf
theorem ilsel_ok {a b c : iN N} : AllP (uN.wf N) («$irelaxed_laneselect_» N a b c) := by
  unfold «$irelaxed_laneselect_»; exact .one mkuN_wf
theorem irswz_tot (hN : 0 < N) {cs : List (iN N)} {a : iN N} (h0 : cs ≠ []) (h : ∀ c ∈ cs, uN.wf N c) (ha : uN.wf N a) :
    Tot (uN.wf N) («$irelaxed_swizzle_lane_» N cs a) := by
  cases a with | «%» a => ?_
  have hl : cs.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.mp e)
  have hm : a % cs.length < cs.length := Nat.mod_lt _ (by omega)
  have hp := Nat.two_pow_pos N
  obtain ⟨r, h1, h2⟩ := relaxed2_tot («$R_swizzle.Impl».wf) (P := uN.wf N) (x := uN.«%» 0) (y := cs[a % cs.length]) (uNwf hp) (h _ (List.getElem_mem hm))
  have h1 : «$relaxed2» «$R_swizzle» (iN N) (uN.«%» 0) cs[a % cs.length] = some r := h1
  simp only [«$irelaxed_swizzle_lane_», decide_eq_true_eq, signed_eq hN (ulo ha), obind, uok' hp, natMod, ite_eq_left hl,
    List.getElem?_eq_getElem hm, h1]
  split
  · rename_i hh; rw [List.getElem?_eq_getElem hh]; exact .mk (h _ (List.getElem_mem hh))
  · split
    · exact .mk (uNwf hp)
    · exact .mk h2

variable {z1 z2 z3 : fN N} (hN : FW N) (h1 : fN.wf N z1) (h2 : fN.wf N z2) (h3 : fN.wf N z3)
include hN h1 h2
theorem frmin_ok : OkF N («$frelaxed_min_» N z1 z2) := by
  unfold «$frelaxed_min_»
  have hm := fmin_ok hN h1 h2
  repeat' split
  all_goals first
    | exact hm
    | (refine rlx_in (P := OkF N) ?_ (r4_lt «$R_fmin.Impl».wf)
       intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
       all_goals first
         | exact hm | exact ok1 h1 | exact ok1 h2 | exact ok1 (fZero_wf hN)
         | exact ⟨by simp, by intro c hc; simp at hc; rcases hc with rfl | rfl; exact .POS (fmag_wf h1); exact .NEG (fmag_wf h1)⟩
         | exact ⟨by simp, by intro c hc; simp at hc; rcases hc with rfl | rfl; exact .POS (fmag_wf h2); exact .NEG (fmag_wf h2)⟩)
theorem frmax_ok : OkF N («$frelaxed_max_» N z1 z2) := by
  unfold «$frelaxed_max_»
  have hm := fmax_ok hN h1 h2
  repeat' split
  all_goals first
    | exact hm
    | (refine rlx_in (P := OkF N) ?_ (r4_lt «$R_fmax.Impl».wf)
       intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
       all_goals first
         | exact hm | exact ok1 h1 | exact ok1 h2 | exact ok1 (fZero_wf hN)
         | exact ⟨by simp, by intro c hc; simp at hc; rcases hc with rfl | rfl; exact .POS (fmag_wf h1); exact .NEG (fmag_wf h1)⟩
         | exact ⟨by simp, by intro c hc; simp at hc; rcases hc with rfl | rfl; exact .POS (fmag_wf h2); exact .NEG (fmag_wf h2)⟩)
include h3
theorem fma_ok : OkF N (fmaL N z1 z2 z3) := by 
  have h0 : ∀ a b, OkF N [fZero N a, fZero N b] := fun a b =>
    ⟨by simp, by intro c hc; simp at hc; rcases hc with rfl | rfl <;> exact fZero_wf hN⟩
  unfold fmaL
  repeat' (first | split | dsimp only)
  all_goals first
    | exact nansL_ok hN
    | exact h0 _ _
    | (refine ok1 ?_; first
        | assumption | exact fInf_wf | exact fZero_wf hN | exact ieeeQ_wf hN | exact ieeeR_wf hN
        | (refine fflip_wf ?_; assumption) | (refine fmk_wf (fmag_wf ?_); assumption))
theorem frmadd_ok : OkF N («$frelaxed_madd_» N z1 z2 z3) := by
  unfold «$frelaxed_madd_»
  refine rlx_in (P := OkF N) ?_ (r2_lt «$R_fmadd.Impl».wf)
  intro x hx; simp at hx; rcases hx with rfl | rfl
  · obtain ⟨h4, h5⟩ := fmul_ok hN h1 h2
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h4
    have h6 := fadd_ok hN (h5 p hp) h3
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h6.1
    refine ⟨fun e => ?_, ?_⟩
    · have := List.mem_flatMap (f := fun p => «$fadd_» N p z3) |>.mpr ⟨p, hp, hq⟩; rw [e] at this; cases this
    · intro c hc; obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc; exact (fadd_ok hN (h5 p hp) h3).2 c hc
  · exact fma_ok hN h1 h2 h3
theorem frnmadd_ok : OkF N («$frelaxed_nmadd_» N z1 z2 z3) := frmadd_ok hN (fflip_wf h1) h2 h3
end

macro "lf" : tactic => `(tactic| first | exact .inl rfl | exact .inr rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl)))
/-- 결과 하나짜리를 목록 하나로 -/
macro "vone " x:ident h:term : tactic => `(tactic| (obtain ⟨c, h1, h2⟩ := $h; exact ⟨[c], by vrun $x, .one h2⟩))
macro "vlst " x:ident h:term : tactic => `(tactic| (obtain ⟨c, h1, h2⟩ := $h; exact ⟨c, by vrun $x, h2⟩))

variable {v v1 v2 v3 : vec_ .V128}

theorem vunop_tot {sh : shape} (hsh : shape.wf sh) {op : vunop_ sh} :
    ∃ rs, «$vunop_» sh op v = some rs ∧ AllP (vec_.wf .V128) rs := by
  rcases sh with ⟨t, M⟩
  have hM := shOk_of hsh; have hs := sh_ok hM
  cases t
  case I32 => cases op with
    | ABS => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$iabs_») (fun N c hN hc => iabs_tot hN.pos hc))
    | NEG => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$ineg_») (fun N c hN hc => ineg_tot hc))
    | POPCNT => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := fun a b => some («$ipopcnt_» a b)) (fun N c hN hc => .mk mkuN_wf))
  case I64 => cases op with
    | ABS => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$iabs_») (fun N c hN hc => iabs_tot hN.pos hc))
    | NEG => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$ineg_») (fun N c hN hc => ineg_tot hc))
    | POPCNT => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := fun a b => some («$ipopcnt_» a b)) (fun N c hN hc => .mk mkuN_wf))
  case F32 => cases op with
    | ABS => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fabs_» a b)) (fun N c hN hc => .mk (fabs_ok hN hc)))
    | NEG => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fneg_» a b)) (fun N c hN hc => .mk (fneg_ok hN hc)))
    | SQRT => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fsqrt_» a b)) (fun N c hN hc => .mk (fsqrt_ok hN hc)))
    | CEIL => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fceil_» a b)) (fun N c hN hc => .mk (fceil_ok hN hc)))
    | FLOOR => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$ffloor_» a b)) (fun N c hN hc => .mk (ffloor_ok hN hc)))
    | TRUNC => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$ftrunc_» a b)) (fun N c hN hc => .mk (ftrunc_ok hN hc)))
    | NEAREST => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fnearest_» a b)) (fun N c hN hc => .mk (fnearest_ok hN hc)))
  case F64 => cases op with
    | ABS => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fabs_» a b)) (fun N c hN hc => .mk (fabs_ok hN hc)))
    | NEG => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fneg_» a b)) (fun N c hN hc => .mk (fneg_ok hN hc)))
    | SQRT => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fsqrt_» a b)) (fun N c hN hc => .mk (fsqrt_ok hN hc)))
    | CEIL => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fceil_» a b)) (fun N c hN hc => .mk (fceil_ok hN hc)))
    | FLOOR => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$ffloor_» a b)) (fun N c hN hc => .mk (ffloor_ok hN hc)))
    | TRUNC => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$ftrunc_» a b)) (fun N c hN hc => .mk (ftrunc_ok hN hc)))
    | NEAREST => vlst «$vunop_» (fvunop_tot (v := v) (by lf) hM (f := fun a b => some («$fnearest_» a b)) (fun N c hN hc => .mk (fnearest_ok hN hc)))
  case I8 => cases op with
    | ABS => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$iabs_») (fun N c hN hc => iabs_tot hN.pos hc))
    | NEG => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$ineg_») (fun N c hN hc => ineg_tot hc))
    | POPCNT => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := fun a b => some («$ipopcnt_» a b)) (fun N c hN hc => .mk mkuN_wf))
  case I16 => cases op with
    | ABS => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$iabs_») (fun N c hN hc => iabs_tot hN.pos hc))
    | NEG => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := «$ineg_») (fun N c hN hc => ineg_tot hc))
    | POPCNT => vone «$vunop_» (ivunop_tot (v := v) (by lf) hM (f := fun a b => some («$ipopcnt_» a b)) (fun N c hN hc => .mk mkuN_wf))

theorem vbinop_tot {sh : shape} (hsh : shape.wf sh) {op : vbinop_ sh} :
    ∃ rs, «$vbinop_» sh op v1 v2 = some rs ∧ AllP (vec_.wf .V128) rs := by
  rcases sh with ⟨t, M⟩
  have hM := shOk_of hsh; have hs := sh_ok hM
  cases t
  case I32 => cases op with
    | ADD => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$iadd_») (fun N a b hN ha hb => iadd_tot))
    | SUB => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$isub_») (fun N a b hN ha hb => isub_tot hb))
    | ADD_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$iadd_sat_») (fun N a b hN ha hb => iadd_sat_tot hN.pos ha hb))
    | SUB_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$isub_sat_») (fun N a b hN ha hb => isub_sat_tot hN.pos ha hb))
    | MUL => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$imul_») (fun N a b hN ha hb => imul_tot))
    | AVGRU => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .U) (f := fun n s a b => some («$iavgr_» n s a b)) (fun N a b hN ha hb => .mk iavgr_wf))
    | Q15MULR_SATS => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$iq15mulr_sat_» n s a b)) (fun N a b hN ha hb => .mk iq15_wf))
    | RELAXED_Q15MULRS => vlst «$vbinop_» (ivbinopsxnd_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$irelaxed_q15mulr_» n s a b)) (fun N a b hN ha hb => .mk irq15_ok))
    | MIN s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imin_») (fun N a b hN ha hb => imin_tot hN.pos ha hb))
    | MAX s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imax_») (fun N a b hN ha hb => imax_tot hN.pos ha hb))
  case I64 => cases op with
    | ADD => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$iadd_») (fun N a b hN ha hb => iadd_tot))
    | SUB => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$isub_») (fun N a b hN ha hb => isub_tot hb))
    | ADD_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$iadd_sat_») (fun N a b hN ha hb => iadd_sat_tot hN.pos ha hb))
    | SUB_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$isub_sat_») (fun N a b hN ha hb => isub_sat_tot hN.pos ha hb))
    | MUL => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$imul_») (fun N a b hN ha hb => imul_tot))
    | AVGRU => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .U) (f := fun n s a b => some («$iavgr_» n s a b)) (fun N a b hN ha hb => .mk iavgr_wf))
    | Q15MULR_SATS => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$iq15mulr_sat_» n s a b)) (fun N a b hN ha hb => .mk iq15_wf))
    | RELAXED_Q15MULRS => vlst «$vbinop_» (ivbinopsxnd_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$irelaxed_q15mulr_» n s a b)) (fun N a b hN ha hb => .mk irq15_ok))
    | MIN s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imin_») (fun N a b hN ha hb => imin_tot hN.pos ha hb))
    | MAX s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imax_») (fun N a b hN ha hb => imax_tot hN.pos ha hb))
  case F32 => cases op with
    | ADD => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fadd_» n a b)) (fun N a b hN ha hb => .mk (fadd_ok hN ha hb)))
    | SUB => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fsub_» n a b)) (fun N a b hN ha hb => .mk (fsub_ok hN ha hb)))
    | MUL => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fmul_» n a b)) (fun N a b hN ha hb => .mk (fmul_ok hN ha hb)))
    | DIV => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fdiv_» n a b)) (fun N a b hN ha hb => .mk (fdiv_ok hN ha hb)))
    | MIN => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fmin_» n a b)) (fun N a b hN ha hb => .mk (fmin_ok hN ha hb)))
    | MAX => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fmax_» n a b)) (fun N a b hN ha hb => .mk (fmax_ok hN ha hb)))
    | PMIN => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fpmin_» n a b)) (fun N a b hN ha hb => .mk (fpmin_ok hN ha hb)))
    | PMAX => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fpmax_» n a b)) (fun N a b hN ha hb => .mk (fpmax_ok hN ha hb)))
    | RELAXED_MIN => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$frelaxed_min_» n a b)) (fun N a b hN ha hb => .mk (frmin_ok hN ha hb)))
    | RELAXED_MAX => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$frelaxed_max_» n a b)) (fun N a b hN ha hb => .mk (frmax_ok hN ha hb)))
  case F64 => cases op with
    | ADD => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fadd_» n a b)) (fun N a b hN ha hb => .mk (fadd_ok hN ha hb)))
    | SUB => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fsub_» n a b)) (fun N a b hN ha hb => .mk (fsub_ok hN ha hb)))
    | MUL => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fmul_» n a b)) (fun N a b hN ha hb => .mk (fmul_ok hN ha hb)))
    | DIV => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fdiv_» n a b)) (fun N a b hN ha hb => .mk (fdiv_ok hN ha hb)))
    | MIN => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fmin_» n a b)) (fun N a b hN ha hb => .mk (fmin_ok hN ha hb)))
    | MAX => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fmax_» n a b)) (fun N a b hN ha hb => .mk (fmax_ok hN ha hb)))
    | PMIN => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fpmin_» n a b)) (fun N a b hN ha hb => .mk (fpmin_ok hN ha hb)))
    | PMAX => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fpmax_» n a b)) (fun N a b hN ha hb => .mk (fpmax_ok hN ha hb)))
    | RELAXED_MIN => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$frelaxed_min_» n a b)) (fun N a b hN ha hb => .mk (frmin_ok hN ha hb)))
    | RELAXED_MAX => vlst «$vbinop_» (fvbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$frelaxed_max_» n a b)) (fun N a b hN ha hb => .mk (frmax_ok hN ha hb)))
  case I8 => cases op with
    | ADD => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$iadd_») (fun N a b hN ha hb => iadd_tot))
    | SUB => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$isub_») (fun N a b hN ha hb => isub_tot hb))
    | ADD_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$iadd_sat_») (fun N a b hN ha hb => iadd_sat_tot hN.pos ha hb))
    | SUB_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$isub_sat_») (fun N a b hN ha hb => isub_sat_tot hN.pos ha hb))
    | MUL => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$imul_») (fun N a b hN ha hb => imul_tot))
    | AVGRU => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .U) (f := fun n s a b => some («$iavgr_» n s a b)) (fun N a b hN ha hb => .mk iavgr_wf))
    | Q15MULR_SATS => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$iq15mulr_sat_» n s a b)) (fun N a b hN ha hb => .mk iq15_wf))
    | RELAXED_Q15MULRS => vlst «$vbinop_» (ivbinopsxnd_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$irelaxed_q15mulr_» n s a b)) (fun N a b hN ha hb => .mk irq15_ok))
    | MIN s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imin_») (fun N a b hN ha hb => imin_tot hN.pos ha hb))
    | MAX s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imax_») (fun N a b hN ha hb => imax_tot hN.pos ha hb))
  case I16 => cases op with
    | ADD => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$iadd_») (fun N a b hN ha hb => iadd_tot))
    | SUB => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$isub_») (fun N a b hN ha hb => isub_tot hb))
    | ADD_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$iadd_sat_») (fun N a b hN ha hb => iadd_sat_tot hN.pos ha hb))
    | SUB_SAT s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$isub_sat_») (fun N a b hN ha hb => isub_sat_tot hN.pos ha hb))
    | MUL => vone «$vbinop_» (ivbinop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$imul_») (fun N a b hN ha hb => imul_tot))
    | AVGRU => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .U) (f := fun n s a b => some («$iavgr_» n s a b)) (fun N a b hN ha hb => .mk iavgr_wf))
    | Q15MULR_SATS => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$iq15mulr_sat_» n s a b)) (fun N a b hN ha hb => .mk iq15_wf))
    | RELAXED_Q15MULRS => vlst «$vbinop_» (ivbinopsxnd_tot (v1 := v1) (v2 := v2) (by lf) hM (s := .S) (f := fun n s a b => some («$irelaxed_q15mulr_» n s a b)) (fun N a b hN ha hb => .mk irq15_ok))
    | MIN s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imin_») (fun N a b hN ha hb => imin_tot hN.pos ha hb))
    | MAX s => vone «$vbinop_» (ivbinopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$imax_») (fun N a b hN ha hb => imax_tot hN.pos ha hb))

theorem vternop_tot {sh : shape} (hsh : shape.wf sh) {op : vternop_ sh} :
    ∃ rs, «$vternop_» sh op v1 v2 v3 = some rs ∧ AllP (vec_.wf .V128) rs := by
  rcases sh with ⟨t, M⟩
  have hM := shOk_of hsh; have hs := sh_ok hM
  cases t
  case I32 => cases op with
    | RELAXED_LANESELECT => vlst «$vternop_» (ivternopnd_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$irelaxed_laneselect_» n a b c)) (fun N a b c hN ha hb hc => .mk ilsel_ok))
  case I64 => cases op with
    | RELAXED_LANESELECT => vlst «$vternop_» (ivternopnd_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$irelaxed_laneselect_» n a b c)) (fun N a b c hN ha hb hc => .mk ilsel_ok))
  case F32 => cases op with
    | RELAXED_MADD => vlst «$vternop_» (fvternop_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$frelaxed_madd_» n a b c)) (fun N a b c hN ha hb hc => .mk (frmadd_ok hN ha hb hc)))
    | RELAXED_NMADD => vlst «$vternop_» (fvternop_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$frelaxed_nmadd_» n a b c)) (fun N a b c hN ha hb hc => .mk (frnmadd_ok hN ha hb hc)))
  case F64 => cases op with
    | RELAXED_MADD => vlst «$vternop_» (fvternop_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$frelaxed_madd_» n a b c)) (fun N a b c hN ha hb hc => .mk (frmadd_ok hN ha hb hc)))
    | RELAXED_NMADD => vlst «$vternop_» (fvternop_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$frelaxed_nmadd_» n a b c)) (fun N a b c hN ha hb hc => .mk (frnmadd_ok hN ha hb hc)))
  case I8 => cases op with
    | RELAXED_LANESELECT => vlst «$vternop_» (ivternopnd_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$irelaxed_laneselect_» n a b c)) (fun N a b c hN ha hb hc => .mk ilsel_ok))
  case I16 => cases op with
    | RELAXED_LANESELECT => vlst «$vternop_» (ivternopnd_tot (v1 := v1) (v2 := v2) (v3 := v3) (by lf) hM (f := fun n a b c => some («$irelaxed_laneselect_» n a b c)) (fun N a b c hN ha hb hc => .mk ilsel_ok))

theorem vrelop_tot {sh : shape} (hsh : shape.wf sh) {op : vrelop_ sh} :
    ∃ c, «$vrelop_» sh op v1 v2 = some c ∧ vec_.wf .V128 c := by
  rcases sh with ⟨t, M⟩
  have hM := shOk_of hsh; have hs := sh_ok hM
  cases t
  case I32 => cases op with
    | EQ => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ieq_») (fun N a b hN ha hb => ieq_tot))
    | NE => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ine_») (fun N a b hN ha hb => ine_tot))
    | LT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ilt_») (fun N a b hN ha hb => ilt_tot hN.pos ha hb))
    | GT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$igt_») (fun N a b hN ha hb => igt_tot hN.pos ha hb))
    | LE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ile_») (fun N a b hN ha hb => ile_tot hN.pos ha hb))
    | GE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ige_») (fun N a b hN ha hb => ige_tot hN.pos ha hb))
  case I64 => cases op with
    | EQ => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ieq_») (fun N a b hN ha hb => ieq_tot))
    | NE => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ine_») (fun N a b hN ha hb => ine_tot))
    | LT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ilt_») (fun N a b hN ha hb => ilt_tot hN.pos ha hb))
    | GT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$igt_») (fun N a b hN ha hb => igt_tot hN.pos ha hb))
    | LE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ile_») (fun N a b hN ha hb => ile_tot hN.pos ha hb))
    | GE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ige_») (fun N a b hN ha hb => ige_tot hN.pos ha hb))
  case F32 => cases op with
    | EQ => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$feq_» n a b)) (fun N a b hN ha hb => .mk feq_b))
    | NE => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fne_» n a b)) (fun N a b hN ha hb => .mk fne_b))
    | LT => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$flt_» n a b)) (fun N a b hN ha hb => .mk flt_b))
    | GT => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fgt_» n a b)) (fun N a b hN ha hb => .mk fgt_b))
    | LE => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fle_» n a b)) (fun N a b hN ha hb => .mk fle_b))
    | GE => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fge_» n a b)) (fun N a b hN ha hb => .mk fge_b))
  case F64 => cases op with
    | EQ => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$feq_» n a b)) (fun N a b hN ha hb => .mk feq_b))
    | NE => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fne_» n a b)) (fun N a b hN ha hb => .mk fne_b))
    | LT => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$flt_» n a b)) (fun N a b hN ha hb => .mk flt_b))
    | GT => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fgt_» n a b)) (fun N a b hN ha hb => .mk fgt_b))
    | LE => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fle_» n a b)) (fun N a b hN ha hb => .mk fle_b))
    | GE => vlst «$vrelop_» (fvrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := fun n a b => some («$fge_» n a b)) (fun N a b hN ha hb => .mk fge_b))
  case I8 => cases op with
    | EQ => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ieq_») (fun N a b hN ha hb => ieq_tot))
    | NE => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ine_») (fun N a b hN ha hb => ine_tot))
    | LT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ilt_») (fun N a b hN ha hb => ilt_tot hN.pos ha hb))
    | GT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$igt_») (fun N a b hN ha hb => igt_tot hN.pos ha hb))
    | LE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ile_») (fun N a b hN ha hb => ile_tot hN.pos ha hb))
    | GE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ige_») (fun N a b hN ha hb => ige_tot hN.pos ha hb))
  case I16 => cases op with
    | EQ => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ieq_») (fun N a b hN ha hb => ieq_tot))
    | NE => vlst «$vrelop_» (ivrelop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$ine_») (fun N a b hN ha hb => ine_tot))
    | LT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ilt_») (fun N a b hN ha hb => ilt_tot hN.pos ha hb))
    | GT s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$igt_») (fun N a b hN ha hb => igt_tot hN.pos ha hb))
    | LE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ile_») (fun N a b hN ha hb => ile_tot hN.pos ha hb))
    | GE s => vlst «$vrelop_» (ivrelopsx_tot (v1 := v1) (v2 := v2) (by lf) hM (s := s) (f := «$ige_») (fun N a b hN ha hb => ige_tot hN.pos ha hb))

end Jeongbon.Rules
