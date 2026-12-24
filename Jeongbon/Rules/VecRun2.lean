import Jeongbon.Rules.VecFam2

/-!
# SIMD 명령 규칙: 비트 연산, 레인 하나를 다루는 명령 (무신뢰, design.md 8.13)
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
attribute [local instance low] Classical.propDecidable

theorem bind_inv {α β : Type} {o : Option α} {f : α → Option β} {a : α} {b : β} (h1 : o = some a) (h : (o >>= f) = some b) :
    f a = some b := by rw [h1] at h; exact h
theorem shwf_M {t : lanetype} {m : dim} (h : shape.wf (.«%X%» t m)) : Jeongbon.Wasm.M.wf m := by cases h; assumption
theorem dec_rfl {α : Type} (a : α) {d : Decidable (a = a)} : some (@decide (a = a) d) = some true := congrArg some (@decide_eq_true _ d rfl)
theorem okS {α : Type} {o : Option α} {a : α} (h : o = some a) : o.isSome = true := by rw [h]; rfl
theorem modify_ok {α : Type} {l : List α} {i : Nat} (x : α) (h : i < l.length) : listModify l i (fun _ => some x) = some (l.set i x) := by
  unfold listModify; rw [List.getElem?_eq_getElem h]; rfl

theorem shuf_len {d : dim} {n : Nat} (h : ((dim.«%».ok? n) >>= fun _ => some (decide (dim.«%» n = d))) = some true) : n = dimv d := by
  cases e : dim.«%».ok? n with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; exact congrArg dimv (@of_decide_eq_true _ _ (Option.some.inj h))
theorem ex_inv {sh : shape} {s : Option sx} {i : laneidx} (h : instr.wf (.VEXTRACT_LANE sh s i)) :
    shape.wf sh ∧ laneidx.wf i ∧ instr.VEXTRACT_LANE.ok? sh s i = some (.VEXTRACT_LANE sh s i) := by
  cases h; exact ⟨by assumption, by assumption, ite_eq_left (by assumption)⟩

/-- 레인이 0이 아닌가 -/
def laneNZ (t : lanetype) (c : lane_ t) : Bool :=
  match t, c with
  | .I32, c => decide (uval c ≠ 0) | .I64, c => decide (uval c ≠ 0) | .I8, c => decide (uval c ≠ 0) | .I16, c => decide (uval c ≠ 0)
  | .F32, _ => false | .F64, _ => false
/-- `all_true`의 결과 -/
noncomputable def allNZ (t : lanetype) (M : dim) (v : vec_ .V128) : Nat := if («$lanes_» (.«%X%» t M) v).all (laneNZ t) then 1 else 0
@[wpe_bnd] theorem allNZ_lt {t : lanetype} {M : dim} {v : vec_ .V128} : allNZ t M v < 2 ^ 32 := by unfold allNZ; split <;> decide
theorem prod_nz {α : Type} {f : α → Option Nat} {g : α → Bool} (h : ∀ c, f c = some (if g c then 1 else 0)) :
    ∀ l : List α, ∃ ns, List.mapM f l = some ns ∧ «$prod» ns = if l.all g then 1 else 0
  | [] => ⟨[], rfl, by simp [«$prod»]⟩
  | c :: l => by
    obtain ⟨ns, h1, h2⟩ := prod_nz h l
    refine ⟨(if g c then 1 else 0) :: ns, by rw [List.mapM_cons, h, h1]; rfl, ?_⟩
    simp only [«$prod», h2, List.all_cons]
    rcases Bool.eq_false_or_eq_true (g c) with e | e <;> simp [e]

theorem inez_nz {N : Nat} {c : iN N} : ((((«$inez_» N c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3) : Option Nat)
    = some (if decide (uval c ≠ 0) then 1 else 0) := by
  obtain ⟨r, h1, h2⟩ := (show Tot B01 («$inez_» N c) from bl01)
  have e : «$inez_» N c = some (.«%» («$bool» (decide (uval c ≠ 0)))) := bind_ok (uok' (Nat.lt_of_le_of_lt (bool_le _) (by decide))) rfl
  rw [e]; cases decide (uval c ≠ 0) <;> rfl

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {v1 v2 v3 : vec_ .V128} {M : dim}
  (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
include hz hVa hV hrest

theorem wp_vvunop {op : vvunop}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VVUNOP .V128 op))
    (hk : ∀ c, c ∈ «$vvunop_» .V128 op v1 → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VVUNOP .V128 op] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  refine wp_out_e (fun r => ∃ c, c ∈ «$vvunop_» .V128 op v1 ∧ r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact vconstwf (vv1_wf c hc)
  · obtain ⟨c, hc⟩ : ∃ c, c ∈ «$vvunop_» .V128 op v1 := by cases op <;> exact ⟨_, List.mem_singleton.mpr rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, Step.pure hz (wfL_snoc hW hwo) (vconstwf (vv1_wf c hc))
      (Step_pure.vvunop w1 (vv1_wf c hc) (@decide_eq_true _ _ (List.length_pos_of_mem hc)) (@decide_eq_true _ _ hc))⟩
  · vinv «Base.VVUNOP», [_]
    exact ⟨_, @of_decide_eq_true _ _ (by assumption), rfl⟩
  · rintro r ⟨c, hc, rfl⟩; exact hk c hc (vv1_wf c hc)

theorem wp_vvbinop {op : vvbinop}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VVBINOP .V128 op))
    (hk : ∀ c, c ∈ «$vvbinop_» .V128 op v1 v2 → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VVBINOP .V128 op] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  refine wp_out_e (fun r => ∃ c, c ∈ «$vvbinop_» .V128 op v1 v2 ∧ r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact vconstwf (vv2_wf c hc)
  · obtain ⟨c, hc⟩ : ∃ c, c ∈ «$vvbinop_» .V128 op v1 v2 := by cases op <;> exact ⟨_, List.mem_singleton.mpr rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, Step.pure hz (wfL_snoc hW hwo) (vconstwf (vv2_wf c hc))
      (Step_pure.vvbinop w1 w2 (vv2_wf c hc) (@decide_eq_true _ _ (List.length_pos_of_mem hc)) (@decide_eq_true _ _ hc))⟩
  · vinv «Base.VVBINOP», [_, _]
    exact ⟨_, @of_decide_eq_true _ _ (by assumption), rfl⟩
  · rintro r ⟨c, hc, rfl⟩; exact hk c hc (vv2_wf c hc)

theorem wp_vvternop {op : vvternop}
    (hops : V.drop (V.length - 3) = [.VCONST .V128 v1, .VCONST .V128 v2, .VCONST .V128 v3]) (hwo : instr.wf (.VVTERNOP .V128 op))
    (hk : ∀ c, c ∈ «$vvternop_» .V128 op v1 v2 v3 → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 3) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VVTERNOP .V128 op] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1, .VCONST .V128 v2, .VCONST .V128 v3] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have w3 := vwf_in (c := v3) hW (by simp)
  refine wp_out_e (fun r => ∃ c, c ∈ «$vvternop_» .V128 op v1 v2 v3 ∧ r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact vconstwf (vv3_wf c hc)
  · obtain ⟨c, hc⟩ : ∃ c, c ∈ «$vvternop_» .V128 op v1 v2 v3 := by cases op <;> exact ⟨_, List.mem_singleton.mpr rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, Step.pure hz (wfL_snoc hW hwo) (vconstwf (vv3_wf c hc))
      (Step_pure.vvternop w1 w2 w3 (vv3_wf c hc) (@decide_eq_true _ _ (List.length_pos_of_mem hc)) (@decide_eq_true _ _ hc))⟩
  · vinv «Base.VVTERNOP», [_, _, _]
    exact ⟨_, @of_decide_eq_true _ _ (by assumption), rfl⟩
  · rintro r ⟨c, hc, rfl⟩; exact hk c hc (vv3_wf c hc)

theorem wp_vshuffle {sh : bshape} {is : List laneidx}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VSHUFFLE sh is))
    (hi : ∀ i ∈ is, uval i < 2 * is.length)
    (hk : ∀ c, «$vshufflop_» sh is v1 v2 = some (some c) → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VSHUFFLE sh is] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have hwo' := hwo
  cases hwo'; rename_i s1 s2 s3
  have hl : is.length = dimv («$dim» (match sh with | .«%» s => s)) := by
    exact shuf_len s3
  obtain ⟨c, h1, h2⟩ := vshufflop_tot (v1 := v1) (v2 := v2) s1 hl hi
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vshuffle (by unfold instr.VSHUFFLE.ok?; rw [ite_eq_left s3]; rfl) w1 w2 s1 s2 h2 (by rw [h1]; rfl) (be1' (by rw [h1]; rfl))
  · vinv «Base.VSHUFFLE», [_, _]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vnarrow {sh1 sh2 : ishape} {s : sx}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VNARROW sh2 sh1 s))
    (hk : ∀ c, «$vnarrowop__» (match sh1 with | .«%» x => x) (match sh2 with | .«%» x => x) s v1 v2 = some c → vec_.wf .V128 c →
      WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VNARROW sh2 sh1 s] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have hwo' := hwo
  cases hwo'; rename_i s2 s1 s3
  have ht : ∃ c, «$vnarrowop__» (match sh1 with | .«%» x => x) (match sh2 with | .«%» x => x) s v1 v2 = some c ∧ vec_.wf .V128 c := by
    rcases sh1 with ⟨⟨t1, M1⟩⟩; rcases sh2 with ⟨⟨t2, M2⟩⟩
    refine vnarrowop_tot (t1 := t1) (t2 := t2) ?_ (shOk_of (ish_wf s1)) (shOk_of (ish_wf s2))
    have s3 := s3
    cases s1; rename_i _ q1; cases s2; rename_i _ q2
    obtain ⟨j1, q1⟩ := q1; obtain ⟨j2, q2⟩ := q2
    have q1 : t1 = _ := @of_decide_eq_true _ _ q1; have q2 : t2 = _ := @of_decide_eq_true _ _ q2; subst q1 q2
    revert s3; cases j1 <;> cases j2 <;> simp [«$lanetype», Jnn.to_lanetype, «$lsize», «$psize», «$size», XP]
  obtain ⟨c, h1, h2⟩ := ht
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vnarrow (by unfold instr.VNARROW.ok?; rw [ite_eq_left s3]; rfl) w1 w2 s2 s1 h2 (be1' h1)
  · vinv «Base.VNARROW», [_, _]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vsplat {t : lanetype} {k : num_ («$lunpack» t)}
    (hops : V.drop (V.length - 1) = [.CONST («$lunpack» t) k]) (hwo : instr.wf (.VSPLAT (.«%X%» t M)))
    (hk : ∀ c, «$inv_lanes_» (.«%X%» t M) (List.replicate (dimv M) («$lpacknum_» t k)) = some c → vec_.wf .V128 c →
      WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VSPLAT (.«%X%» t M)] ++ rest) := by
  have hW : WfL [instr.CONST («$lunpack» t) k] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := nwf_in (c := k) hW (by simp)
  have hwo' := hwo
  cases hwo'; rename_i s1
  have hM := shOk_of s1; have hs := sh_ok hM
  obtain ⟨c, h1, h2⟩ := splat_tot (M := M) hM (lpack_wf w1)
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    cases t
    case I32 => exact Step_pure.vsplat_I32 (okS hs) w1 (shwf_M s1) h2 (be1' (bind_ok hs h1))
    case I64 => exact Step_pure.vsplat_I64 (okS hs) w1 (shwf_M s1) h2 (be1' (bind_ok hs h1))
    case F32 => exact Step_pure.vsplat_F32 (okS hs) w1 (shwf_M s1) h2 (be1' (bind_ok hs h1))
    case F64 => exact Step_pure.vsplat_F64 (okS hs) w1 (shwf_M s1) h2 (be1' (bind_ok hs h1))
    case I8 => exact Step_pure.vsplat_I8 (okS hs) w1 (shwf_M s1) h2 (be1' (bind_ok hs h1))
    case I16 => exact Step_pure.vsplat_I16 (okS hs) w1 (shwf_M s1) h2 (be1' (bind_ok hs h1))
  · cases t <;> (
      vinv «Base.VSPLAT», [_]
      have e := bind_inv hs (be1 ‹_›); have e := h1.symm.trans e; cases e; rfl)
  · rintro r rfl; exact hk c h1 h2

theorem wp_vreplace_lane {t : lanetype} {k : num_ («$lunpack» t)} {i : laneidx}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .CONST («$lunpack» t) k]) (hwo : instr.wf (.VREPLACE_LANE (.«%X%» t M) i))
    (hi : uval i < dimv M)
    (hk : ∀ c, «$inv_lanes_» (.«%X%» t M) ((«$lanes_» (.«%X%» t M) v1).set (uval i) («$lpacknum_» t k)) = some c → vec_.wf .V128 c →
      WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VREPLACE_LANE (.«%X%» t M) i] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1, .CONST («$lunpack» t) k] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := nwf_in (c := k) hW (by simp)
  have hwo' := hwo
  cases hwo'; rename_i s1 s2
  have hM := shOk_of s1; have hs := sh_ok hM
  obtain ⟨c, h1, h2⟩ := replace_tot (M := M) (v := v1) hM (lpack_wf w2) hi
  have hm := modify_ok (l := «$lanes_» (.«%X%» t M) v1) («$lpacknum_» t k) (Nat.lt_of_lt_of_eq hi (lanes_ok (t := t)).1.symm)
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    cases t
    case I32 => exact Step_pure.vreplace_lane_I32 (okS hs) w1 w2 (shwf_M s1) s2 h2 (be1' (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)))
    case I64 => exact Step_pure.vreplace_lane_I64 (okS hs) w1 w2 (shwf_M s1) s2 h2 (be1' (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)))
    case F32 => exact Step_pure.vreplace_lane_F32 (okS hs) w1 w2 (shwf_M s1) s2 h2 (be1' (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)))
    case F64 => exact Step_pure.vreplace_lane_F64 (okS hs) w1 w2 (shwf_M s1) s2 h2 (be1' (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)))
    case I8 => exact Step_pure.vreplace_lane_I8 (okS hs) w1 w2 (shwf_M s1) s2 h2 (be1' (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)))
    case I16 => exact Step_pure.vreplace_lane_I16 (okS hs) w1 w2 (shwf_M s1) s2 h2 (be1' (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)))
  · cases t <;> (
      vinv «Base.VREPLACE_LANE», [_, _]
      have e := be1 ‹_›
      have e := e.symm.trans (bind_ok hs (bind_ok (bind_ok (bind_ok hs hm) rfl) h1)); cases e; rfl)
  · rintro r rfl; exact hk c h1 h2

theorem wp_vextract_num {t : lanetype} {i : laneidx} (ht : t = .I32 ∨ t = .I64 ∨ t = .F32 ∨ t = .F64)
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VEXTRACT_LANE (.«%X%» t M) none i))
    (hi : uval i < dimv M)
    (hk : ∀ a, («$lanes_» (.«%X%» t M) v1)[uval i]? = some a → num_.wf («$lunpack» t) («$lunpacknum_» t a) →
      WPK R Φ z (V.take (V.length - 1) ++ [.CONST («$lunpack» t) («$lunpacknum_» t a)] ++ rest)) :
    WPK R Φ z (V ++ [.VEXTRACT_LANE (.«%X%» t M) none i] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  obtain ⟨s1, s2, hok⟩ := ex_inv hwo
  have hM := shOk_of s1; have hs := sh_ok hM
  obtain ⟨a, h1, h2⟩ := lane_at (v := v1) (t := t) hi
  have h3 := lunpack_wf h2
  have hln : uval i < («$lanes_» (.«%X%» t M) v1).length := Nat.lt_of_lt_of_eq hi (lanes_ok (t := t)).1.symm
  refine wp_out_e (fun r => r = [.CONST («$lunpack» t) («$lunpacknum_» t a)]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact constwf h3
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (constwf h3) ?_⟩
    rcases ht with rfl | rfl | rfl | rfl
    · exact Step_pure.«vextract_lane-num_I32» (okS (bind_ok hs hok)) w1 (shwf_M s1) s2 h3 (bind_ok hs (congrArg some (@decide_eq_true _ _ hln))) (be1' (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl))
    · exact Step_pure.«vextract_lane-num_I64» (okS (bind_ok hs hok)) w1 (shwf_M s1) s2 h3 (bind_ok hs (congrArg some (@decide_eq_true _ _ hln))) (be1' (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl))
    · exact Step_pure.«vextract_lane-num_F32» (okS (bind_ok hs hok)) w1 (shwf_M s1) s2 h3 (bind_ok hs (congrArg some (@decide_eq_true _ _ hln))) (be1' (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl))
    · exact Step_pure.«vextract_lane-num_F64» (okS (bind_ok hs hok)) w1 (shwf_M s1) s2 h3 (bind_ok hs (congrArg some (@decide_eq_true _ _ hln))) (be1' (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl))
  · rcases ht with rfl | rfl | rfl | rfl <;> (
      vinv «Base.VEXTRACT_LANE», [_]
      have e := be1 ‹_›
      have e := e.symm.trans (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl); cases e; rfl)
  · rintro r rfl; exact hk a h1 h3

theorem wp_vextract_I8 {s : sx} {i : laneidx}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VEXTRACT_LANE (.«%X%» .I8 M) (some s) i))
    (hi : uval i < dimv M)
    (hk : ∀ a, («$lanes_» (.«%X%» .I8 M) v1)[uval i]? = some a → num_.wf .I32 («$extend__» 8 32 s a) →
      WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 («$extend__» 8 32 s a)] ++ rest)) :
    WPK R Φ z (V ++ [.VEXTRACT_LANE (.«%X%» .I8 M) (some s) i] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  obtain ⟨s1, s2, hok⟩ := ex_inv hwo
  have hM := shOk_of s1; have hs := sh_ok hM
  obtain ⟨a, h1, h2⟩ := lane_at (v := v1) (t := .I8) hi
  have h3 : num_.wf .I32 («$extend__» 8 32 s a) := extend_wf
  have hln : uval i < («$lanes_» (.«%X%» .I8 M) v1).length := Nat.lt_of_lt_of_eq hi (lanes_ok (t := .I8)).1.symm
  refine wp_out_e (fun r => r = [.CONST .I32 («$extend__» 8 32 s a)]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact constwf h3
  · exact ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (constwf h3)
      (Step_pure.«vextract_lane-pack_I8» (okS (bind_ok hs hok)) w1 (shwf_M s1) s2 h3 (bind_ok hs (congrArg some (@decide_eq_true _ _ hln))) (be1' (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl)))⟩
  · vinv «Base.VEXTRACT_LANE», [_]
    have e := be1 ‹_›
    have e := e.symm.trans (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl); cases e; rfl
  · rintro r rfl; exact hk a h1 h3

theorem wp_vextract_I16 {s : sx} {i : laneidx}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VEXTRACT_LANE (.«%X%» .I16 M) (some s) i))
    (hi : uval i < dimv M)
    (hk : ∀ a, («$lanes_» (.«%X%» .I16 M) v1)[uval i]? = some a → num_.wf .I32 («$extend__» 16 32 s a) →
      WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 («$extend__» 16 32 s a)] ++ rest)) :
    WPK R Φ z (V ++ [.VEXTRACT_LANE (.«%X%» .I16 M) (some s) i] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  obtain ⟨s1, s2, hok⟩ := ex_inv hwo
  have hM := shOk_of s1; have hs := sh_ok hM
  obtain ⟨a, h1, h2⟩ := lane_at (v := v1) (t := .I16) hi
  have h3 : num_.wf .I32 («$extend__» 16 32 s a) := extend_wf
  have hln : uval i < («$lanes_» (.«%X%» .I16 M) v1).length := Nat.lt_of_lt_of_eq hi (lanes_ok (t := .I16)).1.symm
  refine wp_out_e (fun r => r = [.CONST .I32 («$extend__» 16 32 s a)]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact constwf h3
  · exact ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (constwf h3)
      (Step_pure.«vextract_lane-pack_I16» (okS (bind_ok hs hok)) w1 (shwf_M s1) s2 h3 (bind_ok hs (congrArg some (@decide_eq_true _ _ hln))) (be1' (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl)))⟩
  · vinv «Base.VEXTRACT_LANE», [_]
    have e := be1 ‹_›
    have e := e.symm.trans (bind_ok (bind_ok (bind_ok hs h1) rfl) rfl); cases e; rfl
  · rintro r rfl; exact hk a h1 h3

theorem wp_vtestop {t : lanetype} {op : vtestop_ (.«%X%» t M)}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VTESTOP (.«%X%» t M) op))
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 (.«%» (allNZ t M v1))] ++ rest)) :
    WPK R Φ z (V ++ [.VTESTOP (.«%X%» t M) op] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have hwo' := hwo
  cases hwo'; rename_i s1
  have hM := shOk_of s1; have hs := sh_ok hM
  have h0 := lanes_ok (t := t) (M := M) (v := v1)
  have h2 : num_.wf .I32 (.«%» (allNZ t M v1)) := uNwf allNZ_lt
  refine wp_out_e (fun r => r = [.CONST .I32 (.«%» (allNZ t M v1))]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact constwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (constwf h2) ?_⟩
    cases t
    case F32 => cases op
    case F64 => cases op
    case I32 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I32) (f := fun c : iN 32 => ((«$inez_» 32 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I32 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      exact Step_pure.vtestop_I32 (okS hs) (okS hs) (okS hs) w1 (shwf_M s1) h2 h0.2 (bind_ok hs (dec_rfl _))
        (bind_ok hp (congrArg some (@decide_eq_true _ _ p2.symm)))
    case I64 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I64) (f := fun c : iN 64 => ((«$inez_» 64 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I64 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      exact Step_pure.vtestop_I64 (okS hs) (okS hs) (okS hs) w1 (shwf_M s1) h2 h0.2 (bind_ok hs (dec_rfl _))
        (bind_ok hp (congrArg some (@decide_eq_true _ _ p2.symm)))
    case I8 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I8) (f := fun c : iN 8 => ((«$inez_» 8 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I8 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      exact Step_pure.vtestop_I8 (okS hs) (okS hs) (okS hs) w1 (shwf_M s1) h2 h0.2 (bind_ok hs (dec_rfl _))
        (bind_ok hp (congrArg some (@decide_eq_true _ _ p2.symm)))
    case I16 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I16) (f := fun c : iN 16 => ((«$inez_» 16 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I16 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      exact Step_pure.vtestop_I16 (okS hs) (okS hs) (okS hs) w1 (shwf_M s1) h2 h0.2 (bind_ok hs (dec_rfl _))
        (bind_ok hp (congrArg some (@decide_eq_true _ _ p2.symm)))
  · have key : ∀ c : iN 32, uval c = (if («$lanes_» (.«%X%» t M) v1).all (laneNZ t) then 1 else 0) →
        [instr.CONST .I32 c] = [instr.CONST .I32 (.«%» (allNZ t M v1))] := by
      rintro ⟨n⟩ h; have h : n = _ := h; subst h; rfl
    cases t
    case F32 => cases op
    case F64 => cases op
    case I32 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I32) (f := fun c : iN 32 => ((«$inez_» 32 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I32 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      vinv «Base.VTESTOP», [_]
      have q1 := bind_inv hs ‹_›
      have q1 := @of_decide_eq_true _ _ (Option.some.inj q1)
      subst q1
      have q2 := bind_inv hp ‹_›
      have q2 := @of_decide_eq_true _ _ (Option.some.inj q2)
      exact key _ (q2.trans p2)
    case I64 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I64) (f := fun c : iN 64 => ((«$inez_» 64 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I64 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      vinv «Base.VTESTOP», [_]
      have q1 := bind_inv hs ‹_›
      have q1 := @of_decide_eq_true _ _ (Option.some.inj q1)
      subst q1
      have q2 := bind_inv hp ‹_›
      have q2 := @of_decide_eq_true _ _ (Option.some.inj q2)
      exact key _ (q2.trans p2)
    case I8 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I8) (f := fun c : iN 8 => ((«$inez_» 8 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I8 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      vinv «Base.VTESTOP», [_]
      have q1 := bind_inv hs ‹_›
      have q1 := @of_decide_eq_true _ _ (Option.some.inj q1)
      subst q1
      have q2 := bind_inv hp ‹_›
      have q2 := @of_decide_eq_true _ _ (Option.some.inj q2)
      exact key _ (q2.trans p2)
    case I16 =>
      cases op
      obtain ⟨ns, p1, p2⟩ := prod_nz (g := laneNZ .I16) (f := fun c : iN 16 => ((«$inez_» 16 c) >>= fun v2 => some (match v2 with | uN.«%» x0 => x0)) >>= fun v3 => some v3)
        (fun c => inez_nz) («$lanes_» (.«%X%» .I16 M) v1)
      have hp := bind_ok (f := fun v => some v) (bind_ok (f := fun v => some («$prod» v)) (bind_ok (f := fun v => some v) p1 rfl) rfl) rfl
      vinv «Base.VTESTOP», [_]
      have q1 := bind_inv hs ‹_›
      have q1 := @of_decide_eq_true _ _ (Option.some.inj q1)
      subst q1
      have q2 := bind_inv hp ‹_›
      have q2 := @of_decide_eq_true _ _ (Option.some.inj q2)
      exact key _ (q2.trans p2)
  · rintro r rfl; exact hk

theorem wp_vvtestop {op : vvtestop} (hops : V.drop (V.length - 1) = [.VCONST .V128 v1])
    (hwo : instr.wf (.VVTESTOP .V128 op))
    (hk : ∀ c, «$inez_» 128 v1 = some c → num_.wf .I32 c → WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 c] ++ rest)) :
    WPK R Φ z (V ++ [.VVTESTOP .V128 op] ++ rest) := by
  have hW : WfL [instr.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  obtain ⟨c, h1, h3⟩ := (show Tot B01 («$inez_» 128 v1) from bl01)
  have h2 : num_.wf .I32 c := by cases c with | «%» c => exact uNwf (Nat.lt_of_le_of_lt h3 (by decide))
  cases op
  refine wp_out_e (fun r => r = [.CONST .I32 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact constwf h2
  · exact ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (constwf h2) (Step_pure.vvtestop w1 h2 (be1' h1))⟩
  · vinv «Base.VVTESTOP», [_]
    have e := be1 ‹_›; have e := h1.symm.trans e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2
end
end Jeongbon.Rules
