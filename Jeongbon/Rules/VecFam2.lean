import Jeongbon.Rules.VecPair
import Jeongbon.Rules.VecRun

/-!
# SIMD 명령 족: 폭이 바뀌는 연산과 레인 하나를 다루는 연산 (무신뢰, design.md 8.13)
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]
  {v v1 v2 v3 : vec_ .V128} {M M1 M2 : dim}

attribute [local irreducible] «$lanes_» «$inv_lanes_»
theorem ish_wf {sh : shape} (h : ishape.wf (.«%» sh)) : shape.wf sh := by cases h; assumption
theorem bsh_wf {sh : shape} (h : bshape.wf (.«%» sh)) : shape.wf sh := by cases h; assumption

/-- 한 단계 넓히는 짝 -/
def XP (t1 t2 : lanetype) : Prop := (t1 = .I8 ∧ t2 = .I16) ∨ (t1 = .I16 ∧ t2 = .I32) ∨ (t1 = .I32 ∧ t2 = .I64)
theorem XP.dim {t1 t2 : lanetype} (h : XP t1 t2) (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) : dimv M1 = 2 * dimv M2 := by
  unfold ShOk at h1 h2
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [lw] at h1 h2 <;> omega
theorem ShOk.le {t : lanetype} (h : ShOk t (dimv M)) : dimv M ≤ 16 ∧ 2 ≤ dimv M := by
  unfold ShOk at h; cases t <;> simp only [lw] at h <;> omega
macro "xp" : tactic => `(tactic| first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩))
theorem slice_ok {α : Type} {l : List α} {i n : Nat} (h : i + n ≤ l.length) :
    ∃ r, listSlice l i n = some r ∧ r.length = n ∧ ∀ x ∈ r, x ∈ l := by
  refine ⟨(l.drop i).take n, by unfold listSlice; rw [ite_eq_left h], by simp; omega, fun x hx => ?_⟩
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
theorem map_wf {N K : Nat} {s : sx} {l : List (iN K)} : ∀ c ∈ l.map («$extend__» K N s), uN.wf N c := by
  intro c hc; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc; exact extend_wf

theorem vshiftop_tot {sh : ishape} (hsh : ishape.wf sh) {op : vshiftop_ sh} {k : u32} :
    ∃ c, «$vshiftop_» sh op v k = some c ∧ vec_.wf .V128 c := by
  rcases sh with ⟨⟨t, M⟩⟩
  have hM := shOk_of (ish_wf hsh); have hs := sh_ok hM
  have key : ∀ w, IW w → w ≠ 0 ∧ uval k % w < 2 ^ 32 ∧ ∀ N, IW N → uval k % w < 2 ^ N := by
    intro w hw
    have hp := hw.pos
    have h1 := Nat.mod_lt (uval k) hp
    refine ⟨by omega, ?_, fun N hN => ?_⟩
    · rcases hw with rfl | rfl | rfl | rfl <;> omega
    · rcases hw with rfl | rfl | rfl | rfl <;> rcases hN with rfl | rfl | rfl | rfl <;> omega
  cases t
  case F32 => cases op
  case F64 => cases op
  case I32 =>
    obtain ⟨k0, k1, k2⟩ := key 32 iw32
    have e1 : natMod (uval k) 32 = some (uval k % 32) := by unfold natMod; rw [ite_eq_left k0]
    have e2 := uok' k1
    cases op with
    | SHL => obtain ⟨c, h1, h2⟩ := ivshiftop_tot (v := v) (i := .«%» (uval k % 32)) (by lf) hM k2 (f := fun a b c => some («$ishl_» a b c)) (fun N a b hN ha => .mk mkuN_wf)
             exact ⟨c, by vrun «$vshiftop_», h2⟩
    | SHR s => obtain ⟨c, h1, h2⟩ := ivshiftopsx_tot (v := v) (i := .«%» (uval k % 32)) (by lf) hM k2 (s := s) (f := fun a s b c => some («$ishr_» a s b c)) (fun N a b hN ha => .mk ishr_wf)
               exact ⟨c, by vrun «$vshiftop_», h2⟩
  case I64 =>
    obtain ⟨k0, k1, k2⟩ := key 64 iw64
    have e1 : natMod (uval k) 64 = some (uval k % 64) := by unfold natMod; rw [ite_eq_left k0]
    have e2 := uok' k1
    cases op with
    | SHL => obtain ⟨c, h1, h2⟩ := ivshiftop_tot (v := v) (i := .«%» (uval k % 64)) (by lf) hM k2 (f := fun a b c => some («$ishl_» a b c)) (fun N a b hN ha => .mk mkuN_wf)
             exact ⟨c, by vrun «$vshiftop_», h2⟩
    | SHR s => obtain ⟨c, h1, h2⟩ := ivshiftopsx_tot (v := v) (i := .«%» (uval k % 64)) (by lf) hM k2 (s := s) (f := fun a s b c => some («$ishr_» a s b c)) (fun N a b hN ha => .mk ishr_wf)
               exact ⟨c, by vrun «$vshiftop_», h2⟩
  case I8 =>
    obtain ⟨k0, k1, k2⟩ := key 8 iw8
    have e1 : natMod (uval k) 8 = some (uval k % 8) := by unfold natMod; rw [ite_eq_left k0]
    have e2 := uok' k1
    cases op with
    | SHL => obtain ⟨c, h1, h2⟩ := ivshiftop_tot (v := v) (i := .«%» (uval k % 8)) (by lf) hM k2 (f := fun a b c => some («$ishl_» a b c)) (fun N a b hN ha => .mk mkuN_wf)
             exact ⟨c, by vrun «$vshiftop_», h2⟩
    | SHR s => obtain ⟨c, h1, h2⟩ := ivshiftopsx_tot (v := v) (i := .«%» (uval k % 8)) (by lf) hM k2 (s := s) (f := fun a s b c => some («$ishr_» a s b c)) (fun N a b hN ha => .mk ishr_wf)
               exact ⟨c, by vrun «$vshiftop_», h2⟩
  case I16 =>
    obtain ⟨k0, k1, k2⟩ := key 16 iw16
    have e1 : natMod (uval k) 16 = some (uval k % 16) := by unfold natMod; rw [ite_eq_left k0]
    have e2 := uok' k1
    cases op with
    | SHL => obtain ⟨c, h1, h2⟩ := ivshiftop_tot (v := v) (i := .«%» (uval k % 16)) (by lf) hM k2 (f := fun a b c => some («$ishl_» a b c)) (fun N a b hN ha => .mk mkuN_wf)
             exact ⟨c, by vrun «$vshiftop_», h2⟩
    | SHR s => obtain ⟨c, h1, h2⟩ := ivshiftopsx_tot (v := v) (i := .«%» (uval k % 16)) (by lf) hM k2 (s := s) (f := fun a s b c => some («$ishr_» a s b c)) (fun N a b hN ha => .mk ishr_wf)
               exact ⟨c, by vrun «$vshiftop_», h2⟩

theorem vswizzlop_tot {sh : bshape} (hsh : bshape.wf sh) {op : vswizzlop_ sh} :
    ∃ c, «$vswizzlop_» sh op v1 v2 = some c ∧ vec_.wf .V128 c := by
  rcases sh with ⟨⟨t, M⟩⟩
  have hM := shOk_of (bsh_wf hsh); have hs := sh_ok hM
  cases t
  case I8 =>
    cases op with
    | SWIZZLE => obtain ⟨c, h1, h2⟩ := ivswizzlop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$iswizzle_lane_») (fun N cs a hN _ h ha => swz_tot h)
                 exact ⟨c, by vrun «$vswizzlop_», h2⟩
    | RELAXED_SWIZZLE => obtain ⟨c, h1, h2⟩ := ivswizzlop_tot (v1 := v1) (v2 := v2) (by lf) hM (f := «$irelaxed_swizzle_lane_»)
                           (fun N cs a hN hl h ha => irswz_tot hN.pos (by have := hM.le; intro e; subst e; simp at hl; omega) h ha)
                         exact ⟨c, by vrun «$vswizzlop_», h2⟩
  all_goals cases op

theorem vshufflop_tot {sh : bshape} (hsh : bshape.wf sh) {is : List laneidx} (hl : is.length = dimv («$dim» (match sh with | .«%» s => s)))
    (hi : ∀ i ∈ is, uval i < 2 * is.length) :
    ∃ c, «$vshufflop_» sh is v1 v2 = some (some c) ∧ vec_.wf .V128 c := by
  rcases sh with ⟨⟨t, M⟩⟩
  have hM := shOk_of (bsh_wf hsh); have hs := sh_ok hM
  have hl' : is.length = dimv M := hl
  clear hl
  cases t
  case I8 =>
    obtain ⟨c, h1, h2⟩ := ivshufflop_tot (v1 := v1) (v2 := v2) (t := .I8) (by lf) hM hl' (fun i h => hl' ▸ hi i h)
    exact ⟨c, by vrun «$vshufflop_», h2⟩
  all_goals (cases hsh; rename_i h1 h2; simp [«$lanetype»] at h2)

theorem ivextunop_tot {t1 t2 : lanetype} (hx : XP t1 t2) (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) {s : sx} :
    ∃ c, «$ivextunop__» (.«%X%» t1 M1) (.«%X%» t2 M2) «$ivadd_pairwise_» s v = some c ∧ vec_.wf .V128 c := by
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have hd := hx.dim h1 h2
  have h0 := lanes_ok (t := t1) (M := M1) (v := v)
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨rs, a1, a2, a3⟩ := ivadd_pairwise_tot (N := 16) (is := («$lanes_» (.«%X%» .I8 M1) v).map («$extend__» 8 16 s)) (m := dimv M2)
      ((List.length_map ..).trans (h0.1.trans hd)) map_wf
    obtain ⟨c, a4, a5, -⟩ := inv_lanes_ok (t := .I16) h2 ⟨a2, a3⟩
    exact ⟨c, by vrun «$ivextunop__», a5⟩
  · obtain ⟨rs, a1, a2, a3⟩ := ivadd_pairwise_tot (N := 32) (is := («$lanes_» (.«%X%» .I16 M1) v).map («$extend__» 16 32 s)) (m := dimv M2)
      ((List.length_map ..).trans (h0.1.trans hd)) map_wf
    obtain ⟨c, a4, a5, -⟩ := inv_lanes_ok (t := .I32) h2 ⟨a2, a3⟩
    exact ⟨c, by vrun «$ivextunop__», a5⟩
  · obtain ⟨rs, a1, a2, a3⟩ := ivadd_pairwise_tot (N := 64) (is := («$lanes_» (.«%X%» .I32 M1) v).map («$extend__» 32 64 s)) (m := dimv M2)
      ((List.length_map ..).trans (h0.1.trans hd)) map_wf
    obtain ⟨c, a4, a5, -⟩ := inv_lanes_ok (t := .I64) h2 ⟨a2, a3⟩
    exact ⟨c, by vrun «$ivextunop__», a5⟩

theorem ivextbinop_tot {t1 t2 : lanetype} (hx : XP t1 t2) (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) {s1 s2 : sx} {i k : laneidx}
    (hik : uval i + uval k ≤ dimv M1) {f : (N : N) → List (iN N) → List (iN N) → Option (List (iN N))}
    (hf : ∀ N is1 is2, IW N → is1.length = uval k → is2.length = uval k →
      ∃ rs, f N is1 is2 = some rs ∧ rs.length = dimv M2 ∧ ∀ c ∈ rs, uN.wf N c) :
    ∃ c, «$ivextbinop__» (.«%X%» t1 M1) (.«%X%» t2 M2) f s1 s2 i k v1 v2 = some c ∧ vec_.wf .V128 c := by
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have h0 := lanes_ok (t := t1) (M := M1) (v := v1)
  have h0' := lanes_ok (t := t1) (M := M1) (v := v2)
  obtain ⟨l1, b1, b2, -⟩ := slice_ok (l := «$lanes_» (.«%X%» t1 M1) v1) (i := uval i) (n := uval k) (Nat.le_trans hik (Nat.le_of_eq h0.1.symm))
  obtain ⟨l2, b3, b4, -⟩ := slice_ok (l := «$lanes_» (.«%X%» t1 M1) v2) (i := uval i) (n := uval k) (Nat.le_trans hik (Nat.le_of_eq h0'.1.symm))
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨rs, a1, a2, a3⟩ := hf 16 (l1.map («$extend__» 8 16 s1)) (l2.map («$extend__» 8 16 s2)) iw16 ((List.length_map ..).trans b2) ((List.length_map ..).trans b4)
    obtain ⟨c, a4, a5, -⟩ := inv_lanes_ok (t := .I16) h2 ⟨a2, a3⟩
    exact ⟨c, by vrun «$ivextbinop__», a5⟩
  · obtain ⟨rs, a1, a2, a3⟩ := hf 32 (l1.map («$extend__» 16 32 s1)) (l2.map («$extend__» 16 32 s2)) iw32 ((List.length_map ..).trans b2) ((List.length_map ..).trans b4)
    obtain ⟨c, a4, a5, -⟩ := inv_lanes_ok (t := .I32) h2 ⟨a2, a3⟩
    exact ⟨c, by vrun «$ivextbinop__», a5⟩
  · obtain ⟨rs, a1, a2, a3⟩ := hf 64 (l1.map («$extend__» 32 64 s1)) (l2.map («$extend__» 32 64 s2)) iw64 ((List.length_map ..).trans b2) ((List.length_map ..).trans b4)
    obtain ⟨c, a4, a5, -⟩ := inv_lanes_ok (t := .I64) h2 ⟨a2, a3⟩
    exact ⟨c, by vrun «$ivextbinop__», a5⟩

theorem vextunop_tot {sh1 sh2 : ishape} (hsh1 : ishape.wf sh1) (hsh2 : ishape.wf sh2) {op : vextunop__ sh1 sh2} (hw : vextunop__.wf sh1 sh2 op) :
    ∃ c, «$vextunop__» sh1 sh2 op v = some c ∧ vec_.wf .V128 c := by
  rcases sh1 with ⟨⟨t1, M1⟩⟩; rcases sh2 with ⟨⟨t2, M2⟩⟩
  have h1 := shOk_of (ish_wf hsh1); have hs1 := sh_ok h1
  have h2 := shOk_of (ish_wf hsh2); have hs2 := sh_ok h2
  cases t1 <;> cases t2
  case I8.I16 => cases op with | EXTADD_PAIRWISE s => obtain ⟨c, a1, a2⟩ := ivextunop_tot (v := v) (s := s) (by xp) h1 h2; exact ⟨c, by vrun «$vextunop__», a2⟩
  case I16.I32 => cases op with | EXTADD_PAIRWISE s => obtain ⟨c, a1, a2⟩ := ivextunop_tot (v := v) (s := s) (by xp) h1 h2; exact ⟨c, by vrun «$vextunop__», a2⟩
  case I32.I64 => cases op with | EXTADD_PAIRWISE s => obtain ⟨c, a1, a2⟩ := ivextunop_tot (v := v) (s := s) (by xp) h1 h2; exact ⟨c, by vrun «$vextunop__», a2⟩
  all_goals first
    | (cases op; done)
    | (cases op <;> cases hw <;> (rename_i h; exact absurd h (by decide)))

theorem ivrdot_tot {N : Nat} (hN : 0 < N) {is1 is2 : List (iN N)} {m : Nat} (hl : is1.length = 2 * m) (hl2 : is2.length = 2 * m) :
    ∃ rs, «$ivrelaxed_dot_» N is1 is2 = some rs ∧ rs.length = m ∧ ∀ c ∈ rs, uN.wf N c := by
  obtain ⟨r1, a1, a2⟩ := ivdot_tot hl hl2
  obtain ⟨r2, b1, b2⟩ := ivdot_sat_tot hN hl hl2
  obtain ⟨r, c1, c2⟩ := relaxed2_tot («$R_idot.Impl».wf) (P := fun rs : List (iN N) => rs.length = m ∧ ∀ c ∈ rs, uN.wf N c) a2 b2
  exact ⟨r, by vrun «$ivrelaxed_dot_», c2⟩

theorem vextbinop_tot {sh1 sh2 : ishape} (hsh1 : ishape.wf sh1) (hsh2 : ishape.wf sh2) {op : vextbinop__ sh1 sh2} (hw : vextbinop__.wf sh1 sh2 op) :
    ∃ c, «$vextbinop__» sh1 sh2 op v1 v2 = some c ∧ vec_.wf .V128 c := by
  rcases sh1 with ⟨⟨t1, M1⟩⟩; rcases sh2 with ⟨⟨t2, M2⟩⟩
  have h1 := shOk_of (ish_wf hsh1); have hs1 := sh_ok h1
  have h2 := shOk_of (ish_wf hsh2); have hs2 := sh_ok h2
  cases t1 <;> cases t2
  case I8.I16 => 
    have hd := XP.dim (by xp) h1 h2
    have h16 := h1.le
    have z0 := uok' (N := 8) (i := 0) (by decide)
    have z1 := uok' (N := 8) (i := dimv M1) (by omega)
    have z2 := uok' (N := 8) (i := dimv M2) (by omega)
    cases op with
    | EXTMUL hf s =>
      have hh : «$half» hf 0 (dimv M2) + dimv M2 ≤ dimv M1 := by cases hf <;> simp only [«$half»] <;> omega
      have z3 := uok' (N := 8) (i := «$half» hf 0 (dimv M2)) (by omega)
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := s) (s2 := s) (i := .«%» («$half» hf 0 (dimv M2))) (k := .«%» (dimv M2)) (by xp) h1 h2 hh
        (f := «$ivmul_») (fun N is1 is2 hN e1 e2 => by obtain ⟨rs, q1, q2, q3⟩ := ivmul_tot (e1.trans e2.symm); exact ⟨rs, q1, q2.trans e1, q3⟩)
      exact ⟨c, by vrun «$vextbinop__», a2⟩
    | DOTS =>
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := .S) (s2 := .S) (i := .«%» 0) (k := .«%» (dimv M1)) (by xp) h1 h2 (by show 0 + dimv M1 ≤ _; omega)
        (f := «$ivdot_») (fun N is1 is2 hN e1 e2 => ivdot_tot (m := dimv M2) (e1.trans hd) (e2.trans hd))
      exact ⟨c, by vrun «$vextbinop__», a2⟩
    | RELAXED_DOTS =>
      obtain ⟨s2, r1, -⟩ := relaxed2_tot («$R_idot.Impl».wf) (P := fun _ : sx => True) (x := .S) (y := .U) trivial trivial
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := .S) (s2 := s2) (i := .«%» 0) (k := .«%» (dimv M1)) (by xp) h1 h2 (by show 0 + dimv M1 ≤ _; omega)
        (f := «$ivrelaxed_dot_») (fun N is1 is2 hN e1 e2 => ivrdot_tot hN.pos (m := dimv M2) (e1.trans hd) (e2.trans hd))
      exact ⟨c, by vrun «$vextbinop__», a2⟩
  case I16.I32 => 
    have hd := XP.dim (by xp) h1 h2
    have h16 := h1.le
    have z0 := uok' (N := 8) (i := 0) (by decide)
    have z1 := uok' (N := 8) (i := dimv M1) (by omega)
    have z2 := uok' (N := 8) (i := dimv M2) (by omega)
    cases op with
    | EXTMUL hf s =>
      have hh : «$half» hf 0 (dimv M2) + dimv M2 ≤ dimv M1 := by cases hf <;> simp only [«$half»] <;> omega
      have z3 := uok' (N := 8) (i := «$half» hf 0 (dimv M2)) (by omega)
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := s) (s2 := s) (i := .«%» («$half» hf 0 (dimv M2))) (k := .«%» (dimv M2)) (by xp) h1 h2 hh
        (f := «$ivmul_») (fun N is1 is2 hN e1 e2 => by obtain ⟨rs, q1, q2, q3⟩ := ivmul_tot (e1.trans e2.symm); exact ⟨rs, q1, q2.trans e1, q3⟩)
      exact ⟨c, by vrun «$vextbinop__», a2⟩
    | DOTS =>
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := .S) (s2 := .S) (i := .«%» 0) (k := .«%» (dimv M1)) (by xp) h1 h2 (by show 0 + dimv M1 ≤ _; omega)
        (f := «$ivdot_») (fun N is1 is2 hN e1 e2 => ivdot_tot (m := dimv M2) (e1.trans hd) (e2.trans hd))
      exact ⟨c, by vrun «$vextbinop__», a2⟩
    | RELAXED_DOTS =>
      obtain ⟨s2, r1, -⟩ := relaxed2_tot («$R_idot.Impl».wf) (P := fun _ : sx => True) (x := .S) (y := .U) trivial trivial
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := .S) (s2 := s2) (i := .«%» 0) (k := .«%» (dimv M1)) (by xp) h1 h2 (by show 0 + dimv M1 ≤ _; omega)
        (f := «$ivrelaxed_dot_») (fun N is1 is2 hN e1 e2 => ivrdot_tot hN.pos (m := dimv M2) (e1.trans hd) (e2.trans hd))
      exact ⟨c, by vrun «$vextbinop__», a2⟩
  case I32.I64 => 
    have hd := XP.dim (by xp) h1 h2
    have h16 := h1.le
    have z0 := uok' (N := 8) (i := 0) (by decide)
    have z1 := uok' (N := 8) (i := dimv M1) (by omega)
    have z2 := uok' (N := 8) (i := dimv M2) (by omega)
    cases op with
    | EXTMUL hf s =>
      have hh : «$half» hf 0 (dimv M2) + dimv M2 ≤ dimv M1 := by cases hf <;> simp only [«$half»] <;> omega
      have z3 := uok' (N := 8) (i := «$half» hf 0 (dimv M2)) (by omega)
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := s) (s2 := s) (i := .«%» («$half» hf 0 (dimv M2))) (k := .«%» (dimv M2)) (by xp) h1 h2 hh
        (f := «$ivmul_») (fun N is1 is2 hN e1 e2 => by obtain ⟨rs, q1, q2, q3⟩ := ivmul_tot (e1.trans e2.symm); exact ⟨rs, q1, q2.trans e1, q3⟩)
      exact ⟨c, by vrun «$vextbinop__», a2⟩
    | DOTS =>
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := .S) (s2 := .S) (i := .«%» 0) (k := .«%» (dimv M1)) (by xp) h1 h2 (by show 0 + dimv M1 ≤ _; omega)
        (f := «$ivdot_») (fun N is1 is2 hN e1 e2 => ivdot_tot (m := dimv M2) (e1.trans hd) (e2.trans hd))
      exact ⟨c, by vrun «$vextbinop__», a2⟩
    | RELAXED_DOTS =>
      obtain ⟨s2, r1, -⟩ := relaxed2_tot («$R_idot.Impl».wf) (P := fun _ : sx => True) (x := .S) (y := .U) trivial trivial
      obtain ⟨c, a1, a2⟩ := ivextbinop_tot (v1 := v1) (v2 := v2) (s1 := .S) (s2 := s2) (i := .«%» 0) (k := .«%» (dimv M1)) (by xp) h1 h2 (by show 0 + dimv M1 ≤ _; omega)
        (f := «$ivrelaxed_dot_») (fun N is1 is2 hN e1 e2 => ivrdot_tot hN.pos (m := dimv M2) (e1.trans hd) (e2.trans hd))
      exact ⟨c, by vrun «$vextbinop__», a2⟩
  all_goals first
    | (cases op; done)
    | (cases op <;> cases hw <;> (rename_i h; exact absurd h (by decide)))

theorem vnarrowop_tot {t1 t2 : lanetype} (hx : XP t2 t1) (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) {s : sx} :
    ∃ c, «$vnarrowop__» (.«%X%» t1 M1) (.«%X%» t2 M2) s v1 v2 = some c ∧ vec_.wf .V128 c := by
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have hd := hx.dim h2 h1
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  ·
    obtain ⟨c, a1, a2, -⟩ := inv_lanes_ok (t := .I8) (cs := List.append ((«$lanes_» (.«%X%» .I16 M1) v1).map («$narrow__» 16 8 s)) ((«$lanes_» (.«%X%» .I16 M1) v2).map («$narrow__» 16 8 s))) h2
      ⟨by refine List.length_append.trans ?_; exact (congr (congrArg HAdd.hAdd ((List.length_map ..).trans (lanes_ok (t := .I16)).1)) ((List.length_map ..).trans (lanes_ok (t := .I16)).1)).trans (by omega),
       by intro c hc
          rcases List.mem_append.mp hc with hc | hc <;> (obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc; exact narrow_wf)⟩
    exact ⟨c, by vrun «$vnarrowop__», a2⟩
  ·
    obtain ⟨c, a1, a2, -⟩ := inv_lanes_ok (t := .I16) (cs := List.append ((«$lanes_» (.«%X%» .I32 M1) v1).map («$narrow__» 32 16 s)) ((«$lanes_» (.«%X%» .I32 M1) v2).map («$narrow__» 32 16 s))) h2
      ⟨by refine List.length_append.trans ?_; exact (congr (congrArg HAdd.hAdd ((List.length_map ..).trans (lanes_ok (t := .I32)).1)) ((List.length_map ..).trans (lanes_ok (t := .I32)).1)).trans (by omega),
       by intro c hc
          rcases List.mem_append.mp hc with hc | hc <;> (obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc; exact narrow_wf)⟩
    exact ⟨c, by vrun «$vnarrowop__», a2⟩
  ·
    obtain ⟨c, a1, a2, -⟩ := inv_lanes_ok (t := .I32) (cs := List.append ((«$lanes_» (.«%X%» .I64 M1) v1).map («$narrow__» 64 32 s)) ((«$lanes_» (.«%X%» .I64 M1) v2).map («$narrow__» 64 32 s))) h2
      ⟨by refine List.length_append.trans ?_; exact (congr (congrArg HAdd.hAdd ((List.length_map ..).trans (lanes_ok (t := .I64)).1)) ((List.length_map ..).trans (lanes_ok (t := .I64)).1)).trans (by omega),
       by intro c hc
          rcases List.mem_append.mp hc with hc | hc <;> (obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc; exact narrow_wf)⟩
    exact ⟨c, by vrun «$vnarrowop__», a2⟩

theorem bitsOf_ofBits : ∀ (bs : List bit) {n : Nat}, bs.length = n → (∀ b ∈ bs, bitv b < 2) → bitsOf n (ofBits bs) = bs
  | [], _, rfl, _ => rfl
  | d :: bs, _, rfl, h => by
    have h1 := ofBits_lt bs (fun b hb => h b (by simp [hb]))
    have h2 := h d (by simp)
    have ih := bitsOf_ofBits bs rfl (fun b hb => h b (by simp [hb]))
    rw [List.length_cons, bitsOf_succ, ofBits_cons, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h1,
      ← Num.bitsOf_mod _ bs.length _ (Nat.le_refl _), Nat.mul_add_mod, Num.bitsOf_mod _ _ _ (Nat.le_refl _), ih]
    cases d with | «%» d => ?_
    have h2 : d < 2 := h2
    show bit.«%» ((d + 0) % 2) :: bs = _
    rw [Nat.add_zero, Nat.mod_eq_of_lt h2]

theorem bits32_ex (bs : List bit) (h : bs.length = 32) (hb : ∀ b ∈ bs, bitv b < 2) :
    ∃ c : uN 32, uN.wf 32 c ∧ «$ibits_» 32 c = bs ∧ ∀ c' : uN 32, uN.wf 32 c' → «$ibits_» 32 c' = bs → c' = c := by
  have h1 := ofBits_lt bs hb
  rw [h] at h1
  have h2 : bitsOf 32 (ofBits bs) = bs := bitsOf_ofBits bs h hb
  refine ⟨.«%» (ofBits bs), uNwf h1, h2, ?_⟩
  intro c' h3 h4
  cases c' with | «%» i => ?_
  have h4 : bitsOf 32 i = bs := h4
  exact congrArg _ (Num.bitsOf_inj (ulo h3) h1 (h4.trans h2.symm))

theorem splat_tot {t : lanetype} (h : ShOk t (dimv M)) {k : lane_ t} (hk : lane_.wf t k) :
    ∃ c, «$inv_lanes_» (.«%X%» t M) (List.replicate (dimv M) k) = some c ∧ vec_.wf .V128 c := by
  obtain ⟨c, a1, a2, -⟩ := inv_lanes_ok (t := t) h (cs := List.replicate (dimv M) k)
    ⟨List.length_replicate, fun c hc => (List.eq_of_mem_replicate hc) ▸ hk⟩
  exact ⟨c, a1, a2⟩
theorem lpack_wf {t : lanetype} {k : num_ («$lunpack» t)} (h : num_.wf («$lunpack» t) k) : lane_.wf t («$lpacknum_» t k) := by
  cases t
  case I8 => exact mkuN_wf
  case I16 => exact mkuN_wf
  all_goals exact h
theorem lunpack_wf {t : lanetype} {k : lane_ t} (h : lane_.wf t k) : num_.wf («$lunpack» t) («$lunpacknum_» t k) := by
  cases t
  case I8 => exact (show uN.wf 32 («$extend__» 8 32 .U k) from extend_wf)
  case I16 => exact (show uN.wf 32 («$extend__» 16 32 .U k) from extend_wf)
  all_goals exact h
theorem replace_tot {t : lanetype} (h : ShOk t (dimv M)) {k : lane_ t} (hk : lane_.wf t k) {i : Nat} (hi : i < dimv M) :
    ∃ c, «$inv_lanes_» (.«%X%» t M) ((«$lanes_» (.«%X%» t M) v).set i k) = some c ∧ vec_.wf .V128 c := by
  have h0 := lanes_ok (t := t) (M := M) (v := v)
  obtain ⟨c, a1, a2, -⟩ := inv_lanes_ok (t := t) h (cs := («$lanes_» (.«%X%» t M) v).set i k)
    ⟨List.length_set.trans h0.1, fun c hc => (List.mem_or_eq_of_mem_set hc).elim (h0.2 c) (fun e => e ▸ hk)⟩
  exact ⟨c, a1, a2⟩
theorem lane_at {t : lanetype} {i : Nat} (hi : i < dimv M) :
    ∃ c, («$lanes_» (.«%X%» t M) v)[i]? = some c ∧ lane_.wf t c := by
  have h0 := lanes_ok (t := t) (M := M) (v := v)
  have hh : i < («$lanes_» (.«%X%» t M) v).length := Nat.lt_of_lt_of_eq hi h0.1.symm
  exact ⟨_, List.getElem?_eq_getElem hh, h0.2 _ (List.getElem_mem hh)⟩
theorem vv1_wf {op : vvunop} : ∀ c ∈ «$vvunop_» .V128 op v, vec_.wf .V128 c := by
  intro c hc; cases op; simp only [«$vvunop_», List.mem_singleton] at hc; subst hc; exact mkuN_wf
theorem vv2_wf {op : vvbinop} : ∀ c ∈ «$vvbinop_» .V128 op v1 v2, vec_.wf .V128 c := by
  intro c hc; cases op <;> (simp only [«$vvbinop_», List.mem_singleton] at hc; subst hc; exact mkuN_wf)
theorem vv3_wf {op : vvternop} : ∀ c ∈ «$vvternop_» .V128 op v1 v2 v3, vec_.wf .V128 c := by
  intro c hc; cases op; simp only [«$vvternop_», List.mem_singleton] at hc; subst hc; exact mkuN_wf

attribute [local instance low] Classical.propDecidable
theorem ivbitmaskop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) :
    ∃ c, «$ivbitmaskop_» (.«%X%» t M) v = some c ∧ uN.wf 32 c := by
  have hs := sh_ok hM
  have h16 := hM.le
  have h0 := lanes_ok (t := t) (M := M) (v := v)
  have hr : intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int)) = some (32 - dimv M) := by
    unfold intToNat; rw [ite_eq_left (by omega)]; congr 1; omega
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨bs, a1, a2, a3⟩ := mapM_tot (cs := «$lanes_» (.«%X%» .I8 M) v) (Q := fun b => bitv b < 2)
      (f := fun c : iN 8 => (((((@uN.«%».ok? 8 0) >>= fun _ => «$ilt_» 8 .S c (@uN.«%» 8 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r))
      h0.2 (fun c hc => by
        obtain ⟨r, r1, r2⟩ := ilt_tot (N := 8) (s := .S) (a := c) (by decide) hc (uNwf (i := 0) (by decide))
        rw [uok' (N := 8) (i := 0) (by decide)]
        cases r with | «%» r => ?_
        have r2 : r ≤ 1 := r2
        have r3 : bit.«%».ok? r = some (.«%» r) := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
        exact ⟨.«%» r, bind_ok (bind_ok (bind_ok (bind_ok r1 rfl) rfl) rfl) (bind_ok r3 rfl), show r < 2 by omega⟩)
    have a2 : bs.length = dimv M := a2.trans h0.1
    obtain ⟨c, c1, c2, c3⟩ := bits32_ex (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) (by simp [a2]; omega)
      (by intro b hb; rcases List.mem_append.mp hb with hb | hb
          · exact a3 b hb
          · rw [List.eq_of_mem_replicate hb]; decide)
    refine ⟨«$irev_» 32 c, ?_, mkuN_wf⟩
    have e : ∀ g : uN 32, ((((List.mapM (fun c : iN 8 => (((((@uN.«%».ok? 8 0) >>= fun _ => «$ilt_» 8 .S c (@uN.«%» 8 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) («$lanes_» (.«%X%» .I8 M) v)) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v)
        = some (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) := fun g =>
      bind_ok (bind_ok (bind_ok a1 rfl) (bind_ok (bind_ok (bind_ok hr rfl) rfl) rfl)) rfl
    have hK : ∀ g : uN 32, (match ((@shape.«%X%».ok? .I8 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I8 M) v) with
        | none => some none
        | some cs => match ((((List.mapM (fun c : iN 8 => (((((@uN.«%».ok? 8 0) >>= fun _ => «$ilt_» 8 .S c (@uN.«%» 8 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) cs) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v) >>= fun v => some (decide («$ibits_» 32 g = v)) with
          | none => some none
          | some b => if b = true then some (some («$irev_» 32 g)) else none : Option (Option (uN 32)))
        = if «$ibits_» 32 g = List.append bs (List.replicate (32 - dimv M) (.«%» 0)) then some (some («$irev_» 32 g)) else none := by
      intro g
      have hs' : (((@shape.«%X%».ok? .I8 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I8 M) v)) = some («$lanes_» (@shape.«%X%» .I8 M) v) := bind_ok hs rfl
      rw [hs']; dsimp only; rw [e g]
      simp only [bind, Option.bind, decide_eq_true_eq]
    unfold «$ivbitmaskop_»
    have hG := guessC_uniq (ok := fun g : uN 32 => uN.wf 32 g) (g := c) (r := «$irev_» 32 c) c1 ((hK c).trans (ite_eq_left c2)) (fun g' r' h => by
      have h := (hK g').symm.trans h; split at h
      · rename_i hh; simp at h; subst h
        show mkuN 32 (ofBits («$ibits_» 32 g').reverse) = mkuN 32 (ofBits («$ibits_» 32 c).reverse)
        rw [hh, c2]
      · cases h)
    exact congrArg (fun o : Option (Option u32) => match o with | none => (none : Option u32) | some v => v) hG
  · obtain ⟨bs, a1, a2, a3⟩ := mapM_tot (cs := «$lanes_» (.«%X%» .I16 M) v) (Q := fun b => bitv b < 2)
      (f := fun c : iN 16 => (((((@uN.«%».ok? 16 0) >>= fun _ => «$ilt_» 16 .S c (@uN.«%» 16 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r))
      h0.2 (fun c hc => by
        obtain ⟨r, r1, r2⟩ := ilt_tot (N := 16) (s := .S) (a := c) (by decide) hc (uNwf (i := 0) (by decide))
        rw [uok' (N := 16) (i := 0) (by decide)]
        cases r with | «%» r => ?_
        have r2 : r ≤ 1 := r2
        have r3 : bit.«%».ok? r = some (.«%» r) := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
        exact ⟨.«%» r, bind_ok (bind_ok (bind_ok (bind_ok r1 rfl) rfl) rfl) (bind_ok r3 rfl), show r < 2 by omega⟩)
    have a2 : bs.length = dimv M := a2.trans h0.1
    obtain ⟨c, c1, c2, c3⟩ := bits32_ex (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) (by simp [a2]; omega)
      (by intro b hb; rcases List.mem_append.mp hb with hb | hb
          · exact a3 b hb
          · rw [List.eq_of_mem_replicate hb]; decide)
    refine ⟨«$irev_» 32 c, ?_, mkuN_wf⟩
    have e : ∀ g : uN 32, ((((List.mapM (fun c : iN 16 => (((((@uN.«%».ok? 16 0) >>= fun _ => «$ilt_» 16 .S c (@uN.«%» 16 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) («$lanes_» (.«%X%» .I16 M) v)) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v)
        = some (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) := fun g =>
      bind_ok (bind_ok (bind_ok a1 rfl) (bind_ok (bind_ok (bind_ok hr rfl) rfl) rfl)) rfl
    have hK : ∀ g : uN 32, (match ((@shape.«%X%».ok? .I16 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I16 M) v) with
        | none => some none
        | some cs => match ((((List.mapM (fun c : iN 16 => (((((@uN.«%».ok? 16 0) >>= fun _ => «$ilt_» 16 .S c (@uN.«%» 16 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) cs) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v) >>= fun v => some (decide («$ibits_» 32 g = v)) with
          | none => some none
          | some b => if b = true then some (some («$irev_» 32 g)) else none : Option (Option (uN 32)))
        = if «$ibits_» 32 g = List.append bs (List.replicate (32 - dimv M) (.«%» 0)) then some (some («$irev_» 32 g)) else none := by
      intro g
      have hs' : (((@shape.«%X%».ok? .I16 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I16 M) v)) = some («$lanes_» (@shape.«%X%» .I16 M) v) := bind_ok hs rfl
      rw [hs']; dsimp only; rw [e g]
      simp only [bind, Option.bind, decide_eq_true_eq]
    unfold «$ivbitmaskop_»
    have hG := guessC_uniq (ok := fun g : uN 32 => uN.wf 32 g) (g := c) (r := «$irev_» 32 c) c1 ((hK c).trans (ite_eq_left c2)) (fun g' r' h => by
      have h := (hK g').symm.trans h; split at h
      · rename_i hh; simp at h; subst h
        show mkuN 32 (ofBits («$ibits_» 32 g').reverse) = mkuN 32 (ofBits («$ibits_» 32 c).reverse)
        rw [hh, c2]
      · cases h)
    exact congrArg (fun o : Option (Option u32) => match o with | none => (none : Option u32) | some v => v) hG
  · obtain ⟨bs, a1, a2, a3⟩ := mapM_tot (cs := «$lanes_» (.«%X%» .I32 M) v) (Q := fun b => bitv b < 2)
      (f := fun c : iN 32 => (((((@uN.«%».ok? 32 0) >>= fun _ => «$ilt_» 32 .S c (@uN.«%» 32 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r))
      h0.2 (fun c hc => by
        obtain ⟨r, r1, r2⟩ := ilt_tot (N := 32) (s := .S) (a := c) (by decide) hc (uNwf (i := 0) (by decide))
        rw [uok' (N := 32) (i := 0) (by decide)]
        cases r with | «%» r => ?_
        have r2 : r ≤ 1 := r2
        have r3 : bit.«%».ok? r = some (.«%» r) := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
        exact ⟨.«%» r, bind_ok (bind_ok (bind_ok (bind_ok r1 rfl) rfl) rfl) (bind_ok r3 rfl), show r < 2 by omega⟩)
    have a2 : bs.length = dimv M := a2.trans h0.1
    obtain ⟨c, c1, c2, c3⟩ := bits32_ex (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) (by simp [a2]; omega)
      (by intro b hb; rcases List.mem_append.mp hb with hb | hb
          · exact a3 b hb
          · rw [List.eq_of_mem_replicate hb]; decide)
    refine ⟨«$irev_» 32 c, ?_, mkuN_wf⟩
    have e : ∀ g : uN 32, ((((List.mapM (fun c : iN 32 => (((((@uN.«%».ok? 32 0) >>= fun _ => «$ilt_» 32 .S c (@uN.«%» 32 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) («$lanes_» (.«%X%» .I32 M) v)) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v)
        = some (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) := fun g =>
      bind_ok (bind_ok (bind_ok a1 rfl) (bind_ok (bind_ok (bind_ok hr rfl) rfl) rfl)) rfl
    have hK : ∀ g : uN 32, (match ((@shape.«%X%».ok? .I32 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I32 M) v) with
        | none => some none
        | some cs => match ((((List.mapM (fun c : iN 32 => (((((@uN.«%».ok? 32 0) >>= fun _ => «$ilt_» 32 .S c (@uN.«%» 32 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) cs) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v) >>= fun v => some (decide («$ibits_» 32 g = v)) with
          | none => some none
          | some b => if b = true then some (some («$irev_» 32 g)) else none : Option (Option (uN 32)))
        = if «$ibits_» 32 g = List.append bs (List.replicate (32 - dimv M) (.«%» 0)) then some (some («$irev_» 32 g)) else none := by
      intro g
      have hs' : (((@shape.«%X%».ok? .I32 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I32 M) v)) = some («$lanes_» (@shape.«%X%» .I32 M) v) := bind_ok hs rfl
      rw [hs']; dsimp only; rw [e g]
      simp only [bind, Option.bind, decide_eq_true_eq]
    unfold «$ivbitmaskop_»
    have hG := guessC_uniq (ok := fun g : uN 32 => uN.wf 32 g) (g := c) (r := «$irev_» 32 c) c1 ((hK c).trans (ite_eq_left c2)) (fun g' r' h => by
      have h := (hK g').symm.trans h; split at h
      · rename_i hh; simp at h; subst h
        show mkuN 32 (ofBits («$ibits_» 32 g').reverse) = mkuN 32 (ofBits («$ibits_» 32 c).reverse)
        rw [hh, c2]
      · cases h)
    exact congrArg (fun o : Option (Option u32) => match o with | none => (none : Option u32) | some v => v) hG
  · obtain ⟨bs, a1, a2, a3⟩ := mapM_tot (cs := «$lanes_» (.«%X%» .I64 M) v) (Q := fun b => bitv b < 2)
      (f := fun c : iN 64 => (((((@uN.«%».ok? 64 0) >>= fun _ => «$ilt_» 64 .S c (@uN.«%» 64 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r))
      h0.2 (fun c hc => by
        obtain ⟨r, r1, r2⟩ := ilt_tot (N := 64) (s := .S) (a := c) (by decide) hc (uNwf (i := 0) (by decide))
        rw [uok' (N := 64) (i := 0) (by decide)]
        cases r with | «%» r => ?_
        have r2 : r ≤ 1 := r2
        have r3 : bit.«%».ok? r = some (.«%» r) := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
        exact ⟨.«%» r, bind_ok (bind_ok (bind_ok (bind_ok r1 rfl) rfl) rfl) (bind_ok r3 rfl), show r < 2 by omega⟩)
    have a2 : bs.length = dimv M := a2.trans h0.1
    obtain ⟨c, c1, c2, c3⟩ := bits32_ex (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) (by simp [a2]; omega)
      (by intro b hb; rcases List.mem_append.mp hb with hb | hb
          · exact a3 b hb
          · rw [List.eq_of_mem_replicate hb]; decide)
    refine ⟨«$irev_» 32 c, ?_, mkuN_wf⟩
    have e : ∀ g : uN 32, ((((List.mapM (fun c : iN 64 => (((((@uN.«%».ok? 64 0) >>= fun _ => «$ilt_» 64 .S c (@uN.«%» 64 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) («$lanes_» (.«%X%» .I64 M) v)) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v)
        = some (List.append bs (List.replicate (32 - dimv M) (.«%» 0))) := fun g =>
      bind_ok (bind_ok (bind_ok a1 rfl) (bind_ok (bind_ok (bind_ok hr rfl) rfl) rfl)) rfl
    have hK : ∀ g : uN 32, (match ((@shape.«%X%».ok? .I64 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I64 M) v) with
        | none => some none
        | some cs => match ((((List.mapM (fun c : iN 64 => (((((@uN.«%».ok? 64 0) >>= fun _ => «$ilt_» 64 .S c (@uN.«%» 64 0)) >>= fun r => some (match r with | uN.«%» x0 => x0)) >>= fun r => some r) >>= fun r => some r) >>= fun r => (@bit.«%».ok? r) >>= fun _ => some (@bit.«%» r)) cs) >>= fun v => some v) >>= fun v1 => (((intToNat (((32 : Nat) : Int) - ((dimv M : Nat) : Int))) >>= fun k => (@bit.«%».ok? 0) >>= fun _ => some (List.replicate k (@bit.«%» 0))) >>= fun v => some v) >>= fun v2 => some (List.append v1 v2)) >>= fun v => some v) >>= fun v => some (decide («$ibits_» 32 g = v)) with
          | none => some none
          | some b => if b = true then some (some («$irev_» 32 g)) else none : Option (Option (uN 32)))
        = if «$ibits_» 32 g = List.append bs (List.replicate (32 - dimv M) (.«%» 0)) then some (some («$irev_» 32 g)) else none := by
      intro g
      have hs' : (((@shape.«%X%».ok? .I64 M)) >>= fun _ => some («$lanes_» (@shape.«%X%» .I64 M) v)) = some («$lanes_» (@shape.«%X%» .I64 M) v) := bind_ok hs rfl
      rw [hs']; dsimp only; rw [e g]
      simp only [bind, Option.bind, decide_eq_true_eq]
    unfold «$ivbitmaskop_»
    have hG := guessC_uniq (ok := fun g : uN 32 => uN.wf 32 g) (g := c) (r := «$irev_» 32 c) c1 ((hK c).trans (ite_eq_left c2)) (fun g' r' h => by
      have h := (hK g').symm.trans h; split at h
      · rename_i hh; simp at h; subst h
        show mkuN 32 (ofBits («$ibits_» 32 g').reverse) = mkuN 32 (ofBits («$ibits_» 32 c).reverse)
        rw [hh, c2]
      · cases h)
    exact congrArg (fun o : Option (Option u32) => match o with | none => (none : Option u32) | some v => v) hG
end Jeongbon.Rules
