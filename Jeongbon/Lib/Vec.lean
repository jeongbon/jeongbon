import Jeongbon.Lib.RawVec
import Jeongbon.Lib.Slice
import Jeongbon.Elab.Infer

/-!
# `Vec`의 상태 (무신뢰, design.md 단계 6)

머리 `rv`의 `Vec`(용량·주소·길이 순서의 세 단어): `VecS`. 용량과 주소는 메모리에서 읽은 값 그대로 쓴다(따로 이름 붙인
변수가 없으므로 계약의 사후조건에 ∃가 없고, 쓰기 뒤의 값은 `wpe_ld`가 계산한다). 내용은 `wds`가 말한다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

variable {H : HL} {fs : List funcinst} {m : moduleinst} {S S' : store} {L : List (Nat × Nat)} {P : Nat → Prop} {g : Option val}

/-! `Vec`을 쓰는 쪽에서는 요약을 모두 편다 -/
attribute [wpe_unfold] growPre growPost Grown amort
@[wpe_unfold] theorem raw_iff {rv e cap p : Nat} : Raw H fs m S rv e cap p L g ↔
    World H fs m S (own cap e p L) g ∧ sld32 S m x0 rv = cap ∧ sld32 S m x0 (rv + 4) = p :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
attribute [wpe_unfold_proc] Nat.reduceAdd

@[wpe_ld] theorem own_pos {cap e p : Nat} (h : cap ≠ 0) : own cap e p L = (p, cls (cap * e)) :: L := by rw [own, if_neg h]
@[wpe_ld] theorem own_zero {e p : Nat} : own 0 e p L = L := by rw [own, if_pos rfl]

/-- `Vec` 머리 `rv`(원소 `e`바이트)의 길이가 `n`이고 블록이 살아 있다 -/
@[wpe_unfold] def VecS (H : HL) (fs : List funcinst) (m : moduleinst) (S : store) (rv e n : Nat) (L : List (Nat × Nat))
    (g : Option val) : Prop :=
  World H fs m S (own (sld32 S m x0 rv) e (sld32 S m x0 (rv + 4)) L) g ∧ sld32 S m x0 (rv + 8) = n ∧
    n ≤ sld32 S m x0 rv ∧ sld32 S m x0 rv * e ≤ 268435456 ∧
    (sld32 S m x0 rv ≠ 0 → H.lo ≤ sld32 S m x0 (rv + 4) ∧
      sld32 S m x0 (rv + 4) + 2 ^ cls (sld32 S m x0 rv * e) ≤ mlen S m ∧ sld32 S m x0 rv * e ≤ 2 ^ cls (sld32 S m x0 rv * e))

theorem InBlk.own {cap e p ea k : Nat} (h : cap ≠ 0) (h1 : p ≤ ea) (h2 : ea + k ≤ p + 2 ^ cls (cap * e)) :
    InBlk (own cap e p L) ea k := by rw [own_pos h]; exact .here h1 h2

theorem Takes.own {cap e p : Nat} (h : cap ≠ 0) : Takes (own cap e p L) (p, cls (cap * e)) L := by rw [own_pos h]; exact .here

/-- 살아 있는 블록의 자리 -/
theorem own_bnd {cap e p : Nat} (h : World H fs m S (own cap e p L) g) (hc : cap ≠ 0) :
    H.lo ≤ p ∧ p + 2 ^ cls (cap * e) ≤ mlen S m ∧ cap * e ≤ 2 ^ cls (cap * e) := by
  rw [own_pos hc] at h
  obtain ⟨h1, h2, -⟩ := h.ai.nonzero (List.mem_cons_self ..)
  exact ⟨h1, h2, le_cls _⟩

/-! ## 여러 `Vec`이 함께 사는 모듈 -/

theorem own_perm {c e p c' e' p' : Nat} : (own c e p (own c' e' p' L)).Perm (own c' e' p' (own c e p L)) := by
  unfold own; split <;> split <;> first | exact .refl _ | exact .swap ..

theorem mem_own {c e p : Nat} {b : Nat × Nat} (h : b ∈ L) : b ∈ own c e p L := by
  unfold own; split <;> first | exact h | exact List.mem_cons_of_mem _ h

theorem own_sub {c e p : Nat} {b : Nat × Nat} (h : b ∈ own c e p []) : b ∈ own c e p L := by
  unfold own at h ⊢; split <;> simp_all

theorem Kept.sub {L' : List (Nat × Nat)} {a : Nat} (hs : ∀ b ∈ L, b ∈ L') (h : Kept H L a) : Kept H L' a :=
  ⟨h.1, h.2.imp id fun ⟨b, hb, h⟩ => ⟨b, hs b hb, h⟩⟩

/-- 처음의 빈 `Vec` -/
theorem VecS.init {rv e : Nat} (h : World H fs m S L g) (h0 : sld32 S m x0 rv = 0) (h8 : sld32 S m x0 (rv + 8) = 0) :
    VecS H fs m S rv e 0 L g := by
  refine ⟨by rw [h0, own_zero]; exact h, h8, by omega, by rw [h0, Nat.zero_mul]; omega, fun hc => absurd h0 hc⟩

/-- 다른 곳만 바꾼 변화를 지나면 `Vec`은 머리도 내용도 그대로다. 나머지 블록은 `L'`로 바뀌어도 된다. -/
theorem VecS.keep {S' : store} {P : Nat → Prop} {L' : List (Nat × Nat)} {rv e n : Nat} (h : VecS H fs m S rv e n L g)
    (hw : World H fs m S' (own (sld32 S m x0 rv) e (sld32 S m x0 (rv + 4)) L') g) (he : Eff m S S' P) (hr : rv + 12 ≤ H.ta)
    (hP : ∀ a, Kept H (own (sld32 S m x0 rv) e (sld32 S m x0 (rv + 4)) []) a → (rv ≤ a ∧ a < rv + 12) ∨ H.lo ≤ a → P a) :
    VecS H fs m S' rv e n L' g ∧ sld32 S' m x0 rv = sld32 S m x0 rv ∧ sld32 S' m x0 (rv + 4) = sld32 S m x0 (rv + 4) ∧
      ∀ k, 4 * k ≤ n * e → wds S' m (sld32 S m x0 (rv + 4)) k = wds S m (sld32 S m x0 (rv + 4)) k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := H.h1; have := H.h2; have := h1.lo
  have hd : ∀ d, d ≤ 8 → sld32 S' m x0 (rv + d) = sld32 S m x0 (rv + d) := fun d hd =>
    he.ld _ (by omega) fun j hj => hP _ ⟨by unfold Meta; omega, .inl (by omega)⟩ (.inl (by omega))
  have e0 := hd 0 (by omega); have e4 := hd 4 (by omega); have e8 := hd 8 (by omega)
  rw [Nat.add_zero] at e0
  refine ⟨⟨by rw [e0, e4]; exact hw, by rw [e8]; exact h2, by rw [e0]; exact h3, by rw [e0]; exact h4, ?_⟩, e0, e4, fun k hk => ?_⟩
  · rw [e0, e4]; intro hc
    obtain ⟨a1, a2, a3⟩ := h5 hc
    exact ⟨a1, Nat.le_trans a2 he.len, a3⟩
  · by_cases hc : sld32 S m x0 rv = 0
    · have : n = 0 := by omega
      subst this
      have : k = 0 := by rw [Nat.zero_mul] at hk; omega
      subst this; rfl
    · obtain ⟨a1, a2, a3⟩ := h5 hc
      have := Nat.mul_le_mul_right e h3
      refine Eff.wds he (by omega) fun i hi => hP _ ⟨by unfold Meta; omega, .inr ⟨_, by rw [own_pos hc]; exact List.mem_cons_self .., ?_, ?_⟩⟩ (.inr (by omega))
      · dsimp only; omega
      · dsimp only; omega

theorem wsum_fin {S : store} {m : moduleinst} {p n M : Nat} {l : List Nat} (h : wds S m p n = l) :
    [val.CONST .I32 (.«%» (wsum S m p n % M))] = [val.CONST .I32 (.«%» (l.sum % M))] := by rw [wsum_eq, h]

end

macro_rules
  | `(tactic| wpe_inblk) => `(tactic| (with_reducible apply InBlk.own <;> wpe_rng))
macro_rules
  | `(tactic| wpe_takes) => `(tactic| (with_reducible apply Takes.own; omega))
macro_rules
  | `(tactic| wpe_norm_hook) => `(tactic| (try simp (disch := omega) only [own_pos, own_zero] at *))

/-! ## 목록 전체에 관한 마지막 목표: 합, `List.range`로 채운 내용 -/

open Lean Elab Tactic Meta in
/-- `wds … n = l`에서 `n`의 다른 꼴(`n = k + 1`, `n = 0`)이 가정에 있으면 목표를 그것으로 바꾼다 -/
elab "wpe_len" : tactic => withMainContext do
  let some (_, l, _) := (← instantiateMVars (← getMainTarget)).eq? | throwError "wpe_len"
  unless l.isAppOf ``wds do throwError "wpe_len"
  let tgt ← instantiateMVars (← getMainTarget)
  let isLen (e : Expr) : Bool := e == l.appArg! || (e.isFVar && tgt.containsFVar e.fvarId!)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let some rev := (if isLen a then some false else if isLen b then some true else none) | continue
    let k := if rev then a else b
    unless k.nat? == some 0 || k.rawNatLit? == some 0 || k.isAppOfArity ``HAdd.hAdd 6 do continue
    let r ← (← getMainGoal).rewrite tgt (mkFVar d.fvarId) rev
    replaceMainGoal [← (← getMainGoal).replaceTargetEq r.eNew r.eqProof]
    return
  throwError "wpe_len"

macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (rw [List.range_succ]; wpe_wds))
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (
      with_reducible apply wsum_fin
      (try wpe_len)
      (try simp (disch := wpe_mrng) only [wpe_ld])
      first | wpe_wds | (rw [List.range_succ]; wpe_wds)))

/-! ## 읽은 단어와 그 최대·최소의 범위 -/

theorem sld32_bw {X : store} {m : moduleinst} (hb : BW X m x0) (a : Nat) : sld32 X m x0 a < 2 ^ 32 := by
  have h1 : ∀ b ∈ ((smbytes X m x0).drop a).take 4, bval b < 256 :=
    fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact Nat.lt_of_lt_of_le (ldv_lt _ h1) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

macro "wpe_small" : tactic => `(tactic| (
  first
    | refine wfL_cons (ciwf ?_) wfL_nil
    | refine val.wf.CONST (u32wf _ ?_)
    | skip
  repeat' first
    | with_reducible apply Nat.max_lt.mpr
    | with_reducible apply And.intro
  all_goals first
    | (with_reducible exact sld32_bw (by with_reducible assumption) _)
    | (with_reducible assumption)
    | omega))
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (wpe_small))

theorem ret_i32 {a b : Nat} (h : a = b) : [val.CONST .I32 (.«%» a)] = [val.CONST .I32 (.«%» b)] := by rw [h]
theorem ret_i64 {a b : Nat} (h : a = b) : [val.CONST .I64 (.«%» a)] = [val.CONST .I64 (.«%» b)] := by rw [h]
/-- 곱과 합의 순서만 다른 결과 -/
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (
      first | with_reducible apply ret_i32 | with_reducible apply ret_i64
      first | ac_rfl | (simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done)))

/-- 표준이 여러 결과를 허용하는 연산의 결과: `∃ nd r, r ∈ 허용된 것들 ∧ vs = [r]` -/
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (
      -- `∃` 꼴만: 다른 목표(크기 비교 등)에 시도하면 정의를 펴다 재귀 상한에 걸린다
      wpe_is_exists'
      first
        | exact ⟨‹«$ND.Impl»›, _, by assumption, rfl⟩
        | exact ⟨_, by assumption, rfl⟩
        | exact ⟨‹«$ND.Impl»›, by with_reducible assumption⟩))

open Lean Elab Tactic Meta in
/-- 힌트 없는 루프가 있었으면 불변식과 감소량을 추론해 넣는다 -/
elab "wpe_solve_loops" : tactic => do
  unless (← autoLoops.get' #[]).isEmpty do evalTactic (← `(tactic| wpe_solve))

/-- 힙을 쓰는 함수의 본문: 실행하고, 갈래를 정리하고, 사후조건을 조각마다 닫는다 -/
macro "wpe_run" : tactic => `(tactic| (wpe; wpe_solve_loops; all_goals wpe_cases; all_goals wpe_fin))

end Jeongbon.Lib
