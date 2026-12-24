import Jeongbon.Rules.OneStore
import Jeongbon.Logic.OneStep

/-!
# 원자 명령의 한 스텝 (무신뢰, design.md 8.6·8.8)

원자 읽기·쓰기·읽기-수정-쓰기·비교-교환이 redex 자리에서 하는 일을 `OneS`로 적는다. 폭은 `k`바이트이고
타입 `t`(i32, i64)와 줄인 폭(8, 16, 32비트)에 대해 한꺼번에 증명한다.
- 혼자 쥔 칸이면 순차 규칙(`wp_atom_*`)이 된다.
- 불변식의 칸이면 스레드 규칙(`Logic/AtomRule.lean`)이 된다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

/-- 정수 타입 `t`의 수 `v` -/
def cn : (t : Inn) → Nat → num_ (Inn.to_numtype t)
  | .I32, v => uN.«%» v
  | .I64, v => uN.«%» v

/-- 정수 타입 `t`의 값의 수 -/
def nv : (t : Inn) → num_ (Inn.to_numtype t) → Nat
  | .I32, c => uval (N := 32) c
  | .I64, c => uval (N := 64) c

/-- 비트 폭 -/
def wd : Inn → Nat
  | .I32 => 32
  | .I64 => 64

/-- 원자 연산의 결과 -/
def aop (t : Inn) (op : atomicop) (a b : Nat) : Nat :=
  ((«$atomicop_» (wd t) op (uN.«%» a) (uN.«%» b)).map uval).getD 0

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 피연산자 `ops` 뒤 명령 하나의 한 스텝 -/
theorem one_ops {S : store} {g : frame} {V0 ops : List instr} {i : instr} {Ψ : store → List instr → Prop} (hS : store.wf S)
    (hg : frame.wf g) (hVa : AllVal (V0 ++ ops)) (hV : WfL (V0 ++ ops)) (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF)
    (hwi : instr.wf i)
    (hstep : ∃ S' r, Step (.«%;%» (.«%;%» S g) (ops ++ [i])) (.«%;%» (.«%;%» S' g) r) ∧ store.wf S' ∧ WfL r)
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» (.«%;%» S g) (V2 ++ [i])) (.«%;%» z' l'') → V2.length = ops.length ∧
      (V2 = ops → ∃ S', z' = .«%;%» S' g ∧ Ψ S' l'')) :
    OneS S g ((V0 ++ ops) ++ [i]) (fun S' r => ∃ r0, r = V0 ++ r0 ∧ Ψ S' r0) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  refine ⟨⟨V0 ++ ops, i, [], rfl, hVa, hi, hT, hR⟩, ?_, fun z' r hs => ?_⟩
  · obtain ⟨S', r, hs, hS', hr⟩ := hstep
    obtain ⟨vals, e, hvals⟩ := vals_of_allVal (allVal_append.mp hVa).1 (wfL_append.mp hV).1
    refine ⟨S', V0 ++ r, ?_, hS', wfL_append.mpr ⟨(wfL_append.mp hV).1, hr⟩⟩
    have := step_ctxt (is1 := []) hz hvals (wfL_append.mpr ⟨(wfL_append.mp hV).2, wf_one hwi⟩) (by simp) (.«%;%» hS' hg) hr hs
    rw [e]; simpa using this
  · obtain ⟨W, V2, l'', hWV, rfl, hb⟩ := step_inv hVa hi hT hR hs
    obtain ⟨hl, h⟩ := hinv V2 z' l'' hb
    obtain ⟨h2, h3⟩ := List.append_inj' hWV (by omega)
    obtain ⟨S', e, h4⟩ := h h3.symm
    exact ⟨S', e, l'', by rw [h2], h4⟩

/-- 정렬이 맞다 -/
theorem al_inv {n o k : Nat} {q : Nat → Bool} (h : (((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 =>
    natMod (n + o) v3) >>= fun v4 => some (q v4)) = some true) (hk : 0 < k) : q ((n + o) % k) = true := by
  rw [rat_div8] at h
  simpa [bind, Option.bind, rat_toNat, natMod, show k ≠ 0 by omega] using h

theorem al_intro {n o k : Nat} {q : Nat → Bool} (hk : 0 < k) (h : q ((n + o) % k) = true) : (((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 =>
    natMod (n + o) v3) >>= fun v4 => some (q v4)) = some true := by
  rw [rat_div8]
  simpa [bind, Option.bind, rat_toNat, natMod, show k ≠ 0 by omega] using h

/-- 원자 접근의 trap 조건은 범위 밖이거나 정렬이 안 맞는 것이다 -/
theorem atrap_inv {z : state} {x : idx} {n o k : Nat} (hk : 0 < k) (hal : (n + o) % k = 0) (hb : n + o + k ≤ (mbytes z x).length)
    (h : (((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v5 => some (((n + o : Nat) : Rat) + v5)) >>=
      fun v6 => (((((«$mem» z x) >>= fun v1 => some v1.BYTES) >>= fun v2 => some (List.length v2)) >>= fun v3 =>
        some ((v3 : Nat) : Rat)) >>= fun v4 => some v4) >>= fun v7 => some (decide (v6 > v7))) >>= fun v12 =>
      (((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 => natMod (n + o) v3) >>=
        fun v4 => some (decide (v4 ≠ (0 : Nat)))) >>= fun v13 => some (v12 || v13)) = some true) : False := by
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  rw [rat_div8] at h
  simp only [hm, bind, Option.bind, rat_toNat, natMod, show k ≠ 0 by omega, ne_eq, not_false_eq_true, ite_true, hal, decide_false, not_true_eq_false,
    Bool.or_false, Option.some.injEq, decide_eq_true_eq] at h
  rw [← Rat.natCast_add, gt_iff_lt, Rat.natCast_lt_natCast, hB] at h
  omega

theorem le_intro {z : state} {x : idx} {n o k : Nat} (hk : 0 < k) (hb : n + o + k ≤ (mbytes z x).length) :
    ((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v5 => some (((n + o : Nat) : Rat) + v5)) >>=
      fun v6 => (((((«$mem» z x) >>= fun v1 => some v1.BYTES) >>= fun v2 => some (List.length v2)) >>= fun v3 =>
        some ((v3 : Nat) : Rat)) >>= fun v4 => some v4) >>= fun v7 => some (decide (v6 ≤ v7))) = some true := by
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  rw [rat_div8]
  simp only [hm, bind, Option.bind, Option.some.injEq, decide_eq_true_eq]
  rw [← Rat.natCast_add, Rat.natCast_le_natCast, hB]; exact hb

/-- 폭과 피연산자의 조건 -/
structure AtOk (S : store) (g : frame) (t : Inn) (so : Option sz) (x : memidx) (ao : memarg) (k n : Nat) : Prop where
  n32 : n < 2 ^ 32
  sz : «$atomsize» (Inn.to_numtype t) so = 8 * k
  pos : 0 < k
  le : 8 * k ≤ wd t
  al : (n + uval ao.OFFSET) % k = 0
  bd : n + uval ao.OFFSET + k ≤ (smbytes S g.MODULE x).length

/-- 읽는 바이트 -/
def abs (S : store) (g : frame) (x : memidx) (ao : memarg) (k n : Nat) : List byte :=
  ((smbytes S g.MODULE x).drop (n + uval ao.OFFSET)).take k

variable {S : store} {g : frame} {t : Inn} {so : Option sz} {x : memidx} {ao : memarg} {k n : Nat}

theorem abs_len (h : AtOk S g t so x ao k n) : (abs S g x ao k n).length = k := by
  have := h.bd; simp [abs]; omega

theorem abs_lt (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) : ∀ b ∈ abs S g x ao k n, bval b < 256 := by
  intro b hb
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  have h1 := h.bd; have h2 := h.pos
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := .«%;%» S g) (x := x) (by rw [mbytes_mk]; omega)
  refine mem_bytes_lt hz hm b ?_
  rw [hB, mbytes_mk]; exact List.mem_of_mem_drop (List.mem_of_mem_take hb)

theorem abs_slice (h : AtOk S g t so x ao k n) : ∃ mi, «$mem» (.«%;%» S g) x = some mi ∧
    listSlice mi.BYTES (n + uval ao.OFFSET) k = some (abs S g x ao k n) := by
  have h1 := h.bd; have h2 := h.pos
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := .«%;%» S g) (x := x) (by rw [mbytes_mk]; omega)
  refine ⟨mi, hm, ?_⟩
  rw [hB, mbytes_mk, slice_some h1]; rfl

theorem at_with (h : AtOk S g t so x ao k n) {bs : List byte} (hl : bs.length = k) :
    «$with_mem» (.«%;%» S g) x (n + uval ao.OFFSET) k bs = some (.«%;%» (smemSet S g.MODULE x (n + uval ao.OFFSET) bs) g) := by
  have h1 := h.bd; have h2 := h.pos
  have := with_mem_eq (z := .«%;%» S g) (x := x) (ea := n + uval ao.OFFSET) (bs := bs) (by omega) (by rw [mbytes_mk]; omega)
  rw [hl] at this; exact this

theorem at_wf (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) {bs : List byte} (hl : bs.length = k)
    (hb : ∀ b ∈ bs, bval b < 256) : store.wf (smemSet S g.MODULE x (n + uval ao.OFFSET) bs) := by
  have h1 := h.bd
  have := memSet_wf (z := .«%;%» S g) (x := x) (ea := n + uval ao.OFFSET) (.«%;%» hS hg) hb (by rw [hl, mbytes_mk]; exact h1)
  cases this; assumption

theorem cn_wf {v : Nat} (h : v < 2 ^ wd t) : num_.wf (Inn.to_numtype t) (cn t v) := by
  cases t
  · exact u32wf _ h
  · exact u64wf _ h

theorem ldv_wd (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) : ldv (abs S g x ao k n) < 2 ^ wd t := by
  have h1 := ldv_lt _ (abs_lt hS hg h)
  rw [abs_len h, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h.le)

theorem ext_cn {N : Nat} (hv : k ≤ N / 8) (bs : List byte) (hl : bs.length = k) (hb : ∀ b ∈ bs, bval b < 256) (hN : 8 * k ≤ N) :
    «$extend__» (8 * k) N .U (uN.«%» (ldv bs)) = uN.«%» (ldv bs) := by
  have h1 := ldv_lt _ hb
  rw [hl, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul] at h1
  simp only [«$extend__», mkuN, uval]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hN))]

theorem at_ops_wf {n : Nat} {i : instr} {l : List instr} (hn : n < 2 ^ 32) (hi : instr.wf i) (hl : WfL l) :
    ∀ v ∈ instr.CONST .I32 (uN.«%» n) :: (l ++ [i]), instr.wf v := by
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact instr.wf.CONST (u32wf _ hn)
  · rcases List.mem_append.1 hv with hv | hv
    · exact hl v hv
    · simp at hv; subst hv; exact hi

/-- 원자 읽기 -/
theorem one_aload (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) (hwi : instr.wf (.«ATOMIC.LOAD» t so x ao))
    {V0 : List instr} (hVa : AllVal V0) (hV : WfL V0) :
    OneS S g ((V0 ++ [.CONST .I32 (uN.«%» n)]) ++ [.«ATOMIC.LOAD» t so x ao])
      (fun S' r => ∃ r0, r = V0 ++ r0 ∧ S' = S ∧ r0 = [.CONST (Inn.to_numtype t) (cn t (ldv (abs S g x ao k n)))]) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨hso, hx, hao⟩ : (∀ v, so = some v → sz.wf v) ∧ idx.wf x ∧ memarg.wf ao := by cases hwi; exact ⟨‹_›, ‹_›, ‹_›⟩
  obtain ⟨mi, hm, hs⟩ := abs_slice h
  have hlen := abs_len h
  have hlt := abs_lt hS hg h
  have hc := cn_wf (ldv_wd hS hg h)
  have hcw : iN.wf (8 * k) (uN.«%» (ldv (abs S g x ao k n))) := iN_wf (by have := ldv_lt _ hlt; rwa [hlen] at this)
  have hib : «$ibytes_» (8 * k) (uN.«%» (ldv (abs S g x ao k n))) = abs S g x ao k n := ibytes_ldv hlen hlt
  have hcn : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ h.n32
  refine one_ops hS hg (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩) (wfL_append.mpr ⟨hV, wf_one (.CONST hcn)⟩) rfl (by simp) (by simp) hwi
    ⟨S, _, ?_, hS, wf_one (.CONST hc)⟩ ?_
  · have hw1 := at_ops_wf (l := []) h.n32 hwi (by simp [WfL])
    have hw2 : ∀ v ∈ [instr.CONST (Inn.to_numtype t) (cn t (ldv (abs S g x ao k n)))], instr.wf v := wf_one (.CONST hc)
    cases t with
    | I32 =>
      have he := ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
      refine «Base.ATOMIC.LOAD.sound» (cast (congrArg (fun c => «Base.ATOMIC.LOAD» _ (.«%;%» _ [.CONST .I32 c])) he)
        (.«r_atomic.load-val_I32_I32» (c := uN.«%» (ldv (abs S g x ao k n))) hz hcn hso hx hao hcw (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
          (by rw [hib]; exact slice_intro hm hs) hz hw1 (by show ∀ v ∈ [instr.CONST .I32 («$extend__» (8 * k) 32 .U _)], _; rw [he]; exact hw2)))
    | I64 =>
      have he := ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
      refine «Base.ATOMIC.LOAD.sound» (cast (congrArg (fun c => «Base.ATOMIC.LOAD» _ (.«%;%» _ [.CONST .I64 c])) he)
        (.«r_atomic.load-val_I32_I64» (c := uN.«%» (ldv (abs S g x ao k n))) hz hcn hso hx hao hcw (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
          (by rw [hib]; exact slice_intro hm hs) hz hw1 (by show ∀ v ∈ [instr.CONST .I64 («$extend__» (8 * k) 64 .U _)], _; rw [he]; exact hw2)))
  · intro V2 z' l'' hb
    change «Base.ATOMIC.LOAD» _ _ at hb
    generalize hc : config.«%;%» (.«%;%» S g) (V2 ++ [_]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb
    all_goals (injection hc' with e3 e4; injection hc with e1 e2; subst e1 e3 e4
               obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
               cases hl)
    all_goals (refine ⟨rfl, fun hv => ?_⟩; try (simp at hv; done))
    all_goals
      have hN : _ = «$atomsize» _ so := of_decide_eq_true ‹decide (_ = «$atomsize» _ so) = true›
      rw [h.sz] at hN; subst hN
      have hv := (List.cons.inj hv).1
      cases hv
    · exact (atrap_inv (z := .«%;%» S g) h.pos h.al (by rw [mbytes_mk]; exact h.bd) ‹_›).elim
    all_goals
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) ‹_›
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj ‹iN.wf (8 * k) _› (Option.some.inj hs').symm
      subst h9
      refine ⟨S, rfl, rfl, ?_⟩
    · exact congrArg (fun c => [instr.CONST .I32 c]) (ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)
    · exact congrArg (fun c => [instr.CONST .I64 c]) (ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)

/-! ## 쓰기 -/

theorem wmr_intro {z z' : state} {x : idx} {n o k : Nat} {bs : List byte} {r : List instr}
    (h : «$with_mem» z x (n + o) k bs = some z') :
    ((((((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 => some v3) >>=
      fun v4 => «$with_mem» z x (n + o) v4 bs) >>= fun v5 => some v5) >>= fun v6 =>
        some (@config.«%;%» v6 r)) >>= fun v7 => some v7) = some (.«%;%» z' r) := by
  rw [rat_div8]; simp [bind, Option.bind, rat_toNat, h]

theorem wmr_inv {z z' : state} {x : idx} {n o k : Nat} {bs : List byte} {r l'' : List instr}
    (h : ((((((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 => some v3) >>=
      fun v4 => «$with_mem» z x (n + o) v4 bs) >>= fun v5 => some v5) >>= fun v6 =>
        some (@config.«%;%» v6 r)) >>= fun v7 => some v7) = some (.«%;%» z' l'')) :
    l'' = r ∧ «$with_mem» z x (n + o) k bs = some z' := by
  rw [rat_div8] at h
  simp only [bind, Option.bind, rat_toNat] at h
  cases hw : «$with_mem» z x (n + o) k bs with
  | none => simp [hw] at h
  | some z2 =>
    simp only [hw, Option.some.injEq, config.«%;%».injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem uv_cn {c : num_ (Inn.to_numtype t)} : cn t (nv t c) = c := by cases t <;> cases c <;> rfl

/-- 원자 쓰기 -/
theorem one_astore (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) (hwi : instr.wf (.«ATOMIC.STORE» t so x ao))
    {v : Nat} (hv : v < 2 ^ wd t) {V0 : List instr} (hVa : AllVal V0) (hV : WfL V0) :
    OneS S g ((V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t v)]) ++ [.«ATOMIC.STORE» t so x ao])
      (fun S' r => ∃ r0, r = V0 ++ r0 ∧ S' = smemSet S g.MODULE x (n + uval ao.OFFSET) (leb k v) ∧ r0 = []) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨hso, hx, hao⟩ : (∀ v, so = some v → sz.wf v) ∧ idx.wf x ∧ memarg.wf ao := by cases hwi; exact ⟨‹_›, ‹_›, ‹_›⟩
  have hcn : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ h.n32
  have hcv := cn_wf (t := t) hv
  have hw := at_with h (leb_length k v)
  have hS' := at_wf hS hg h (leb_length k v) (bytes_wf_leb k v)
  refine one_ops hS hg (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩) (wfL_append.mpr ⟨hV, by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact .CONST hcn
    · exact .CONST hcv⟩) rfl (by simp) (by simp) hwi ⟨_, [], ?_, hS', by simp [WfL]⟩ ?_
  · cases t with
    | I32 =>
      exact «Base.ATOMIC.STORE.sound» (.«s_atomic.store-val_I32_I32» («b*» := leb k v) (wmr_intro hw) hz hcn hcv hso hx hao (leb_wf _ _)
        (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
        (le_intro h.pos (by rw [mbytes_mk]; exact h.bd)) (by simp only [decide_eq_true_eq]; exact (wrap_bytes (M := 32) (uN.«%» v)).symm))
    | I64 =>
      exact «Base.ATOMIC.STORE.sound» (.«s_atomic.store-val_I32_I64» («b*» := leb k v) (wmr_intro hw) hz hcn hcv hso hx hao (leb_wf _ _)
        (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
        (le_intro h.pos (by rw [mbytes_mk]; exact h.bd)) (by simp only [decide_eq_true_eq]; exact (wrap_bytes (M := 64) (uN.«%» v)).symm))
  · intro V2 z' l'' hb
    change «Base.ATOMIC.STORE» _ _ at hb
    generalize hc : config.«%;%» (.«%;%» S g) (V2 ++ [_]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb
    all_goals (injection hc with e1 e2; subst e1
               obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
               cases hl)
    all_goals (refine ⟨rfl, fun hv => ?_⟩; have hv1 := (List.cons.inj hv).1; have hv2 := (List.cons.inj (List.cons.inj hv).2).1
               first | (cases hv1; done) | skip)
    all_goals
      have hN : _ = «$atomsize» _ so := of_decide_eq_true ‹decide (_ = «$atomsize» _ so) = true›
      rw [h.sz] at hN; subst hN
      cases hv1; cases hv2
    all_goals first | exact (atrap_inv (z := .«%;%» S g) h.pos h.al (by rw [mbytes_mk]; exact h.bd) ‹_›).elim | skip
    all_goals
      subst hc'
      rename_i hbs hwm
      simp only [decide_eq_true_eq] at hbs
      subst hbs
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
    · rw [show «$ibytes_» (8 * k) («$wrap__» («$size» (Inn.to_numtype .I32)) (8 * k) (cn .I32 v)) = leb k v from wrap_bytes (M := 32) (uN.«%» v)] at hw'
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, rfl⟩
    · rw [show «$ibytes_» (8 * k) («$wrap__» («$size» (Inn.to_numtype .I64)) (8 * k) (cn .I64 v)) = leb k v from wrap_bytes (M := 64) (uN.«%» v)] at hw'
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, rfl⟩


/-! ## 읽기-수정-쓰기와 비교-교환 -/

theorem isub_some {N a b : Nat} (hb : b < 2 ^ N) : ∃ c, «$isub_» N (uN.«%» a) (uN.«%» b) = some c := by
  simp only [«$isub_», intMod, bind, Option.bind, uN.«%».ok?]
  have h0 : 0 < 2 ^ N := Nat.pow_pos (by decide)
  generalize 2 ^ N = M at *
  have e1 : (((M + a : Nat) : Int) - ((b : Nat) : Int)) = ((M + a - b : Nat) : Int) := (Int.ofNat_sub (by omega)).symm
  have e4 : (((M + a - b : Nat) : Int).tmod (M : Int)) = (((M + a - b) % M : Nat) : Int) := (Int.ofNat_tmod _ _).symm
  have h1 : (M : Int) ≠ 0 := by omega
  have hl := Nat.mod_lt (M + a - b) h0
  rw [e1, e4]
  generalize (M + a - b) % M = r at hl ⊢
  have hl : r ≤ M - 1 := by omega
  have h4 : (0 : Int) ≤ (M : Int) - ((1 : Nat) : Int) := by omega
  have h5 : ((M : Int) - ((1 : Nat) : Int)).toNat = M - 1 := by omega
  refine ⟨uN.«%» r, ?_⟩
  simp only [h1, ne_eq, not_false_eq_true, ite_true, intToNat, Int.natCast_nonneg, Int.toNat_natCast, h4, h5, hl, decide_true, ge_iff_le, Nat.zero_le, Bool.and_self]

theorem aop_ok (t : Inn) (op : atomicop) (a : Nat) {b : Nat} (hb : b < 2 ^ wd t) :
    «$atomicop_» (wd t) op (uN.«%» a) (uN.«%» b) = some (uN.«%» (aop t op a b)) := by
  have h : ∃ c, «$atomicop_» (wd t) op (uN.«%» a) (uN.«%» b) = some c := by
    cases op
    · cases t
      · have : (a + b) % 4294967296 ≤ 4294967295 := by omega
        exact ⟨uN.«%» ((a + b) % 2 ^ 32), by
          simp [«$atomicop_», «$iadd_», natMod, uN.«%».ok?, intToNat, wd, Option.bind, this]⟩
      · have : (a + b) % 18446744073709551616 ≤ 18446744073709551615 := by omega
        exact ⟨uN.«%» ((a + b) % 2 ^ 64), by
          simp [«$atomicop_», «$iadd_», natMod, uN.«%».ok?, intToNat, wd, Option.bind, this]⟩
    · obtain ⟨c, h⟩ := isub_some (N := wd t) (a := a) hb; exact ⟨c, by simp [«$atomicop_», h, bind, Option.bind]⟩
    all_goals exact ⟨_, rfl⟩
  obtain ⟨c, h⟩ := h
  simp only [aop, h, Option.map_some, Option.getD_some]
  cases c; rfl

/-- 읽어서 고쳐 쓰기 -/
theorem one_armw (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) {op : atomicop} (hwi : instr.wf (.«ATOMIC.RMW» t so op x ao))
    {v : Nat} (hv : v < 2 ^ wd t) {V0 : List instr} (hVa : AllVal V0) (hV : WfL V0) :
    OneS S g ((V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t v)]) ++ [.«ATOMIC.RMW» t so op x ao])
      (fun S' r => ∃ r0, r = V0 ++ r0 ∧ S' = smemSet S g.MODULE x (n + uval ao.OFFSET) (leb k (aop t op (ldv (abs S g x ao k n)) v)) ∧
        r0 = [.CONST (Inn.to_numtype t) (cn t (ldv (abs S g x ao k n)))]) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨hso, hx, hao⟩ : (∀ v, so = some v → sz.wf v) ∧ idx.wf x ∧ memarg.wf ao := by cases hwi; exact ⟨‹_›, ‹_›, ‹_›⟩
  have hcn : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ h.n32
  have hcv := cn_wf (t := t) hv
  obtain ⟨mi, hm, hs⟩ := abs_slice h
  have hlen := abs_len h
  have hlt := abs_lt hS hg h
  have hc := cn_wf (ldv_wd hS hg h)
  have hcw : iN.wf (8 * k) (uN.«%» (ldv (abs S g x ao k n))) := iN_wf (by have := ldv_lt _ hlt; rwa [hlen] at this)
  have hib : «$ibytes_» (8 * k) (uN.«%» (ldv (abs S g x ao k n))) = abs S g x ao k n := ibytes_ldv hlen hlt
  have hw := at_with h (leb_length k (aop t op (ldv (abs S g x ao k n)) v))
  have hS' := at_wf hS hg h (leb_length k (aop t op (ldv (abs S g x ao k n)) v)) (bytes_wf_leb k _)
  have ha := aop_ok t op (ldv (abs S g x ao k n)) hv
  refine one_ops hS hg (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩) (wfL_append.mpr ⟨hV, by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact .CONST hcn
    · exact .CONST hcv⟩) rfl (by simp) (by simp) hwi ⟨_, [.CONST (Inn.to_numtype t) (cn t (ldv (abs S g x ao k n)))], ?_, hS', wf_one (.CONST hc)⟩ ?_
  · cases t with
    | I32 =>
      have he := ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
      refine «Base.ATOMIC.RMW.sound» (.«s_atomic.rmw-val_I32_I32» («b*» := leb k _) (c_r := uN.«%» (ldv (abs S g x ao k n))) (wmr_intro hw) hz hcn hcv hso hx hao (leb_wf _ _) hc hcw
        (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
        (by rw [hib]; exact slice_intro hm hs) (by simp only [decide_eq_true_eq]; exact he.symm) ?_)
      rw [show «$atomicop_» («$size» (Inn.to_numtype .I32)) op (cn .I32 (ldv (abs S g x ao k n))) (cn .I32 v) = _ from ha]
      simp only [bind, Option.bind, Option.some.injEq, decide_eq_true_eq]
      exact (wrap_bytes (M := 32) (uN.«%» _)).symm
    | I64 =>
      have he := ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
      refine «Base.ATOMIC.RMW.sound» (.«s_atomic.rmw-val_I32_I64» («b*» := leb k _) (c_r := uN.«%» (ldv (abs S g x ao k n))) (wmr_intro hw) hz hcn hcv hso hx hao (leb_wf _ _) hc hcw
        (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
        (by rw [hib]; exact slice_intro hm hs) (by simp only [decide_eq_true_eq]; exact he.symm) ?_)
      rw [show «$atomicop_» («$size» (Inn.to_numtype .I64)) op (cn .I64 (ldv (abs S g x ao k n))) (cn .I64 v) = _ from ha]
      simp only [bind, Option.bind, Option.some.injEq, decide_eq_true_eq]
      exact (wrap_bytes (M := 64) (uN.«%» _)).symm
  · intro V2 z' l'' hb
    change «Base.ATOMIC.RMW» _ _ at hb
    generalize hc : config.«%;%» (.«%;%» S g) (V2 ++ [_]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb
    all_goals (injection hc with e1 e2; subst e1
               obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
               cases hl)
    all_goals (refine ⟨rfl, fun hv => ?_⟩; have hv1 := (List.cons.inj hv).1; have hv2 := (List.cons.inj (List.cons.inj hv).2).1
               first | (cases hv1; done) | skip)
    all_goals
      have hN : _ = «$atomsize» _ so := of_decide_eq_true ‹decide (_ = «$atomsize» _ so) = true›
      rw [h.sz] at hN; subst hN
      cases hv1; cases hv2
    all_goals first | exact (atrap_inv (z := .«%;%» S g) h.pos h.al (by rw [mbytes_mk]; exact h.bd) ‹_›).elim | skip
    all_goals subst hc'
    · rename_i bs c1 _ _ _ _ _ _ _ cr hcr h1 _ _ _ hsl _ hop hwm
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) hsl
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj hcr (Option.some.inj hs').symm
      subst h9
      simp only [decide_eq_true_eq] at h1
      have h1 : c1 = cn .I32 (ldv (abs S g x ao k n)) := h1.trans (ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)
      subst h1
      rw [show «$atomicop_» («$size» (Inn.to_numtype .I32)) op (cn .I32 (ldv (abs S g x ao k n))) (cn .I32 v) = _ from ha] at hop
      simp only [bind, Option.bind, Option.some.injEq, decide_eq_true_eq] at hop
      have hop : bs = leb k _ := hop.trans (wrap_bytes (M := 32) (uN.«%» _))
      subst hop
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, rfl⟩
    · rename_i bs c1 _ _ _ _ _ _ _ cr hcr h1 _ _ _ hsl _ hop hwm
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) hsl
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj hcr (Option.some.inj hs').symm
      subst h9
      simp only [decide_eq_true_eq] at h1
      have h1 : c1 = cn .I64 (ldv (abs S g x ao k n)) := h1.trans (ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)
      subst h1
      rw [show «$atomicop_» («$size» (Inn.to_numtype .I64)) op (cn .I64 (ldv (abs S g x ao k n))) (cn .I64 v) = _ from ha] at hop
      simp only [bind, Option.bind, Option.some.injEq, decide_eq_true_eq] at hop
      have hop : bs = leb k _ := hop.trans (wrap_bytes (M := 64) (uN.«%» _))
      subst hop
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, rfl⟩

theorem wrap_cn {M : Nat} (e : Nat) : «$wrap__» M (8 * k) (uN.«%» e) = uN.«%» (e % 2 ^ (8 * k)) := by
  simp [«$wrap__», mkuN, uval]

/-- 비교-교환이 메모리에 쓰는 바이트: 같으면 새 값, 다르면 읽은 바이트 그대로 -/
def casw (k e v : Nat) (bs : List byte) : List byte := if ldv bs = e % 2 ^ (8 * k) then leb k v else bs

/-- 비교-교환 -/
theorem one_acas (hS : store.wf S) (hg : frame.wf g) (h : AtOk S g t so x ao k n) (hwi : instr.wf (.«ATOMIC.CMPXCHG» t so x ao))
    {e v : Nat} (he : e < 2 ^ wd t) (hv : v < 2 ^ wd t) {V0 : List instr} (hVa : AllVal V0) (hV : WfL V0) :
    OneS S g ((V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)]) ++ [.«ATOMIC.CMPXCHG» t so x ao])
      (fun S' r => ∃ r0, r = V0 ++ r0 ∧ S' = smemSet S g.MODULE x (n + uval ao.OFFSET) (casw k e v (abs S g x ao k n)) ∧
        r0 = [.CONST (Inn.to_numtype t) (cn t (ldv (abs S g x ao k n)))]) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  obtain ⟨hso, hx, hao⟩ : (∀ v, so = some v → sz.wf v) ∧ idx.wf x ∧ memarg.wf ao := by cases hwi; exact ⟨‹_›, ‹_›, ‹_›⟩
  have hcn : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ h.n32
  have hcv := cn_wf (t := t) hv
  have hcw2 := cn_wf (t := t) he
  obtain ⟨mi, hm, hs⟩ := abs_slice h
  have hlen := abs_len h
  have hlt := abs_lt hS hg h
  have hc := cn_wf (ldv_wd hS hg h)
  have hcw : iN.wf (8 * k) (uN.«%» (ldv (abs S g x ao k n))) := iN_wf (by have := ldv_lt _ hlt; rwa [hlen] at this)
  have hib : «$ibytes_» (8 * k) (uN.«%» (ldv (abs S g x ao k n))) = abs S g x ao k n := ibytes_ldv hlen hlt
  have hcl : (casw k e v (abs S g x ao k n)).length = k := by unfold casw; split <;> first | exact leb_length _ _ | exact hlen
  have hcb : ∀ b ∈ casw k e v (abs S g x ao k n), bval b < 256 := by unfold casw; split <;> first | exact bytes_wf_leb _ _ | exact hlt
  have hw := at_with h hcl
  have hS' := at_wf hS hg h hcl hcb
  refine one_ops hS hg (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩) (wfL_append.mpr ⟨hV, by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
    · exact .CONST hcn
    · exact .CONST hcw2
    · exact .CONST hcv⟩) rfl (by simp) (by simp) hwi ⟨_, [.CONST (Inn.to_numtype t) (cn t (ldv (abs S g x ao k n)))], ?_, hS', wf_one (.CONST hc)⟩ ?_
  · clear hS' hcl hcb
    unfold casw at hw ⊢
    cases t with
    | I32 =>
     by_cases hq : ldv (abs S g x ao k n) = e % 2 ^ (8 * k)
     · rw [ite_eq_left hq] at hw ⊢
       have he := ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
       have hx3 := «Base.ATOMIC.CMPXCHG.sound» (.«s_atomic.cmpxchg-eq_I32_I32» («b*» := leb k v) (c_r := uN.«%» (ldv (abs S g x ao k n))) (wmr_intro hw) hz hcn hcw2 hcv hso hx hao (leb_wf _ _) hcw
         (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
         (by rw [hib]; exact slice_intro hm hs) (by simp only [ne_eq, decide_eq_true_eq]; rw [show «$wrap__» («$size» (Inn.to_numtype .I32)) (8 * k) (cn .I32 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 32) e]; rw [hq])
         (by simp only [decide_eq_true_eq]; exact (wrap_bytes (M := 32) (uN.«%» v)).symm))
       rw [show «$extend__» (8 * k) («$size» (Inn.to_numtype .I32)) .U (uN.«%» (ldv (abs S g x ao k n))) = cn .I32 (ldv (abs S g x ao k n)) from he] at hx3
       exact hx3
     · rw [ite_eq_right hq] at hw ⊢
       have he := ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
       have hx3 := «Base.ATOMIC.CMPXCHG.sound» (.«s_atomic.cmpxchg-ne_I32_I32» («b*» := abs S g x ao k n) (c_r := uN.«%» (ldv (abs S g x ao k n))) (wmr_intro hw) hz hcn hcw2 hcv hso hx hao (fun b hb => byte_wf_of (hlt b hb)) hcw
         (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
         (by rw [hib]; exact slice_intro hm hs) (by simp only [ne_eq, decide_eq_true_eq]; rw [show «$wrap__» («$size» (Inn.to_numtype .I32)) (8 * k) (cn .I32 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 32) e]; exact fun hh => hq (by injection hh))
         (by simp only [decide_eq_true_eq]; exact hib.symm))
       rw [show «$extend__» (8 * k) («$size» (Inn.to_numtype .I32)) .U (uN.«%» (ldv (abs S g x ao k n))) = cn .I32 (ldv (abs S g x ao k n)) from he] at hx3
       exact hx3
    | I64 =>
     by_cases hq : ldv (abs S g x ao k n) = e % 2 ^ (8 * k)
     · rw [ite_eq_left hq] at hw ⊢
       have he := ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
       have hx3 := «Base.ATOMIC.CMPXCHG.sound» (.«s_atomic.cmpxchg-eq_I32_I64» («b*» := leb k v) (c_r := uN.«%» (ldv (abs S g x ao k n))) (wmr_intro hw) hz hcn hcw2 hcv hso hx hao (leb_wf _ _) hcw
         (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
         (by rw [hib]; exact slice_intro hm hs) (by simp only [ne_eq, decide_eq_true_eq]; rw [show «$wrap__» («$size» (Inn.to_numtype .I64)) (8 * k) (cn .I64 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 64) e]; rw [hq])
         (by simp only [decide_eq_true_eq]; exact (wrap_bytes (M := 64) (uN.«%» v)).symm))
       rw [show «$extend__» (8 * k) («$size» (Inn.to_numtype .I64)) .U (uN.«%» (ldv (abs S g x ao k n))) = cn .I64 (ldv (abs S g x ao k n)) from he] at hx3
       exact hx3
     · rw [ite_eq_right hq] at hw ⊢
       have he := ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le
       have hx3 := «Base.ATOMIC.CMPXCHG.sound» (.«s_atomic.cmpxchg-ne_I32_I64» («b*» := abs S g x ao k n) (c_r := uN.«%» (ldv (abs S g x ao k n))) (wmr_intro hw) hz hcn hcw2 hcv hso hx hao (fun b hb => byte_wf_of (hlt b hb)) hcw
         (by simp only [decide_eq_true_eq]; exact h.sz.symm) (al_intro (q := fun v => decide (v = 0)) h.pos (decide_eq_true h.al))
         (by rw [hib]; exact slice_intro hm hs) (by simp only [ne_eq, decide_eq_true_eq]; rw [show «$wrap__» («$size» (Inn.to_numtype .I64)) (8 * k) (cn .I64 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 64) e]; exact fun hh => hq (by injection hh))
         (by simp only [decide_eq_true_eq]; exact hib.symm))
       rw [show «$extend__» (8 * k) («$size» (Inn.to_numtype .I64)) .U (uN.«%» (ldv (abs S g x ao k n))) = cn .I64 (ldv (abs S g x ao k n)) from he] at hx3
       exact hx3
  · clear hS' hcl hcb
    unfold casw at hw ⊢
    intro V2 z' l'' hb
    change «Base.ATOMIC.CMPXCHG» _ _ at hb
    generalize hc : config.«%;%» (.«%;%» S g) (V2 ++ [_]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb
    all_goals (injection hc with e1 e2; subst e1
               obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2)
               cases hl)
    all_goals (refine ⟨rfl, fun hv => ?_⟩; have hv1 := (List.cons.inj hv).1; have hv2 := (List.cons.inj (List.cons.inj hv).2).1
               have hv3 := (List.cons.inj (List.cons.inj (List.cons.inj hv).2).2).1
               first | (cases hv1; done) | skip)
    all_goals
      have hN : _ = «$atomsize» _ so := of_decide_eq_true ‹decide (_ = «$atomsize» _ so) = true›
      rw [h.sz] at hN; subst hN
      cases hv1; cases hv2; cases hv3
    all_goals first | exact (atrap_inv (z := .«%;%» S g) h.pos h.al (by rw [mbytes_mk]; exact h.bd) ‹_›).elim | skip
    all_goals subst hc'
    · rename_i bs _ _ _ _ _ _ cr hcr _ _ _ hsl _ h1 _ hbs hwm
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) hsl
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj hcr (Option.some.inj hs').symm
      subst h9
      simp only [ne_eq, decide_eq_true_eq] at h1 hbs
      rw [show «$wrap__» («$size» (Inn.to_numtype .I32)) (8 * k) (cn .I32 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 32) e] at h1
      have hbs : bs = leb k v := hbs.trans (wrap_bytes (M := 32) (uN.«%» v))
      subst hbs
      have heq : ldv (abs S g x ao k n) = e % 2 ^ (8 * k) := by injection h1
      rw [ite_eq_left heq] at hw ⊢
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, congrArg (fun c => [instr.CONST .I32 c]) (ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)⟩
    · rename_i bs _ _ _ _ _ _ cr hcr _ _ _ hsl _ h1 _ hbs hwm
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) hsl
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj hcr (Option.some.inj hs').symm
      subst h9
      simp only [ne_eq, decide_eq_true_eq] at h1 hbs
      rw [show «$wrap__» («$size» (Inn.to_numtype .I64)) (8 * k) (cn .I64 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 64) e] at h1
      have hbs : bs = leb k v := hbs.trans (wrap_bytes (M := 64) (uN.«%» v))
      subst hbs
      have heq : ldv (abs S g x ao k n) = e % 2 ^ (8 * k) := by injection h1
      rw [ite_eq_left heq] at hw ⊢
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, congrArg (fun c => [instr.CONST .I64 c]) (ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)⟩
    · rename_i bs _ _ _ _ _ _ cr hcr hbs _ _ _ hsl _ h1 _ hwm
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) hsl
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj hcr (Option.some.inj hs').symm
      subst h9
      simp only [ne_eq, decide_eq_true_eq] at h1 hbs
      rw [show «$wrap__» («$size» (Inn.to_numtype .I32)) (8 * k) (cn .I32 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 32) e] at h1
      have hbs : bs = abs S g x ao k n := hbs.trans hib
      subst hbs
      have heq : ¬ ldv (abs S g x ao k n) = e % 2 ^ (8 * k) := fun hh => h1 (by rw [hh])
      rw [ite_eq_right heq] at hw ⊢
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, congrArg (fun c => [instr.CONST .I32 c]) (ext_cn (N := 32) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)⟩
    · rename_i bs _ _ _ _ _ _ cr hcr hbs _ _ _ hsl _ h1 _ hwm
      obtain ⟨rfl, hw'⟩ := wmr_inv (o := uval ao.OFFSET) hwm
      obtain ⟨mi', hm', hs'⟩ := slice_inv (o := uval ao.OFFSET) hsl
      rw [hm] at hm'; cases hm'; rw [hs] at hs'
      have h9 := ibytes_inj hcr (Option.some.inj hs').symm
      subst h9
      simp only [ne_eq, decide_eq_true_eq] at h1 hbs
      rw [show «$wrap__» («$size» (Inn.to_numtype .I64)) (8 * k) (cn .I64 e) = uN.«%» (e % 2 ^ (8 * k)) from wrap_cn (M := 64) e] at h1
      have hbs : bs = abs S g x ao k n := hbs.trans hib
      subst hbs
      have heq : ¬ ldv (abs S g x ao k n) = e % 2 ^ (8 * k) := fun hh => h1 (by rw [hh])
      rw [ite_eq_right heq] at hw ⊢
      exact ⟨_, (Option.some.inj (hw'.symm.trans hw)), rfl, congrArg (fun c => [instr.CONST .I64 c]) (ext_cn (N := 64) (by have := h.le; simp only [wd] at this; omega) _ hlen hlt h.le)⟩

end
end Jeongbon.Rules
