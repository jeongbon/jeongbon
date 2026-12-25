import Jeongbon.Rules.ParFn
import Jeongbon.Rules.Word
import Jeongbon.Rules.Tab
import Jeongbon.Rules.InitMem
import Jeongbon.Elab.Tab
import Jeongbon.Rules.Room
import Jeongbon.Elab.Infer

/-!
# 스레드 증명 엘라보레이터 (무신뢰, design.md 8.6)

- `tw_go`: 다음 원자 명령(또는 함수 끝)까지 순차 실행기로 간다. 남는 목표는 `TW … (plug E [FRAME …])`이거나 함수 끝의 조건이다.
- 문맥에 있어야 하는 것: 껍질의 크기 `Fits E dp S.depth`, 바깥 프레임 `frame.wf f0`, 메모리 번호 `m.MEMS[0]? = some a`, 공유 `Shr S a`, 길이 `(smbytes S m x0).length = …`.
  쓰기를 지난 저장소에서는 저절로 옮겨진다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab Jeongbon.Lib
set_option linter.unusedSectionVars false

/-- 유령 상태가 필요 없는 모듈 -/
instance unitRA : RA Unit where
  op _ _ := ()
  unit := ()
  valid _ := True
  op_assoc _ _ _ := rfl
  op_comm _ _ := rfl
  unit_op _ := rfl
  valid_op _ _ _ := trivial
  valid_unit := trivial

/-- 메모리 `a`의 바이트 `[lo, hi)` -/
def rng (a lo hi : Nat) : Nat × Nat → Bool := fun c => decide (c.1 = a ∧ lo ≤ c.2 ∧ c.2 < hi)

@[simp] theorem rng_iff {a lo hi : Nat} {c : Nat × Nat} : rng a lo hi c = true ↔ c.1 = a ∧ lo ≤ c.2 ∧ c.2 < hi := by simp [rng]

theorem splice_len' (l : List byte) (ea : Nat) (bs : List byte) : (splice l ea bs).length = l.length := by
  unfold splice; split
  · simp; omega
  · rfl

@[simp] theorem shr_smemSet {S : store} {mi : moduleinst} {x : idx} {ea a : Nat} {bs : List byte} :
    Shr (smemSet S mi x ea bs) a ↔ Shr S a := by
  unfold smemSet
  cases mi.MEMS[uval x]? with
  | none => rfl
  | some b =>
    simp only
    cases hb : S.MEMS[b]? with
    | none => rfl
    | some m =>
      simp only [Shr, List.getElem?_set]
      by_cases e : b = a
      · subst e
        have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hb]; simp [this, isShared]
      · simp [e]

theorem sgSet_mems {S : store} {m : moduleinst} {x : idx} {v : val} : (sgSet S m x v).MEMS = S.MEMS := by unfold sgSet; split <;> (try split) <;> rfl
theorem stabSet_mems {S : store} {m : moduleinst} {x : idx} {ea : Nat} {rs : List ref} : (stabSet S m x ea rs).MEMS = S.MEMS := by unfold stabSet; split <;> (try split) <;> rfl
theorem stabPut_mems {S : store} {m : moduleinst} {x : idx} {t : tableinst} : (stabPut S m x t).MEMS = S.MEMS := by unfold stabPut; split <;> rfl
theorem sgrowt_mems {S : store} {m : moduleinst} {x : idx} {n : Nat} {v : ref} : (sgrowt S m x n v).MEMS = S.MEMS := by unfold sgrowt; split <;> (try exact stabPut_mems) <;> rfl
theorem selemDrop_mems {S : store} {m : moduleinst} {y : idx} : (selemDrop S m y).MEMS = S.MEMS := by unfold selemDrop; split <;> (try split) <;> rfl
theorem sdataDrop_mems {S : store} {m : moduleinst} {y : idx} : (sdataDrop S m y).MEMS = S.MEMS := by unfold sdataDrop; split <;> (try split) <;> rfl
@[simp] theorem shr_sgSet {S : store} {m : moduleinst} {x : idx} {v : val} {a : Nat} : Shr (sgSet S m x v) a ↔ Shr S a := by unfold Shr; rw [sgSet_mems]

theorem len_sgSet {S : store} {mi m : moduleinst} {x y : idx} {v : val} : (smbytes (sgSet S m y v) mi x).length = (smbytes S mi x).length := by
  unfold smbytes; rw [sgSet_mems]

theorem len_smemSet' {S : store} {mi : moduleinst} {x y : idx} {ea : Nat} {bs : List byte} :
    (smbytes (smemSet S mi x ea bs) mi y).length = (smbytes S mi y).length := by
  unfold smemSet smbytes
  cases hx : mi.MEMS[uval x]? with
  | none => rfl
  | some a =>
    simp only
    cases hb : S.MEMS[a]? with
    | none => rfl
    | some m =>
      cases hy : mi.MEMS[uval y]? with
      | none => rfl
      | some b =>
        simp only [List.getElem?_set]
        by_cases e : a = b
        · subst e
          have := (List.getElem?_eq_some_iff.mp hb).1
          rw [hb]; simpa [this] using splice_len' ..
        · simp [e]

/-- 데이터 세그먼트는 메모리와 전역 변수에 쓰는 것과 상관없다 -/
theorem sdbytes_datas {S S' : store} {m : moduleinst} {y : idx} (h : S'.DATAS = S.DATAS) : sdbytes S' m y = sdbytes S m y := by unfold sdbytes; rw [h]
theorem smemSet_datas {S : store} {mi : moduleinst} {x : idx} {ea : Nat} {bs : List byte} : (smemSet S mi x ea bs).DATAS = S.DATAS := by
  unfold smemSet; split <;> (try split) <;> rfl
theorem sgSet_datas {S : store} {m : moduleinst} {x : idx} {v : val} : (sgSet S m x v).DATAS = S.DATAS := by unfold sgSet; split <;> (try split) <;> rfl
theorem sdbytes_smemSet {S : store} {mi m : moduleinst} {x y : idx} {ea : Nat} {bs : List byte} : sdbytes (smemSet S mi x ea bs) m y = sdbytes S m y := sdbytes_datas smemSet_datas
theorem sdbytes_sgSet {S : store} {mi m : moduleinst} {x y : idx} {v : val} : sdbytes (sgSet S mi x v) m y = sdbytes S m y := sdbytes_datas sgSet_datas

theorem virt_smemSet {S : store} {mi : moduleinst} {x : idx} {ea a : Nat} {bs : List byte} (hx : mi.MEMS[uval x]? = some a) (hsh : Shr S a) :
    Virt S (smemSet S mi x ea bs) := by
  unfold smemSet
  rw [hx]
  simp only
  cases hb : S.MEMS[a]? with
  | none => exact virt_refl _
  | some m =>
    refine ⟨rfl, by simp, fun b mb ms h1 h2 => ?_⟩
    simp only [List.getElem?_set] at h2
    by_cases e : a = b
    · subst e
      have h3 := (List.getElem?_eq_some_iff.mp hb).1
      simp only [ite_true, h3, Option.some.injEq] at h2
      rw [hb] at h1; cases h1; subst h2
      refine ⟨rfl, (splice_len' ..).symm, fun h => ?_⟩
      unfold Shr at hsh; rw [hb] at hsh; simp [h] at hsh
    · simp only [e, ite_false] at h2; rw [h1] at h2; cases h2; exact ⟨rfl, rfl, fun _ => rfl⟩

theorem kr_smemSet_any {S : store} {mi : moduleinst} {x : idx} {ea : Nat} {bs : List byte} : KR False S (smemSet S mi x ea bs) := by
  refine ⟨fun a => ?_, fun a => shr_smemSet, fun h => h.elim⟩
  unfold smemSet
  cases mi.MEMS[uval x]? with
  | none => rfl
  | some b =>
    simp only
    cases hb : S.MEMS[b]? with
    | none => rfl
    | some m =>
      simp only [bytesOf, List.getElem?_set]
      by_cases e : b = a
      · subst e
        have := (List.getElem?_eq_some_iff.mp hb).1
        rw [hb]
        simpa [this] using splice_len' ..
      · simp [e]

/-- 바이트가 같으면 그 구간의 목록도 같다: 락의 불변식이 지킨 영역에만 기대는 것을 보일 때 쓴다 -/
theorem slice_congr {S S' : store} {a o k : Nat} (h : ∀ i, o ≤ i → i < o + k → bval S a i = bval S' a i) :
    slice (bytesOf S a) o k = slice (bytesOf S' a) o k := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · have := h (o + i) (by omega) (by omega)
    rw [bval_slice hi, bval_slice hi] at this
    cases h1 : (slice (bytesOf S a) o k)[i]? <;> cases h2 : (slice (bytesOf S' a) o k)[i]? <;> rw [h1, h2] at this <;> simp at this ⊢
    exact byteVal_inj this
  · rw [List.getElem?_eq_none (by unfold slice; simp; omega), List.getElem?_eq_none (by unfold slice; simp; omega)]

theorem sld_congr {S S' : store} {mi : moduleinst} {a e k : Nat} (hm : mi.MEMS[0]? = some a) (h : ∀ i, e ≤ i → i < e + k → bval S a i = bval S' a i) :
    sld k S mi x0 e = sld k S' mi x0 e := by
  have hx : maddr ⟨[], mi⟩ x0 = some a := by unfold maddr; rw [uNval_uval]; exact hm
  have e1 := sld_slice hx S e k
  have e2 := sld_slice hx S' e k
  rw [slice_congr h] at e1
  exact e1.symm.trans e2

theorem bval_some {S : store} {mi : moduleinst} {a k : Nat} (hm : mi.MEMS[0]? = some a) (h : k < (smbytes S mi x0).length) : (bval S a k).isSome := by
  have hx : maddr ⟨[], mi⟩ x0 = some a := by unfold maddr; rw [uNval_uval]; exact hm
  have h1 : k < (bytesOf S a).length := by rw [← smbytes_bytesOf hx]; exact h
  unfold bval; simp [h1]

theorem smemSet_bval {S : store} {mi : moduleinst} {a ea b k : Nat} {bs : List byte} (hm : mi.MEMS[0]? = some a) (hb : ea + bs.length ≤ (smbytes S mi x0).length)
    (hp : 0 < bs.length) (h : ¬ (b = a ∧ ea ≤ k ∧ k < ea + bs.length)) : bval (smemSet S mi x0 ea bs) b k = bval S b k := by
  have hx : maddr ⟨[], mi⟩ x0 = some a := by unfold maddr; rw [uNval_uval]; exact hm
  rw [smbytes_bytesOf hx] at hb
  rw [show smemSet S mi x0 ea bs = putB S a ea bs from smemSet_putB hx hb hp]
  exact putB_out hb hp h

/-- 지키는 영역 안에만 썼다 -/
theorem sameOut_smemSet {S : store} {mi : moduleinst} {D : Nat × Nat → Bool} {y : ILoc} {a ea : Nat} {bs : List byte} (hm : mi.MEMS[0]? = some a)
    (hb : ea + bs.length ≤ (smbytes S mi x0).length) (hp : 0 < bs.length) (hD : ∀ i, ea ≤ i → i < ea + bs.length → D (a, i) = true) :
    SameOut D y S (smemSet S mi x0 ea bs) := fun b k h1 _ => smemSet_bval hm hb hp fun ⟨e, h2, h3⟩ => by
  subst e; rw [hD k h2 h3] at h1; cases h1

theorem SameOut.comp {D D' : Nat × Nat → Bool} {y : ILoc} {S0 S1 S2 : store} (h : SameOut D y S0 S1) (h' : SameOut D' y S1 S2) (hD : ∀ c, D' c = true → D c = true) :
    SameOut D y S0 S2 := fun a k h1 h2 => (h' a k (by
      cases h3 : D' (a, k) with
      | false => rfl
      | true => rw [hD _ h3] at h1; cases h1) h2).trans (h a k h1 h2)

/-- 바뀐 곳 밖의 값은 그대로 -/
theorem SameOut.sld {D : Nat × Nat → Bool} {y : ILoc} {S S' : store} {mi : moduleinst} {a e k : Nat} (h : SameOut D y S S') (hm : mi.MEMS[0]? = some a)
    (hd : ∀ i, e ≤ i → i < e + k → D (a, i) = false ∧ ¬ (a = y.a ∧ inY y i)) : sld k S' mi x0 e = sld k S mi x0 e :=
  sld_congr hm fun i h1 h2 => h a i (hd i h1 h2).1 (hd i h1 h2).2

/-- 0인 자리의 바이트는 모두 0 -/
theorem bval_zero {S : store} {mi : moduleinst} {a e k : Nat} (hm : mi.MEMS[0]? = some a) (hl : e + k ≤ (smbytes S mi x0).length) (h : sld k S mi x0 e = 0) :
    ∀ i, e ≤ i → i < e + k → bval S a i = some 0 := by
  intro i h1 h2
  have hx : maddr ⟨[], mi⟩ x0 = some a := by unfold maddr; rw [uNval_uval]; exact hm
  have hz := zb_iff.1 ((sld_slice hx S e k).trans h)
  rw [smbytes_bytesOf hx] at hl
  have hb := bval_slice (S := S) (a := a) (o := e) (show i - e < k by omega)
  rw [show e + (i - e) = i by omega] at hb
  have hl' : (slice (bytesOf S a) e k).length = k := slice_len hl
  rw [hb, List.getElem?_eq_getElem (by rw [hl']; omega)]
  simp only [Option.map_some, Option.some.injEq]
  exact hz _ (List.getElem_mem _)

/-- 저장소의 단어를 불변식의 위치로 본 것 -/
theorem word_at {S : store} {mi : moduleinst} {y : ILoc} (hm : mi.MEMS[0]? = some y.a) (hl : y.off + y.len ≤ (smbytes S mi x0).length) :
    (∀ i, inY y i → bval S y.a i = some ((bval S y.a i).getD 0)) ∧ yv y (fun i => (bval S y.a i).getD 0) = sld y.len S mi x0 y.off := by
  have hx : maddr ⟨[], mi⟩ x0 = some y.a := by unfold maddr; rw [uNval_uval]; exact hm
  have h1 : ∀ i, inY y i → bval S y.a i = some ((bval S y.a i).getD 0) := fun i hi => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (bval_some hm (S := S) (k := i) (by have := hi.2; omega))
    rw [hv]; rfl
  refine ⟨h1, ?_⟩
  rw [← sld_slice hx S y.off y.len]
  rw [smbytes_bytesOf hx] at hl
  refine yv_ldv (slice_len hl) fun i hi => ?_
  rw [← bval_slice hi]
  exact h1 _ ⟨by omega, by omega⟩

/-- 가상 변화는 길이와 공유 여부를 지킨다 -/
theorem virt_facts {S S' : store} {mi : moduleinst} {a : Nat} (hm : mi.MEMS[0]? = some a) (hV : Virt S S') (hs : Shr S a) :
    Shr S' a ∧ (smbytes S' mi x0).length = (smbytes S mi x0).length := by
  have hx : maddr ⟨[], mi⟩ x0 = some a := by unfold maddr; rw [uNval_uval]; exact hm
  refine ⟨(shr_virt hV).2 hs, ?_⟩
  have e1 := smbytes_bytesOf hx (S := S)
  have e2 := smbytes_bytesOf hx (S := S')
  simp only at e1 e2
  rw [e1, e2]; exact (virt_len hV a).symm

theorem virt_sgval {S S' : store} (hV : Virt S S') (mi : moduleinst) (x : idx) : sgval S' mi x = sgval S mi x := by
  unfold sgval; rw [hV.pm]

section
variable {S : ConcSpec} {U : Type} [RA U] {kp : Prop} {c : Option Cls} {r : TR S.A U} {S0 S1 : store} {f : frame} {x : idx} {a dp : Nat}

theorem acc_rt {ea n : Nat} {w : Bool} (hx : f.MODULE.MEMS[uval x]? = some a) (h : ∀ k, ea ≤ k → k < ea + n → r.π (a, k) = some 1) :
    (Rd S kp r c S0 dp).down.acc (.mem (maddr f x) (some ea) n w) := by
  have : maddr f x = some a := by unfold maddr; rw [uNval_uval]; exact hx
  rw [this]
  exact .inr fun k h1 h2 _ => ⟨1, h k h1 h2, fun _ => rfl⟩

theorem keep_rt {f' : frame} {ea : Nat} {bs : List byte} (hx : f.MODULE.MEMS[uval x]? = some a) (hsh : Shr S1 a) :
    Keep (Rd S kp r c S0 dp).down (.«%;%» S1 f) (.«%;%» (smemSet S1 f.MODULE x ea bs) f') := .inr (.of_virt (virt_smemSet hx hsh))

/-- 메모리 밖의 것(전역, 표, 세그먼트)은 그 인스턴스를 부르는 스레드의 것이라 마음대로 바꾼다 (시작 함수이거나 인스턴스가 스레드마다일 때, `kp = False`) -/
theorem keep_loc {f' : frame} {S2 : store} (h : S2.MEMS = S1.MEMS) : Keep (Rd S False r c S0 dp).down (.«%;%» S1 f) (.«%;%» S2 f') :=
  .inr ⟨fun a => by show (bytesOf S2 a).length = (bytesOf S1 a).length; unfold bytesOf; rw [h], fun a => by show Shr S2 a ↔ Shr S1 a; unfold Shr; rw [h], fun h => h.elim⟩

theorem mayWrite_rt (hx : f.MODULE.MEMS[uval x]? = some a) : MayWrite (Rd S kp r c S0 dp).down f.MODULE x (Shr · a) :=
  ⟨fun _ _ _ h => .of_virt (virt_smemSet hx h), fun _ _ _ h => shr_smemSet.2 h⟩

end

theorem mem_x0 {mi : moduleinst} {a : Nat} (h : mi.MEMS[0]? = some a) : mi.MEMS[uval x0]? = some a := h

theorem πall_own {s : store} {a k : Nat} (h : Shr s a) : πall s (a, k) = some 1 := if_pos h
theorem shr_of {s : store} {a : Nat} (h : Shr s a) : Shr s a := h

/-- 권한: `r.π (a, k) = some 1` -/
syntax "tw_pi" : tactic
macro_rules
  | `(tactic| tw_pi) => `(tactic| first
      | assumption
      | (intros; exact πall_own (by assumption))
      | (intro _k _h1 _h2; simp only [TR.lock, TR.unlock, callR, instR, rng_iff, inY] at *; first | (rw [if_pos (by omega)]) | (simp; omega))
      | (intro _k _h1 _h2; apply_assumption <;> omega))

macro_rules
  | `(tactic| wpe_hook) => `(tactic| first
      | (refine acc_rt (mem_x0 (by assumption)) ?_; tw_pi; done)
      | (refine keep_rt (mem_x0 (by assumption)) ?_; (try simp only [shr_smemSet, shr_sgSet]); assumption)
      | exact keep_loc (by simp only [sgSet_mems, stabSet_mems, stabPut_mems, sgrowt_mems, selemDrop_mems, sdataDrop_mems])
      | exact mayWrite_rt (mem_x0 (by assumption))
      | (with_reducible refine shr_of ?_; (try simp only [shr_smemSet, shr_sgSet]); assumption)
      | (intro _i _hi; refine acc_rt (mem_x0 (by assumption)) ?_; tw_pi; done))

/-- 스레드가 자기 칸에 하는 `memory.init`: 문맥에 세그먼트의 길이 `(sdbytes S m y).length = n`이 있어야 한다 -/
macro_rules
  | `(tactic| wpe_ext «MEMORY.INIT») => `(tactic| (refine wp_minit_e (i := ?i) (j := ?j) (n := ?n) ?hops (by wpe_hook) ?hP ?hA ?_ ?_ ?_ ?_ ?_ ?_ ?h0 ?h1 ?_ ?h3 ?hk; (case hops => wpe_ops); (case hP => (try dsimp only); wpe_hook); (case hA => wpe_hook); (case h0 => wpe_trng); (case h1 => wpe_trng); (case h3 => first | assumption | ((try simp only [sdbytes_smemSet, sdbytes_sgSet]); omega) | wpe_trng); (case' hk => wpe_tin)))

/-! ## 원자 명령의 규칙을 고르는 전술 -/

open Lean Meta Elab Tactic in
/-- 목록에서 다음 redex: (앞의 값들, 명령) -/
partial def redexOf (l : Expr) : MetaM (Option (List Expr × Expr)) := do
  let some es ← listElems l | return none
  let mut vs := []
  for e in es do
    if ← isValExpr e then vs := vs ++ [e]
    else
      let e ← whnf e
      match e.getAppFn.constName? with
      | some n =>
        if n == ``instr.«LABEL_%{%}%» || n == ``instr.«FRAME_%{%}%» || n == ``instr.«HANDLER_%{%}%» then return ← redexOf e.appArg!
        return some (vs, e)
      | none => return none
  return none

open Lean Meta Elab Tactic in
/-- `TW` 목표의 다음 원자 명령: (V0, 값 인자들, t, so, x, ao, 바이트 수) -/
def twRedex : TacticM (List Expr × List Expr × Name × Expr × Expr × Expr × Expr × Nat) := do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.getAppFn.isConstOf ``TW do throwError "tw: TW 목표가 아님"
  let l := t.appArg!
  let some (vs, i) ← redexOf (if l.isAppOfArity ``plug 2 then l.appArg! else l) | throwError "tw: 다음 명령이 없음"
  let some n := i.getAppFn.constName? | throwError "tw: 명령 아님"
  let a := i.getAppArgs
  let nb : Nat := if n == ``instr.«ATOMIC.STORE» then 2 else if n == ``instr.«ATOMIC.CMPXCHG» then 3 else if n == ``instr.«ATOMIC.LOAD» then 1 else 2
  if n == ``instr.«MEMORY.ATOMIC.NOTIFY» then
    return (vs.take (vs.length - 2), vs.drop (vs.length - 2), n, mkConst ``Inn.I32, mkConst ``Inn.I32, a[0]!, a[1]!, 4)
  let tt ← whnf a[0]!
  let so ← whnf a[1]!
  let x := a[a.size - 2]!
  let ao := a[a.size - 1]!
  let k ← if so.isAppOf ``Option.some then do
      let some b ← (evalNat (← whnf (← whnf so.appArg!).appArg!)).run | throwError "tw: 크기"
      pure (b / 8)
    else pure (if tt.isConstOf ``Inn.I32 then 4 else 8)
  return (vs.take (vs.length - nb), vs.drop (vs.length - nb), n, tt, so, x, ao, k)

theorem πs_of {S : store} {π : Perm} {b : Nat} (h : ∀ a k q, π (a, k) = some q → a = b) (hs : Shr S b) : ∀ a k q, π (a, k) = some q → Shr S a :=
  fun a k q hq => by obtain rfl := h a k q hq; exact hs

open Lean Meta Elab Tactic in
/-- 다음 명령이 읽고 고쳐 쓰는 명령이면 그 연산 -/
def twOp : TacticM Expr := do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let l := t.appArg!
  let some (_, i) ← redexOf (if l.isAppOfArity ``plug 2 then l.appArg! else l) | return mkConst ``atomicop.ADD
  if i.isAppOf ``instr.«ATOMIC.RMW» then return i.getArg! 2 else return mkConst ``atomicop.ADD

/-- 원자 규칙의 부수 조건. 저장소의 길이 `(smbytes S m x0).length = n`은 문맥에 있다. -/
syntax "tw_side" : tactic
macro_rules
  | `(tactic| tw_side) => `(tactic| (
      (try simp only [shr_smemSet, len_smemSet', shr_sgSet, len_sgSet])
      first
      | with_reducible assumption
      | with_reducible rfl
      | decide
      | (intro _; rfl)
      | (constructor <;> first | decide | (simp; done) | (simp; omega) | omega)
      | (intros; refine Fits.dep (by assumption) _ ?_; simp [sdepth] <;> omega)
      | (intros; simp [sdepth]; done)
      | (intros; simp [sdepth]; omega)
      | exact πs_of (by assumption) (by assumption)
      | tw_pi
      | (intro _i _h; simp [callR, instR, TR.lock, TR.unlock, TR.owe, rng, inY] at _h ⊢; done)
      | (intro _i _h; simp [callR, instR, TR.lock, TR.unlock, TR.owe, rng, inY] at _h ⊢; omega)
      | (intro _a _k _q _h; simp [callR, instR, TR.lock, TR.unlock, TR.owe, rng] at _h; done)
      | (intro _a _k _q _h; (try simp only [shr_smemSet, shr_sgSet]); simp [callR, instR, TR.lock, TR.unlock, TR.owe, rng] at _h; obtain ⟨⟨_e, _⟩, _⟩ := _h; subst _e; assumption)
      | (intros; rfl)
      | (simp [callR, instR, TR.lock, TR.unlock, TR.owe]; done)
      | (intro _ _h; simp only [rng_iff] at _h; simp [*]; omega)
      | wpe_side
      | (simp (disch := wpe_mem) only [wpe_ld]; first | done | rfl)
      | (simp [*]; omega)))

open Lean Meta Elab Tactic in
/-- 이어 갈 목표(`TW`, `WPA`로 끝나는 것)는 부수 조건이 아니다 -/
elab "tw_is_side" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  if (t.find? fun e => e.isConstOf ``TW || e.isConstOf ``WPA).isSome then throwError "tw: 이어 갈 목표"

theorem cn_32 (v : Nat) : instr.CONST (Inn.to_numtype .I32) (cn .I32 v) = .CONST .I32 (uN.«%» v) := rfl
theorem cn_64 (v : Nat) : instr.CONST (Inn.to_numtype .I64) (cn .I64 v) = .CONST .I64 (uN.«%» v) := rfl

/-- 명령 목록을 평평하게 -/
macro "tw_flat" : tactic => `(tactic| (try simp only [List.nil_append, List.append_nil, List.cons_append, cn_32, cn_64, Option.toList, List.length_nil, List.length_cons, Nat.reduceAdd, Nat.add_zero, sld_four]))

/-- `focus F l = some (?g, vs, i, ?k)` 계산 -/
macro "tw_focus" : tactic => `(tactic| (
  simp only [focus, focusAt, instrVal?, Option.map_some, List.nil_append, List.cons_append]
  rfl))

/-- 빚 표시를 정리한다 -/
macro "tw_debt" : tactic => `(tactic| (
  (try simp only [exists_false, and_false])
  (try rw [pay_nil rfl])
  (try rw [due_neg not_false])))

open Lean Meta Elab Tactic in
/-- 락 단어의 원자 명령을 값 꼴(`AtV`)로 바꾼 증명: 규칙 하나에 넣을 항 -/
def twAtV : TacticM Term := withMainContext do
  let (v0, vs, n, t, so, x, ao, k) ← twRedex
  let v0 ← Term.exprToSyntax (← mkListLit (mkConst ``instr) v0)
  let nums ← vs.mapM fun e => do Term.exprToSyntax (← whnf (← whnf e).appArg!).appArg!
  let t ← Term.exprToSyntax t
  let x ← Term.exprToSyntax x
  let ao ← Term.exprToSyntax ao
  let so ← Term.exprToSyntax so
  let k := Syntax.mkNumLit (toString k)
  let op ← Term.exprToSyntax (← twOp)
  if n == ``instr.«ATOMIC.CMPXCHG» then
    `(atV_cas_ctx' (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!)) (e := $(nums[1]!)) (v := $(nums[2]!))
      (by assumption) (by assumption) (by assumption) ?hl ?hx ?hs ?hfo ?hk' ?he ?hv ?he' ?hv')
  else if n == ``instr.«ATOMIC.RMW» && (← twOp).isConstOf ``atomicop.XCHG then
    `(atV_xchg_ctx (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!)) (v := $(nums[1]!))
      (by assumption) (by assumption) (by assumption) ?hl ?hx ?hs ?hfo ?hk' ?hv ?hv')
  else if n == ``instr.«ATOMIC.RMW» then
    `(atV_rmw_ctx (op := $op) (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!)) (v := $(nums[1]!))
      (by assumption) (by assumption) (by assumption) ?hl ?hx ?hs ?hfo ?hk' ?hv)
  else if n == ``instr.«ATOMIC.LOAD» then
    `(atV_load_ctx (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!))
      (by assumption) (by assumption) (by assumption) ?hl ?hx ?hs ?hfo ?hk')
  else throwError "tw: 값을 읽는 원자 명령이 아님"

/-- 락 규칙의 부수 조건을 닫는다 -/
macro "tw_lock_side" : tactic => `(tactic| (
    case hfo => tw_focus
    case hk' => exact fun _ => rfl
    all_goals (try case htok => first | assumption | (intro _; rfl) | (intro _h; cases _h; done))
    all_goals (try dsimp only [uval])
    case hkn => first | with_reducible assumption | rfl | (simp [callR, instR, TR.lock, TR.unlock, TR.owe, kn0]; rfl) | assumption
    any_goals (tw_is_side; tw_side)))

open Lean Meta Elab Tactic in
/-- 락 얻기: 원자 명령 하나(비교 교환이나 맞바꾸기)를 될 때까지 되풀이하는 루프. 남는 목표: 얻은 뒤, 실패해서 머리로 돌아오는 순차 구간. -/
elab "tw_lock " L:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let v ← twAtV
  evalTactic (← `(tactic| (
    apply tw_lock_word $L $v ?hv0 ?hvw (by assumption) (by assumption) (by assumption) ?hx ?hkn ?hsh ?hb ?πy ?πs ?πD ?hho ?htok ?hdb ?hDin ?hd0 ?hd ?ok ?no
    case hv0 => simp
    case hvw => intro w hw; simp [hw]
    tw_lock_side
    any_goals (tw_flat))))

open Lean Meta Elab Tactic in
/-- 락 단어에 하는 원자 명령 하나. 남는 목표: `got`(얻은 뒤), `zero`(0을 읽었지만 얻지 않은 뒤), `held`(잡혀 있는 것을 본 뒤). 일어날 수 없는 것은 저절로 닫힌다. -/
elab "tw_atom " L:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let v ← twAtV
  let a := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData.getAppArgs
  let S ← Term.exprToSyntax a[0]!
  let U ← Term.exprToSyntax a[1]!
  evalTactic (← `(tactic| (
    apply tw_word (S := $S) (U := $U) $L $v (by assumption) (by assumption) ?hx ?hkn ?hsh ?hb ?πy ?πs ?πD ?hho ?htok ?hDin ?hd ?got ?zero ?held
    tw_lock_side
    any_goals (tw_flat)
    any_goals (first | (intro _h; exact absurd rfl _h) | (intro _h; exact absurd _h (by decide)) | skip))))

open Lean Meta Elab Tactic in
/-- 공유 단어(`WordAt`)에 하는 원자 명령 하나. 남는 목표 `ok`: 읽은 값 `w`에서 불변식을 다시 세우고(호출이 일어난 것으로 해도 된다) 이어 간다. -/
elab "tw_shared " W:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let v ← twAtV
  evalTactic (← `(tactic| (
    apply tw_shared $W $v (by assumption) (by assumption) ?hx ?hkn ?hsh ?hb ?πy ?πs ?hd ?ok
    tw_lock_side
    any_goals (tw_flat))))

open Lean Meta Elab Tactic in
/-- 자리를 나누어 주는 단어(`RoomAt`)에서 번호를 받는 원자 명령 하나. 남는 목표 `ok`: 읽은 번호 `w`에서 다음 상태를 정하고, 그 사이의 칸을 갖고 이어 간다.
`πP`(그 칸들을 아직 갖고 있지 않다)와 `hDin`(칸들이 메모리 안이다)은 저절로 닫히지 않으면 남는다. -/
elab "tw_room " W:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let v ← twAtV
  evalTactic (← `(tactic| (
    apply tw_room $W $v (by assumption) (by assumption) ?hx ?hkn ?hsh ?hb ?πy ?πs ?πP ?hDin ?hd ?ok
    case' πP => skip
    case' hDin => skip
    case hfo => tw_focus
    case hk' => exact fun _ => rfl
    all_goals (try dsimp only [uval])
    case hkn => first | with_reducible assumption | rfl | assumption
    any_goals (tw_is_side; tw_side)
    any_goals (tw_flat))))

open Lean Meta Elab Tactic in
/-- 락 단어에서 `memory.atomic.wait32`. 남는 목표: `ne`(값이 달라 바로 돌아옴), `woke`(깨어남, 빚을 진다), `late`(제한 시간이 지남; 제한이 없으면 저절로 닫힌다). -/
elab "tw_wait " L:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let l := t.appArg!
  let some (vs, i) ← redexOf (if l.isAppOfArity ``plug 2 then l.appArg! else l) | throwError "tw_wait: 다음 명령이 없음"
  unless i.isAppOf ``instr.«MEMORY.ATOMIC.WAIT» do throwError "tw_wait: 기다리는 명령이 아님"
  let v0 ← Term.exprToSyntax (← mkListLit (mkConst ``instr) (vs.take (vs.length - 3)))
  let nums ← (vs.drop (vs.length - 3)).mapM fun e => do Term.exprToSyntax (← whnf (← whnf e).appArg!).appArg!
  let a := i.getAppArgs
  let x ← Term.exprToSyntax a[a.size - 2]!
  let ao ← Term.exprToSyntax a[a.size - 1]!
  evalTactic (← `(tactic| (
    apply tw_wait_word (V0 := $v0) (x := $x) (ao := $ao) (m := $(nums[0]!)) (v := $(nums[1]!)) (tmo := $(nums[2]!)) $L (by first | assumption | rfl) (by assumption) ?hx ?hfo ?hk' ?hv ?hv0 ?hC ?hkn ?hdb ?hsh ?hb ?hal ?hd ?ne ?woke ?late
    tw_lock_side
    any_goals (tw_flat)
    any_goals (first | (intro _h; exact absurd _h (by decide)) | skip))))

open Lean Meta Elab Tactic in
/-- 락 `ι`의 위치에서 깨우고 그 빚을 갚는다 -/
elab "tw_wake_pay " i:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let (v0, vs, n, _, _, x, ao, _) ← twRedex
  unless n == ``instr.«MEMORY.ATOMIC.NOTIFY» do throwError "tw_wake_pay: 깨우는 명령이 아님"
  let v0 ← Term.exprToSyntax (← mkListLit (mkConst ``instr) v0)
  let nums ← vs.mapM fun e => do Term.exprToSyntax (← whnf (← whnf e).appArg!).appArg!
  let x ← Term.exprToSyntax x
  let ao ← Term.exprToSyntax ao
  evalTactic (← `(tactic| (
    apply tw_wake (pay := some $i) (V0 := $v0) (x := $x) (ao := $ao) (m := $(nums[0]!)) (kk := $(nums[1]!))
    case hfo => apply focus_plug (by assumption); tw_focus
    case hpay => intro _i _h; cases _h; exact ⟨by decide, _, _, by assumption⟩
    all_goals (try dsimp only [uval])
    any_goals (tw_is_side; tw_side)
    any_goals (tw_flat))))

theorem frame_of_wf {S : store} {f : frame} (h : state.wf (.«%;%» S f)) : frame.wf f := by cases h; assumption
theorem store_of_wf {S : store} {f : frame} (h : state.wf (.«%;%» S f)) : store.wf S := by cases h; assumption

theorem lin_ret {S : ConcSpec} {a a' : S.A} {nm : String} {args vs : List val} (h1 : S.ok a nm args vs) (h2 : a' = S.next a nm args vs) :
    Lin S a a' (.pend nm args) (.done vs) := .inr ⟨_, _, _, rfl, h1, rfl, h2⟩

open Lean Meta Elab Tactic in
/-- 락 놓기: 상태를 `a'`으로 하고 놓는다. `ret vs`가 있으면 이 순간에 호출이 결과 `vs`로 일어난 것으로 한다.
남는 목표: `lin`(명세의 `ok`와 `next`), `hInv`(불변식), `ok`(놓은 뒤). -/
def twUnlock (L a' : Term) (ret : Option Term) : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let (v0, vs, n, t, so, x, ao, k) ← twRedex
  unless n == ``instr.«ATOMIC.STORE» || n == ``instr.«ATOMIC.RMW» do throwError "tw_unlock: 원자 쓰기도 맞바꾸기도 아님"
  let v0 ← Term.exprToSyntax (← mkListLit (mkConst ``instr) v0)
  let m ← Term.exprToSyntax (← whnf (← whnf vs[0]!).appArg!).appArg!
  let t ← Term.exprToSyntax t
  let x ← Term.exprToSyntax x
  let ao ← Term.exprToSyntax ao
  let so ← Term.exprToSyntax so
  let k := Syntax.mkNumLit (toString k)
  let lin ← match ret with
    | some vs => `(lin_ret (vs := $vs) ?_ ?_)
    | none => `(.inl ⟨rfl, rfl⟩)
  let rule ← if n == ``instr.«ATOMIC.STORE» then
      `(tactic| apply tw_unlock_store (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $m) (s' := $a') $L (by assumption) (by assumption) (by assumption))
    else `(tactic| apply tw_unlock_xchg (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $m) (s' := $a') $L (by assumption) (by assumption) (by assumption))
  evalTactic (← `(tactic| (
    $rule:tactic
    case hfo => tw_focus
    case hk' => first | rfl | exact fun _ => rfl
    all_goals (try dsimp only [uval])
    case hkn => first | with_reducible assumption | rfl | (simp [callR, instR, TR.lock, TR.unlock, TR.owe, kn0]; rfl) | assumption
    case htok => first | (intro _; rfl) | assumption | (intro _h; cases _h)
    case' hlin => first | with_reducible assumption | rfl | (simp only [↓reduceIte]; refine $lin)
    any_goals (tw_is_side; tw_side)
    any_goals (tw_debt; tw_flat))))

elab "tw_unlock " L:term " to " a:term : tactic => twUnlock L a none
elab "tw_unlock " L:term " to " a:term " ret " vs:term : tactic => twUnlock L a (some vs)

theorem tw_reframe {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
    {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f : frame} {n : Nat} {b : List instr} {S0 S1 : store} {E : Cx}
    (hz : state.wf (.«%;%» S0 f)) (h : state.wf (.«%;%» S1 f) → TW S I K busy kp Φ c r (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» n f b])) :
    state.wf (.«%;%» S1 f0) → TW S I K busy kp Φ c r (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» n f b]) :=
  fun h1 => h (.«%;%» (store_of_wf h1) (frame_of_wf hz))

theorem wfl_frame {S0 : store} {f : frame} {n : Nat} {b : List instr} {E : Cx} {dp D : Nat} (hE : Fits E dp D) (hz : state.wf (.«%;%» S0 f)) (hb : WfL b) :
    WfL (plug E [.«FRAME_%{%}%» n f b]) := plug_wf hE (wfL_one' (.«FRAME_%{%}%» (frame_of_wf hz) hb))

open Lean Meta Elab Tactic in
/-- 자기 것(아직 아무와도 나누지 않은 바이트)에 하는 원자 명령: 보통 읽기·쓰기처럼 센다.
비교 교환은 `ok`(기대한 값)와 `no`(다른 값) 두 목표, 쓰기와 깨우기는 `ok` 하나. -/
elab "tw_own_step" : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let (v0, vs, n, t, so, x, ao, k) ← twRedex
  let v0 ← Term.exprToSyntax (← mkListLit (mkConst ``instr) v0)
  let num (e : Expr) : MetaM Expr := do return (← whnf (← whnf e).appArg!).appArg!
  let nums ← vs.mapM fun e => do Term.exprToSyntax (← num e)
  let t ← Term.exprToSyntax t
  let x ← Term.exprToSyntax x
  let ao ← Term.exprToSyntax ao
  let so ← Term.exprToSyntax so
  let k := Syntax.mkNumLit (toString k)
  let fin ← `(tactic| (
    case hfo => apply focus_plug (by assumption); tw_focus
    all_goals (try dsimp only [uval])
    any_goals (tw_is_side; first | (refine wfl_frame (by assumption) (by assumption) ?_; wpe_side) | tw_side)
    any_goals (tw_flat)
    any_goals (first | (refine tw_reframe (by assumption) ?_) | (intro _he; refine tw_reframe (by assumption) ?_) | skip)))
  if n == ``instr.«ATOMIC.CMPXCHG» then
    evalTactic (← `(tactic| apply tw_own_cas (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!)) (e := $(nums[1]!)) (v := $(nums[2]!)) (store_of_wf (by assumption))))
  else if n == ``instr.«ATOMIC.STORE» then
    evalTactic (← `(tactic| apply tw_own_store (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!)) (v := $(nums[1]!)) (store_of_wf (by assumption))))
  else if n == ``instr.«ATOMIC.RMW» then
    let op ← Term.exprToSyntax (← twOp)
    evalTactic (← `(tactic| apply tw_own_rmw (op := $op) (so := $so) (V0 := $v0) (t := $t) (x := $x) (ao := $ao) (k := $k) (m := $(nums[0]!)) (v := $(nums[1]!)) (store_of_wf (by assumption))))
  else if n == ``instr.«MEMORY.ATOMIC.NOTIFY» then
    evalTactic (← `(tactic| apply tw_wake (pay := none) (V0 := $v0) (x := $x) (ao := $ao) (m := $(nums[0]!)) (kk := $(nums[1]!))))
  else throwError "tw_own_step: 규칙이 없는 명령 {n}"
  evalTactic fin


theorem land_end' {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
    {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 : frame} {E : Cx} {dp n : Nat} {b : List instr} {S0 : store} {z : state}
    (S1 : store) (vs : List val) (hE : Fits E dp S.depth) (h1 : 1 ≤ dp) (hf0 : frame.wf f0) (h : FnEnd n (fun S' ws => S' = S1 ∧ ws = vs) z b)
    (hQ : store.wf S1 → TW S I K busy kp Φ c r (.«%;%» S1 f0) (plug E (vs.map val.to_instr))) : Land S I K busy kp Φ c r f0 E n S0 z b :=
  land_end hE h1 hf0 h fun S' ws ⟨h1, h2⟩ h3 _ => by subst h1; subst h2; exact hQ h3

open Lean Meta Elab Tactic in
/-- 앞 구간에서 연 구현 인스턴스를 지운다. 남겨 두면 다음 구간의 것과 섞인다. -/
elab "tw_close" : tactic => withMainContext do
  let mut fs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← isClass? d.type).isSome && d.userName.hasMacroScopes then fs := fs.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany fs]

/-- 함수 표는 쓰기와 가상 변화에서 그대로 -/
syntax "tw_funcs" : tactic
macro_rules
  | `(tactic| tw_funcs) => `(tactic| first
      | assumption
      | exact Ev.fs (by assumption)
      | (simp only [smemSet_FUNCS, sgSet_FUNCS]; tw_funcs)
      | (refine (virt_fs (by assumption)).trans ?_; tw_funcs))

/-- 부른 함수가 돌아온 뒤의 상태 -/
theorem wf_at {S S' : store} {f : frame} (h : state.wf (.«%;%» S f)) (h' : store.wf S') : state.wf (.«%;%» S' f) := .«%;%» h' ((by cases h; assumption))

/-- 멈춘 자리에서 `TW` 목표로 -/
macro "tw_land" : tactic => `(tactic| (
  first
    | refine land_mk (by assumption) fun _ => ?_
    | (refine land_mk' ?_ fun _ _ => ?_
       · wpe_side)
  tw_flat))

open Lean Meta Elab Tactic in
/-- 부른 스레드 함수가 돌아온 뒤: 저장소의 적격성 `h`에서 지금 상태의 적격성을 얻는다 -/
elab "tw_ret " h:term : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.getAppFn.isConstOf ``TW do throwError "tw_ret: TW 목표가 아님"
  let some [fr] ← listElems t.appArg!.appArg! | throwError "tw_ret: 프레임이 아님"
  let f ← Term.exprToSyntax fr.appFn!.appArg!
  evalTactic (← `(tactic| have _hz := wf_at (f := $f) (by assumption) $h))

open Lean Meta Elab Tactic in
/-- `WPA I …` 목표를 연다 -/
elab "tw_open" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOf ``WPA do throwError "tw_open: WPA 목표가 아님"
  let i ← Term.exprToSyntax (t.getArg! 0)
  evalTactic (← `(tactic| (tw_close; unfold WPA; useI $i, noHost)))

open Lean Meta Elab Tactic in
/-- 함수의 끝 `Land … (값들)`: 결과 값들을 읽고 사후조건만 남긴다 -/
elab "tw_end" : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOf ``Land do throwError "tw_end: 함수 끝이 아님"
  let a := t.getAppArgs
  let some n ← (evalNat a[a.size - 4]!).run | throwError "tw_end: 결과 수"
  let S1 := (← whnf a[a.size - 2]!).getAppArgs[0]!
  let some es ← listElems a[a.size - 1]! | throwError "tw_end: 목록 아님"
  let mut vs := #[]
  for e in es do
    let e ← whnfR e
    if let some v ← instrToVal? e then vs := vs.push v
    else if e.isConstOf ``instr.RETURN then break
    else throwError "tw_end: 값이 아님"
  let vl ← Term.exprToSyntax (← mkListLit (mkConst ``val) (vs.extract (vs.size - n) vs.size).toList)
  let S1 ← Term.exprToSyntax S1
  evalTactic (← `(tactic| (
    refine land_end' $S1 $vl (by assumption) (by first | assumption | decide | omega) (by assumption) ?_ ?_
    · wpe_fnend
      all_goals first | wpe_side | exact ⟨rfl, rfl⟩
    intro _hw
    (try rw [plug_nil])
    first | (refine tw_done ⟨.«%;%» _hw (by assumption), rfl, rfl, _, rfl, .inl ?_⟩; rfl) | skip)))

open Lean Meta Elab Tactic in
/-- 문맥에서 스레드 함수(`ThrFn`)에 닿는 `call`의 함수 번호들 -/
def findThr : TacticM (Array (Expr × Expr)) := withMainContext do
  let mut as := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``ThrFn then as := as.push (ty.getArg! 7, d.toExpr)
  let mut xs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    unless r.isAppOfArity ``Option.some 2 && l.isAppOf ``getElem? do continue
    let some (_, h) ← as.findM? fun p => withReducible (isDefEq p.1 r.appArg!) | continue
    let i := l.appArg!
    if i.isAppOfArity ``uval 2 then xs := xs.push (i.appArg!, h)
    else
      -- 본문의 번호는 가정 `ι.f j = .«%» k`에서 온 식 그대로다
      for e in ← getLCtx do
        if e.isImplementationDetail then continue
        let some (_, _, r) := (← instantiateMVars e.type).eq? | continue
        if r.isAppOf ``uN.«%» && r.appArg! == i then xs := xs.push (r, h)
  return xs

open Lean Meta Elab Tactic in
elab "tw_wpe" : tactic => do
  stopsRef.set { calls := (← findThr).map (·.1), enter := true }
  try evalTactic (← `(tactic| wpe)) finally stopsRef.set {}

/-- 다음 원자 명령, 스레드 함수의 `call`, 함수 끝까지 -/
macro "tw_go" : tactic => `(tactic| (
  refine tw_run (by assumption) (by assumption) (frame_of_wf (by assumption)) (by simp [sdepth] <;> omega) ?_
  tw_open
  tw_wpe))

theorem fitsL_mk {E : List Lay} {dp D : Nat} (h1 : ∀ y ∈ E, y.wf) (h2 : nfr E + dp ≤ D) (h3 : ∀ l, sdepth l ≤ dp → sdepth (plugL E l) ≤ D) : FitsL E dp D := ⟨h1, h2, h3⟩

open Lean Meta Elab Tactic in
/-- `call`까지의 층들과 그 자리의 값들, 남은 명령들, 부르는 번호 -/
partial def callPath (l : Expr) : MetaM (List Expr × List Expr × Expr × Expr) := do
  let some es ← listElems l | throwError "tw_call: 목록 아님"
  let mut vs := []
  let mut es := es
  repeat
    match es with
    | [] => throwError "tw_call: 다음 명령이 없음"
    | e :: r =>
      if ← isValExpr e then vs := vs ++ [e]; es := r
      else
        let e ← whnf e
        let ty := mkConst ``instr
        let a := e.getAppArgs
        match e.getAppFn.constName? with
        | some ``instr.«LABEL_%{%}%» =>
          let (ls, v, R, y) ← callPath a[2]!
          return (mkAppN (mkConst ``Lay.lb) #[a[0]!, a[1]!, ← mkListLit ty vs, ← mkListLit ty r] :: ls, v, R, y)
        | some ``instr.«HANDLER_%{%}%» =>
          let (ls, v, R, y) ← callPath a[2]!
          return (mkAppN (mkConst ``Lay.hd) #[a[0]!, a[1]!, ← mkListLit ty vs, ← mkListLit ty r] :: ls, v, R, y)
        | some ``instr.CALL => return ([], vs, ← mkListLit ty r, a[0]!)
        | _ => throwError "tw_call: call이 아님 {e}"
  throwError "tw_call"

open Lean Meta Elab Tactic in
/-- 스레드 함수(`ThrFn`)를 부른다. 남는 목표: 그 계약(`P args …`), 이어질 증명이 그 안에 있다. -/
elab "tw_call" : tactic => withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.getAppFn.isConstOf ``TW do throwError "tw_call: TW 목표가 아님"
  let some [fr] ← listElems t.appArg!.appArg! | throwError "tw_call: 프레임이 아님"
  let (ls, vs, R, y) ← callPath fr.appArg!
  let some (_, h) := (← findThr).find? (·.1 == y) | throwError "tw_call: 계약(ThrFn)을 모르는 함수 {y}"
  let ty ← instantiateMVars (← inferType h)
  let some k ← (evalNat (ty.getArg! 8)).run | throwError "tw_call: 인자 수"
  let toVal (e : Expr) : TacticM Expr := do
    if let some v ← instrToVal? (← whnfR e) then return v else throwError "tw_call: 상수가 아닌 인자"
  let as ← Term.exprToSyntax (← mkListLit (mkConst ``val) (← (vs.drop (vs.length - k)).mapM toVal))
  let V ← Term.exprToSyntax (← mkListLit (mkConst ``instr) (vs.take (vs.length - k)))
  let R ← Term.exprToSyntax R
  let y ← Term.exprToSyntax y
  let E ← Term.exprToSyntax (← mkListLit (mkConst ``Lay) ls)
  let h ← Term.exprToSyntax h
  evalTactic (← `(tactic| (
    refine tw_callT (y := $y) $h $E $V $R $as (by assumption) (by assumption) (by assumption) ?hE' ?hV ?wV ?wR ?dR ?hb ?hfs ?hy ?hx ?hargs ?hl ?h
    case hE' =>
      refine fitsL_mk ?_ (by simp [nfr]) (by intro _l _hl; simp [plugL, Lay.put, sdepth] <;> omega)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Lay.wf]
      (repeat' refine And.intro ?_ ?_) <;> first | exact frame_of_wf (by assumption) | (simp [AllVal, WfL]; done) | wpe_side
    case hV => first | (simp [AllVal]; done) | wpe_side
    case wV => first | (simp [WfL]; done) | wpe_side
    case wR => first | (simp [WfL]; done) | wpe_side
    case dR => simp [sdepth]
    case hb => rfl
    case hfs => tw_funcs
    case hy => first | assumption | exact .«%» (by decide) | wpe_side
    case hx => first | assumption | (simp only [inFrL]; assumption)
    case hargs => first | (simp; done) | wpe_side
    case hl => rfl
    case' h => (try simp only [plugL, Lay.put]); (try dsimp only))))

end Jeongbon.Logic.Conc
