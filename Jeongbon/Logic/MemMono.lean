import Jeongbon.Trusted.Wasm.Sem
import Lean

/-!
# IL 스텝은 메모리를 줄이지 않는다 (무신뢰, design.md 8.6 `memory.grow` 근거 G1)
-/

namespace Jeongbon.Logic

open Jeongbon.Wasm

def cstore : config → store
  | .«%;%» z _ => «$sof» z

/-- 메모리 수와 메모리마다 바이트 길이가 줄지 않는다 -/
def MemLe (s s' : store) : Prop :=
  s.MEMS.length ≤ s'.MEMS.length ∧
  ∀ (a : Nat) (mi : meminst), s.MEMS[a]? = some mi →
    ∃ mi' : meminst, s'.MEMS[a]? = some mi' ∧ mi.BYTES.length ≤ mi'.BYTES.length

theorem memLe_refl (s : store) : MemLe s s := ⟨Nat.le_refl _, fun _ mi h => ⟨mi, h, Nat.le_refl _⟩⟩

theorem memLe_trans {s1 s2 s3 : store} (h1 : MemLe s1 s2) (h2 : MemLe s2 s3) : MemLe s1 s3 :=
  ⟨Nat.le_trans h1.1 h2.1, fun a mi h => by
    obtain ⟨m2, h2', l2⟩ := h1.2 a mi h
    obtain ⟨m3, h3, l3⟩ := h2.2 a m2 h2'
    exact ⟨m3, h3, Nat.le_trans l2 l3⟩⟩

theorem memLe_eq {s s' : store} (h : s'.MEMS = s.MEMS) : MemLe s s' := by
  rw [MemLe, h]; exact memLe_refl s

/-- 가정의 `∃`·`∧`와 순서쌍 변수를 모두 벗긴다. -/
syntax "destr" : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| destr) => do
    let rec loop : Nat → TacticM Unit
      | 0 => pure ()
      | fuel+1 => do
        let g ← getMainGoal
        let found ← g.withContext do
          for d in (← getLCtx) do
            if d.isImplementationDetail then continue
            let t := (← instantiateMVars d.type).consumeMData
            if t.isAppOf ``Exists || t.isAppOf ``And || t.isAppOf ``Prod then return some d.fvarId
          return none
        match found with
        | none => pure ()
        | some f =>
          let gs ← g.cases f
          replaceMainGoal (gs.toList.map (·.mvarId))
          loop fuel
    loop 500

/-- 가정 `@decide p i = true`를 모두 `p`로 바꾼다 (생성 코드의 고전 결정 인스턴스용). -/
syntax "undec" : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| undec) => do
    let rec loop : Nat → Array Expr → TacticM Unit
      | 0, _ => pure ()
      | fuel+1, done => do
        let g ← getMainGoal
        let found ← g.withContext do
          for d in (← getLCtx) do
            if d.isImplementationDetail then continue
            let t := (← instantiateMVars d.type).consumeMData
            if let some (_, lhs, rhs) := t.eq? then
              if rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``Decidable.decide 2 &&
                  !(done.contains lhs) then
                return some (d.fvarId, lhs, d.toExpr)
          return none
        match found with
        | none => pure ()
        | some (f, lhs, e) =>
          let p := lhs.getArg! 0
          let r ← g.replace f (mkAppN (mkConst ``of_decide_eq_true) #[p, lhs.getArg! 1, e]) (some p)
          replaceMainGoal [r.mvarId]
          loop fuel (done.push lhs)
    loop 500 #[]

theorem decEq' {α : Type} {a b : α} {i : Decidable (a = b)} (h : @decide (a = b) i = true) : a = b :=
  @of_decide_eq_true _ i h

theorem ofDecP {p : Prop} {i : Decidable p} (h : @decide p i = true) : p := @of_decide_eq_true p i h

theorem memLe_modify {s : store} {i : Nat} {f : meminst → Option meminst} {ms : List meminst}
    (h : listModify s.MEMS i f = some ms)
    (hf : ∀ x y, s.MEMS[i]? = some x → f x = some y → x.BYTES.length ≤ y.BYTES.length) :
    MemLe s { s with MEMS := ms } := by
  unfold listModify at h
  split at h
  · simp at h
  · rename_i x hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    refine ⟨by simp, fun a mi ha => ?_⟩
    by_cases e : a = i
    · subst e
      rw [hx] at ha; cases ha
      exact ⟨y, by simp [List.getElem?_set, (List.getElem?_eq_some_iff.mp hx).1], hf _ _ hx hy⟩
    · exact ⟨mi, by simp [List.getElem?_set, Ne.symm e, ha], Nat.le_refl _⟩

theorem spliceM_len {α : Type} {xs ys : List α} {i n : Nat} {f : List α → Option (List α)}
    (h : listSpliceM xs i n f = some ys) : ys.length = xs.length := by
  unfold listSpliceM at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨zs, -, h⟩ := h
    split at h
    · cases h; simp; omega
    · simp at h
  · simp at h

theorem growmem_len {mi mi' : meminst} {n : Nat} (h : «$growmem» mi n = some (some mi')) :
    mi.BYTES.length ≤ mi'.BYTES.length := by
  unfold «$growmem» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    unfold guessC at hv
    split at hv
    · rename_i hex
      have hs := Classical.choose_spec hex
      simp only [Option.some.injEq] at hv
      rw [hv] at hs
      obtain ⟨g, -, hk⟩ := hs
      obtain ⟨m3, at', i, j, sh, bs, i'⟩ := g
      simp only at hk
      repeat' (first | (simp at hk; done) | split at hk)
      simp only [Option.some.injEq] at hk; subst hk; subst_vars
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
      destr
      have e1 := decEq' (a := mi) ‹_›
      have e2 := decEq' (a := m3) ‹_›
      subst e1 e2
      simp
    · split at hv <;> simp at hv

section
variable {z z' : state} {l l' : List instr}

macro "same_mems " d:ident : tactic => `(tactic| (
  apply memLe_eq; cases z
  simp only [$d:ident, Option.bind_eq_some_iff, bind, Option.some.injEq] at *
  destr; subst_vars; simp [cstore, «$sof», «$store», «$fof», «$frame»]))

theorem ml_local {x v} (h : «$with_local» z x v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_local»
theorem ml_global {x v} (h : «$with_global» z x v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_global»
theorem ml_table {x i v} (h : «$with_table» z x i v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_table»
theorem ml_tableinst {x v} (h : «$with_tableinst» z x v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_tableinst»
theorem ml_elem {x v} (h : «$with_elem» z x v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_elem»
theorem ml_data {x v} (h : «$with_data» z x v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_data»
theorem ml_struct {x i v} (h : «$with_struct» z x i v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_struct»
theorem ml_array {x i v} (h : «$with_array» z x i v = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems «$with_array»

theorem ml_mem {x i j bs} (h : «$with_mem» z x i j bs = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by
  cases z
  simp only [«$with_mem», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  simp only [cstore, «$sof»]
  refine memLe_modify ‹_› fun x y _ hy => ?_
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hy
  destr; subst_vars
  exact Nat.le_of_eq (spliceM_len ‹_›).symm

theorem ml_grow {x mi m0 n} (hg : «$growmem» m0 n = some (some mi)) (hm : «$mem» z x = some m0)
    (h : «$with_meminst» z x mi = some z') :
    MemLe (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by
  cases z
  simp only [«$with_meminst», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  simp only [«$mem», Option.bind_eq_some_iff, bind, Option.some.injEq] at hm
  destr; subst_vars
  simp only [cstore, «$sof»]
  refine memLe_modify ‹_› fun x y hx hy => ?_
  cases hy
  simp only [«$sof», «$store», «$fof», «$frame»] at *
  have := growmem_len hg
  grind

end



section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 호스트 응답이 메모리를 줄이지 않는다 -/
def HostMemLe : Prop :=
  ∀ hf s args s' r, hostcallresult.RES s' r ∈ «$hostcall» hf s args → MemLe s s'

set_option maxHeartbeats 16000000 in
/-- **IL 스텝은 메모리를 줄이지 않는다** (호스트 응답이 그러면) -/
theorem step_memLe' (hH : HostMemLe) {c c' : config} (h : Step c c') : MemLe (cstore c) (cstore c') := by
  induction h
  all_goals first
    | exact memLe_refl _
    | assumption
    | skip
  all_goals
    (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *) <;> destr <;> (try subst_vars)
  all_goals first
    | exact memLe_refl _
    | assumption
    | exact ml_local ‹_›
    | exact ml_global ‹_›
    | exact ml_table ‹_›
    | exact ml_tableinst ‹_›
    | exact ml_elem ‹_›
    | exact ml_data ‹_›
    | exact ml_struct ‹_›
    | exact ml_array ‹_›
    | exact ml_mem ‹_›
    | (have e := decEq' ‹_›; subst e; exact ml_grow ‹_› ‹_› ‹_›)
    | exact hH _ _ _ _ _ (ofDecP (p := hostcallresult.RES _ _ ∈ «$hostcall» _ _ _) ‹_›)

theorem steps_memLe (hH : HostMemLe) {c c' : config} (h : Steps c c') : MemLe (cstore c) (cstore c') := by
  induction h with
  | refl => exact memLe_refl _
  | trans _ _ _ _ _ _ hs _ ih => exact memLe_trans (step_memLe' hH hs) ih

theorem eval_memLe (hH : HostMemLe) {z z' : state} {e : expr} {vs : List val} (h : Eval_expr z e z' vs) :
    MemLe («$sof» z) («$sof» z') := by
  cases h with
  | rule0 _ _ _ _ hs => exact steps_memLe hH hs

end

theorem noHost_memLe : @HostMemLe noHost := fun _ _ _ _ _ h => by cases h

variable (I : Impl)

theorem step_memLe {c c' : config} (h : IStep I noHost c c') : MemLe (cstore c) (cstore c') :=
  @step_memLe' I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
    I.laneselect I.rtrunc noHost noHost_memLe c c' h

end Jeongbon.Logic
