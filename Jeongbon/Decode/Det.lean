import Jeongbon.Decode.FBytes
import Jeongbon.Decode.Shape
import Jeongbon.Decode.OkC
import Lean

/-! # 디코드의 결정성: 너그러운 파서와 소비 정리 (무신뢰, design.md 8.2 "디코드와 검증 규칙")

문법 `G`마다 파서 `p`와 소비 정리 `Cons G p`(`G b v`이면 `p (b ++ r) = some (v, r)`)를 둔다.
같은 바이트의 두 유도는 같은 파서 결과를 내므로 값과 읽은 길이가 같다(`det_of_cons`).
-/

namespace Jeongbon.Decode
open Jeongbon.Wasm

/-- 파서: 남은 바이트를 받아 값과 남은 바이트를 낸다. -/
abbrev P (α : Type) := List Nat → Option (α × List Nat)

/-- 소비 정리 -/
def Cons {α : Type} (G : List Nat → α → Prop) (p : P α) : Prop :=
  ∀ {b : List Nat} {v : α}, G b v → ∀ r, p (b ++ r) = some (v, r)

/-- 결정성: 두 유도가 같은 바이트 흐름의 앞부분을 읽으면 읽은 길이와 값이 같다. -/
def Det {α : Type} (G : List Nat → α → Prop) : Prop :=
  ∀ {b v b' v'} {r r' : List Nat}, G b v → G b' v' → b ++ r = b' ++ r' → b = b' ∧ v = v'

theorem det_of_cons {α : Type} {G : List Nat → α → Prop} {p : P α} (h : Cons G p) : Det G := by
  intro b v b' v' r r' hb hb' e
  have h1 := h hb r
  have h2 := h hb' r'
  rw [e, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨List.append_cancel_right e, rfl⟩

/-- 같은 식에서 계산된 값은 같다 -/
theorem some_inj' {α : Type} {o : Option α} {v v' : α} (h : o = some v) (h' : o = some v') : v = v' :=
  Option.some.inj (h.symm.trans h')

/-! ## 증명 전술 -/

open Lean Meta Elab Tactic

/-- 가정 하나를 푼다. 푼 것이 있으면 새 목표들을 낸다. -/
def destrStep (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      return some (gs.toList.map (·.mvarId))
    if ty.isAppOfArity ``Eq 3 then
      let a := ty.getArg! 1
      let b := ty.getArg! 2
      if b.isConstOf ``Bool.true then
        if a.isAppOfArity ``and 2 || a.isAppOfArity ``Bool.and 2 then
          let e ← mkAppM ``Bool.and_eq_true #[a.getArg! 0, a.getArg! 1]
          let t ← mkAppM ``And #[← mkEq (a.getArg! 0) b, ← mkEq (a.getArg! 1) b]
          let r ← g.replaceLocalDecl d.fvarId t e
          return some [r.mvarId]
        if a.isAppOfArity ``Decidable.decide 2 then
          let e := mkApp2 (mkConst ``decide_eq_true_eq) (a.getArg! 0) (a.getArg! 1)
          let r ← g.replaceLocalDecl d.fvarId (a.getArg! 0) e
          return some [r.mvarId]
      let ca ← withReducible (whnf a)
      let cb ← withReducible (whnf b)
      if (← isConstructorApp ca) && (← isConstructorApp cb) && !ca.isRawNatLit && !(ca.isAppOfArity ``OfNat.ofNat 3) then
        try
          match ← Lean.Meta.injection g d.fvarId with
          | .solved => return some []
          | .subgoal g' _ _ => return some [g']
        catch _ => pure ()
  return none

/-- 모든 목표에서 더 풀 것이 없을 때까지 푼다. -/
partial def destrCore : TacticM Unit := do
  let rec go (g : MVarId) : MetaM (List MVarId) := do
    match ← destrStep g with
    | some gs => return (← gs.mapM go).flatten
    | none => return [g]
  let gs ← getGoals
  match gs with
  | g :: rest => setGoals ((← go g) ++ rest)
  | [] => pure ()

elab "destr" : tactic => withMainContext do
  destrCore
  evalTactic (← `(tactic| try subst_vars))
  if (← getGoals).isEmpty then return
  withMainContext destrCore
  evalTactic (← `(tactic| try subst_vars))

/-- 타입이 `uN _`인 지역 변수를 모두 생성자로 나눈다(값 패턴을 거꾸로 맞출 때). -/
elab "cases_uN" : tactic => withMainContext do
  let g ← getMainGoal
  let mut gs := [g]
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let ty ← whnf (← instantiateMVars d.type)
    if ty.isAppOfArity ``Jeongbon.Wasm.uN 1 then
      let mut next := []
      for g' in gs do
        let r ← g'.cases d.fvarId
        next := next ++ r.toList.map (·.mvarId)
      gs := next
  replaceMainGoal gs

/-! ## 바이트 -/

def pbyte : P byte
  | b :: r => some (.«%» b, r)
  | [] => none

theorem cons_Bbyte : Cons Bbyte pbyte := by
  intro b v h r
  cases h with | prod0 h1 h2 _ _ h5 =>
  subst h2 h5
  simp only [bind, Option.bind_eq_some_iff] at h1
  obtain ⟨_, _, h⟩ := h1
  cases h; rfl

/-! ## 부호 없는 LEB128 -/

/-- `N`비트 부호 없는 수. 연료는 재귀 깊이(바이트 수)다. -/
def puN : Nat → (N' : N) → P (uN N')
  | 0, _ => fun _ => none
  | f + 1, N' => fun
    | b :: r =>
      if b < 2 ^ 7 then (if b < 2 ^ N' then some (.«%» b, r) else none)
      else if N' ≤ 7 then none
      else match puN f ((intToNat ((N' : Int) - ((7 : Nat) : Int)) >>= fun v => some v).getD 0) r with
        | some (.«%» m', r') => some (.«%» (2 ^ 7 * m' + (b - 2 ^ 7)), r')
        | none => none
    | [] => none

/-- 바이트 하나의 유도는 그 바이트다 -/
theorem Bbyte_inv {b : List Nat} {v : byte} (h : Bbyte b v) : ∃ k, b = [k] ∧ v = .«%» k ∧ k ≤ 255 := by
  cases h with | prod0 h1 h2 _ h4 h5 =>
  subst h2 h5
  simp only [bind, Option.bind_eq_some_iff] at h1
  obtain ⟨_, _, h⟩ := h1
  exact ⟨_, rfl, (Option.some.inj h).symm, h4⟩

/-- `ok?` 꼴 값 계산 -/
theorem bind_some_eq {α β : Type} {o : Option α} {f : α → Option β} {v : β} :
    (o >>= f) = some v ↔ ∃ a, o = some a ∧ f a = some v := Option.bind_eq_some_iff

theorem cons_BuN : ∀ {N' : N} {b : List Nat} {v : uN N'}, BuN N' b v →
    ∀ r f, b.length < f → puN f N' (b ++ r) = some (v, r) := by
  intro N' b v h
  induction h with
  | prod0 h1 h2 hb hc =>
    intro r f hf
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h1 h2
    obtain ⟨_, _, h2⟩ := h2; cases h2
    obtain ⟨_, _, h1⟩ := h1; cases h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp [puN, hc.1, hc.2]
  | prod1 h1 _ _ _ _ he h4 h5 hb h6 h7 _ hc ih =>
    intro r f hf
    subst he h4 h6
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h5
    obtain ⟨_, _, h5⟩ := h5; cases h5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.length_append, List.length_singleton] at hf
    have := ih r f (by omega)
    simp only [bind_some_eq] at h7
    obtain ⟨_, _, h7⟩ := h7; cases h7
    have hn := Nat.not_lt.mpr hc.1
    rw [List.append_assoc, List.singleton_append]
    dsimp only [puN]
    rw [if_neg hn, if_neg (Nat.not_le.mpr hc.2), this]
    simp only [bind_some_eq, intToNat, Option.ite_none_right_eq_some, Option.some.injEq] at h1
    destr
    simp only [Option.some.injEq, Prod.mk.injEq, uN.«%».injEq, and_true]
    omega

/-! ## 부호 있는 LEB128 -/

/-- `sN.wf`의 계산 판정 -/
def swfB (N' : Nat) (i : Int) : Bool :=
  decide (1 ≤ N') && decide (-((2 ^ (N' - 1) : Nat) : Int) ≤ i) && decide (i < ((2 ^ (N' - 1) : Nat) : Int))

theorem swf_iff (N' : Nat) (i : Int) (hN : 1 ≤ N') :
    sN.wf N' (sN.«%» i) ↔ -((2 ^ (N' - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (N' - 1) : Nat) : Int) := by
  have hP := Nat.one_le_two_pow (n := N' - 1)
  have e : ((N' : Int) - ((1 : Nat) : Int)).toNat = N' - 1 := by omega
  constructor
  · intro h
    cases h with
    | «%» h =>
      simp only [intToNat] at h
      rw [if_pos (by omega)] at h
      simp only [e, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      revert h hP
      generalize 2 ^ (N' - 1) = P
      intro hP h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  · intro h
    refine sN.wf.«%» ?_
    simp only [intToNat]
    rw [if_pos (by omega)]
    simp only [e, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    revert h hP
    generalize 2 ^ (N' - 1) = P
    intro hP h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem sN_pos {N' : Nat} {i : Int} (h : sN.wf N' (sN.«%» i)) : 1 ≤ N' := by
  cases h with
  | «%» hc =>
    apply Classical.byContradiction; intro hn
    simp only [intToNat] at hc
    rw [if_neg (by omega)] at hc
    simp at hc

theorem swfB_iff {N' : Nat} {i : Int} : swfB N' i = true ↔ sN.wf N' (sN.«%» i) := by
  constructor
  · intro h
    simp only [swfB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (swf_iff N' i h.1.1).mpr ⟨h.1.2, h.2⟩
  · intro h
    have h1 := sN_pos h
    have := (swf_iff N' i h1).mp h
    simp only [swfB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, this.1⟩, this.2⟩

theorem sok_wf {N' : Nat} {i : Int} {x : sN N'} (h : sN.«%».ok? N' i = some x) : sN.wf N' (sN.«%» i) := by
  unfold sN.«%».ok? at h
  split at h
  · exact sN.wf.«%» (by assumption)
  · cases h

def psN : Nat → (N' : N) → P (sN N')
  | 0, _ => fun _ => none
  | f + 1, N' => fun
    | b :: r =>
      if b < 2 ^ 6 then (if swfB N' b then some (.«%» (b : Int), r) else none)
      else if b < 2 ^ 7 then (if swfB N' ((b : Int) - 2 ^ 7) then some (.«%» ((b : Int) - 2 ^ 7), r) else none)
      else if N' ≤ 7 then none
      else match psN f ((intToNat ((N' : Int) - ((7 : Nat) : Int)) >>= fun v => some v).getD 0) r with
        | some (.«%» i, r') => some (.«%» (2 ^ 7 * i + ((b : Int) - 2 ^ 7)), r')
        | none => none
    | [] => none

theorem cons_BsN : ∀ {N' : N} {b : List Nat} {v : sN N'}, BsN N' b v →
    ∀ r f, b.length < f → psN f N' (b ++ r) = some (v, r) := by
  intro N' b v h
  induction h with
  | prod0 h1 h2 hb hc =>
    intro r f hf
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h1 h2
    destr
    simp only [bind_some_eq] at hc
    destr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hw := swfB_iff.mpr (sok_wf (by assumption))
    simp_all [psN]
  | prod1 h1 h2 hb hc =>
    intro r f hf
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h1 h2
    destr
    simp only [bind_some_eq] at hc
    destr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [Nat.reducePow] at *
    have hw := swfB_iff.mpr (sok_wf (by assumption))
    simp only [List.singleton_append, psN, Nat.reducePow, if_neg (show ¬ k < 64 by omega),
      if_pos (show k < 128 by omega)]
    rw [if_pos (by simpa using hw)]
    rfl
  | @prod2 N'' _ i _ _ _ _ _ _ _ h1 _ _ _ _ _ _ he h4 h5 hb h6 h7 hc0 ih =>
    intro r f hf
    have hN : 7 < N'' := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
      exact hc0.2
    subst he h4 h6
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h5 h1
    destr
    simp only [Nat.reducePow] at *
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.length_append, List.length_singleton] at hf
    have := ih r f (by omega)
    rw [List.append_assoc, List.singleton_append]
    dsimp only [psN]
    simp only [Nat.reducePow]
    dsimp only [n] at *
    rw [if_neg (show ¬ k < 64 by omega), if_neg (show ¬ k < 128 by omega), if_neg (Nat.not_le.mpr hN), this]
    cases i
    simp

/-! ## 정수 -/

def piN (f : Nat) (N' : N) : P (iN N') := fun s =>
  match psN f N' s with
  | some (i, s) => match ((((«$inv_signed_» (N') (((match i with | sN.«%» x0 => x0)))) >>= fun v2 => some (v2)) >>= fun v3 => (@uN.«%».ok? (N') (v3)) >>= fun _ => some (@uN.«%» (N') (v3))) >>= fun v4 => some (v4)) with
    | some v => some (v, s)
    | none => none
  | none => none

theorem cons_BiN {N' : N} {b : List Nat} {v : iN N'} (h : BiN N' b v) :
    ∀ r f, b.length < f → piN f N' (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with | prod0 h1 _ hb =>
  simp only [piN, cons_BsN hb r f hf, h1]

/-! ## 감싼 문법과 리터럴로 고르는 문법 -/

def pu32 (f : Nat) : P u32 := puN f 32

theorem cons_Bu32 {b : List Nat} {v : u32} (h : Bu32 b v) : ∀ r f, b.length < f → pu32 f (b ++ r) = some (v, r) := by
  cases h with | prod0 _ h => exact cons_BuN h

def pu64 (f : Nat) : P u64 := puN f 64

theorem cons_Bu64 {b : List Nat} {v : u64} (h : Bu64 b v) : ∀ r f, b.length < f → pu64 f (b ++ r) = some (v, r) := by
  cases h with | prod0 _ h => exact cons_BuN h

def pnumtype : P numtype
  | 124 :: r => some (.F64, r)
  | 125 :: r => some (.F32, r)
  | 126 :: r => some (.I64, r)
  | 127 :: r => some (.I32, r)
  | _ => none

theorem cons_Bnumtype : Cons Bnumtype pnumtype := by
  intro b v h r
  cases h <;> (subst_vars; rfl)

def plimits (f : Nat) : P (addrtype × limits)
  | 0 :: r => match pu64 f r with
    | some (.«%» n', r) => some ((.I32, .«[%..%]» (.«%» n') none), r)
    | none => none
  | 1 :: r => match pu64 f r with
    | some (.«%» n', r) => match pu64 f r with
      | some (.«%» m', r) => some ((.I32, .«[%..%]» (.«%» n') (some (.«%» m'))), r)
      | none => none
    | none => none
  | 4 :: r => match pu64 f r with
    | some (.«%» n', r) => some ((.I64, .«[%..%]» (.«%» n') none), r)
    | none => none
  | 5 :: r => match pu64 f r with
    | some (.«%» n', r) => match pu64 f r with
      | some (.«%» m', r) => some ((.I64, .«[%..%]» (.«%» n') (some (.«%» m'))), r)
      | none => none
    | none => none
  | _ => none

theorem cons_Blimits {b : List Nat} {v : addrtype × limits} (h : Blimits b v) :
    ∀ r f, b.length < f → plimits f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h <;> (
    subst_vars
    simp only [bind_some_eq] at *
    destr
    simp only [List.length_append, List.length_singleton] at hf
    simp only [List.singleton_append, List.append_assoc, List.cons_append]
    unfold plimits
    simp (disch := first | assumption | omega) only [List.nil_append, cons_Bu64] )

/-! ## 반복 -/

/-- `k`번 되풀이 -/
def prep {α : Type} (p : Nat → P α) (f : Nat) : Nat → P (List α)
  | 0 => fun r => some ([], r)
  | k + 1 => fun r => match p f r with
    | some (x, r') => match prep p f k r' with
      | some (xs, r'') => some (x :: xs, r'')
      | none => none
    | none => none

theorem cons_rep {α : Type} {G : List Nat → α → Prop} {p : Nat → P α}
    (hG : ∀ {b v}, G b v → ∀ r f, b.length < f → p f (b ++ r) = some (v, r)) :
    ∀ {ws : List (List Nat)} {vs : List α}, vs.length = ws.length →
    (∀ i, i < ws.length → ∀ w v, ws[i]? = some w → vs[i]? = some v → G w v) →
    ∀ r f, ws.flatten.length < f → prep p f ws.length (ws.flatten ++ r) = some (vs, r) := by
  intro ws
  induction ws with
  | nil => intro vs hl _ r f _; cases vs <;> simp_all [prep]
  | cons w ws ih =>
    intro vs hl hall r f hf
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.flatten_cons, List.length_append] at hf
      have h0 := hG (hall 0 (by simp) w v rfl rfl) (ws.flatten ++ r) f (by omega)
      have h1 := ih hl (fun i hi w' v' h1 h2 => hall (i + 1) (by simp; omega) w' v' (by simpa using h1) (by simpa using h2)) r f (by omega)
      simp only [List.length_cons, prep, List.flatten_cons, List.append_assoc, h0, h1]

/-- 길이가 앞에 붙은 목록 -/
def plist {α : Type} (p : Nat → P α) (f : Nat) : P (List α) := fun s =>
  match pu32 f s with
  | some (.«%» n', r) => prep p f n' r
  | none => none

theorem cons_Blist {α : Type} {BX : List Nat → α → Prop} {p : Nat → P α}
    (hG : ∀ {b v}, BX b v → ∀ r f, b.length < f → p f (b ++ r) = some (v, r))
    {b : List Nat} {v : List α} (h : Blist α BX b v) :
    ∀ r f, b.length < f → plist p f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with
  | prod0 h1 he h2 h3 hb h4 h5 h6 h7 h8 =>
    subst_vars
    simp only [bind_some_eq] at *
    destr
    simp only [List.length_append] at hf
    have hr := cons_rep hG h6 h8 r f (by omega)
    simp only [List.append_assoc, plist]
    simp (disch := first | assumption | omega) only [cons_Bu32]
    exact hr

/-! ## 멈춤 바이트까지 되풀이 -/

def pstar {α : Type} (p : P α) (stop : Nat → Bool) : Nat → P (List α)
  | 0 => fun _ => none
  | g + 1 => fun s => match s with
    | [] => none
    | k :: t => if stop k then some ([], k :: t) else
      match p (k :: t) with
      | some (x, s') => match pstar p stop g s' with
        | some (xs, s'') => some (x :: xs, s'')
        | none => none
      | none => none

theorem cons_star {α : Type} {G : List Nat → α → Prop} {q : Nat → P α} {stop : Nat → Bool}
    (hd : ∀ {b v}, G b v → ∃ k t, b = k :: t ∧ stop k = false) :
    ∀ {ws : List (List Nat)} {vs : List α}, vs.length = ws.length →
    (∀ i, i < ws.length → ∀ w v, ws[i]? = some w → vs[i]? = some v → G w v) →
    (∀ i, i < ws.length → ∀ w v, ws[i]? = some w → vs[i]? = some v →
      ∀ r f, w.length < f → q f (w ++ r) = some (v, r)) →
    ∀ k r g h, stop k = true → ws.flatten.length < g → ws.flatten.length < h →
      pstar (q g) stop h (ws.flatten ++ k :: r) = some (vs, k :: r) := by
  intro ws
  induction ws with
  | nil =>
    intro vs hl _ _ k r g h hk _ hh
    cases vs with
    | cons => simp at hl
    | nil =>
      obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp at hh; omega⟩
      simp [pstar, hk]
  | cons w ws ih =>
    intro vs hl hG hp k r g h hk hg hh
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.flatten_cons, List.length_append] at hg hh
      have hw := hG 0 (by simp) w v rfl rfl
      obtain ⟨k0, t, rfl, hk0⟩ := hd hw
      have h0 := hp 0 (by simp) (k0 :: t) v rfl rfl (ws.flatten ++ k :: r) g (by omega)
      have h1 := ih hl (fun i hi w' v' h1 h2 => hG (i + 1) (by simp; omega) w' v' (by simpa using h1) (by simpa using h2))
        (fun i hi w' v' h1 h2 => hp (i + 1) (by simp; omega) w' v' (by simpa using h1) (by simpa using h2))
        k r g (h - 1) hk (by omega) (by simp only [List.length_cons] at hh; omega)
      obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp only [List.length_cons] at hh; omega⟩
      simp only [List.flatten_cons, List.append_assoc, List.cons_append] at h0 ⊢
      simp only [pstar, hk0, h0, Nat.add_sub_cancel] at h1 ⊢
      simp [h1]

/-- 명령 되풀이를 멈추는 바이트: `end`(0x0B)와 `else`(0x05) -/
def stopI (k : Nat) : Bool := k == 11 || k == 5

/-! ## 부동소수 -/

def pbyteF (_ : Nat) : P byte := pbyte

theorem cons_BbyteF {b : List Nat} {v : byte} (h : Bbyte b v) : ∀ r f, b.length < f → pbyteF f (b ++ r) = some (v, r) :=
  fun r _ _ => cons_Bbyte h r

def pfN (f : Nat) (N' : N) : P (fN N') := fun s =>
  match ((ratDiv (((N' : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v8 => ratToNat (v8)) with
  | some c => match prep pbyteF f c s with
    | some (bs, s) => match ((invFB (N') (bs)) >>= fun v9 => some (v9)) with
      | some v => some (v, s)
      | none => none
    | none => none
  | none => none

theorem cons_BfN {N' : N} {b : List Nat} {v : fN N'} (h : BfN N' b v) :
    ∀ r f, b.length < f → pfN f N' (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with | prod0 h1 _ h3 h4 h5 h6 h7 =>
  subst h3 h4
  have hr := cons_rep cons_BbyteF h5 h7 r f hf
  simp only [pfN, h6, hr, ← inv_fbytes_eq, h1]

end Jeongbon.Decode
