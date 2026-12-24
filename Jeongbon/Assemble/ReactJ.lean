import Jeongbon.Assemble.ReactG

/-!
# 표준 불변식 위의 import: 스트림과 퓨처 (무신뢰, design.md 8.12.1의 2)

내장 함수를 셋으로 나눈다: 호스트 상태만 고치는 앞부분(`…P`, `UWP`로 증명한다), 바깥 차례(`Trn`), 사건을 기다리거나 받는 뒷부분(`EndFin`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

def endsNewP (stream : Bool) (t : Option ValType) : Prog (Nat × Nat) := do
  let r ← newObj (.send { t := t, stream := stream, readable := true, owned := true })
  let w ← newObj (.send { t := t, stream := stream, readable := false, owned := true, other := some r })
  modEnd r fun e => { e with other := some w }
  let ri ← handlesAdd r
  modEnd r fun e => { e with index := some ri }
  let wi ← handlesAdd w
  modEnd w fun e => { e with index := some wi }
  pure (ri, wi)

def copyP (stream readable : Bool) (t : Option ValType) (c : Canon) (xs : List (CoreValType × Nat)) : Prog Nat := do
  let i ← arg xs 0
  let o ← handlesGet i
  let e ← getEnd o
  checkEnd e stream readable t
  trapIf (e.state ≠ .IDLE)
  trapIf (e.w.wset.isSome && !c.cx.async_)
  let cx : Opts := { c.cx with direction := if readable then .lower else .lift }
  let ptr ← arg xs 1
  let n ← if stream then arg xs 2 else pure 1
  let buffer ← guestBuffer e.t c cx ptr n
  endCopy o buffer
  pure o

def cancelP (stream readable : Bool) (t : Option ValType) (async_ : Bool) (xs : List (CoreValType × Nat)) : Prog Nat := do
  let o ← handlesGet (← arg xs 0)
  let e ← getEnd o
  checkEnd e stream readable t
  trapIf (e.state ≠ .COPYING)
  trapIf e.w.hasSyncWaiter
  trapIf (e.w.wset.isSome && !async_)
  endCancel o
  pure o

def dropEndP (stream readable : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) : Prog Unit := do
  let o ← handlesRemove (← arg xs 0)
  let e ← getEnd o
  checkEnd e stream readable t
  trapIf (e.state = .COPYING ∨ e.state = .CANCELLING_COPY)
  trapIf (!stream && !readable && e.state ≠ .DONE)
  endDrop o

def forwardP (stream : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) : Prog Unit := do
  let r ← handlesRemove (← arg xs 0)
  let re ← getEnd r
  checkEnd re stream true t
  trapIf (re.state ≠ .IDLE ∨ re.w.wset.isSome)
  let w ← handlesRemove (← arg xs 1)
  let we ← getEnd w
  checkEnd we stream false t
  trapIf (we.state ≠ .IDLE ∨ we.w.wset.isSome)
  endForward r w

/-- 사건을 받아 답한다 -/
def endAns (o : Nat) : Prog Unit := do
  let (_, _, payload) ← getPendingEvent o
  answer [(.i32, payload)]

def endTail (async_ : Bool) (o : Nat) : Prog Unit := do
  if !(← getState).hasPendingEvent o && async_ then answer [(.i32, BLOCKED)] else do
    if !(← getState).hasPendingEvent o then waitForPendingEvent o
    endAns o

theorem bind_eq' {α β : Type} (p : Prog α) (f : α → Prog β) : (p >>= f) = p.bind f := rfl
theorem pure_eq' {α : Type} (a : α) : (pure a : Prog α) = .ret a := rfl
theorem ret_bind' {α β : Type} (a : α) (f : α → Prog β) : (Prog.ret a).bind f = f a := rfl

theorem endsNew_eq (st : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) :
    builtin (.endsNew st t) xs = checkMayLeave.bind fun _ => (endsNewP st t).bind fun p => answer [(.i64, p.1 ||| (p.2 <<< 32))] := by
  simp only [builtin, endsNewP, bind_eq', pure_eq', prog_assoc, ret_bind']

theorem copy_eq (st rd : Bool) (t : Option ValType) (c : Canon) (xs : List (CoreValType × Nat)) :
    builtin (.copy st rd t c) xs = checkMayLeave.bind fun _ => (copyP st rd t c xs).bind fun o => (outsideTurn).bind fun _ => endTail c.cx.async_ o := by
  cases st <;> simp only [builtin, copyP, endTail, endAns, bind_eq', pure_eq', prog_assoc, ret_bind', if_true, Bool.false_eq_true, if_false]

theorem cancel_eq (st rd : Bool) (t : Option ValType) (as : Bool) (xs : List (CoreValType × Nat)) :
    builtin (.cancelCopy st rd t as) xs = checkMayLeave.bind fun _ => (cancelP st rd t as xs).bind fun o => (outsideTurn).bind fun _ => endTail as o := by
  simp only [builtin, cancelP, endTail, endAns, bind_eq', pure_eq', prog_assoc, ret_bind']

theorem dropEnd_eq (st rd : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) :
    builtin (.dropEnd st rd t) xs = checkMayLeave.bind fun _ => (dropEndP st rd t xs).bind fun _ => (outsideTurn).bind fun _ => answer [] := by
  simp only [builtin, dropEndP, bind_eq', prog_assoc]

theorem forward_eq (st : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) :
    builtin (.forward st t) xs = checkMayLeave.bind fun _ => (forwardP st t xs).bind fun _ => (outsideTurn).bind fun _ => answer [] := by
  simp only [builtin, forwardP, bind_eq', prog_assoc]

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

/-- 앞부분의 의무 -/
def UPre (cn : Canon) {α : Type} (p : Prog α) (r : CS) (W : CW E.C (WT G)) (s : store) (R : α → CW E.C (WT G) → store → Prop) : Prop :=
  Room E W ∧ UWP K cn (CanTrap E W) (· = r.task) (fun a V s' => R a { W with V := V } s') p W.V s

/-- 끝 `o`의 사건을 받아 답한다 -/
def EndTake (o : Nat) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  TakeEv W.V (CanTrap E W) (· = r.task) o fun ev V => Q [(.i32, ev.2.2)] r { W with V := V } s

/-- 사건이 있으면 받고, 없으면 비동기는 `BLOCKED`를 답하고 동기는 기다린다 -/
def EndFin (as : Bool) (o : Nat) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  let sw (x : End) (b : Bool) : Obj := .send { x with w := { x.w with hasSyncWaiter := b } }
  ∃ x, W.V.ob o = some (.send x) ∧
    if x.w.pending.isSome = true then EndTake E o r W s Q
    else if as = true then Q [(.i32, BLOCKED)] r W s
    else CoreWait E I r { W with V := W.V.setO o (some (sw x true)) } s fun W2 s2 => ∃ x2, W2.V.ob o = some (.send x2) ∧
      (x2.w.pending.isSome = true → EndTake E o r { W2 with V := W2.V.setO o (some (sw x2 false)) } s2 Q)

def EndsNewOk (cn : Canon) (st : Bool) (t : Option ValType) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  UPre E K cn (endsNewP st t) r W s fun p => Q [(.i64, p.1 ||| (p.2 <<< 32))] r
def CopyOk (cn : Canon) (st rd : Bool) (t : Option ValType) (c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  UPre E K cn (copyP st rd t c xs) r W s fun o W1 s1 => Trn E K W1 s1 fun W2 s2 => EndFin E I c.cx.async_ o r W2 s2 Q
def CancelOk (cn : Canon) (st rd : Bool) (t : Option ValType) (as : Bool) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  UPre E K cn (cancelP st rd t as xs) r W s fun o W1 s1 => Trn E K W1 s1 fun W2 s2 => EndFin E I as o r W2 s2 Q
def DropEndOk (cn : Canon) (st rd : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  UPre E K cn (dropEndP st rd t xs) r W s fun _ W1 s1 => Trn E K W1 s1 (Q [] r)
def ForwardOk (cn : Canon) (st : Bool) (t : Option ValType) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  UPre E K cn (forwardP st t xs) r W s fun _ W1 s1 => Trn E K W1 s1 (Q [] r)

end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q0 : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))} {Q : AnsP E.C G} {xs : List (CoreValType × Nat)}

theorem ans_dir (hA : Ans E K r d An Q) {d' : Bool} (h : d' = true → d = true) : Ans E K r d' An Q :=
  fun rs r' W' s' d'' wd' a1 a2 => hA rs r' W' s' d'' wd' a1 fun a3 => h (a2 a3)

theorem On.pend (h : On E K r W d wd) {o : Nat} {x : End} (hx : W.V.ob o = some (.send x)) : wd.hs.hasPendingEvent o = x.w.pending.isSome := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h; exact hs_pend hw.run.base.rel hx

theorem i_endTake (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {o : Nat} {x : End} (hx : W.V.ob o = some (.send x)) (hp : x.w.pending.isSome = true) (h1 : EndTake E o r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (endAns o) Never wd s :=
  o_take h h1 (by rw [h.pend hx]; exact hp) fun ev V' wd' h2 h3 => i_ans hA h3 hs0 h2

theorem i_endFin (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {as : Bool} {o : Nat} (h1 : EndFin E I as o r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (endTail as o) Never wd s := by
  obtain ⟨x, hx, h1⟩ := h1
  have h0 := h
  have hp := h.pend hx
  obtain ⟨hs, L, rfl⟩ := h.fr
  dsimp only at hp
  show TWP E _ X An Go cn _ (if (!hs.hasPendingEvent o && as) = true then answer [(.i32, BLOCKED)] else
    getState.bind fun hs => if (!hs.hasPendingEvent o) = true then (waitForPendingEvent o).bind fun _ => endAns o else endAns o) _ _ _
  have tl : TWP E (stdS E K I) X An Go cn (r.task + 2) (if (!hs.hasPendingEvent o) = true then (waitForPendingEvent o).bind fun _ => endAns o else endAns o) Never ⟨.up W.w, hs, L, d, none⟩ s →
      TWP E (stdS E K I) X An Go cn (r.task + 2) (getState.bind fun hs => if (!hs.hasPendingEvent o) = true then (waitForPendingEvent o).bind fun _ => endAns o else endAns o) Never ⟨.up W.w, hs, L, d, none⟩ s := id
  rw [hp] at tl ⊢
  cases hq : x.w.pending.isSome with
  | true =>
    rw [if_pos hq] at h1
    simp only [hq, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false] at tl ⊢
    refine tl ?_
    exact i_endTake hA h0 hs0 hx hq h1
  | false =>
    rw [if_neg (by simp [hq])] at h1
    cases as with
    | true => simp only [Bool.not_false, Bool.true_and, if_true]; rw [if_pos rfl] at h1; exact i_ans hA h0 hs0 h1
    | false =>
      simp only [hq, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false, if_true] at tl ⊢
      refine tl ?_
      rw [if_neg (by simp)] at h1
      have e1 : W.V.wt o = some x.w := by unfold HV.wt; rw [hx]
      have e2 : ∀ w, W.V.setW o w = W.V.setO o (some (.send { x with w := w })) := fun w => by unfold HV.setW; rw [hx]; rfl
      unfold waitForPendingEvent
      show TWP E _ X An Go cn _ (((modWaitable o _).bind fun _ => (waitUntil (.waitable o)).bind fun _ => modWaitable o _).bind _) _ _ _
      rw [prog_assoc]
      refine o_modW h0 e1 fun wd1 h2 => ?_
      rw [e2] at h2
      rw [prog_assoc]
      refine o_wait h2 hs0 h1 fun W2 s2 q2 hs2 L2 d2 c1 c2 c3 c4 c5 => ?_
      obtain ⟨x2, c6, c7⟩ := c1
      have c8 : x2.w.pending.isSome = true := by rw [← c5.pend c6]; exact c3
      have e3 : W2.V.wt o = some x2.w := by unfold HV.wt; rw [c6]
      have e4 : ∀ w, W2.V.setW o w = W2.V.setO o (some (.send { x2 with w := w })) := fun w => by unfold HV.setW; rw [c6]; rfl
      refine o_modW c5 e3 fun wd3 c9 => ?_
      rw [e4] at c9
      exact i_endTake (x := { x2 with w := { x2.w with hasSyncWaiter := false } }) (ans_dir hA c4) c9 c2 (by simp [HV.setO, upd]) c8 (c7 c8)

theorem i_endsNew (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {st : Bool} {t : Option ValType} (h1 : EndsNewOk E K cn st t r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.endsNew st t) xs) Never wd s := by
  rw [endsNew_eq]
  exact o_ml h (o_uwp hK hX h hs0 h1.1 h1.2 fun p V' wd' s' h2 h3 h4 => i_ans hA h3 h4 h2)

theorem i_copy (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {st rd : Bool} {t : Option ValType} {c : Canon} (h1 : CopyOk E K I cn st rd t c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.copy st rd t c) xs) Never wd s := by
  rw [copy_eq]
  exact o_ml h (o_uwp hK hX h hs0 h1.1 h1.2 fun p V' wd' s' h2 h3 h4 => o_turn h3 h2 fun W1 s1 q1 hs1 L1 a3 a4 a5 a6 => i_endFin hA a6 a4 a3)

theorem i_cancel (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {st rd : Bool} {t : Option ValType} {as : Bool} (h1 : CancelOk E K I cn st rd t as xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.cancelCopy st rd t as) xs) Never wd s := by
  rw [cancel_eq]
  exact o_ml h (o_uwp hK hX h hs0 h1.1 h1.2 fun p V' wd' s' h2 h3 h4 => o_turn h3 h2 fun W1 s1 q1 hs1 L1 a3 a4 a5 a6 => i_endFin hA a6 a4 a3)

theorem i_dropEnd (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {st rd : Bool} {t : Option ValType} (h1 : DropEndOk E K cn st rd t xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.dropEnd st rd t) xs) Never wd s := by
  rw [dropEnd_eq]
  exact o_ml h (o_uwp hK hX h hs0 h1.1 h1.2 fun p V' wd' s' h2 h3 h4 => o_turn h3 h2 fun W1 s1 q1 hs1 L1 a3 a4 a5 a6 => i_ans hA a6 a4 a3)

theorem i_forward (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {st : Bool} {t : Option ValType} (h1 : ForwardOk E K cn st t xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.forward st t) xs) Never wd s := by
  rw [forward_eq]
  exact o_ml h (o_uwp hK hX h hs0 h1.1 h1.2 fun p V' wd' s' h2 h3 h4 => o_turn h3 h2 fun W1 s1 q1 hs1 L1 a3 a4 a5 a6 => i_ans hA a6 a4 a3)

end
end Jeongbon.Assemble.React
