import Jeongbon.Assemble.ReactF

/-!
# 표준 불변식 위의 import 2: `waitable-set`, `subtask`, `backpressure`, 오류 문맥 (무신뢰, design.md 8.12.1의 2)
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

/-! ## 그림의 waitable -/

def HV.wt (V : HV) (o : Nat) : Option Waitable := match V.ob o with
  | some (.subtask x) => some x.w
  | some (.send e) => some e.w
  | _ => none

def HV.setW (V : HV) (o : Nat) (w : Waitable) : HV := match V.ob o with
  | some (.subtask x) => { V with ob := upd V.ob o (some (.subtask { x with w := w })) }
  | some (.send e) => { V with ob := upd V.ob o (some (.send { e with w := w })) }
  | _ => V

def HV.setO (V : HV) (o : Nat) (x : Option Obj) : HV := { V with ob := upd V.ob o x }

/-- `Waitable.join`의 뒤쪽 -/
def HV.join2 (V : HV) (o : Nat) (w : Waitable) (wset : Option Nat) (Q : HV → Prop) : Prop :=
  match wset with
  | some ws => ∃ es n, V.ob ws = some (.wset es n) ∧ Q ((V.setW o { w with wset := wset }).setO ws (some (.wset (es ++ [o]) n)))
  | none => Q (V.setW o { w with wset := wset })

/-- `Waitable.join` -/
def HV.join (V : HV) (o : Nat) (wset : Option Nat) (Q : HV → Prop) : Prop :=
  ∃ w, V.wt o = some w ∧ match w.wset with
    | some old => ∃ es n, V.ob old = some (.wset es n) ∧ (V.setO old (some (.wset (es.erase o) n))).join2 o w wset Q
    | none => V.join2 o w wset Q

/-- 사건을 메모리에 적는다 (`unpack_event`의 앞) -/
def unpackPre (c : Canon) (ptr : Nat) (ev : Nat × Nat × Nat) : Prog Unit := do
  let cx : Opts := { c.cx with direction := .lower }
  trapIf (ptr ≠ alignTo ptr 4)
  trapIf (ptr + 8 > (← memLen cx.mem))
  store cx ptr .u32 (.int ev.2.1)
  store cx (ptr + 4) .u32 (.int ev.2.2)

theorem trapIf_bind {b : Prop} [Decidable b] {α : Type} (f : Unit → Prog α) : (trapIf b).bind f = if b then .trap else f () := by unfold trapIf; split <;> rfl

theorem unpack_eq (c : Canon) (ptr : Nat) (ev : Nat × Nat × Nat) : unpackEvent c ptr ev = (unpackPre c ptr ev).bind fun _ => answer [(.i32, ev.1)] := by
  unfold unpackEvent unpackPre
  show (trapIf _).bind _ = ((trapIf _).bind _).bind _
  rw [prog_assoc]
  congr 1; funext _
  show (memLen _).bind _ = ((memLen _).bind _).bind _
  rw [prog_assoc]
  congr 1; funext _
  show (trapIf _).bind _ = ((trapIf _).bind _).bind _
  rw [prog_assoc]
  congr 1

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

def EvOk (cn c : Canon) (ptr : Nat) (ev : Nat × Nat × Nat) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  Room E W ∧ UWP K cn (CanTrap E W) (· = r.task) (fun _ V s' => Q [(.i32, ev.1)] r { W with V := V } s') (unpackPre c ptr ev) W.V s

def WsNewOk (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∀ o, W.V.ob o = none → HAdd (CanTrap E W) (W.V.setO o (some (.wset [] 0))) o fun i V => Q [(.i32, i)] r { W with V := V } s

/-- `waitable-set` `ws`에서 사건 하나를 꺼내 준다 -/
def WsGet (cn c : Canon) (ptr : Nat) (es : List Nat) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∀ o ∈ es, TakeEv W.V (CanTrap E W) (· = r.task) o fun ev V => EvOk E K cn c ptr ev r { W with V := V } s Q

def WsPollOk (cn c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i t' ptr ws es n, xs[0]? = some (t, i) ∧ xs[1]? = some (t', ptr) ∧ W.V.hd i = some ws ∧ W.V.ob ws = some (.wset es n) ∧ WsGet E K cn c ptr es r W s Q ∧
    ((∀ o ∈ es, ((W.V.wt o).bind (·.pending)).isSome = false) → EvOk E K cn c ptr (EventCode.NONE, 0, 0) r W s Q)

def WsWaitOk (cn c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i t' ptr ws es n, xs[0]? = some (t, i) ∧ xs[1]? = some (t', ptr) ∧ W.V.hd i = some ws ∧ W.V.ob ws = some (.wset es n) ∧
    CoreWait E I r { W with V := W.V.setO ws (some (.wset es (n + 1))) } s fun W' s' => ∃ es' n', W'.V.ob ws = some (.wset es' n') ∧
      WsGet E K cn c ptr es' r { W' with V := W'.V.setO ws (some (.wset es' (n' - 1))) } s' Q

def WsDropOk (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i ws, xs[0]? = some (t, i) ∧ W.V.hd i = some ws ∧ W.V.ob ws = some (.wset [] 0) ∧ Q [] r { W with V := { W.V with hd := upd W.V.hd i none, n := W.V.n - 1, ob := upd W.V.ob ws none } } s

def JoinOk (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i t' si o w, xs[0]? = some (t, i) ∧ xs[1]? = some (t', si) ∧ W.V.hd i = some o ∧ W.V.wt o = some w ∧ w.hasSyncWaiter = false ∧
    if si = 0 then W.V.join o none fun V => Q [] r { W with V := V } s
    else ∃ ws es n, W.V.hd si = some ws ∧ W.V.ob ws = some (.wset es n) ∧ W.V.join o (some ws) fun V => Q [] r { W with V := V } s

/-- 다 쓴 객체는 잊어도 된다 -/
def Forget (V : HV) (o : Nat) (Q : HV → Prop) : Prop := Q V ∨ ∃ x, V.ob o = some x ∧ Dead x ∧ Q (V.setO o none)

def SubDropOk (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i o x, xs[0]? = some (t, i) ∧ W.V.hd i = some o ∧ W.V.ob o = some (.subtask x) ∧ x.lenders = none ∧
    ({ W.V with hd := upd W.V.hd i none, n := W.V.n - 1 } : HV).join o none fun V => Forget V o fun V => Q [] r { W with V := V } s

def YieldOk (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop := CoreWait E I r W s fun W' s' => Q [(.i32, 0)] r W' s'

def BpIncOk (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  if W.V.bp + 1 = 2 ^ 16 then CanTrap E W else Q [] r { W with V := { W.V with bp := W.V.bp + 1 } } s
def BpDecOk (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  if W.V.bp - 1 < 0 then CanTrap E W else Q [] r { W with V := { W.V with bp := W.V.bp - 1 } } s

def ErrNewOk (cn c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  let fin (m : Val) (W : CW E.C (WT G)) (s : store) : Prop := ∀ o, W.V.ob o = none → HAdd (CanTrap E W) (W.V.setO o (some (.errorContext m))) o fun i V => Q [(.i32, i)] r { W with V := V } s
  ∃ t ptr t' len, xs[0]? = some (t, ptr) ∧ xs[1]? = some (t', len) ∧ fin (.string "" .UTF8 0) W s ∧
    Room E W ∧ UWP K cn (CanTrap E W) (· = r.task) (fun _ V s' => ∀ x h n, StrOk x h n → E.C.req W.w (.hostString (.string x h n)) → fin (.string x h n) { W with V := V, w := E.C.next W.w (.hostString (.string x h n)) } s')
      (loadStringFromRange { c.cx with direction := .lift } ptr len) W.V s

/-- `error-context.debug-message`의 쓰는 부분 -/
def dbgPre (c : Canon) (ptr : Nat) (msg : Val) : Prog Unit := do
  let cx : Opts := { c.cx with direction := .lower }
  trapIf (ptr ≠ alignTo ptr (alignment cx .string))
  trapIf (ptr + elemSize cx .string > (← memLen cx.mem))
  (store cx ptr .string msg).via c

def ErrMsgOk (cn c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i t' ptr o m, xs[0]? = some (t, i) ∧ xs[1]? = some (t', ptr) ∧ W.V.hd i = some o ∧ W.V.ob o = some (.errorContext m) ∧ Room E W ∧
    UWP K cn (CanTrap E W) (· = r.task) (fun _ V s' => Q [] r { W with V := V } s') (dbgPre c ptr m) W.V s

def ErrDropOk (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i o m, xs[0]? = some (t, i) ∧ W.V.hd i = some o ∧ W.V.ob o = some (.errorContext m) ∧
    Forget { W.V with hd := upd W.V.hd i none, n := W.V.n - 1 } o fun V => Q [] r { W with V := V } s

end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q0 : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))} {Q : AnsP E.C G} {xs : List (CoreValType × Nat)}

/-! ## 걸음 -/

theorem o_hget (h : On E K r W d wd) {i o : Nat} (h1 : W.V.hd i = some o) {f : Nat → Prog β} (h2 : TWP E (stdS E K I) X An Go cn (r.task + 2) (f o) Q0 wd s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((handlesGet i).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h; exact w_hget hw h1 h2

theorem o_hrem (h : On E K r W d wd) {i o : Nat} (h1 : W.V.hd i = some o) {f : Nat → Prog β}
    (h2 : ∀ wd', On E K r { W with V := { W.V with hd := upd W.V.hd i none, n := W.V.n - 1 } } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f o) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((handlesRemove i).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  obtain ⟨t, h3, h4⟩ := hr.hrem h1
  unfold handlesRemove
  show TWP E _ X An Go cn _ (((need (hs.handles.remove i)).bind fun p => (putState { hs with handles := p.2 }).bind fun _ => .ret p.1).bind f) Q0 _ s
  rw [h3]
  exact ⟨rfl, (sk_hd _ _).keep _ _, h2 _ ⟨tk, th, _, _, rfl, ht, hw.sk (hw.run.sk h4 (sk_hd _ _)) (sk_hd _ _)⟩⟩

theorem o_elems (h : On E K r W d wd) {ws : Nat} {es : List Nat} {n : Nat} (h1 : W.V.ob ws = some (.wset es n)) {f : List Nat × Nat → Prog β}
    (h2 : TWP E (stdS E K I) X An Go cn (r.task + 2) (f (es, n)) Q0 wd s) : TWP E (stdS E K I) X An Go cn (r.task + 2) ((wsetElems ws).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h; exact w_elems hw h1 h2

theorem o_getObj (h : On E K r W d wd) {o : Nat} {x : Obj} (h1 : W.V.ob o = some x) {f : Obj → Prog β}
    (h2 : TWP E (stdS E K I) X An Go cn (r.task + 2) (f x) Q0 wd s) : TWP E (stdS E K I) X An Go cn (r.task + 2) ((getObj o).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have := (hw.run.base.rel.ob _ _ h1).1
  dsimp only at this
  unfold getObj
  show TWP E _ X An Go cn _ ((need (hs.obj o)).bind f) Q0 _ s
  rw [this]; exact h2

theorem o_set (h : On E K r W d wd) {o : Nat} {x y : Obj} (ho : W.V.ob o = some x) (hy : ¬ IsTT y) {f : Unit → Prog β}
    (h1 : ∀ wd', On E K r { W with V := W.V.setO o (some y) } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((setObj o y).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact r_set hw.run ho hy fun hs' h3 h4 => h1 _ ⟨tk, th, _, _, rfl, ht, hw.sk h3 h4⟩

theorem o_uwp (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (h : On E K r W d wd) (hs0 : StOk E s) (hn : Room E W) {p : Prog α} {R : α → HV → store → Prop} {f : α → Prog β}
    (h1 : UWP K cn (CanTrap E W) (· = r.task) R p W.V s)
    (h2 : ∀ a V' wd' s', R a V' s' → On E K r { W with V := V' } d wd' → StOk E s' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f a) Q0 wd' s') :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (p.bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact w_uwp hK hX hw hs0 hn (by rw [ht.task]; exact h1) fun a V' hs' s' h3 h4 h5 => h2 a V' _ s' h3 ⟨tk, th, _, _, rfl, ht, h4⟩ h5

/-- 다 쓴 객체를 그림에서 지운다 -/
theorem On.forget (h : On E K r W d wd) {o : Nat} {x : Obj} (h1 : W.V.ob o = some x) (h2 : Dead x) : On E K r { W with V := W.V.setO o none } d wd := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact ⟨tk, th, hs, L, rfl, ht, hw.sk (hw.run.sk (hw.run.base.rel.drop h1 h2) (.refl _)) (.refl _)⟩

theorem ob_wt {V : HV} {o : Nat} {w : Waitable} (h : V.wt o = some w) : (∃ x, V.ob o = some (.subtask x) ∧ x.w = w) ∨ ∃ e, V.ob o = some (.send e) ∧ e.w = w := by
  unfold HV.wt at h
  split at h
  · rename_i x hx; cases h; exact .inl ⟨x, hx, rfl⟩
  · rename_i x hx; cases h; exact .inr ⟨x, hx, rfl⟩
  · cases h

theorem wt_hs {V : HV} {hs : HState} (hr : Rel V hs) {o : Nat} {w : Waitable} (h : V.wt o = some w) : hs.waitable? o = some w := by
  unfold HState.waitable?
  rcases ob_wt h with ⟨x, h1, rfl⟩ | ⟨x, h1, rfl⟩ <;> rw [(hr.ob _ _ h1).1]

theorem o_getW (h : On E K r W d wd) {o : Nat} {w : Waitable} (h1 : W.V.wt o = some w) {f : Waitable → Prog β}
    (h2 : TWP E (stdS E K I) X An Go cn (r.task + 2) (f w) Q0 wd s) : TWP E (stdS E K I) X An Go cn (r.task + 2) (getState.bind fun s => (need (s.waitable? o)).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have := wt_hs hw.run.base.rel h1
  dsimp only at this
  show TWP E _ X An Go cn _ ((need (hs.waitable? o)).bind f) Q0 _ s
  rw [this]; exact h2

theorem o_modW (h : On E K r W d wd) {o : Nat} {w : Waitable} (h1 : W.V.wt o = some w) {g : Waitable → Waitable} {f : Unit → Prog β}
    (h2 : ∀ wd', On E K r { W with V := W.V.setW o (g w) } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((modWaitable o g).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  have e1 := wt_hs hr h1
  unfold modWaitable
  show TWP E _ X An Go cn _ (((need (hs.waitable? o)).bind fun w => putState (hs.setWaitable o (g w))).bind f) Q0 _ s
  rw [e1]
  have : ∃ x y, W.V.ob o = some x ∧ ¬ IsTT y ∧ ¬ IsTT x ∧ hs.setWaitable o (g w) = hs.setObj o y ∧ W.V.setW o (g w) = { W.V with ob := upd W.V.ob o (some y) } := by
    rcases ob_wt h1 with ⟨x, h3, rfl⟩ | ⟨x, h3, rfl⟩
    · exact ⟨_, .subtask { x with w := g x.w }, h3, id, id, by unfold HState.setWaitable; rw [(hr.ob _ _ h3).1], by unfold HV.setW; rw [h3]⟩
    · exact ⟨_, .send { x with w := g x.w }, h3, id, id, by unfold HState.setWaitable; rw [(hr.ob _ _ h3).1], by unfold HV.setW; rw [h3]⟩
  obtain ⟨x, y, h3, h4, h5, h6, h7⟩ := this
  have h8 := sk_set (hr.ob _ _ h3).1 h5 h4
  rw [h7] at h2
  refine ⟨rfl, ?_, ?_⟩
  · rw [h6]; exact h8.keep _ _
  · rw [h6]; exact h2 _ ⟨tk, th, _, _, rfl, ht, hw.sk (hw.run.sk (hr.set h3 h4) h8) h8⟩

theorem setO_wt {V : HV} {o u : Nat} {y : Obj} (h : u ≠ o) : (V.setO u (some y)).wt o = V.wt o := by
  unfold HV.wt HV.setO; simp only [upd]; rw [if_neg (Ne.symm h)]

theorem setW_ob {V : HV} {o u : Nat} {w : Waitable} (h : u ≠ o) : (V.setW o w).ob u = V.ob u := by
  unfold HV.setW; split <;> simp [upd, h]

theorem o_join2 (h : On E K r W d wd) {o : Nat} {w : Waitable} (h1 : W.V.wt o = some w) {wset : Option Nat} {R : HV → Prop} (h2 : W.V.join2 o w wset R) {f : Unit → Prog β}
    (hk : ∀ V' wd', R V' → On E K r { W with V := V' } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (((modWaitable o fun w => { w with wset := wset }).bind fun _ => match wset with
      | some ws => (getState.bind fun s => match s.obj ws with | some (.wset es n) => setObj ws (.wset (es ++ [o]) n) | _ => .trap)
      | none => pure ()).bind f) Q0 wd s := by
  rw [prog_assoc]
  refine o_modW h h1 fun wd1 h3 => ?_
  cases wset with
  | none => exact hk _ _ h2 h3
  | some ws =>
    obtain ⟨es, n, h4, h5⟩ := h2
    have hne : ws ≠ o := by rintro rfl; rcases ob_wt h1 with ⟨x, h6, -⟩ | ⟨x, h6, -⟩ <;> rw [h4] at h6 <;> cases h6
    have h6 : ({ W with V := W.V.setW o { w with wset := some ws } } : CW E.C (WT G)).V.ob ws = some (.wset es n) := (setW_ob hne).trans h4
    obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h3
    have h7 := (hw.run.base.rel.ob _ _ h6).1
    dsimp only at h7 ⊢
    show TWP E _ X An Go cn _ (Prog.bind (match hs.obj ws with | some (.wset es n) => setObj ws (.wset (es ++ [o]) n) | _ => .trap) f) Q0 _ s
    rw [h7]
    exact o_set (W := { W with V := W.V.setW o { w with wset := some ws } }) ⟨tk, th, hs, L, rfl, ht, hw⟩ h6 (y := .wset (es ++ [o]) n) id fun wd' h8 => hk _ _ h5 h8

theorem o_join (h : On E K r W d wd) {o : Nat} {wset : Option Nat} {R : HV → Prop} (h2 : W.V.join o wset R) {f : Unit → Prog β}
    (hk : ∀ V' wd', R V' → On E K r { W with V := V' } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((waitableJoin o wset).bind f) Q0 wd s := by
  obtain ⟨⟨pe, wo, sw⟩, h1, h2⟩ := h2
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  have e1 := wt_hs hr h1
  unfold waitableJoin
  show TWP E _ X An Go cn _ (Prog.bind (Prog.bind (need (hs.waitable? o)) _) f) Q0 _ s
  rw [e1]
  cases wo with
  | none => exact o_join2 ⟨tk, th, hs, L, rfl, ht, hw⟩ h1 h2 hk
  | some old =>
    obtain ⟨es, n, h3, h4⟩ := h2
    have hne : old ≠ o := by rintro rfl; rcases ob_wt h1 with ⟨x, h6, -⟩ | ⟨x, h6, -⟩ <;> rw [h3] at h6 <;> cases h6
    have e2 := (hr.ob _ _ h3).1
    show TWP E _ X An Go cn _ (Prog.bind (match hs.obj old with | some (.wset es n) => (setObj old (.wset (es.erase o) n)).bind _ | _ => Prog.trap.bind _) f) Q0 _ s
    rw [e2]
    show TWP E _ X An Go cn _ (((setObj old (.wset (es.erase o) n)).bind _).bind f) Q0 _ s
    rw [prog_assoc]
    refine o_set (y := .wset (es.erase o) n) ⟨tk, th, hs, L, rfl, ht, hw⟩ h3 id fun wd' h8 => o_join2 h8 ((setO_wt hne).trans h1) h4 hk

/-! ## import마다 -/

theorem i_ev (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {c : Canon} {ptr : Nat} {ev : Nat × Nat × Nat}
    (h1 : EvOk E K cn c ptr ev r W s Q) : TWP E (stdS E K I) X An Go cn (r.task + 2) (unpackEvent c ptr ev) Never wd s := by
  rw [unpack_eq]
  exact o_uwp hK hX h hs0 h1.1 h1.2 fun _ V' wd' s' h2 h3 h4 => i_ans hA h3 h4 h2

theorem i_wsNew (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : WsNewOk E r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .waitableSetNew xs) Never wd s :=
  o_ml h (o_new h (x := .wset [] 0) id fun o wd' h2 h3 => o_hadd h3 (h1 o h2) fun i V' wd'' h4 h5 => i_ans hA h5 hs0 h4)

theorem o_take (h : On E K r W d wd) {o : Nat} {R : Nat × Nat × Nat → HV → Prop} (h1 : TakeEv W.V (CanTrap E W) (· = r.task) o R) (hp : wd.hs.hasPendingEvent o = true) {f : Nat × Nat × Nat → Prog β}
    (hk : ∀ ev V' wd', R ev V' → On E K r { W with V := V' } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ev) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((getPendingEvent o).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact w_take hw (by rw [ht.task]; exact h1) hp fun ev V' hs' h2 h3 => hk ev V' _ h2 ⟨tk, th, _, _, rfl, ht, h3⟩

theorem i_wsGet (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {c : Canon} {ptr ws n : Nat} {es : List Nat}
    (h0 : W.V.ob ws = some (.wset es n)) (h1 : WsGet E K cn c ptr es r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((wsetGetPendingEvent ws).bind fun ev => unpackEvent c ptr ev) Never wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  refine w_wget hw h0 (R := fun ev V => EvOk E K cn c ptr ev r { W with V := V } s Q) (by rw [ht.task]; exact h1) fun ev V' hs' h2 h3 => ?_
  exact i_ev hK hX hA ⟨tk, th, _, _, rfl, ht, h3⟩ hs0 h2

theorem i_wsPoll (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {c : Canon} (h1 : WsPollOk E K cn c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.waitableSetPoll c) xs) Never wd s := by
  obtain ⟨t, i, t', ptr, ws, es, n, h2, h3, h4, h5, h6, h7⟩ := h1
  refine o_ml h (i_arg h2 (o_hget h h4 (o_elems h h5 (i_arg h3 ?_))))
  have h0 := h
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  show TWP E _ X An Go cn _ (Prog.bind (if hs.wsetHasPending ws = true then wsetGetPendingEvent ws else pure (EventCode.NONE, 0, 0)) fun ev => unpackEvent c ptr ev) Never _ s
  split
  · exact i_wsGet hK hX hA h0 hs0 h5 h6
  · rename_i hp
    refine i_ev hK hX hA h0 hs0 (h7 fun o ho => ?_)
    unfold HState.wsetHasPending at hp
    rw [(hr.ob _ _ h5).1] at hp
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hp
    have h8 := hp o ho
    cases hw : W.V.wt o with
    | none => rfl
    | some w => unfold HState.hasPendingEvent at h8; rw [wt_hs hr hw] at h8; exact h8

theorem i_wsWait (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {c : Canon} (h1 : WsWaitOk E K I cn c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.waitableSetWait c) xs) Never wd s := by
  obtain ⟨t, i, t', ptr, ws, es, n, h2, h3, h4, h5, h6⟩ := h1
  refine o_ml h (i_arg h2 (o_hget h h4 (o_elems h h5 (i_arg h3 ?_))))
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  unfold wsetWait
  show TWP E _ X An Go cn _ (((modNumWaiting ws 1).bind fun _ => (waitUntil (.wset ws)).bind fun _ => (modNumWaiting ws (-1)).bind fun _ => wsetGetPendingEvent ws).bind _) Never _ s
  rw [prog_assoc]
  refine w_numw hw h5 (n' := n + 1) (i := 1) (by omega) fun hs1 h7 => ?_
  rw [prog_assoc]
  refine o_wait (W := { W with V := W.V.setO ws (some (.wset es (n + 1))) }) ⟨tk, th, _, _, rfl, ht, h7⟩ hs0 h6 fun W' s' q hs' L' d' h8 hs0' _ hd h9 => ?_
  obtain ⟨es', n', h10, h11⟩ := h8
  obtain ⟨tk, th, hs, L, e, ht, hw⟩ := h9
  cases e
  rw [prog_assoc]
  refine w_numw hw h10 (n' := n' - 1) (i := -1) (by omega) fun hs1 h7 => ?_
  exact i_wsGet (W := { W' with V := W'.V.setO ws (some (.wset es' (n' - 1))) }) (d := d') (es := es') (n := n' - 1) hK hX (fun rs r' W' s' d'' wd' a1 a2 => hA rs r' W' s' d'' wd' a1 fun a3 => hd (a2 a3))
    ⟨tk, th, _, _, rfl, ht, h7⟩ hs0' (by simp [HV.setO, upd]) h11

theorem i_wsDrop (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : WsDropOk E xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .waitableSetDrop xs) Never wd s := by
  obtain ⟨t, i, ws, h2, h3, h4, h5⟩ := h1
  refine o_ml h (i_arg h2 (o_hrem h h3 fun wd' h6 => o_elems h6 h4 ?_))
  exact i_ans hA (h6.forget h4 trivial) hs0 h5

theorem i_join (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : JoinOk E xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .waitableJoin xs) Never wd s := by
  obtain ⟨t, i, t', si, o, w, h2, h3, h4, h5, h6, h7⟩ := h1
  refine o_ml h (i_arg h2 (o_hget h h4 (o_getW h h5 ?_)))
  have hfr : ∃ q hs L, wd = ⟨q, hs, L, d, none⟩ := by obtain ⟨_, _, hs, L, rfl, -⟩ := h; exact ⟨_, hs, L, rfl⟩
  obtain ⟨q, hs, L, rfl⟩ := hfr
  refine trap_if (by simp [h6]) (i_arg h3 ?_)
  split
  · rename_i e
    rw [if_pos e] at h7
    exact o_join h h7 fun V' wd' h8 h9 => i_ans hA h9 hs0 h8
  · rename_i e
    rw [if_neg e] at h7
    obtain ⟨ws, es, n, h8, h9, h10⟩ := h7
    exact o_hget h h8 (o_elems h h9 (o_join h h10 fun V' wd' h8 h9 => i_ans hA h9 hs0 h8))

theorem On.fr (h : On E K r W d wd) : ∃ hs L, wd = ⟨.up W.w, hs, L, d, none⟩ := by obtain ⟨_, _, hs, L, rfl, -⟩ := h; exact ⟨hs, L, rfl⟩

theorem i_subDrop (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : SubDropOk E xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .subtaskDrop xs) Never wd s := by
  obtain ⟨t, i, o, x, h2, h3, h4, h5, h6⟩ := h1
  refine o_ml h (i_arg h2 (o_hrem h h3 fun wd' h7 => o_getSub h7 h4 ?_))
  obtain ⟨hs, L, rfl⟩ := h7.fr
  refine trap_if (by simp [h5]) (o_join h7 h6 fun V' wd' h8 h9 => ?_)
  rcases h8 with h8 | ⟨y, h10, h11, h8⟩
  · exact i_ans hA h9 hs0 h8
  · exact i_ans hA (h9.forget h10 h11) hs0 h8

theorem i_yield (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : YieldOk E I r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .threadYield xs) Never wd s :=
  o_ml h (o_wait h hs0 h1 fun W' s' q hs' L' d' h2 h3 _ h4 h5 => i_ans (fun rs r' W' s' d'' wd' a1 a2 => hA rs r' W' s' d'' wd' a1 fun a3 => h4 (a2 a3)) h5 h3 h2)

theorem i_bpInc (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : BpIncOk E r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .backpressureInc xs) Never wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  refine w_cnt hw (b := W.V.bp + 1) (n := W.V.nw) (by rw [← hr.bp, ← hr.nw]) fun hs' h2 => ?_
  have hr' := h2.run.base.rel.bp
  dsimp only at hr'
  show TWP E _ X An Go cn _ ((trapIf (hs'.backpressure = 2 ^ 16)).bind _) Never _ s
  rw [trapIf_bind, hr']
  unfold BpIncOk at h1
  split
  · rename_i e; rw [if_pos e] at h1; exact h1
  · rename_i e; rw [if_neg e] at h1; exact i_ans hA ⟨tk, th, _, _, rfl, ht, h2⟩ hs0 h1

theorem i_bpDec (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : BpDecOk E r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .backpressureDec xs) Never wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  refine w_cnt hw (b := W.V.bp - 1) (n := W.V.nw) (by rw [← hr.bp, ← hr.nw]) fun hs' h2 => ?_
  have hr' := h2.run.base.rel.bp
  dsimp only at hr'
  show TWP E _ X An Go cn _ ((trapIf (hs'.backpressure < 0)).bind _) Never _ s
  rw [trapIf_bind, hr']
  unfold BpDecOk at h1
  split
  · rename_i e; rw [if_pos e] at h1; exact h1
  · rename_i e; rw [if_neg e] at h1; exact i_ans hA ⟨tk, th, _, _, rfl, ht, h2⟩ hs0 h1

theorem i_errDrop (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : ErrDropOk E xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .errorContextDrop xs) Never wd s := by
  obtain ⟨t, i, o, m, h2, h3, h4, h5⟩ := h1
  refine o_ml h (i_arg h2 (o_hrem h h3 fun wd' h7 => o_getObj h7 h4 ?_))
  rcases h5 with h8 | ⟨y, h10, h11, h8⟩
  · exact i_ans hA h7 hs0 h8
  · exact i_ans hA (h7.forget h10 h11) hs0 h8

end
end Jeongbon.Assemble.React
