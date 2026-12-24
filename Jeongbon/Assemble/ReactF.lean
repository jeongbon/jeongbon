import Jeongbon.Assemble.ReactE

/-!
# 표준 불변식 위의 import 1: `canon lower`와 자원, `context`, `task.return` (무신뢰, design.md 8.12.1의 2)

import마다 의무 하나(`FuncOk`, `ResNewOk`, …)와 보조정리 하나(`i_func`, `i_resNew`, …)다. 의무는 세상 `CW`와 저장소만 말한다.
새 내장 함수는 같은 꼴로 하나 더하고 `ReactP.lean`의 `ImpOk`에 갈래를 더한다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

/-- import의 답을 받는 것 -/
abbrev AnsP (C : RSpec) (G : Type) := List (CoreValType × Nat) → CS → CW C (WT G) → store → Prop

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

/-- 코어가 부른 import 안에서 기다린다: `I`를 세우고, 깨어나면 `Q`로 이어 간다 -/
def CoreWait (r : CS) (W : CW E.C (WT G)) (s : store) (Q : CW E.C (WT G) → store → Prop) : Prop :=
  r.ex.ft.async_ = true ∧ ∃ g, I { W with L := upd W.L (r.task + 2) (some ⟨g, r, .core⟩) } s ∧
    ∀ W' s', I W' s' → W'.L (r.task + 2) = some ⟨g, r, .core⟩ → Q { W' with L := upd W'.L (r.task + 2) none } s'

/-- 다 쓴 객체를 그림에서 지운다 -/
def HV.gone (V : HV) (o : Nat) : HV := { V with ob := upd V.ob o none }

/-- 해결된 subtask를 전한다 -/
def Deliver (V : HV) (o : Nat) (Q : SubtaskObj → HV → Prop) : Prop := V.op False (fun _ => False) (.endSubtask o) fun _ V' => ∃ x, V'.ob o = some (.subtask x) ∧ x.state.resolved = true ∧ Q x V'

/-- 핸들을 넣는다 -/
def HAdd (T : Prop) (V : HV) (o : Nat) (Q : Nat → HV → Prop) : Prop :=
  (T ∨ V.n < TMAX) ∧ ∀ i, 0 < i → i < 2 ^ 28 → V.hd i = none → Q i { V with hd := upd V.hd i (some o), n := V.n + 1 }

def subNew (name : String) (ft : FuncType) (c : Canon) (xs : List (CoreValType × Nat)) : SubtaskObj :=
  { site := ⟨name, ft, c, xs, if c.cx.async_ then MAX_FLAT_ASYNC_PARAMS else MAX_FLAT_PARAMS, if c.cx.async_ then 0 else MAX_FLAT_RESULTS⟩ }

/-- `canon lower`된 import 호출 -/
def FuncOk (name : String) (ft : FuncType) (c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∀ o, W.V.ob o = none →
    Trn E K { W with V := { W.V with ob := upd W.V.ob o (some (.subtask (subNew name ft c xs))) } } s fun W2 s2 =>
      ∃ x, W2.V.ob o = some (.subtask x) ∧ ((ft.async_ = false → x.state.resolved = true) →
        if c.cx.async_ = false then
          let Fin (W3 : CW E.C (WT G)) (s3 : store) := Deliver W3.V o fun x' V => Q (typedFlat (flattenFunctype (lowerCx x o) ft).results x'.flat) r { W3 with V := V.gone o } s3
          if x.state.resolved = true then Fin W2 s2
          else CoreWait E I r W2 s2 fun W3 s3 => ∃ x', W3.V.ob o = some (.subtask x') ∧ (x'.state.resolved = true → Fin W3 s3)
        else if x.state.resolved = true then Deliver W2.V o fun _ V => Q [(.i32, SubtaskState.RETURNED.toNat)] r { W2 with V := V.gone o } s2
        else HAdd (CanTrap E W2) W2.V o fun i V => Q [(.i32, x.state.toNat ||| (i <<< 4))] r
          { W2 with V := { V with ob := upd V.ob o (some (.subtask { x with progress := some i })) } } s2)

def ResNewOk (rt : Nat) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t v, xs[0]? = some (t, v) ∧ W.V.op (CanTrap E W) (· = r.task) (.addOwn rt v) fun i V => Q [(.i32, i)] r { W with V := V } s

def ResRepOk (rt : Nat) (rep : CoreValType) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t v, xs[0]? = some (t, v) ∧ W.V.op (CanTrap E W) (· = r.task) (.rep rt v) fun i V => Q [(rep, i)] r { W with V := V } s

def ResDropOk (rt : Nat) (repT : ValType) (dtor : Option String) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t v, xs[0]? = some (t, v) ∧ W.V.op (CanTrap E W) (· = r.task) (.isOwn rt v) fun own V1 => V1.op (CanTrap E W) (· = r.task) (.drop rt v) fun rep V2 =>
    if own = 1 then match dtor with
      | some d => Room E W ∧ InnerOk K (CanTrap E W) d ⟨[repT], [], false⟩ false 0 [.int rep] (fun _ s' => Q [] r { W with V := V2 } s') s
      | none => Q [] r { W with V := V2 } s
    else Q [] r { W with V := V2 } s

def CtxGetOk (ty : CoreValType) (i : Nat) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop := Q [(ty, if i = 0 then r.sto.1 else r.sto.2)] r W s

def CtxSetOk (i : Nat) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t v, xs[0]? = some (t, v) ∧ Q [] { r with sto := if i = 0 then (v, r.sto.2) else (r.sto.1, v) } W s

def TaskRetOk (cn : Canon) (rts : List ValType) (c : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  r.ex.canon.cx.async_ = true ∧ ValType.beqList rts r.ex.ft.result = true ∧ c.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c.cx.mem = r.ex.canon.cx.mem ∧ Room E W ∧
  UWP K cn (CanTrap E W) (· = r.task) (fun res V2 s2 => RetOk E K r res.1 { W with V := V2 } s2 fun W3 s3 => Q [] { r with ret := true } W3 s3)
    (liftFlatValues { c.cx with direction := .lift, scope := r.task } MAX_FLAT_PARAMS r.ex.ft.result xs) W.V s

/-- `task.cancel`: 전해진 취소 요청을 받아들인다 -/
def TaskCxlOk (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  r.ex.canon.cx.async_ = true ∧ r.ret = false ∧ r.can = true ∧ CxlOk E K r.task W s fun W' s' => Q [] { r with ret := true } W' s'

end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q0 : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))} {Q : AnsP E.C G} {xs : List (CoreValType × Nat)}

/-- 답하면 코어가 이어 간다 -/
def Ans (E : Env0) (K : Contracts) {G : Type} (r : CS) (d : Bool) (An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))) (Q : AnsP E.C G) : Prop :=
  ∀ rs r' W' s' d' wd', Q rs r' W' s' → (d' = true → d = true) → On E K r' W' d' wd' → StOk E s' → r'.task = r.task → r'.ex = r.ex → An rs wd' s'

theorem i_ans (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {rs : List (CoreValType × Nat)} (h1 : Q rs r W s) {Q0 : Unit → SP E.C (Memo E.C (WT G))} :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (answer rs) Q0 wd s :=
  ⟨by obtain ⟨_, _, _, _, rfl, -⟩ := h; rfl, ⟨_, rfl⟩, hA _ _ _ _ _ _ h1 id h hs0 rfl rfl⟩

theorem o_ml (h : On E K r W d wd) {f : Unit → Prog β} (h1 : TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (checkMayLeave.bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hml := hw.run.base.rel.ml
  dsimp only at hml
  unfold checkMayLeave
  show TWP E _ X An Go cn _ (((trapIf (hs.mayLeave = false))).bind f) Q0 _ s
  exact trap_if (by simp [hml]) h1

theorem i_arg {i : Nat} {t : CoreValType} {v : Nat} (h : xs[i]? = some (t, v)) {f : Nat → Prog β} {a : Nat} (h1 : TWP E (stdS E K I) X An Go cn a (f v) Q0 wd s) :
    TWP E (stdS E K I) X An Go cn a ((arg xs i).bind f) Q0 wd s := by
  unfold arg; rw [h]; exact h1

theorem o_op (h : On E K r W d wd) {o : HandleOp} {R : Nat → HV → Prop} (h1 : W.V.op (CanTrap E W) (· = r.task) o R) {f : Nat → Prog β}
    (hk : ∀ i V' wd', R i V' → On E K r { W with V := V' } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f i) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((handleOp o).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  refine w_op hw (by rw [ht.task]; exact h1) fun i V' hs' h2 h3 => hk i V' _ h2 ⟨tk, th, _, _, rfl, ht, h3⟩

theorem i_resNew {rt : Nat} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : ResNewOk E rt xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.resourceNew rt) xs) Never wd s := by
  obtain ⟨t, v, h2, h3⟩ := h1
  exact o_ml h (i_arg h2 (o_op h h3 fun i V' wd' h4 h5 => i_ans hA h5 hs0 h4))

theorem i_resRep {rt : Nat} {rep : CoreValType} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : ResRepOk E rt rep xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.resourceRep rt rep) xs) Never wd s := by
  obtain ⟨t, v, h2, h3⟩ := h1
  exact i_arg h2 (o_op h h3 fun i V' wd' h4 h5 => i_ans hA h5 hs0 h4)

theorem i_ctxGet {ty : CoreValType} {i : Nat} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : CtxGetOk E ty i r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.contextGet ty i) xs) Never wd s := by
  have h0 := h
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  refine t_self (t_getThread hw.slt.thr ?_)
  rw [ht.sto]
  exact i_ans hA h0 hs0 h1

theorem i_ctxSet {i : Nat} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : CtxSetOk E i xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.contextSet i) xs) Never wd s := by
  obtain ⟨t, v, h2, h3⟩ := h1
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  refine i_arg h2 (t_self (w_th hw rfl rfl rfl rfl fun hs1 h4 => ?_))
  exact i_ans (r := { r with sto := if i = 0 then (v, r.sto.2) else (r.sto.1, v) }) hA
    ⟨tk, { th with storage := if i = 0 then (v, th.storage.2) else (th.storage.1, v) }, _, _, rfl, ⟨ht.callee, ht.ft, ht.canon, ht.args, ht.res, ht.st, ht.thread, ht.task, ht.idx, by dsimp only; rw [ht.sto], ht.run, ht.ready, ht.canc⟩, h4⟩ hs0 h3

theorem i_taskCxl (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : TaskCxlOk E K r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin .taskCancel xs) Never wd s := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  have h0 := h
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have et := ht.task
  have hst := ht.st
  unfold StR at hst; rw [a2, a3] at hst
  obtain ⟨task, ex, ret, sto, can⟩ := r
  dsimp only at *
  subst et
  refine twp_bind _ (t_self (t_getThread hw.slt.thr ?_))
  refine o_ml h0 (w_getTask hw fun k _ _ => ?_)
  refine trap_if (by dsimp only; rw [ht.canon]; simp [a1]) ?_
  refine w_cancel hw (by simpa using hst) ht.res a4 fun W' L' hs' s' b1 b2 b3 => ?_
  exact i_ans (r := ⟨th.task, ex, true, sto, can⟩) (fun rs r' W' s' d' wd' c1 c2 c3 c4 c5 c6 => hA rs r' W' s' d' wd' c1 c2 c3 c4 c5 c6)
    ⟨{ tk with result := some none, state := .RESOLVED }, th, _, _, rfl, ⟨ht.callee, ht.ft, ht.canon, ht.args, ht.res, by unfold StR; simp, ht.thread, rfl, ht.idx, ht.sto, ht.run, ht.ready, ht.canc⟩, b3⟩ b2 b1

theorem i_taskRet (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) {rts : List ValType} {c : Canon} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : TaskRetOk E K cn rts c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (builtin (.taskReturn rts c) xs) Never wd s := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  have h0 := h
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have et := ht.task
  obtain ⟨task, ex, ret, sto, can⟩ := r
  dsimp only at *
  subst et
  refine twp_bind _ (t_self (t_getThread hw.slt.thr ?_))
  refine o_ml h0 (w_getTask hw fun k _ _ => ?_)
  rw [ht.canon, ht.ft]
  refine trap_if (by simp [a1]) (trap_if (by simp [a2]) (trap_if (by simp [a3, a4]) ?_))
  refine w_uwp hK hX hw hs0 a5 a6 fun res V2 hs2 s2 h2 h3 h4 => ?_
  dsimp only
  refine o_return (r := ⟨th.task, ex, ret, sto, can⟩) (W := { W with V := V2 }) h3 ht h2 fun W3 s3 wd3 h5 h6 h7 => ?_
  exact i_ans (r := ⟨th.task, ex, true, sto, can⟩) hA h7 h6 h5

theorem i_resDrop (hK : KOk.{0} E K) {rt : Nat} {repT : ValType} {dtor : Option String} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : ResDropOk E K rt repT dtor xs r W s Q) :
    TWP E (stdS E K I) (SX E (stdS E K I)).nc An Go cn (r.task + 2) (builtin (.resourceDrop rt repT dtor) xs) Never wd s := by
  obtain ⟨t, v, h2, h3⟩ := h1
  refine o_ml h (i_arg h2 (o_op h h3 fun own V1 wd1 h4 h5 => o_op h5 h4 fun rep V2 wd2 h6 h7 => ?_))
  split
  · rename_i ho
    rw [if_pos ho] at h6
    cases dtor with
    | none => exact i_ans hA h7 hs0 h6
    | some dt =>
      obtain ⟨h8, h9⟩ := h6
      obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h7
      obtain ⟨g, hg⟩ := hw.run.base.tab
      have hr := hw.run.base.rel
      dsimp only at hr hg
      have e : ({ hs with mayLeave := true } : HState) = hs := by have := hr.ml; cases hs; simp only at this; subst this; rfl
      refine twp_bind _ (inner_run hK (dead_std E K I) hs0 (T := CanTrap E W) (q := .up W.w) (fun h => h) hw.slt.thr hw.run.base.lok hw.run.la (by rw [e]; exact hr) hg h8 h9 ?_)
      intro res s' hs' h10 h11 h12 h13 h14
      have e' : ({ hs' with mayLeave := true } : HState) = hs' := by rw [hr.ml] at h13; cases hs'; simp only at h13; subst h13; rfl
      rw [e'] at h12
      exact i_ans hA ⟨tk, th, hs', L, rfl, ht, hw.sk (hw.run.sk h12 h14) h14⟩ h11 h10
  · rename_i ho
    rw [if_neg ho] at h6
    exact i_ans hA h7 hs0 h6


/-! ## `canon lower` -/

theorem o_new (h : On E K r W d wd) {x : Obj} (hx : ¬ IsTT x) {f : Nat → Prog β}
    (h1 : ∀ o wd', W.V.ob o = none → On E K r { W with V := { W.V with ob := upd W.V.ob o (some x) } } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f o) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((newObj x).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact r_new hw.run hx fun hs' h2 h3 h4 => h1 _ _ h2 ⟨tk, th, _, _, rfl, ht, hw.sk h3 h4⟩

theorem o_getSub (h : On E K r W d wd) {o : Nat} {x : SubtaskObj} (ho : W.V.ob o = some (.subtask x)) {f : SubtaskObj → Prog β}
    (h1 : TWP E (stdS E K I) X An Go cn (r.task + 2) (f x) Q0 wd s) : TWP E (stdS E K I) X An Go cn (r.task + 2) ((getSubtask o).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact r_getSub hw.run ho h1

theorem o_modSub (h : On E K r W d wd) {o : Nat} {x : SubtaskObj} (ho : W.V.ob o = some (.subtask x)) {g : SubtaskObj → SubtaskObj} {f : Unit → Prog β}
    (h1 : ∀ wd', On E K r { W with V := { W.V with ob := upd W.V.ob o (some (.subtask (g x))) } } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((modSubtask o g).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact r_modSub hw.run ho fun hs' h2 h3 => h1 _ ⟨tk, th, _, _, rfl, ht, hw.sk h2 h3⟩

theorem o_deliver (h : On E K r W d wd) {o : Nat} {R : SubtaskObj → HV → Prop} (h1 : Deliver W.V o R) {f : Unit → Prog β}
    (hk : ∀ x V' wd', V'.ob o = some (.subtask x) → x.state.resolved = true → R x V' → On E K r { W with V := V' } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((deliverResolve o).bind f) Q0 wd s := by
  unfold deliverResolve
  show TWP E _ X An Go cn _ (((handleOp (.endSubtask o)).bind fun _ => .ret ()).bind f) Q0 _ s
  rw [prog_assoc]
  exact o_op h (o := .endSubtask o) (R := fun _ V' => ∃ x, V'.ob o = some (.subtask x) ∧ x.state.resolved = true ∧ R x V') h1 fun _ V' wd' ⟨x, h2, h3, h5⟩ h4 => hk x V' wd' h2 h3 h5 h4

theorem o_hadd (h : On E K r W d wd) {o : Nat} {R : Nat → HV → Prop} (h1 : HAdd (CanTrap E W) W.V o R) {f : Nat → Prog β}
    (hk : ∀ i V' wd', R i V' → On E K r { W with V := V' } d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f i) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((handlesAdd o).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hr := hw.run.base.rel
  dsimp only at hr
  unfold handlesAdd
  show TWP E _ X An Go cn _ (((need (hs.handles.add o)).bind fun p => (putState { hs with handles := p.2 }).bind fun _ => .ret p.1).bind f) Q0 _ s
  rcases add_cases hr h1.1 o with ⟨h2, h3⟩ | ⟨i, t, h2, h3, h4, h5, h6⟩
  · rw [h3]; exact h2
  · rw [h2]
    exact ⟨rfl, (sk_hd _ _).keep _ _, hk i _ _ (h1.2 i h3 h4 h5) ⟨tk, th, _, _, rfl, ht, hw.sk (hw.run.sk h6 (sk_hd _ _)) (sk_hd _ _)⟩⟩

theorem o_turn (h : On E K r W d wd) {R : CW E.C (WT G) → store → Prop} (h1 : Trn E K W s R) {dn : HState → Bool} {f : Unit → Prog β}
    (hk : ∀ W' s' q hs' L', R W' s' → StOk E s' → dn hs' = true → On E K r W' d ⟨q, hs', L', d, none⟩ → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 ⟨q, hs', L', d, none⟩ s') :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((outsideTurn dn).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  obtain ⟨P, h2, h3, h4⟩ := h1
  exact w_turn hw h3 h2 fun W' L' hs' s' a1 a2 a3 a4 => hk W' s' _ hs' L' (h4 _ _ a1) a2 a3 ⟨tk, th, _, _, rfl, ht, a4⟩

theorem o_wait (h : On E K r W d wd) (hs0 : StOk E s) {R : CW E.C (WT G) → store → Prop} (h1 : CoreWait E I r W s R) {rdy : Ready} {f : Unit → Prog β}
    (hk : ∀ W' s' q hs' L' d', R W' s' → StOk E s' → rdy.holds hs' = true → (d' = true → d = true) → On E K r W' d' ⟨q, hs', L', d', none⟩ → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q0 ⟨q, hs', L', d', none⟩ s') :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((waitUntil rdy).bind f) Q0 wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  obtain ⟨ha, g, h2, h3⟩ := h1
  exact w_wait hw hs0 ht.ready ht.run (by rw [ht.ft]; exact ha) ht.thread h2 fun W' L' hs' s' d' st a1 a2 a3 b1 a4 a5 a6 =>
    hk _ s' _ hs' L' d' (h3 W' s' a1 a3) a2 (a4.resolve_right (by rintro ⟨h4, -⟩; have := ht.st; unfold StR at this; rw [h4] at this; split at this <;> (try split at this) <;> simp at this)) a5
      ⟨{ tk with state := st }, th, _, _, rfl, ⟨ht.callee, ht.ft, ht.canon, ht.args, ht.res, ht.st.wait b1, ht.thread, ht.task, ht.idx, ht.sto, ht.run, ht.ready, ht.canc⟩, a6⟩

theorem resolved_ob (h : On E K r W d ⟨q, hs, L, d, none⟩) {o : Nat} {x : SubtaskObj} (h1 : W.V.ob o = some (.subtask x)) (h2 : hs.subtaskResolved o = true) : x.state.resolved = true := by
  obtain ⟨tk, th, hs', L', e, ht, hw⟩ := h
  cases e
  have := (hw.run.base.rel.ob _ _ h1).1
  dsimp only at this
  unfold HState.subtaskResolved at h2; rw [this] at h2; exact h2

theorem On.gone (h : On E K r W d wd) {o : Nat} {x : SubtaskObj} (h1 : W.V.ob o = some (.subtask x)) (h2 : x.state.resolved = true) : On E K r { W with V := W.V.gone o } d wd := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact ⟨tk, th, hs, L, rfl, ht, hw.sk (hw.run.sk (hw.run.base.rel.drop h1 h2) (.refl _)) (.refl _)⟩

theorem i_func {name : String} {ft : FuncType} {c : Canon} (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : FuncOk E K I name ft c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (lowerCall name ft c xs) Never wd s := by
  unfold lowerCall
  refine o_ml h ?_
  -- 전한 뒤의 답
  have fin : ∀ {W3 : CW E.C (WT G)} {wd3 s3 d3 o}, (d3 = true → d = true) → StOk E s3 → On E K r W3 d3 wd3 → ∀ {fl : SubtaskObj → List (CoreValType × Nat)},
      Deliver W3.V o (fun x' V => Q (fl x') r { W3 with V := V.gone o } s3) →
      TWP E (stdS E K I) X An Go cn (r.task + 2) ((deliverResolve o).bind fun _ => (getSubtask o).bind fun x => Prog.answer (fl x) (.ret ())) Never wd3 s3 := by
    intro W3 wd3 s3 d3 o hd3 hs3 h3 fl h4
    refine o_deliver h3 h4 fun x V' wd' h5 h5' h6 h7 => o_getSub h7 h5 ?_
    exact i_ans (d := d3) (fun rs r' W' s' d' wd' a1 a2 => hA rs r' W' s' d' wd' a1 fun a3 => hd3 (a2 a3)) (h7.gone h5 h5') hs3 h6
  have fin' : ∀ {W3 : CW E.C (WT G)} {wd3 s3 o rs}, StOk E s3 → On E K r W3 d wd3 →
      Deliver W3.V o (fun _ V => Q rs r { W3 with V := V.gone o } s3) →
      TWP E (stdS E K I) X An Go cn (r.task + 2) ((deliverResolve o).bind fun _ => Prog.answer rs (.ret ())) Never wd3 s3 := by
    intro W3 wd3 s3 o rs hs3 h3 h4
    exact o_deliver h3 h4 fun x V' wd' h5 h5' h6 h7 => i_ans hA (h7.gone h5 h5') hs3 h6
  cases hc : c.cx.async_ with
  | false =>
    simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
    refine o_new h ntt_sub fun o wd1 h2 h3 => ?_
    have h4 := h1 o h2
    simp only [subNew, hc, Bool.false_eq_true, if_false, if_true] at h4
    refine o_turn h3 h4 fun W2 s2 q hs2 L2 h5 hs02 h6 h7 => ?_
    obtain ⟨x, h8, h9⟩ := h5
    have h9 := h9 fun h10 => by rw [h10, Bool.false_or] at h6; exact resolved_ob h7 h8 h6
    refine o_getSub h7 h8 ?_
    cases hr : x.state.resolved with
    | true =>
      rw [if_pos hr] at h9
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact fin id hs02 h7 h9
    | false =>
      rw [if_neg (by simp [hr])] at h9
      simp only [Bool.not_false, if_true]
      refine o_wait h7 hs02 h9 fun W3 s3 q3 hs3 L3 d3 h10 hs03 h11 h12 h13 => ?_
      obtain ⟨x', h14, h15⟩ := h10
      exact fin h12 hs03 h13 (h15 (resolved_ob h13 h14 h11))
  | true =>
    simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
    refine o_new h ntt_sub fun o wd1 h2 h3 => ?_
    have h4 := h1 o h2
    simp only [subNew, hc, if_true, Bool.true_eq_false, if_false] at h4
    refine o_turn h3 h4 fun W2 s2 q hs2 L2 h5 hs02 h6 h7 => ?_
    obtain ⟨x, h8, h9⟩ := h5
    have h9 := h9 fun h10 => by rw [h10, Bool.false_or] at h6; exact resolved_ob h7 h8 h6
    refine o_getSub h7 h8 ?_
    split
    · rename_i hr
      rw [if_pos hr] at h9
      exact fin' hs02 h7 h9
    · rename_i hr
      rw [if_neg hr] at h9
      have hV : ∀ i V', (∃ V0, V' = { W2.V with hd := upd W2.V.hd i (some o), n := V0 }) → V'.ob o = some (.subtask x) := by rintro i V' ⟨_, rfl⟩; exact h8
      have h10 : HAdd (CanTrap E W2) W2.V o (fun i V => V.ob o = some (.subtask x) ∧ Q [(.i32, x.state.toNat ||| (i <<< 4))] r
          { W2 with V := { V with ob := upd V.ob o (some (.subtask { x with progress := some i })) } } s2) := ⟨h9.1, fun i a b c => ⟨h8, h9.2 i a b c⟩⟩
      refine o_hadd h7 h10 fun i V' wd' h11 h12 => o_modSub h12 h11.1 fun wd'' h13 => ?_
      exact i_ans hA h13 hs02 h11.2

end
end Jeongbon.Assemble.React
