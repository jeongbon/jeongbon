import Jeongbon.Assemble.HView
import Jeongbon.Trusted.Abi.Protocol
import Jeongbon.Assemble.CompFns
import Jeongbon.Assemble.CompCall

/-!
# 값 변환 프로그램의 WP: 자원 핸들까지 (무신뢰, design.md 8.12.1의 2)

`VWP`는 저장소만 말한다. `UWP`는 여기에 호스트 상태의 그림 `HV`를 더해, 핸들을 주고받는 값 변환도 다룬다.
명세의 단계와 스레드는 나오지 않으므로 성분마다 다시 증명할 것이 없다. `ReactV.lean`이 이것을 `TWP`로 옮긴다.
-/

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Abi Jeongbon.Assemble

/-- `T`: trap해도 되는가. `tk`: 빌린 핸들의 태스크인가 -/
inductive UWP (K : Contracts) (cn : Canon) (T : Prop) (tk : Nat → Prop) {α : Type} (Q : α → HV → store → Prop) : Prog α → HV → store → Prop
  | ret {a V s} : Q a V s → UWP K cn T tk Q (.ret a) V s
  | trap {V s} : T → UWP K cn T tk Q .trap V s
  | read {a p n k V s} : (∀ bs : List byte, bs.length = n → HostAccess s (.memRead a p bs false) s → UWP K cn T tk Q (k (bs.map byteNat)) V s) →
      UWP K cn T tk Q (.read a p n k) V s
  | write {a p bs k V s} : (∀ s', HostAccess s (.memWrite a p (bs.map byte.«%») false) s' → UWP K cn T tk Q k V s') → UWP K cn T tk Q (.write a p bs k) V s
  | size {a k V s} : (∀ n, HostAccess s (.memSize a n) s → UWP K cn T tk Q (k n) V s) → UWP K cn T tk Q (.size a k) V s
  | pick {P k V s} : (∀ n, P n → UWP K cn T tk Q (k n) V s) → UWP K cn T tk Q (.pick P k) V s
  | realloc {o os al ns k V s} (R : Nat → store → Prop) (f : String) : cn.realloc = some f → f ∈ K.names →
      (∀ vs, CarriesAll (let pt : CoreValType := if cn.cx.mem64 then .i64 else .i32; [(pt, o), (pt, os), (pt, al), (pt, ns)]) vs → K.pre f T s vs ∧
        ∀ s' vs', K.post f s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if cn.cx.mem64 then 64 else 32) ∧ R r s') →
      (∀ r s', R r s' → UWP K cn T tk Q (k r) V s') → UWP K cn T tk Q (.realloc o os al ns k) V s
  | reallocBy {c : Canon} {o os al ns k V s} (R : Nat → store → Prop) (f : String) : c.realloc = some f → f ∈ K.names →
      (∀ vs, CarriesAll (let pt : CoreValType := if c.cx.mem64 then .i64 else .i32; [(pt, o), (pt, os), (pt, al), (pt, ns)]) vs → K.pre f T s vs ∧
        ∀ s' vs', K.post f s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if c.cx.mem64 then 64 else 32) ∧ R r s') →
      (∀ r s', R r s' → UWP K cn T tk Q (k r) V s') → UWP K cn T tk Q (.reallocBy c o os al ns k) V s
  /-- 호스트 상태를 본다: 그림에 맞는 어떤 상태든 -/
  | look {k V s} : (∀ hs, Rel V hs → UWP K cn T tk Q (k hs) V s) → UWP K cn T tk Q (.get k) V s
  /-- 호스트 상태를 고친다: 새 그림과 이어지는 프로그램은 `R` 가운데 하나다 -/
  | act {kk V s} (R : Prog α → HV → Prop) : (∀ hs, Rel V hs → (T ∧ kk hs = .trap) ∨ ∃ hs' V' k', kk hs = .put hs' k' ∧ Rel V' hs' ∧ SK hs hs' ∧ R k' V') →
      (∀ k' V', R k' V' → UWP K cn T tk Q k' V' s) → UWP K cn T tk Q (.get kk) V s
  | op {o k V s} (R : Nat → HV → Prop) : V.op T tk o R → (∀ r V', R r V' → UWP K cn T tk Q (k r) V' s) → UWP K cn T tk Q ((handleOp o).bind k) V s

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {α β : Type}

theorem UWP.mono {Q Q' : α → HV → store → Prop} (h : ∀ a V s, Q a V s → Q' a V s) {p : Prog α} {V : HV} {s : store} (h1 : UWP K cn T tk Q p V s) : UWP K cn T tk Q' p V s := by
  induction h1 with
  | ret h1 => exact .ret (h _ _ _ h1)
  | trap h1 => exact .trap h1
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | size _ ih => exact .size ih
  | pick _ ih => exact .pick ih
  | realloc R f h1 h2 h3 _ ih => exact .realloc R f h1 h2 h3 ih
  | reallocBy R f h1 h2 h3 _ ih => exact .reallocBy R f h1 h2 h3 ih
  | look _ ih => exact .look ih
  | act R h1 _ ih => exact .act R h1 ih
  | op R h1 _ ih => exact .op R h1 ih

theorem UWP.bind {p : Prog α} {f : α → Prog β} {Q : β → HV → store → Prop} {V : HV} {s : store}
    (h1 : UWP K cn T tk (fun a V s => UWP K cn T tk Q (f a) V s) p V s) : UWP K cn T tk Q (p.bind f) V s := by
  induction h1 with
  | ret h1 => exact h1
  | trap h1 => exact .trap h1
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | size _ ih => exact .size ih
  | pick _ ih => exact .pick ih
  | realloc R f h1 h2 h3 _ ih => exact .realloc R f h1 h2 h3 ih
  | reallocBy R f h1 h2 h3 _ ih => exact .reallocBy R f h1 h2 h3 ih
  | look _ ih => exact .look ih
  | @act kk V s R h1 _ ih =>
    refine .act (fun k'' V' => ∃ k', R k' V' ∧ k'' = k'.bind f) (fun hs hr => ?_) (by rintro _ V' ⟨k', h2, rfl⟩; exact ih k' V' h2)
    rcases h1 hs hr with ⟨h2, h3⟩ | ⟨hs', V', k', h2, h3, h4, h5⟩
    · exact .inl ⟨h2, by rw [h3]; rfl⟩
    · exact .inr ⟨hs', V', _, by rw [h2]; rfl, h3, h4, k', h5, rfl⟩
  | op R h1 _ ih => rw [prog_assoc]; exact .op R h1 ih

/-- 핸들이 없는 값 변환은 `VWP`로 충분하다 -/
theorem UWP.of {p : Prog α} {Q : α → store → Prop} {V : HV} : ∀ {s : store}, VWP K cn T p Q s → UWP K cn T tk (fun a V' s => V' = V ∧ Q a s) p V s := by
  induction p with
  | ret a => exact fun h => .ret ⟨rfl, h⟩
  | trap => exact fun h => .trap h
  | read a p n k ih => exact fun h => .read fun bs h1 h2 => ih _ (h bs h1 h2)
  | write a p bs k ih => exact fun h => .write fun s' h1 => ih (h s' h1)
  | size a k ih => exact fun h => .size fun n h1 => ih _ (h n h1)
  | pick P k ih => exact fun h => .pick fun n h1 => ih _ (h n h1)
  | realloc o os al ns k ih => exact fun ⟨f, h1, h2, h3⟩ => .realloc (fun r s' => VWP K cn T (k r) Q s') f h1 h2 h3 fun r s' h => ih _ h
  | _ => exact fun h => h.elim

theorem UWP.op' {o : HandleOp} {Q : Nat → HV → store → Prop} {V : HV} {s : store} (h : V.op T tk o fun r V' => Q r V' s) : UWP K cn T tk Q (handleOp o) V s := by
  have := UWP.op (K := K) (cn := cn) (T := T) (tk := tk) (Q := Q) (o := o) (k := .ret) (s := s) (fun r V' => Q r V' s) h fun r V' h => .ret h
  rwa [bind_ret] at this

theorem via_op (c : Canon) (o : HandleOp) (k : Nat → Prog α) : ((handleOp o).bind k).via c = (handleOp o).bind fun r => (k r).via c := by
  show Prog.get _ = Prog.get _
  congr 1; funext hs
  show Prog.via c (Prog.bind (match hs.apply o with | some (r, s) => do putState s; pure r | none => Prog.trap) k) = Prog.bind (match hs.apply o with | some (r, s) => do putState s; pure r | none => Prog.trap) _
  cases hs.apply o <;> rfl

/-- 다른 정의 `c`의 `realloc`을 쓰는 값 변환: `c`로 증명하면 어디서 돌아도 된다 -/
theorem UWP.via {c : Canon} {p : Prog α} {Q : α → HV → store → Prop} {V : HV} {s : store} (h : UWP K c T tk Q p V s) : UWP K cn T tk Q (p.via c) V s := by
  induction h with
  | ret h1 => exact .ret h1
  | trap h1 => exact .trap h1
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | size _ ih => exact .size ih
  | pick _ ih => exact .pick ih
  | realloc R f h1 h2 h3 _ ih => exact .reallocBy R f h1 h2 h3 ih
  | reallocBy R f h1 h2 h3 _ ih => exact .reallocBy R f h1 h2 h3 ih
  | look _ ih => exact .look ih
  | @act kk V s R h1 _ ih =>
    refine .act (fun k'' V' => ∃ k', R k' V' ∧ k'' = k'.via c) (fun hs hr => ?_) (by rintro _ V' ⟨k', h2, rfl⟩; exact ih k' V' h2)
    rcases h1 hs hr with ⟨h2, h3⟩ | ⟨hs', V', k', h2, h3, h4, h5⟩
    · exact .inl ⟨h2, by rw [h3]; rfl⟩
    · exact .inr ⟨hs', V', _, by rw [h2]; rfl, h3, h4, k', h5, rfl⟩
  | op R h1 _ ih => rw [via_op]; exact .op R h1 ih

/-! ## 호스트 상태를 고치는 걸음 -/

variable {Q : β → HV → store → Prop} {V : HV} {s : store}

/-- `need`로 꺼낸 값이 그림에서 정해진다 -/
theorem u_need {γ : Type} {g : HState → Option γ} {x : γ} {k : γ → Prog β} (h : ∀ hs, Rel V hs → g hs = some x) (h1 : UWP K cn T tk Q (k x) V s) :
    UWP K cn T tk Q (getState.bind fun hs => (need (g hs)).bind k) V s :=
  .look fun hs hr => by show UWP K cn T tk Q ((need (g hs)).bind k) V s; rw [h hs hr]; exact h1

theorem u_ob {o : Nat} {x : Obj} (h : V.ob o = some x) {k : Obj → Prog β} (h1 : UWP K cn T tk Q (k x) V s) : UWP K cn T tk Q ((getObj o).bind k) V s := by
  show UWP K cn T tk Q (getState.bind fun s => (need (s.obj o)).bind k) V s
  exact u_need (fun hs hr => (hr.ob _ _ h).1) h1

theorem u_end {o : Nat} {x : End} (h : V.ob o = some (.send x)) {k : End → Prog β} (h1 : UWP K cn T tk Q (k x) V s) : UWP K cn T tk Q ((getEnd o).bind k) V s := by
  unfold getEnd; rw [show Prog.bind (getObj o >>= _) k = (getObj o).bind _ from prog_assoc ..]
  exact u_ob h h1

theorem u_sub {o : Nat} {x : SubtaskObj} (h : V.ob o = some (.subtask x)) {k : SubtaskObj → Prog β} (h1 : UWP K cn T tk Q (k x) V s) : UWP K cn T tk Q ((getSubtask o).bind k) V s := by
  unfold getSubtask; rw [show Prog.bind (getObj o >>= _) k = (getObj o).bind _ from prog_assoc ..]
  exact u_ob h h1

theorem u_set {o : Nat} {x y : Obj} (h : V.ob o = some x) (hy : ¬ IsTT y) {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) { V with ob := upd V.ob o (some y) } s) :
    UWP K cn T tk Q ((setObj o y).bind k) V s :=
  .act (fun k' V' => k' = k () ∧ V' = { V with ob := upd V.ob o (some y) })
    (fun hs hr => .inr ⟨hs.setObj o y, _, k (), rfl, hr.set h hy, sk_set (hr.ob _ _ h).1 (hr.ob _ _ h).2 hy, rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h1)

theorem u_modEnd {o : Nat} {x : End} (h : V.ob o = some (.send x)) {f : End → End} {k : Unit → Prog β}
    (h1 : UWP K cn T tk Q (k ()) { V with ob := upd V.ob o (some (.send (f x))) } s) : UWP K cn T tk Q ((modEnd o f).bind k) V s := by
  unfold modEnd; rw [show Prog.bind (getEnd o >>= _) k = (getEnd o).bind _ from prog_assoc ..]
  exact u_end h (u_set h ntt_send h1)

theorem u_new {x : Obj} (hx : ¬ IsTT x) {k : Nat → Prog β} (h1 : ∀ o, V.ob o = none → UWP K cn T tk Q (k o) { V with ob := upd V.ob o (some x) } s) :
    UWP K cn T tk Q ((newObj x).bind k) V s :=
  .act (fun k' V' => ∃ o, V.ob o = none ∧ k' = k o ∧ V' = { V with ob := upd V.ob o (some x) })
    (fun hs hr => .inr ⟨(hs.newObj x).2, _, k hs.objs.length, rfl, hr.new hx, sk_new _ (by rintro t rfl; exact absurd trivial hx), _, hr.fresh (Nat.le_refl _), rfl, rfl⟩)
    (by rintro _ _ ⟨o, h2, rfl, rfl⟩; exact h1 o h2)

theorem u_hadd {o : Nat} (hn : T ∨ V.n < TMAX) {k : Nat → Prog β}
    (h1 : ∀ i, 0 < i → i < 2 ^ 28 → V.hd i = none → UWP K cn T tk Q (k i) { V with hd := upd V.hd i (some o), n := V.n + 1 } s) : UWP K cn T tk Q ((handlesAdd o).bind k) V s := by
  refine .act (fun k' V' => ∃ i, 0 < i ∧ i < 2 ^ 28 ∧ V.hd i = none ∧ k' = k i ∧ V' = { V with hd := upd V.hd i (some o), n := V.n + 1 }) (fun hs hr => ?_)
    (by rintro _ _ ⟨i, a1, a2, a3, rfl, rfl⟩; exact h1 i a1 a2 a3)
  rcases add_cases hr hn o with ⟨h2, h3⟩ | ⟨i, t, h3, h4, h5, h6, h7⟩
  · refine .inl ⟨h2, ?_⟩; dsimp only [getState, bind, Prog.bind]; rw [h3]; rfl
  · refine .inr ⟨_, _, k i, ?_, h7, sk_hd _ _, i, h4, h5, h6, rfl, rfl⟩; dsimp only [getState, bind, Prog.bind]; rw [h3]; rfl

theorem u_hget {i o : Nat} (h : V.hd i = some o) {k : Nat → Prog β} (h1 : UWP K cn T tk Q (k o) V s) : UWP K cn T tk Q ((handlesGet i).bind k) V s := by
  show UWP K cn T tk Q (getState.bind fun s => (need (s.handles.get i)).bind k) V s
  exact u_need (fun hs hr => (hr.hd.get i).trans h) h1

theorem u_hrem {i o : Nat} (h : V.hd i = some o) {k : Nat → Prog β} (h1 : UWP K cn T tk Q (k o) { V with hd := upd V.hd i none, n := V.n - 1 } s) :
    UWP K cn T tk Q ((handlesRemove i).bind k) V s := by
  refine .act (fun k' V' => k' = k o ∧ V' = { V with hd := upd V.hd i none, n := V.n - 1 }) (fun hs hr => ?_) (by rintro _ _ ⟨rfl, rfl⟩; exact h1)
  obtain ⟨t, h3, h4⟩ := hr.hrem h
  refine .inr ⟨_, _, k o, ?_, h4, sk_hd _ _, rfl, rfl⟩; dsimp only [getState, bind, Prog.bind]; rw [h3]; rfl

theorem u_trapIf {b : Prop} [Decidable b] (h : ¬ b) {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) V s) : UWP K cn T tk Q ((trapIf b).bind k) V s := by
  unfold trapIf; rw [if_neg h]; exact h1

theorem u_state {k : HState → Prog β} (h : ∀ hs, Rel V hs → UWP K cn T tk Q (k hs) V s) : UWP K cn T tk Q (getState.bind k) V s := .look h

theorem u_arg {xs : List (CoreValType × Nat)} {i : Nat} {t : CoreValType} {v : Nat} (h : xs[i]? = some (t, v)) {k : Nat → Prog β} (h1 : UWP K cn T tk Q (k v) V s) :
    UWP K cn T tk Q ((arg xs i).bind k) V s := by unfold arg; rw [h]; exact h1

theorem hs_wt {hs : HState} {o : Nat} {x : End} (hr : Rel V hs) (h : V.ob o = some (.send x)) : hs.waitable? o = some x.w := by
  unfold HState.waitable?; rw [(hr.ob _ _ h).1]

/-- 끝에 사건이 있는가는 그림이 정한다 -/
theorem hs_pend {hs : HState} {o : Nat} {x : End} (hr : Rel V hs) (h : V.ob o = some (.send x)) : hs.hasPendingEvent o = x.w.pending.isSome := by
  unfold HState.hasPendingEvent; rw [hs_wt hr h]; rfl

theorem hs_setW {hs : HState} {o : Nat} {x : End} (hr : Rel V hs) (h : V.ob o = some (.send x)) (w : Waitable) : hs.setWaitable o w = hs.setObj o (.send { x with w := w }) := by
  unfold HState.setWaitable; rw [(hr.ob _ _ h).1]

theorem u_modW {o : Nat} {x : End} (h : V.ob o = some (.send x)) {f : Waitable → Waitable} {k : Unit → Prog β}
    (h1 : UWP K cn T tk Q (k ()) { V with ob := upd V.ob o (some (.send { x with w := f x.w })) } s) : UWP K cn T tk Q ((modWaitable o f).bind k) V s := by
  refine .act (fun k' V' => k' = k () ∧ V' = { V with ob := upd V.ob o (some (.send { x with w := f x.w })) }) (fun hs hr => .inr ⟨hs.setObj o (.send { x with w := f x.w }), _, k (), ?_, hr.set h ntt_send,
    sk_set (hr.ob _ _ h).1 (hr.ob _ _ h).2 ntt_send, rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h1)
  dsimp only [getState, bind, Prog.bind]; rw [hs_wt hr h]; show Prog.put (hs.setWaitable o _) _ = _; rw [hs_setW hr h]; rfl

theorem u_setP {o : Nat} {x : End} (h : V.ob o = some (.send x)) {p : Pending} {k : Unit → Prog β}
    (h1 : UWP K cn T tk Q (k ()) { V with ob := upd V.ob o (some (.send { x with w := { x.w with pending := some p } })) } s) : UWP K cn T tk Q ((setPendingEvent o p).bind k) V s :=
  u_modW (f := fun w => { w with pending := some p }) h h1

/-- 끝에 사건을 알린다 -/
def _root_.Jeongbon.Abi.End.told (x : End) (n : Nat) : End := { x with w := { x.w with pending := some (if x.stream then .stream n else .future n) } }

theorem u_notify {o : Nat} {x : End} (h : V.ob o = some (.send x)) {n : Nat} {k : Unit → Prog β}
    (h1 : UWP K cn T tk Q (k ()) { V with ob := upd V.ob o (some (.send (End.told x n))) } s) : UWP K cn T tk Q ((notify o n).bind k) V s := by
  unfold notify; rw [show Prog.bind (getEnd o >>= _) k = (getEnd o).bind _ from prog_assoc ..]
  exact u_end h (u_setP h h1)

/-- 끝에서 사건을 꺼낸 값과, 그 뒤의 끝 -/
def _root_.Jeongbon.Abi.End.taken (x : End) : Option ((Nat × Nat × Nat) × End) :=
  let x0 : End := { x with w := { x.w with pending := none } }
  match x.w.pending with
  | some (.stream p) =>
    let r : Nat × EndState := if x.other.isNone then (1, .DONE) else if x.state = .CANCELLING_COPY then (2, .IDLE) else (0, .IDLE)
    some ((x.eventCode, x.index.getD 0, r.1 ||| (p <<< 4)), { x0 with buffer := none, state := r.2 })
  | some (.future p) =>
    if p = 1 then some ((x.eventCode, x.index.getD 0, 0), { x0 with state := .DONE })
    else if x.other.isNone then some ((x.eventCode, x.index.getD 0, 1), { x0 with buffer := none, state := .DONE })
    else some ((x.eventCode, x.index.getD 0, 2), { x0 with buffer := none, state := .IDLE })
  | _ => none

/-- `get_pending_event`의 뒤쪽 -/
def takeRest (o : Nat) : Pending → Prog (Nat × Nat × Nat)
  | .subtask i => do
    let x ← getSubtask o
    if x.state.resolved then deliverResolve o
    pure (EventCode.SUBTASK, i, (← getSubtask o).state.toNat)
  | .stream progress => do
    let e ← getEnd o
    let (result, st) : Nat × EndState :=
      if e.other.isNone then (1, .DONE)
      else if e.state = .CANCELLING_COPY then (2, .IDLE)
      else (0, .IDLE)
    modEnd o fun e => { e with buffer := none, state := st }
    pure (e.eventCode, e.index.getD 0, result ||| (progress <<< 4))
  | .future progress => do
    let e ← getEnd o
    if progress = 1 then do
      modEnd o fun e => { e with state := .DONE }
      pure (e.eventCode, e.index.getD 0, 0)
    else if e.other.isNone then do
      modEnd o fun e => { e with buffer := none, state := .DONE }
      pure (e.eventCode, e.index.getD 0, 1)
    else do
      modEnd o fun e => { e with buffer := none, state := .IDLE }
      pure (e.eventCode, e.index.getD 0, 2)

theorem take_eq (o : Nat) : getPendingEvent o = getState.bind fun s => (need (s.waitable? o)).bind fun w => (need w.pending).bind fun p => (modWaitable o fun w => { w with pending := none }).bind fun _ => takeRest o p := by
  unfold getPendingEvent
  show Prog.bind _ _ = _
  congr 1

theorem u_takeEnd {o : Nat} {x y : End} {ev : Nat × Nat × Nat} (h : V.ob o = some (.send x)) (ht : x.taken = some (ev, y)) {k : Nat × Nat × Nat → Prog β}
    (h1 : UWP K cn T tk Q (k ev) { V with ob := upd V.ob o (some (.send y)) } s) : UWP K cn T tk Q ((getPendingEvent o).bind k) V s := by
  have uu : ∀ a b : Option Obj, upd (upd V.ob o a) o b = upd V.ob o b := fun a b => by funext j; simp only [upd]; split <;> rfl
  have hu : ∀ z : End, ({ V with ob := upd V.ob o (some (.send z)) } : HV).ob o = some (.send z) := fun z => by simp [upd]
  rw [take_eq, prog_assoc]
  refine u_state fun hs hr => ?_
  rw [hs_wt hr h]; show UWP K cn T tk Q (((need x.w.pending).bind _).bind k) V s
  unfold Abi.End.taken at ht
  cases hp : x.w.pending with
  | none => rw [hp] at ht; cases ht
  | some p =>
    rw [hp] at ht
    show UWP K cn T tk Q (((modWaitable o _).bind _).bind k) V s
    rw [prog_assoc]
    refine u_modW h ?_
    cases p with
    | subtask => cases ht
    | stream p =>
      cases ht
      unfold takeRest; rw [show Prog.bind (getEnd o >>= _) k = (getEnd o).bind _ from prog_assoc ..]
      refine u_end (hu _) ?_
      show UWP K cn T tk Q (Prog.bind ((modEnd o _).bind _) k) _ s
      rw [prog_assoc]
      refine u_modEnd (hu _) ?_
      simp only [uu]; exact h1
    | future p =>
      unfold takeRest; rw [show Prog.bind (getEnd o >>= _) k = (getEnd o).bind _ from prog_assoc ..]
      refine u_end (hu _) ?_
      dsimp only at ht ⊢
      split at ht
      · cases ht
        rw [if_pos ‹_›]; show UWP K cn T tk Q (Prog.bind ((modEnd o _).bind _) k) _ s
        rw [prog_assoc]; refine u_modEnd (hu _) ?_; simp only [uu]; exact h1
      · rw [if_neg ‹_›]
        split at ht
        · cases ht
          rw [if_pos ‹_›]; show UWP K cn T tk Q (Prog.bind ((modEnd o _).bind _) k) _ s
          rw [prog_assoc]; refine u_modEnd (hu _) ?_; simp only [uu]; exact h1
        · cases ht
          rw [if_neg ‹_›]; show UWP K cn T tk Q (Prog.bind ((modEnd o _).bind _) k) _ s
          rw [prog_assoc]; refine u_modEnd (hu _) ?_; simp only [uu]; exact h1

/-- 어느 집합에도 없는 끝을 버릴 때 -/
theorem u_unjoin {o : Nat} {x : End} (h : V.ob o = some (.send x)) (hw : x.w.wset = none) {k : Unit → Prog β}
    (h1 : UWP K cn T tk Q (k ()) V s) : UWP K cn T tk Q ((waitableJoin o none).bind k) V s := by
  unfold waitableJoin; rw [show Prog.bind (getState >>= _) k = getState.bind _ from prog_assoc ..]
  refine u_state fun hs hr => ?_
  rw [hs_wt hr h]
  show UWP K cn T tk Q (Prog.bind (match x.w.wset with | some old => _ | none => _) k) V s
  rw [hw]
  show UWP K cn T tk Q (Prog.bind ((modWaitable o _).bind _) k) V s
  rw [prog_assoc]
  refine u_modW h ?_
  have : ({ V with ob := upd V.ob o (some (.send { x with w := { x.w with wset := none } })) } : HV) = V := by
    have : ({ x with w := { x.w with wset := none } } : End) = x := by rw [← hw]
    rw [this]
    have : upd V.ob o (some (.send x)) = V.ob := by
      funext j; simp only [upd]; split
      · rename_i e; rw [e, h]
      · rfl
    rw [this]
  rw [this]; exact h1

/-- 집합에 든 끝을 버릴 때 -/
theorem u_unjoin' {o ws n : Nat} {es : List Nat} {x : End} (h : V.ob o = some (.send x)) (hw : x.w.wset = some ws) (hs : V.ob ws = some (.wset es n)) {k : Unit → Prog β}
    (h1 : UWP K cn T tk Q (k ()) { V with ob := upd (upd V.ob ws (some (.wset (es.erase o) n))) o (some (.send { x with w := { x.w with wset := none } })) } s) :
    UWP K cn T tk Q ((waitableJoin o none).bind k) V s := by
  have hne : o ≠ ws := by rintro rfl; rw [h] at hs; cases hs
  unfold waitableJoin; rw [show Prog.bind (getState >>= _) k = getState.bind _ from prog_assoc ..]
  refine u_state fun hs' hr => ?_
  rw [hs_wt hr h]
  show UWP K cn T tk Q (Prog.bind (match x.w.wset with | some old => _ | none => _) k) V s
  rw [hw]
  show UWP K cn T tk Q (Prog.bind (match hs'.obj ws with | some (.wset es n) => _ | _ => _) k) V s
  rw [(hr.ob _ _ hs).1]
  show UWP K cn T tk Q (Prog.bind ((setObj ws _).bind _) k) V s
  rw [prog_assoc]
  refine u_set hs (y := .wset (es.erase o) n) id ?_
  show UWP K cn T tk Q (Prog.bind ((modWaitable o _).bind _) k) _ s
  rw [prog_assoc]
  exact u_modW (x := x) (by simp [upd, hne, h]) h1

end
end Jeongbon.Assemble.React
