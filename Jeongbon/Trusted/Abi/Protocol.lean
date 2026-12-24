import Jeongbon.Trusted.Abi.Runtime
import Jeongbon.Trusted.Wasm.Sem

/-!
# Canonical ABI: 호출 규약, 내장 함수, ABI 기계 (신뢰 대상, design.md 8.5)

성분(component)의 관측은 코어 모듈의 관측(`Wasm.Ev` 기록)을 ABI 기계로 읽은 것이다.
ABI 기계는 바깥(호스트 런타임)이 하는 일, 곧 `canon lift`·`canon lower`와 내장 함수를
`Prog` 프로그램으로 돌린다. 프로그램의 효과 하나가 코어 사건 하나다:

| `Prog` 동작 | 코어 사건 |
|---|---|
| `read`, `write`, `size` | 지금 스레드 번호 호스트의 `access` (`memRead`, `memWrite`, `memSize`) |
| `tableSize`, `tableGet`, `takes` | `access` (`tableSize`, `tableGet`, `funcType`) |
| `callRef` | `callRef` 뒤에 `ret`·`trap`·`exn` |
| `call` | `call` 뒤에 `ret` (응답) 또는 `trap`·`exn` (응답 `none`) |
| `answer` | `importRet` |
| 코어의 `importCall` | `canon lower`나 내장 함수 프로그램을 시작 |

`realloc`은 Python처럼 `store.lift`를 거친 태스크와 스레드로 돈다. `pick`·`get`·`put`은 사건이 없고,
`emit`·`recv`는 성분 사건이다. 스레드 전환(`resume`, `block`)과 쉬는 동안의 선택(`Store.tick`, 바깥 입력)은
기계가 맡는다(설계는 design.md 8.5 "비동기 설계").

원천: `definitions.py`의 `canon_lift`, `canon_lower`, `canon_*` 내장 함수 전부.
-/

namespace Jeongbon.Abi

open Jeongbon.Wasm

/-! ## 코어 값 -/

def byteNat : byte → Nat
  | .«%» n => n

/-- WASM 값의 평탄 값 (부동소수점은 비트 패턴) -/
def valNat : val → Option (CoreValType × Nat)
  | .CONST .I32 a => some (.i32, uval a)
  | .CONST .I64 a => some (.i64, uval a)
  | .CONST .F32 z => some (.f32, ofBits (fbitsOf _ z))
  | .CONST .F64 z => some (.f64, ofBits (fbitsOf _ z))
  | _ => none

def CoreValType.toVal : CoreValType → valtype
  | .i32 => .I32 | .i64 => .I64 | .f32 => .F32 | .f64 => .F64

/-- 함수 참조의 함수 주소 -/
def refFunc : ref → Option Nat
  | .«REF.FUNC_ADDR» fa => some fa
  | _ => none

/-- 평탄 값 `x`를 나르는 WASM 값 `v` -/
def Carries (x : CoreValType × Nat) (v : val) : Prop := val.wf v ∧ valNat v = some x

def CarriesAll (xs : List (CoreValType × Nat)) (vs : List val) : Prop :=
  xs.length = vs.length ∧ ∀ p ∈ xs.zip vs, Carries p.1 p.2

/-! ## 값의 타입 -/

/-- 바깥이 건네는 글의 코드 단위 수. UTF-16의 코드 단위는 2바이트다 (`store_string_copy`의 `assert(dst_byte_length == len(encoded))`). -/
def StrOk (s : String) : StringHint → Nat → Prop
  | .UTF8, n => n = (utf8Encode s).length
  | .UTF16, n => 2 * n = (utf16Encode s).length
  | .DYNAMIC_LATIN1, n => (∀ c ∈ s.toList, c.toNat < 256) ∧ n = s.length
  | .DYNAMIC_UTF16, n => 2 * n = (utf16Encode s).length

def intRange : ValType → Option (Int × Int)
  | .s8 => some (-2 ^ 7, 2 ^ 7)
  | .u8 => some (0, 2 ^ 8)
  | .s16 => some (-2 ^ 15, 2 ^ 15)
  | .u16 => some (0, 2 ^ 16)
  | .s32 => some (-2 ^ 31, 2 ^ 31)
  | .u32 => some (0, 2 ^ 32)
  | .s64 => some (-2 ^ 63, 2 ^ 63)
  | .u64 => some (0, 2 ^ 64)
  | _ => none

/-- 바깥이 가진, 건넬 수 있는 읽는 끝 (`lower_async_value`의 `assert`) -/
def OutsideEnd (hs : HState) (stream : Bool) (t : Option ValType) (e : Nat) : Prop :=
  ∃ x, hs.obj e = some (.send x) ∧ x.stream = stream ∧ x.readable = true ∧ ValType.beqOpt x.t t = true ∧
    x.state = .IDLE ∧ x.outside = true

/-- 성분 값의 타입 (바깥이 건네는 값이 지키는 것) -/
inductive Typed (hs : HState) : ValType → Val → Prop
  | bool (b : Bool) : Typed hs .bool (.bool b)
  | int {t lo hi} (i : Int) : intRange t = some (lo, hi) → lo ≤ i → i < hi → Typed hs t (.int i)
  | f32 (b : Nat) : b < 2 ^ 32 → canonicalizeNan32 b = b → Typed hs .f32 (.float b)
  | f64 (b : Nat) : b < 2 ^ 64 → canonicalizeNan64 b = b → Typed hs .f64 (.float b)
  | char (c : Char) : Typed hs .char (.char c)
  | string (s : String) (h : StringHint) (n : Nat) : StrOk s h n → Typed hs .string (.string s h n)
  | errorContext (h : Nat) (msg : Val) : hs.obj h = some (.errorContext msg) → Typed hs .errorContext (.errorContext h)
  | list {t l} (vs : List Val) : (∀ v ∈ vs, Typed hs t v) → (l = none ∨ l = some vs.length) →
      Typed hs (.list t l) (.list vs)
  | record {fs : List (String × ValType)} (vs : List (String × Val)) :
      vs.map (·.1) = fs.map (·.1) → (∀ i (h₁ : i < fs.length) (h₂ : i < vs.length), Typed hs fs[i].2 vs[i].2) →
      Typed hs (.record fs) (.record vs)
  | variantNone {cases : List (String × Option ValType)} (l : String) :
      (l, none) ∈ cases → Typed hs (.variant cases) (.variant l none)
  | variantSome {cases : List (String × Option ValType)} {t} (l : String) (v : Val) :
      (l, some t) ∈ cases → Typed hs t v → Typed hs (.variant cases) (.variant l (some v))
  | flags {labels : List String} (fs : List (String × Bool)) : fs.map (·.1) = labels →
      Typed hs (.flags labels) (.flags fs)
  /-- tuple, enum, option, result, map: 특수화를 푼 타입의 값 -/
  | special {t v} : despecialize t ≠ t → Typed hs (despecialize t) v → Typed hs t v
  | own (rt rep : Nat) : Typed hs (.own rt) (.handle rep)
  | borrow (rt rep : Nat) : Typed hs (.borrow rt) (.handle rep)
  | stream (t : Option ValType) (e : Nat) : OutsideEnd hs true t e → Typed hs (.stream t) (.stream e)
  | future (t : Option ValType) (e : Nat) : OutsideEnd hs false t e → Typed hs (.future t) (.future e)

def TypedAll (hs : HState) (ts : List ValType) (vs : List Val) : Prop :=
  vs.length = ts.length ∧ ∀ i (h₁ : i < ts.length) (h₂ : i < vs.length), Typed hs ts[i] vs[i]

/-- 바깥이 지금 값 `vs`를 건넬 수 있다: 타입에 맞고, 든 스트림·퓨처 끝은 서로 다르고 아직 건네지 않았다 -/
def Given (hs : HState) (ts : List ValType) (vs : List Val) : Prop :=
  TypedAll hs ts vs ∧ (Val.endsList vs).Nodup ∧ ∀ e ∈ Val.endsList vs, hs.promised e = false

/-! ## 성분의 경계 -/

/-- 성분 export 하나: `canon lift`된 코어 export -/
structure Export where
  core : String
  ft : FuncType
  canon : Canon

/-- 코어 import 하나가 가리키는 것: `canon lower`된 성분 import이거나 내장 함수 -/
inductive Import where
  | func (name : String) (ft : FuncType) (canon : Canon)
  | resourceNew (rt : Nat)
  /-- 소멸자: 코어 export 이름과 `rep`의 타입 -/
  | resourceDrop (rt : Nat) (rep : ValType) (dtor : Option String)
  | resourceRep (rt : Nat) (rep : CoreValType)
  | contextGet (ty : CoreValType) (i : Nat)
  | contextSet (i : Nat)
  | backpressureInc
  | backpressureDec
  | taskReturn (result : List ValType) (canon : Canon)
  | taskCancel
  | waitableSetNew
  | waitableSetWait (canon : Canon)
  | waitableSetPoll (canon : Canon)
  | waitableSetDrop
  | waitableJoin
  | subtaskCancel (async_ : Bool)
  | subtaskDrop
  | endsNew (stream : Bool) (t : Option ValType)
  /-- `stream.read`·`stream.write`·`future.read`·`future.write` -/
  | copy (stream readable : Bool) (t : Option ValType) (canon : Canon)
  | cancelCopy (stream readable : Bool) (t : Option ValType) (async_ : Bool)
  | dropEnd (stream readable : Bool) (t : Option ValType)
  | forward (stream : Bool) (t : Option ValType)
  | threadIndex
  /-- `thread.new-indirect`: 코어 테이블(주소)과 인자 타입(`i64`면 참) -/
  | threadNewIndirect (table : Nat) (is64 : Bool)
  | threadResumeLater
  | threadSuspend
  | threadYield
  | threadSuspendThenResume
  | threadYieldThenResume
  | threadSuspendThenPromote
  | threadYieldThenPromote
  | errorContextNew (canon : Canon)
  | errorContextDebugMessage (canon : Canon)
  | errorContextDrop

/-- 성분의 경계: export 이름과 코어 import 이름의 뜻 -/
structure Iface where
  exports : String → Option Export
  imports : String → Option Import

/-! ## `canon lift` -/

def typedFlat (ts : List CoreValType) (xs : List Nat) : List (CoreValType × Nat) := ts.zip xs

/-- `call_and_trap_on_throw` -/
def callCore (name : String) (args : List (CoreValType × Nat)) : Prog (List Nat) :=
  Prog.call name args true fun
    | some rs => .ret rs
    | none => .trap

/-- 새 스레드 객체를 만들고 몸체를 준비한다 (`Thread(task, thread_func)`) -/
def newThread (task : Nat) (b : Body) : Prog Nat := do
  let th ← newObj (.thread { task := task, body := b })
  Prog.spawn th (.ret th)

/-- `canon_lift`의 `thread_func` -/
def liftBody (task : Nat) : Prog Unit := do
  if !(← enterImplicitThread task) then modTask task fun t => { t with args := [] } else
  let t ← getTask task
  let cx : Opts := { t.canon.cx with direction := .lift, scope := task }
  let flatFt := flattenFunctype cx t.ft
  modTask task fun t => { t with state := .STARTED }
  match t.resolver with
  | .exported _ => outsideTurn
  | .internal => pure ()
  let flatArgs ← lowerFlatValues cx.reverseDirection MAX_FLAT_PARAMS t.args t.ft.params
  modTask task fun t => { t with args := [] }
  if !t.canon.cx.async_ then do
    let flatResults ← callCore t.callee (typedFlat flatFt.params flatArgs)
    let (result, _) ← liftFlatValues cx MAX_FLAT_RESULTS t.ft.result (typedFlat flatFt.results flatResults)
    taskReturn task result
    match t.canon.postReturn with
    | some pr => do
      modify fun s => { s with mayLeave := false }
      let _ ← callCore pr (typedFlat flatFt.results flatResults)
      modify fun s => { s with mayLeave := true }
    | none => pure ()
    exitImplicitThread task
  else match t.canon.callback with
    | none => do
      let _ ← callCore t.callee (typedFlat flatFt.params flatArgs)
      exitImplicitThread task
    | some _ => do
      match ← callCore t.callee (typedFlat flatFt.params flatArgs) with
      | [packed] => .goto (.callbackLoop task packed)
      | _ => .trap

/-- `canon_lift`의 콜백 루프 한 바퀴 -/
def callbackBody (task packed : Nat) : Prog Unit := do
  let code := packed % 16
  trapIf (code > 2)
  let si := packed / 16
  if code = 0 then exitImplicitThread task else
  let t ← getTask task
  let me ← currentThread
  let ev ← if ← deliverPendingCancel task then pure (EventCode.TASK_CANCELLED, 0, 0) else do
    modify fun s => { s with exclusive := none }
    modThread me fun x => { x with cancellable := true }
    let ev ← if code = 1 then do
        waitUntil .exclusiveFree
        if ← deliverPendingCancel task then pure (EventCode.TASK_CANCELLED, 0, 0)
        else pure (EventCode.NONE, 0, 0)
      else do
        let ws ← handlesGet si
        let _ ← wsetElems ws
        wsetWaitFromCallback ws
    modThread me fun x => { x with cancellable := false }
    modify fun s => { s with exclusive := some me }
    pure ev
  let cb ← need t.canon.callback
  match ← callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)] with
  | [p] => .goto (.callbackLoop task p)
  | _ => .trap

/-- `thread.new-indirect`의 `thread_func` -/
def indirectBody (fa : Nat) (a : CoreValType × Nat) : Prog Unit := do
  let rs ← Prog.callRef fa [a] fun
    | some rs => .ret rs
    | none => .trap
  trapIf (rs ≠ [])
  let i ← need (← getThread (← currentThread)).index
  let s ← getState
  let (_, h) ← need (s.threads.remove i)
  putState { s with threads := h }

def bodyOf : Body → Prog Unit
  | .lift task => liftBody task
  | .callbackLoop task packed => callbackBody task packed
  | .indirect _ fa a => indirectBody fa a

/-- `store.invoke(store.lift(...))`: 태스크의 스레드를 만들어 돌리고, 동기 함수면 해결될 때까지 기다린다 -/
def invoke (task : Nat) : Prog Unit := do
  let th ← newThread task (.lift task)
  Prog.resume th (.ret ())
  if !(← getTask task).ft.async_ then Prog.waitResolved task (.ret ())

/-- 호스트가 게스트 함수를 부른다 (`realloc`, 소멸자): 결과 값 -/
def invokeInternal (callee : String) (ft : FuncType) (c : Canon) (args : List Val) : Prog (List Val) := do
  let cx : Opts := { direction := .lift, mem64 := c.cx.mem64, mem := c.cx.mem }
  let canon : Canon := { cx := cx }
  let task ← newObj (.task { callee := callee, ft := ft, canon := canon, args := args, resolver := .internal })
  invoke task
  match (← getTask task).result with
  | some (some vs) => pure vs
  | _ => .trap

/-- `LiftLowerContext.reallocate`의 호출 부분 (검사는 `Conv.reallocate`) -/
def reallocInvoke (c : Canon) (old oldSize align newSize : Nat) : Prog Nat := do
  let f ← need c.realloc
  let pt : ValType := if c.cx.mem64 then .u64 else .u32
  modify fun s => { s with mayLeave := false }
  let r ← invokeInternal f ⟨[pt, pt, pt, pt], [pt], false⟩ c [.int old, .int oldSize, .int align, .int newSize]
  modify fun s => { s with mayLeave := true }
  match r with
  | [.int p] => pure p.toNat
  | _ => .trap

/-! ## `canon lower` -/

def lowerCx (x : SubtaskObj) (sub : Nat) : Opts := { x.site.canon.cx with direction := .lower, scope := sub }

def maybeOnProgress (sub : Nat) : Prog Unit := do
  match (← getSubtask sub).progress with
  | some i => setPendingEvent sub (.subtask i)
  | none => pure ()

/-- `on_start` (바깥 import 함수가 부른다): 인자를 들어올려 바깥에 건넨다 -/
def onStart (sub : Nat) : Prog Unit := do
  maybeOnProgress sub
  trapIf ((← getSubtask sub).state ≠ .STARTING)
  modSubtask sub fun x => { x with state := .STARTED }
  let x ← getSubtask sub
  let (args, rest) ← liftFlatValues (lowerCx x sub).reverseDirection x.site.maxParams x.site.ft.params x.site.flatArgs
  modSubtask sub fun x => { x with site := { x.site with flatArgs := rest } }
  Prog.emit (.importCall sub x.site.name args) (.ret ())

/-- `on_resolve` (바깥 import 함수가 부른다) -/
def onResolve (sub : Nat) (r : Option (List Val)) : Prog Unit := do
  maybeOnProgress sub
  let x ← getSubtask sub
  match r with
  | none => do
    trapIf (x.cancelReq = false)
    let st := if x.state = .STARTING then SubtaskState.CANCELLED_BEFORE_STARTED else .CANCELLED_BEFORE_RETURNED
    modSubtask sub fun x => { x with state := st, flat := [] }
  | some vs => do
    trapIf (x.state ≠ .STARTED)
    let flat ← lowerFlatValues (lowerCx x sub) x.site.maxResults vs x.site.ft.result (some x.site.flatArgs)
    modSubtask sub fun x => { x with state := .RETURNED, flat := flat }

def BLOCKED : Nat := 0xffffffff

/-- 코어가 `canon lower`된 import를 부른 뒤 (`canon_lower`) -/
def lowerCall (name : String) (ft : FuncType) (c : Canon) (xs : List (CoreValType × Nat)) : Prog Unit := do
  checkMayLeave
  let (mp, mr) := if c.cx.async_ then (MAX_FLAT_ASYNC_PARAMS, 0) else (MAX_FLAT_PARAMS, MAX_FLAT_RESULTS)
  let sub ← newObj (.subtask { site := ⟨name, ft, c, xs, mp, mr⟩ })
  -- `callee(on_start, on_resolve)`: 바깥 함수가 돈다. 동기 함수는 돌아오기 전에 해결한다.
  outsideTurn fun s => ft.async_ || s.subtaskResolved sub
  let x ← getSubtask sub
  let flatFt := flattenFunctype (lowerCx x sub) ft
  if !c.cx.async_ then do
    if !x.state.resolved then waitUntil (.resolved sub)
    deliverResolve sub
    let x ← getSubtask sub
    Prog.answer (typedFlat flatFt.results x.flat) (.ret ())
  else if x.state.resolved then do
    deliverResolve sub
    Prog.answer [(.i32, SubtaskState.RETURNED.toNat)] (.ret ())
  else do
    let i ← handlesAdd sub
    modSubtask sub fun x => { x with progress := some i }
    Prog.answer [(.i32, x.state.toNat ||| (i <<< 4))] (.ret ())

/-! ## 내장 함수 -/

def answer (xs : List (CoreValType × Nat)) : Prog Unit := Prog.answer xs (.ret ())

def arg (xs : List (CoreValType × Nat)) (i : Nat) : Prog Nat := do pure (← need xs[i]?).2

/-- `unpack_event` -/
def unpackEvent (c : Canon) (ptr : Nat) (ev : Nat × Nat × Nat) : Prog Unit := do
  let cx : Opts := { c.cx with direction := .lower }
  trapIf (ptr ≠ alignTo ptr 4)
  trapIf (ptr + 8 > (← memLen cx.mem))
  store cx ptr .u32 (.int ev.2.1)
  store cx (ptr + 4) .u32 (.int ev.2.2)
  answer [(.i32, ev.1)]

def checkEnd (e : End) (stream readable : Bool) (t : Option ValType) : Prog Unit :=
  trapIf (e.stream ≠ stream ∨ e.readable ≠ readable ∨ ValType.beqOpt e.t t = false)

def threadAt (i : Nat) : Prog Nat := do need ((← getState).threads.get i)

def builtin (im : Import) (xs : List (CoreValType × Nat)) : Prog Unit :=
  match im with
  | .func .. => .trap
  | .resourceNew rt => do
    checkMayLeave
    answer [(.i32, ← handleOp (.addOwn rt (← arg xs 0)))]
  | .resourceDrop rt repT dtor => do
    checkMayLeave
    let i ← arg xs 0
    let own ← handleOp (.isOwn rt i)
    let rep ← handleOp (.drop rt i)
    if own = 1 then match dtor with
      | some d => do let _ ← invokeInternal d ⟨[repT], [], false⟩ {cx := {direction := .lift}} [.int rep]
      | none => pure ()
    answer []
  | .resourceRep rt repT => do answer [(repT, ← handleOp (.rep rt (← arg xs 0)))]
  | .contextGet ty i => do
    let x ← getThread (← currentThread)
    answer [(ty, if i = 0 then x.storage.1 else x.storage.2)]
  | .contextSet i => do
    let v ← arg xs 0
    modThread (← currentThread) fun x => { x with storage := if i = 0 then (v, x.storage.2) else (x.storage.1, v) }
    answer []
  | .backpressureInc => do
    modify fun s => { s with backpressure := s.backpressure + 1 }
    trapIf ((← getState).backpressure = 2 ^ 16)
    answer []
  | .backpressureDec => do
    modify fun s => { s with backpressure := s.backpressure - 1 }
    trapIf ((← getState).backpressure < 0)
    answer []
  | .taskReturn rts c => do
    let task ← currentTask
    checkMayLeave
    let t ← getTask task
    trapIf (t.canon.cx.async_ = false)
    trapIf (ValType.beqList rts t.ft.result = false)
    trapIf (c.cx.stringEncoding ≠ t.canon.cx.stringEncoding ∨ c.cx.mem ≠ t.canon.cx.mem)
    let cx : Opts := { c.cx with direction := .lift, scope := task }
    let (result, _) ← liftFlatValues cx MAX_FLAT_PARAMS t.ft.result xs
    taskReturn task result
    answer []
  | .taskCancel => do
    let task ← currentTask
    checkMayLeave
    trapIf ((← getTask task).canon.cx.async_ = false)
    taskCancel task
    answer []
  | .waitableSetNew => do
    checkMayLeave
    answer [(.i32, ← handlesAdd (← newObj (.wset [] 0)))]
  | .waitableSetWait c => do
    checkMayLeave
    let ws ← handlesGet (← arg xs 0)
    let _ ← wsetElems ws
    unpackEvent c (← arg xs 1) (← wsetWait ws)
  | .waitableSetPoll c => do
    checkMayLeave
    let ws ← handlesGet (← arg xs 0)
    let _ ← wsetElems ws
    unpackEvent c (← arg xs 1) (← wsetPoll ws)
  | .waitableSetDrop => do
    checkMayLeave
    let (es, n) ← wsetElems (← handlesRemove (← arg xs 0))
    trapIf (es.length > 0)
    trapIf (n > 0)
    answer []
  | .waitableJoin => do
    checkMayLeave
    let o ← handlesGet (← arg xs 0)
    let w ← need ((← getState).waitable? o)
    trapIf w.hasSyncWaiter
    let si ← arg xs 1
    if si = 0 then waitableJoin o none else do
      let ws ← handlesGet si
      let _ ← wsetElems ws
      waitableJoin o (some ws)
    answer []
  | .subtaskCancel async_ => do
    checkMayLeave
    let i ← arg xs 0
    let o ← handlesGet i
    let x ← getSubtask o
    trapIf x.lenders.isNone
    trapIf x.cancelReq
    trapIf x.w.wset.isSome
    let blocked ← if !x.state.resolved then do
        modSubtask o fun x => { x with cancelReq := true, w := { x.w with hasSyncWaiter := true } }
        Prog.emit (.importCancel o) (.ret ())
        outsideTurn
        if !async_ && !(← getSubtask o).state.resolved then waitUntil (.resolved o)
        modSubtask o fun x => { x with w := { x.w with hasSyncWaiter := false } }
        pure !(← getSubtask o).state.resolved
      else pure false
    if blocked then answer [(.i32, BLOCKED)] else do
      let _ ← getPendingEvent o
      answer [(.i32, (← getSubtask o).state.toNat)]
  | .subtaskDrop => do
    checkMayLeave
    let o ← handlesRemove (← arg xs 0)
    let x ← getSubtask o
    trapIf x.lenders.isSome
    waitableJoin o none
    answer []
  | .endsNew stream t => do
    checkMayLeave
    let r ← newObj (.send { t := t, stream := stream, readable := true, owned := true })
    let w ← newObj (.send { t := t, stream := stream, readable := false, owned := true, other := some r })
    modEnd r fun e => { e with other := some w }
    let ri ← handlesAdd r
    modEnd r fun e => { e with index := some ri }
    let wi ← handlesAdd w
    modEnd w fun e => { e with index := some wi }
    answer [(.i64, ri ||| (wi <<< 32))]
  | .copy stream readable t c => do
    checkMayLeave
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
    outsideTurn
    if !(← getState).hasPendingEvent o && c.cx.async_ then answer [(.i32, BLOCKED)] else do
      if !(← getState).hasPendingEvent o then waitForPendingEvent o
      let (_, _, payload) ← getPendingEvent o
      answer [(.i32, payload)]
  | .cancelCopy stream readable t async_ => do
    checkMayLeave
    let o ← handlesGet (← arg xs 0)
    let e ← getEnd o
    checkEnd e stream readable t
    trapIf (e.state ≠ .COPYING)
    trapIf e.w.hasSyncWaiter
    trapIf (e.w.wset.isSome && !async_)
    endCancel o
    outsideTurn
    if !(← getState).hasPendingEvent o && async_ then answer [(.i32, BLOCKED)] else do
      if !(← getState).hasPendingEvent o then waitForPendingEvent o
      let (_, _, payload) ← getPendingEvent o
      answer [(.i32, payload)]
  | .dropEnd stream readable t => do
    checkMayLeave
    let o ← handlesRemove (← arg xs 0)
    let e ← getEnd o
    checkEnd e stream readable t
    trapIf (e.state = .COPYING ∨ e.state = .CANCELLING_COPY)
    trapIf (!stream && !readable && e.state ≠ .DONE)
    endDrop o
    outsideTurn
    answer []
  | .forward stream t => do
    checkMayLeave
    let r ← handlesRemove (← arg xs 0)
    let re ← getEnd r
    checkEnd re stream true t
    trapIf (re.state ≠ .IDLE ∨ re.w.wset.isSome)
    let w ← handlesRemove (← arg xs 1)
    let we ← getEnd w
    checkEnd we stream false t
    trapIf (we.state ≠ .IDLE ∨ we.w.wset.isSome)
    endForward r w
    outsideTurn
    answer []
  | .threadIndex => do answer [(.i32, (← getThread (← currentThread)).index.getD 0)]
  | .threadNewIndirect table is64 => do
    let task ← currentTask
    checkMayLeave
    let fi ← arg xs 0
    let c ← arg xs 1
    let pt : CoreValType := if is64 then .i64 else .i32
    trapIf (fi ≥ (← Prog.tableSize table .ret))
    let fa ← need (← Prog.tableGet table fi .ret)
    trapIf ((← Prog.takes fa pt .ret) = false)
    let s ← getState
    let fail ← if s.deterministic then pure 0 else Prog.pick (· < 2) .ret
    if fail = 1 then answer [(.i32, 0xffffffff)] else do
    let th ← newThread task (.indirect task fa (pt, c))
    let s ← getState
    let (i, h) ← need (s.threads.add th)
    putState { s with threads := h }
    modThread th fun t => { t with index := some i }
    answer [(.i32, i)]
  | .threadResumeLater => do
    checkMayLeave
    let o ← threadAt (← arg xs 0)
    trapIf (!(← threadSuspended o))
    resumeLater o
    answer []
  | .threadSuspend => do checkMayLeave; suspend; answer [(.i32, 0)]
  | .threadYield => do checkMayLeave; yield_; answer [(.i32, 0)]
  | .threadSuspendThenResume => do
    checkMayLeave
    let o ← threadAt (← arg xs 0)
    trapIf (!(← threadSuspended o))
    suspendThenResume o
    answer [(.i32, 0)]
  | .threadYieldThenResume => do
    checkMayLeave
    let o ← threadAt (← arg xs 0)
    trapIf (!(← threadSuspended o))
    yieldThenResume o
    answer [(.i32, 0)]
  | .threadSuspendThenPromote => do
    checkMayLeave
    let i ← arg xs 0
    trapIf ((← getThread (← currentThread)).index = some i)
    suspendThenPromote (← threadAt i)
    answer [(.i32, 0)]
  | .threadYieldThenPromote => do
    checkMayLeave
    let i ← arg xs 0
    trapIf ((← getThread (← currentThread)).index = some i)
    yieldThenPromote (← threadAt i)
    answer [(.i32, 0)]
  | .errorContextNew c => do
    checkMayLeave
    let s ← getState
    let empty : Val := .string "" .UTF8 0
    let keep ← if s.deterministic then pure 0 else Prog.pick (· < 2) .ret
    let msg ← if keep = 0 then pure empty else do
      let _ ← loadStringFromRange { c.cx with direction := .lift } (← arg xs 0) (← arg xs 1)
      -- `host_defined_transformation`: 바깥이 정하는 문자열
      Prog.recv (fun | .hostString v => Typed s .string v | _ => False) fun
        | .hostString v => .ret v
        | _ => .trap
    answer [(.i32, ← handlesAdd (← newObj (.errorContext msg)))]
  | .errorContextDebugMessage c => do
    checkMayLeave
    match ← getObj (← handlesGet (← arg xs 0)) with
    | .errorContext msg => do
      let cx : Opts := { c.cx with direction := .lower }
      let ptr ← arg xs 1
      trapIf (ptr ≠ alignTo ptr (alignment cx .string))
      trapIf (ptr + elemSize cx .string > (← memLen cx.mem))
      (store cx ptr .string msg).via c
      answer []
    | _ => .trap
  | .errorContextDrop => do
    checkMayLeave
    match ← getObj (← handlesRemove (← arg xs 0)) with
    | .errorContext _ => answer []
    | _ => .trap

/-! ## 바깥이 하는 일 (쉬는 동안의 입력) -/

/-- 바깥이 가진 끝의 사건을 받는다: 사건과, 읽은 값(바깥 버퍼에 쌓인 것) -/
def outsideTakeEvent (e : Nat) : Prog Unit := do
  let vals := (← getEnd e).got
  modEnd e fun x => { x with got := [] }
  let (code, _, payload) ← getPendingEvent e
  Prog.emit (.copied e code payload vals) (.ret ())

/-! ## ABI 기계 -/

/-- 코어 호출의 응답을 기다리는 프로그램 -/
structure Frame where
  k : Option (List Nat) → Prog Unit
  canon : Canon

/-- 스레드 객체(또는 바깥 호출자) 하나의 칸 -/
structure Slot where
  /-- 이어 갈 프로그램과 그 메모리 문맥 (`none`: 게스트 코드가 돌고 있거나 끝남) -/
  prog : Option (Prog Unit × Canon) := none
  /-- 응답을 기다리는 코어 호출들 -/
  stack : List Frame := []

structure Mach where
  hs : HState := {}
  slot : Nat → Slot := fun _ => {}
  /-- 지금 도는 칸 -/
  active : Option Nat := none
  /-- `resume`한 칸들 (되돌아갈 곳) -/
  chain : List Nat := []
  /-- 성분이 trap했다 -/
  dead : Bool := false

namespace Mach

def setSlot (m : Mach) (a : Nat) (s : Slot) : Mach :=
  { m with slot := fun u => if u = a then s else m.slot u }

def setProg (m : Mach) (a : Nat) (p : Option (Prog Unit × Canon)) : Mach := m.setSlot a { m.slot a with prog := p }

def run (m : Mach) (a : Nat) (p : Prog Unit) (c : Canon) : Mach := m.setProg a (some (p, c))

def modThread (m : Mach) (o : Nat) (f : ThreadObj → ThreadObj) : Mach :=
  match m.hs.thread? o with
  | some t => { m with hs := m.hs.setObj o (.thread (f t)) }
  | none => m

/-- 칸 `a`의 코어 스레드 번호 -/
def tid (m : Mach) (a : Nat) : Nat := ((m.hs.thread? a).map (·.tid)).getD 0

/-- 지금 칸이 막히거나 끝난 뒤: 사슬에서 꺼낸다 -/
def popChain (m : Mach) : Mach :=
  match m.chain with
  | c :: rest => { m with active := some c, chain := rest }
  | [] => { m with active := none, chain := [] }

/-- 칸 `th`를 돌게 한다 (`stop_waiting`, `cont = 'running'`) -/
def wake (m : Mach) (th : Nat) : Mach :=
  (m.modThread th fun t => { t with ready := none, status := .running })

/-- 코어 스레드 번호 `n`을 어느 스레드 객체도 쓰지 않는다 -/
def FreeTid (m : Mach) (n : Nat) : Prop := ∀ o t, m.hs.thread? o = some t → t.tid ≠ n

/-- 바깥이 지금 움직일 수 있으면, 바깥이 시작한 칸이 끝난 뒤 되돌아갈 사슬: 쉬는 중이거나(`Store.tick` 사이),
지금 칸의 프로그램이 바깥 차례다. -/
def outside (m : Mach) : Option (List Nat) :=
  match m.active with
  | none => some []
  | some a => match (m.slot a).prog with
    | some (.turn _ _, _) => some (a :: m.chain)
    | _ => none

/-- 바깥이 시작하는 칸의 코어 스레드 번호: 바깥 차례면 그 자리의 번호, 쉬는 중이면 새 번호 -/
def OutsideTid (m : Mach) (n : Nat) : Prop :=
  match m.active with
  | none => m.FreeTid n
  | some a => n = m.tid a

/-- 새 칸(바깥 호출자)을 만든다 -/
def newSlot (m : Mach) (task tid : Nat) : Nat × Mach :=
  let (o, hs) := m.hs.newObj (.thread { task := task, body := .lift task, tid := tid, status := .running })
  (o, { m with hs := hs })

end Mach

/-- 바깥 버퍼의 길이: 퓨처는 하나 -/
def End.LenOk (e : End) (n : Nat) : Prop := if e.stream then n ≤ TABLE_MAX_LENGTH else n = 1

/-- 프로그램이 받을 코어 응답 -/
def coreResults (vs : List val) : Option (List Nat) := (vs.mapM valNat).map (·.map (·.2))

def defaultCanon : Canon := { cx := { direction := .lift } }

/-- ABI 기계의 한 걸음: 코어 사건(있으면)과 성분 사건(있으면) -/
inductive MStep (I : Iface) : Mach → Option Ev → Option CEvent → Mach → Prop
  -- ### 도는 칸의 프로그램
  | read {m : Mach} {a mem p n k c} {bs : List byte} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.read mem p n k, c) → bs.length = n →
      MStep I m (some (.access (m.tid a) (.memRead mem p bs false))) none (m.run a (k (bs.map byteNat)) c)
  | write {m : Mach} {a mem p bs k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.write mem p bs k, c) →
      MStep I m (some (.access (m.tid a) (.memWrite mem p (bs.map byte.«%») false))) none (m.run a k c)
  | size {m : Mach} {a mem k c} {n : Nat} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.size mem k, c) →
      MStep I m (some (.access (m.tid a) (.memSize mem n))) none (m.run a (k n) c)
  | realloc {m : Mach} {a o os al ns k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.realloc o os al ns k, c) →
      MStep I m none none (m.run a ((reallocInvoke c o os al ns).bind k) c)
  | reallocBy {m : Mach} {a o os al ns k c} {c' : Canon} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.reallocBy c' o os al ns k, c) →
      MStep I m none none (m.run a ((reallocInvoke c' o os al ns).bind k) c)
  | call {m : Mach} {a f xs ml k c} {vs : List val} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.call f xs ml k, c) → CarriesAll xs vs →
      MStep I m (some (.call (m.tid a) 0 f vs)) none
        (m.setSlot a { prog := none, stack := ⟨k, c⟩ :: (m.slot a).stack })
  | tableSize {m : Mach} {a tb k c} {n : Nat} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.tableSize tb k, c) →
      MStep I m (some (.access (m.tid a) (.tableSize tb n))) none (m.run a (k n) c)
  | tableGet {m : Mach} {a tb i k c} {r : ref} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.tableGet tb i k, c) →
      MStep I m (some (.access (m.tid a) (.tableGet tb i r))) none (m.run a (k (refFunc r)) c)
  | takes {m : Mach} {a fa p k c} {ts rs : List valtype} {b : Bool} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.takes fa p k, c) →
      (b = true ↔ ts = [p.toVal] ∧ rs = []) →
      MStep I m (some (.access (m.tid a) (.funcType fa ts rs))) none (m.run a (k b) c)
  | callRef {m : Mach} {a fa xs k c} {vs : List val} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.callRef fa xs k, c) → CarriesAll xs vs →
      MStep I m (some (.callRef (m.tid a) fa vs)) none
        (m.setSlot a { prog := none, stack := ⟨k, c⟩ :: (m.slot a).stack })
  | answer {m : Mach} {a xs k c} {vs : List val} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.answer xs k, c) → CarriesAll xs vs →
      MStep I m (some (.importRet (m.tid a) vs)) none (m.run a k c)
  | pick {m : Mach} {a P k c} {n : Nat} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.pick P k, c) → P n →
      MStep I m none none (m.run a (k n) c)
  | get {m : Mach} {a k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.get k, c) →
      MStep I m none none (m.run a (k m.hs) c)
  | put {m : Mach} {a s k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.put s k, c) →
      MStep I m none none ({ m with hs := s }.run a k c)
  | emit {m : Mach} {a e k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.emit e k, c) →
      MStep I m none (some e) (m.run a k c)
  | recv {m : Mach} {a P k c} {e : CEvent} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.recv P k, c) → P e →
      MStep I m none (some e) (m.run a (k e) c)
  | self {m : Mach} {a k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.self k, c) →
      MStep I m none none (m.run a (k a) c)
  /-- `cont_new`: 쓰이지 않은 코어 스레드 번호를 고른다 -/
  | spawn {m : Mach} {a th k c} {t : ThreadObj} {task : TaskObj} {n : Nat} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.spawn th k, c) →
      m.hs.thread? th = some t → m.hs.task? t.task = some task → m.FreeTid n →
      MStep I m none none
        (({ m with hs := m.hs.setObj th (.thread { t with tid := n, status := .blocked }) }.setSlot th
          { prog := some (bodyOf t.body, task.canon), stack := [] }).run a k c)
  | resume {m : Mach} {a th k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.resume th k, c) →
      MStep I m none none
        { (m.run a k c).wake th with active := some th, chain := a :: m.chain }
  | block {m : Mach} {a sw k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.block sw k, c) →
      MStep I m none none
        (let m' := (m.run a k c).modThread a fun t => { t with status := .blocked }
         match sw with
         | some o => { m'.wake o with active := some o }
         | none => m'.popChain)
  | goto {m : Mach} {a b c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.goto b, c) →
      MStep I m none none (m.run a (bodyOf b) c)
  | waitDone {m : Mach} {a task k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.waitResolved task k, c) →
      ((m.hs.task? task).map (·.state)) = some .RESOLVED →
      MStep I m none none (m.run a k c)
  /-- 해결되지 않았으면 준비된 스레드 하나를 돌리고 다시 확인한다 -/
  | waitRun {m : Mach} {a task k c th} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.waitResolved task k, c) →
      ((m.hs.task? task).map (·.state)) ≠ some .RESOLVED →
      th ∈ m.hs.threads.elems → m.hs.threadReady th →
      MStep I m none none { m.wake th with active := some th, chain := a :: m.chain }
  | waitTrap {m : Mach} {a task k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.waitResolved task k, c) →
      ((m.hs.task? task).map (·.state)) ≠ some .RESOLVED →
      (∀ th ∈ m.hs.threads.elems, m.hs.threadReady th = false) →
      MStep I m none (some .trap) { m with dead := true }
  /-- 프로그램이 끝났다: 코어 호출 안이면 게스트로 돌아가고, 아니면 스레드가 끝난다 -/
  | done {m : Mach} {a c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.ret (), c) →
      MStep I m none none
        (if (m.slot a).stack = [] then
          ((m.setProg a none).modThread a fun t => { t with status := .exited }).popChain
         else m.setProg a none)
  | turnDone {m : Mach} {a d k c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.turn d k, c) → d m.hs = true →
      MStep I m none none (m.run a k c)
  | trap {m : Mach} {a c} :
      m.dead = false → m.active = some a → (m.slot a).prog = some (.trap, c) →
      MStep I m none (some .trap) { m with dead := true }
  -- ### 도는 칸의 게스트 코드
  /-- 코어가 import를 부른다 -/
  | importCall {m : Mach} {a : Nat} {name : String} {vs : List val} {xs : List (CoreValType × Nat)}
      {fr : Frame} {rest : List Frame} {im : Import} :
      m.dead = false → m.active = some a → (m.slot a).prog = none → (m.slot a).stack = fr :: rest →
      vs.mapM valNat = some xs → I.imports name = some im →
      MStep I m (some (.importCall (m.tid a) name vs)) none
        (match im with
         | .func n ft c => m.run a (lowerCall n ft c xs) c
         | b => m.run a (builtin b xs) fr.canon)
  | coreRet {m : Mach} {a : Nat} {vs : List val} {rs : List Nat} {fr : Frame} {rest : List Frame} :
      m.dead = false → m.active = some a → (m.slot a).prog = none → (m.slot a).stack = fr :: rest →
      coreResults vs = some rs →
      MStep I m (some (.ret (m.tid a) vs)) none (m.setSlot a { prog := some (fr.k (some rs), fr.canon), stack := rest })
  | coreFail {m : Mach} {a : Nat} {e : Ev} {fr : Frame} {rest : List Frame} :
      m.dead = false → m.active = some a → (m.slot a).prog = none → (m.slot a).stack = fr :: rest →
      (∃ k, e = .trap (m.tid a) k) ∨ (∃ tag args, e = .exn (m.tid a) tag args) →
      MStep I m (some e) none (m.setSlot a { prog := some (fr.k none, fr.canon), stack := rest })
  -- ### 쉬는 동안 (바깥 입력은 바깥 차례에도)
  /-- `Store.tick`: 준비된 대기 스레드 하나를 돌린다 -/
  | tick {m : Mach} {th : Nat} :
      m.dead = false → m.active = none → m.hs.threadReady th →
      MStep I m none none { m.wake th with active := some th, chain := [] }
  /-- 바깥이 성분 export를 부른다 -/
  | start {m : Mach} {ch : List Nat} {name : String} {ex : Export} {args : List Val} {n : Nat} :
      m.dead = false → m.outside = some ch → I.exports name = some ex → Given m.hs ex.ft.params args → m.OutsideTid n →
      MStep I m none (some (.call (m.hs.objs.length + 1) name args))
        (let tobj : TaskObj := { callee := ex.core, ft := ex.ft, canon := ex.canon, args := args,
                                 resolver := .exported (m.hs.objs.length + 1) }
         let (task, hs) := m.hs.newObj (.task tobj)
         let (c, m') := { m with hs := hs }.newSlot task n
         { m'.run c (invoke task) ex.canon with active := some c, chain := ch })
  /-- 바깥이 진행 중인 export 호출의 취소를 요청한다 -/
  | cancel {m : Mach} {ch : List Nat} {c : Nat} {t : ThreadObj} {task : TaskObj} :
      m.dead = false → m.outside = some ch → (m.slot c).prog = none → m.hs.thread? c = some t →
      m.hs.task? t.task = some task → task.resolver = .exported c → (task.state = .INITIAL ∨ task.state = .STARTED) →
      MStep I m none (some (.cancel c)) { m.run c (requestCancellation t.task) defaultCanon with active := some c, chain := ch }
  /-- 바깥 import 함수가 늦게 인자를 받는다 (`on_start`) -/
  | importStart {m : Mach} {ch : List Nat} {sub : Nat} {x : SubtaskObj} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj sub = some (.subtask x) → x.state = .STARTING → m.OutsideTid n →
      MStep I m none none
        (let (c, m') := m.newSlot 0 n
         { m'.run c (onStart sub) x.site.canon with active := some c, chain := ch })
  /-- 바깥 import 함수가 늦게 반환한다 (`on_resolve(result)`) -/
  | importRet {m : Mach} {ch : List Nat} {sub : Nat} {x : SubtaskObj} {rs : List Val} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj sub = some (.subtask x) → x.state = .STARTED →
      Given m.hs x.site.ft.result rs → m.OutsideTid n →
      MStep I m none (some (.importRet sub rs))
        (let (c, m') := m.newSlot 0 n
         { m'.run c (onResolve sub (some rs)) x.site.canon with active := some c, chain := ch })
  /-- 바깥 import 함수가 취소로 끝난다 (`on_resolve(None)`) -/
  | importCancelled {m : Mach} {ch : List Nat} {sub : Nat} {x : SubtaskObj} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj sub = some (.subtask x) → x.cancelReq = true →
      x.state.resolved = false → m.OutsideTid n →
      MStep I m none (some (.importCancelled sub))
        (let (c, m') := m.newSlot 0 n
         { m'.run c (onResolve sub none) x.site.canon with active := some c, chain := ch })
  /-- 바깥이 새 스트림·퓨처를 만든다 -/
  | newEnds {m : Mach} {ch : List Nat} {stream : Bool} {t : Option ValType} :
      m.dead = false → m.outside = some ch →
      MStep I m none (some (.newEnds stream t m.hs.objs.length (m.hs.objs.length + 1)))
        (let r : End := { t := t, stream := stream, readable := true, other := some (m.hs.objs.length + 1) }
         let w : End := { t := t, stream := stream, readable := false, other := some m.hs.objs.length }
         { m with hs := ((m.hs.newObj (.send r)).2.newObj (.send w)).2 })
  | newErrorContext {m : Mach} {ch : List Nat} {v : Val} :
      m.dead = false → m.outside = some ch → Typed m.hs .string v →
      MStep I m none (some (.newErrorContext v m.hs.objs.length)) { m with hs := (m.hs.newObj (.errorContext v)).2 }
  /-- 바깥이 자기 끝으로 쓰기·읽기를 시작한다 -/
  | outsideCopy {m : Mach} {ch : List Nat} {e : Nat} {x : End} {b : Buffer} {ev : CEvent} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj e = some (.send x) → x.outside = true → m.hs.promised e = false → x.state = .IDLE →
      ((x.readable = false ∧ ∃ vs, x.LenOk vs.length ∧ (match x.t with
            | some t => Given m.hs (List.replicate vs.length t) vs
            | none => ∀ v ∈ vs, v = unitVal) ∧
          b = .host vs 0 vs.length ∧ ev = .write e vs) ∨
       (x.readable = true ∧ ∃ k, x.LenOk k ∧ b = .host [] 0 k ∧ ev = .read e k)) → m.OutsideTid n →
      MStep I m none (some ev)
        (let (c, m') := m.newSlot 0 n
         { m'.run c (endCopy e b) defaultCanon with active := some c, chain := ch })
  | outsideCancel {m : Mach} {ch : List Nat} {e : Nat} {x : End} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj e = some (.send x) → x.outside = true → m.hs.promised e = false → x.state = .COPYING →
      m.OutsideTid n →
      MStep I m none (some (.cancelCopy e))
        (let (c, m') := m.newSlot 0 n
         { m'.run c (endCancel e) defaultCanon with active := some c, chain := ch })
  | outsideDrop {m : Mach} {ch : List Nat} {e : Nat} {x : End} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj e = some (.send x) → x.outside = true → m.hs.promised e = false →
      x.state ≠ .COPYING → x.state ≠ .CANCELLING_COPY → m.OutsideTid n →
      MStep I m none (some (.dropEnd e))
        (let (c, m') := m.newSlot 0 n
         { m'.run c (do endDrop e; modEnd e fun x => { x with dropped := true }) defaultCanon with active := some c, chain := ch })
  /-- 바깥이 자기 끝의 사건을 받는다 -/
  | outsideEvent {m : Mach} {ch : List Nat} {e : Nat} {x : End} {n : Nat} :
      m.dead = false → m.outside = some ch → m.hs.obj e = some (.send x) → x.outside = true → m.hs.promised e = false →
      m.hs.hasPendingEvent e = true → m.OutsideTid n →
      MStep I m none none
        (let (c, m') := m.newSlot 0 n
         { m'.run c (outsideTakeEvent e) defaultCanon with active := some c, chain := ch })
  | instantiate {m : Mach} {xs} : MStep I m (some (.instantiate xs)) (some .instantiate) m
  | instantiated {m : Mach} : MStep I m (some .instantiated) (some .instantiated) m
  | instantiateFailed {m : Mach} {k} : MStep I m (some (.instantiateFailed k)) (some .instantiateFailed) m
  | terminate {m : Mach} : MStep I m (some .terminate) (some .terminate) m

/-- 코어 기록 `es`를 ABI 기계로 읽으면 성분 기록 `cs`가 된다 -/
inductive Reads (I : Iface) : Mach → List Ev → List CEvent → Prop
  | nil {m : Mach} : Reads I m [] []
  | step {m m' : Mach} {oe : Option Ev} {oc : Option CEvent} {es : List Ev} {cs : List CEvent} :
      MStep I m oe oc m' → Reads I m' es cs → Reads I m (oe.toList ++ es) (oc.toList ++ cs)

/-- 결정성 프로필이면 `true` -/
def initMach (deterministic : Bool) : Mach := { hs := { deterministic := deterministic } }

/-- 성분의 관측: 코어 관측의 유한 기록(또는 무한 기록의 유한 앞부분) 가운데 ABI를 지키는 바깥과의
상호작용인 것을 성분 기록으로 읽은 것. 성분에 대한 주장은 이 위에 쓴다. -/
def componentTraces (I : Iface) (det : Bool) (o : Obs Ev) : List CEvent → Prop := fun cs =>
  ∃ es, Reads I (initMach det) es cs ∧
    match o.beh with
    | .finite t | .silent t => es <+: t
    | .reacts f => ∃ n, es = (List.range n).map f

end Jeongbon.Abi
