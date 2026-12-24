import Jeongbon.Trusted.Abi.Conv

/-!
# Canonical ABI: 런타임 메서드 (신뢰 대상, design.md 8.5)

원천: `definitions.py`의 `Thread`, `Task`, `Waitable`, `WaitableSet`, `Subtask`, 버퍼, `End`의 메서드.
메서드 하나가 `Prog` 함수 하나다. 상태는 `HState`(State.lean), 스레드 전환은 `Prog.resume`·`Prog.block`이다.
-/

namespace Jeongbon.Abi

open Prog

/-! ## 상태 다루기 -/

def modify (f : HState → HState) : Prog Unit := .get fun s => .put (f s) (.ret ())

def need {α : Type} : Option α → Prog α
  | some a => .ret a
  | none => .trap

def getObj (o : Nat) : Prog Obj := do need ((← getState).obj o)
def getTask (o : Nat) : Prog TaskObj := do need ((← getState).task? o)
def getThread (o : Nat) : Prog ThreadObj := do need ((← getState).thread? o)
def getSubtask (o : Nat) : Prog SubtaskObj := do
  match ← getObj o with
  | .subtask x => pure x
  | _ => .trap
def getEnd (o : Nat) : Prog End := do
  match ← getObj o with
  | .send e => pure e
  | _ => .trap

def setObj (o : Nat) (x : Obj) : Prog Unit := modify fun s => s.setObj o x
def modTask (o : Nat) (f : TaskObj → TaskObj) : Prog Unit := modify fun s => s.modTask o f
def modThread (o : Nat) (f : ThreadObj → ThreadObj) : Prog Unit := do setObj o (.thread (f (← getThread o)))
def modSubtask (o : Nat) (f : SubtaskObj → SubtaskObj) : Prog Unit := do setObj o (.subtask (f (← getSubtask o)))
def modEnd (o : Nat) (f : End → End) : Prog Unit := do setObj o (.send (f (← getEnd o)))

def handlesGet (i : Nat) : Prog Nat := do need ((← getState).handles.get i)
def handlesAdd (o : Nat) : Prog Nat := do
  let s ← getState
  let (i, h) ← need (s.handles.add o)
  putState { s with handles := h }
  pure i
def handlesRemove (i : Nat) : Prog Nat := do
  let s ← getState
  let (o, h) ← need (s.handles.remove i)
  putState { s with handles := h }
  pure o

def currentThread : Prog Nat := .self .ret
def currentTask : Prog Nat := do pure (← getThread (← currentThread)).task

/-- `trap_if(not inst.may_leave)` -/
def checkMayLeave : Prog Unit := do trapIf ((← getState).mayLeave = false)

/-! ## 스레드 (`Thread`) -/

def startWaiting (th : Nat) (r : Ready) : Prog Unit := modThread th fun t => { t with ready := some r }
def stopWaiting (th : Nat) : Prog Unit := modThread th fun t => { t with ready := none }
def threadSuspended (th : Nat) : Prog Bool := do
  let t ← getThread th
  pure (t.status == .blocked && t.ready.isNone)

def suspend : Prog Unit := .block none (.ret ())

/-- `wait_until`: 결정성 프로필이 아니면 이미 준비됐을 때 기다리지 않을 수도 있다 -/
def waitUntil (r : Ready) : Prog Unit := do
  let s ← getState
  let skip ← if r.holds s && !s.deterministic then Prog.pick (· < 2) .ret else pure 0
  if skip = 1 then pure () else do
    startWaiting (← currentThread) r
    .block none (.ret ())

def yield_ : Prog Unit := waitUntil .always
def suspendThenResume (other : Nat) : Prog Unit := .block (some other) (.ret ())
def yieldThenResume (other : Nat) : Prog Unit := do
  startWaiting (← currentThread) .always
  .block (some other) (.ret ())
def suspendThenPromote (other : Nat) : Prog Unit := do
  if (← getState).threadReady other then do stopWaiting other; suspendThenResume other
  else suspend
def yieldThenPromote (other : Nat) : Prog Unit := do
  if (← getState).threadReady other then do stopWaiting other; yieldThenResume other
  else yield_
def resumeLater (th : Nat) : Prog Unit := startWaiting th .always

/-! ## 태스크 (`Task`) -/

def taskOnResolve (task : Nat) (r : Option (List Val)) : Prog Unit := do
  let t ← getTask task
  modTask task fun t => { t with result := some r }
  match t.resolver, r with
  | .exported c, some vs => do Prog.emit (.ret c vs) (.ret ()); outsideTurn
  | .exported c, none => do Prog.emit (.cancelled c) (.ret ()); outsideTurn
  | .internal, _ => pure ()

def deliverPendingCancel (task : Nat) : Prog Bool := do
  if (← getTask task).state == .PENDING_CANCEL then do
    modTask task fun t => { t with state := .CANCEL_DELIVERED }
    pure true
  else pure false

/-- `Task.cancel` -/
def taskCancel (task : Nat) : Prog Unit := do
  let t ← getTask task
  trapIf (t.state ≠ .CANCEL_DELIVERED)
  trapIf (t.numBorrows > 0)
  taskOnResolve task none
  modTask task fun t => { t with state := .RESOLVED }

/-- `Task.return_` -/
def taskReturn (task : Nat) (result : List Val) : Prog Unit := do
  let t ← getTask task
  trapIf (t.state = .RESOLVED)
  trapIf (t.numBorrows > 0)
  taskOnResolve task (some result)
  modTask task fun t => { t with state := .RESOLVED }

/-- `Task.enter_implicit_thread` -/
def enterImplicitThread (task : Nat) : Prog Bool := do
  let me ← currentThread
  modTask task fun t => { t with thread := some me }
  let t ← getTask task
  let go : Prog Bool := do
    if t.ft.async_ && HState.needsExclusive t then modify fun s => { s with exclusive := some me }
    let i ← (do
      let s ← getState
      let (i, h) ← need (s.threads.add me)
      putState { s with threads := h }
      pure i)
    modThread me fun th => { th with index := some i }
    pure true
  if t.ft.async_ then do
    let s ← getState
    if s.hasBackpressure task || s.numWaitingToEnter > 0 then do
      modify fun s => { s with numWaitingToEnter := s.numWaitingToEnter + 1 }
      waitUntil (.noBackpressure task)
      modify fun s => { s with numWaitingToEnter := s.numWaitingToEnter - 1 }
      if ← deliverPendingCancel task then do taskCancel task; pure false
      else go
    else go
  else go

/-- `Task.exit_implicit_thread` -/
def exitImplicitThread (task : Nat) : Prog Unit := do
  let t ← getTask task
  let th ← need t.thread
  let i ← need (← getThread th).index
  let s ← getState
  let (_, h) ← need (s.threads.remove i)
  putState { s with threads := h }
  if t.ft.async_ && HState.needsExclusive t then modify fun s => { s with exclusive := none }

/-- `Task.request_cancellation` (바깥이 부른다) -/
def requestCancellation (task : Nat) : Prog Unit := do
  let t ← getTask task
  let th ← need t.thread
  if t.state = .INITIAL then do
    modTask task fun t => { t with state := .PENDING_CANCEL }
    Prog.resume th (.ret ())
  else do
    modTask task fun t => { t with state := .PENDING_CANCEL }
    let x ← getThread th
    if x.cancellable && (← getState).threadReady th then Prog.resume th (.ret ())

/-! ## waitable (`Waitable`, `WaitableSet`) -/

def setPendingEvent (o : Nat) (p : Pending) : Prog Unit := do
  let s ← getState
  let w ← need (s.waitable? o)
  putState (s.setWaitable o { w with pending := some p })

def modWaitable (o : Nat) (f : Waitable → Waitable) : Prog Unit := do
  let s ← getState
  let w ← need (s.waitable? o)
  putState (s.setWaitable o (f w))

/-- `Waitable.join` -/
def waitableJoin (o : Nat) (wset : Option Nat) : Prog Unit := do
  let s ← getState
  let w ← need (s.waitable? o)
  match w.wset with
  | some old => match s.obj old with
    | some (.wset es n) => setObj old (.wset (es.erase o) n)
    | _ => .trap
  | none => pure ()
  modWaitable o fun w => { w with wset := wset }
  match wset with
  | some ws => match (← getState).obj ws with
    | some (.wset es n) => setObj ws (.wset (es ++ [o]) n)
    | _ => .trap
  | none => pure ()

/-- `Subtask.deliver_resolve` -/
def deliverResolve (sub : Nat) : Prog Unit := do let _ ← handleOp (.endSubtask sub)

/-- `get_pending_event`: 클로저(`Pending`)를 부르고 사건 `(code, index, payload)`를 돌려준다 -/
def getPendingEvent (o : Nat) : Prog (Nat × Nat × Nat) := do
  let s ← getState
  let w ← need (s.waitable? o)
  let p ← need w.pending
  modWaitable o fun w => { w with pending := none }
  match p with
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

/-- `Waitable.wait_for_pending_event` -/
def waitForPendingEvent (o : Nat) : Prog Unit := do
  modWaitable o fun w => { w with hasSyncWaiter := true }
  waitUntil (.waitable o)
  modWaitable o fun w => { w with hasSyncWaiter := false }

def wsetElems (ws : Nat) : Prog (List Nat × Nat) := do
  match ← getObj ws with
  | .wset es n => pure (es, n)
  | _ => .trap

/-- `WaitableSet.get_pending_event`: 사건이 있는 원소 아무것이나 (`random.shuffle` 뒤 첫 것) -/
def wsetGetPendingEvent (ws : Nat) : Prog (Nat × Nat × Nat) := do
  let (es, _) ← wsetElems ws
  let s ← getState
  let ready := es.filter s.hasPendingEvent
  let i ← Prog.pick (· < ready.length) .ret
  getPendingEvent (← need ready[i]?)

def modNumWaiting (ws : Nat) (d : Int) : Prog Unit := do
  let (es, n) ← wsetElems ws
  setObj ws (.wset es (n + d).toNat)

def wsetWait (ws : Nat) : Prog (Nat × Nat × Nat) := do
  modNumWaiting ws 1
  waitUntil (.wset ws)
  modNumWaiting ws (-1)
  wsetGetPendingEvent ws

def wsetPoll (ws : Nat) : Prog (Nat × Nat × Nat) := do
  if (← getState).wsetHasPending ws then wsetGetPendingEvent ws else pure (EventCode.NONE, 0, 0)

def wsetWaitFromCallback (ws : Nat) : Prog (Nat × Nat × Nat) := do
  let me ← currentThread
  let task := (← getThread me).task
  modNumWaiting ws 1
  waitUntil (.callback me ws)
  modNumWaiting ws (-1)
  if ← deliverPendingCancel task then pure (EventCode.TASK_CANCELLED, 0, 0)
  else wsetGetPendingEvent ws

/-! ## 버퍼 -/

def unitVal : Val := .record []

/-- `ReadableBuffer.read(n)`: 값과 바뀐 버퍼 -/
def bufferRead (b : Buffer) (n : Nat) : Prog (List Val × Buffer) :=
  match b with
  | .guest t c cx ptr progress length => match t with
    | some et => do
      let vs ← (List.range n).mapM fun i => load cx (ptr + i * elemSize cx et) et
      pure (vs, .guest t c cx (ptr + n * elemSize cx et) (progress + n) length)
    | none => pure (List.replicate n unitVal, .guest t c cx ptr (progress + n) length)
  | .host vals progress length => pure (vals.take n, .host (vals.drop n) (progress + n) length)

/-- `WritableBuffer.write(vs)` -/
def bufferWrite (b : Buffer) (vs : List Val) : Prog Buffer :=
  match b with
  | .guest t c cx ptr progress length => match t with
    | some et => do
      for i in List.range vs.length do
        (store cx (ptr + i * elemSize cx et) et (vs[i]?.getD unitVal)).via c
      pure (.guest t c cx (ptr + vs.length * elemSize cx et) (progress + vs.length) length)
    | none => pure (.guest t c cx ptr (progress + vs.length) length)
  | .host vals progress length => pure (.host (vals ++ vs) (progress + vs.length) length)

/-- `GuestBuffer.__init__`의 검사 -/
def guestBuffer (t : Option ValType) (c : Canon) (cx : Opts) (ptr length : Nat) : Prog Buffer := do
  trapIf (length > TABLE_MAX_LENGTH)
  match t with
  | some et => do
    trapIf (ptr ≠ alignTo ptr (alignment cx et))
    trapIf (ptr + length * elemSize cx et > (← memLen cx.mem))
  | none => pure ()
  pure (.guest t c cx ptr 0 length)

/-! ## 스트림·퓨처 끝 (`End`) -/

def notify (o : Nat) (progress : Nat) : Prog Unit := do
  let e ← getEnd o
  setPendingEvent o (if e.stream then .stream progress else .future progress)

def noneOrNumberType : Option ValType → Bool
  | none => true
  | some t => match t with
    | .u8 | .u16 | .u32 | .u64 | .s8 | .s16 | .s32 | .s64 | .f32 | .f64 => true
    | _ => false

/-- `End.copy` -/
def endCopy (o : Nat) (buffer : Buffer) : Prog Unit := do
  let e ← getEnd o
  let isRead := e.readable
  modEnd o fun e => { e with state := .COPYING }
  match e.other with
  | none => pure ()
  | some oth => do
    let x ← getEnd oth
    match x.buffer with
    | none => modEnd o fun e => { e with buffer := some buffer }
    | some ob => do
      trapIf (e.owned && x.owned && !noneOrNumberType e.t)
      if buffer.remain > 0 && ob.remain > 0 then do
        let n := min buffer.remain ob.remain
        let (buffer', ob') ← if isRead then do
            let (vs, ob') ← bufferRead ob n
            pure (← bufferWrite buffer vs, ob')
          else do
            let (vs, b') ← bufferRead buffer n
            pure (b', ← bufferWrite ob vs)
        modEnd oth fun x => { x with buffer := some ob' }
        match if isRead then (o, buffer') else (oth, ob') with
        | (rd, .host vals _ _) => modEnd rd fun x => { x with got := vals }
        | _ => pure ()
        notify o buffer'.progress
        notify oth ob'.progress
        if ob'.remain = 0 then modEnd oth fun x => { x with buffer := none }
      else if buffer.remain > 0 || (isRead && ob.remain = 0) then do
        notify oth 0
        modEnd oth fun x => { x with buffer := none }
        modEnd o fun e => { e with buffer := some buffer }
      else notify o 0

/-- `End.cancel` -/
def endCancel (o : Nat) : Prog Unit := do
  modEnd o fun e => { e with state := .CANCELLING_COPY }
  let s ← getState
  if !s.hasPendingEvent o then do
    let e ← getEnd o
    let otherOwned ← match e.other with
      | some oth => pure (← getEnd oth).owned
      | none => pure false
    let go ← if otherOwned || s.deterministic then pure true else (do pure ((← Prog.pick (· < 2) .ret) = 1))
    if go then notify o 0

/-- `End.drop` -/
def endDrop (o : Nat) : Prog Unit := do
  let e ← getEnd o
  match e.other with
  | some oth => do
    modEnd oth fun x => { x with other := none }
    let x ← getEnd oth
    if x.state ≠ .DONE && !(← getState).hasPendingEvent oth then notify oth 0
    modEnd o fun e => { e with other := none }
  | none => pure ()
  waitableJoin o none

/-- `End.forward` -/
def endForward (src dst : Nat) : Prog Unit := do
  let a ← getEnd src
  let b ← getEnd dst
  if a.other = some dst || a.other.isNone || b.other.isNone then do endDrop src; endDrop dst
  else do
    let we ← need a.other
    let re ← need b.other
    modEnd we fun x => { x with other := some re }
    modEnd re fun x => { x with other := some we }
    let wx ← getEnd we
    let rx ← getEnd re
    match wx.buffer, rx.buffer with
    | some wb, some rb => do
      let smaller := if rb.remain < wb.remain then re else we
      let sb ← need (← getEnd smaller).buffer
      modEnd smaller fun x => { x with buffer := none }
      endCopy smaller sb
    | _, _ => pure ()

end Jeongbon.Abi
