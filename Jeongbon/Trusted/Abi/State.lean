import Jeongbon.Trusted.Abi.Types

/-!
# Canonical ABI: 런타임 상태 (신뢰 대상, design.md 8.5)

원천: `definitions.py`의 Runtime State 절(`Table`, `ResourceHandle`, `Waitable`, `WaitableSet`, `Subtask`,
`Buffer`, `End`)과 `ComponentInstance`, `Thread`, `Task`의 자료 부분.

옮기면서 정한 것:
- Python 객체는 객체 더미 `objs`의 번호로 가리킨다. 핸들 표와 스레드 표의 칸에는 객체 번호가 들어간다.
  같은 객체를 가리킨다(`is`)는 번호가 같다는 것이다.
- Python의 클로저는 자료로 쓴다: 대기 조건은 `Ready`, 대기 중인 사건은 `Pending`.
  뜻은 각각 `Ready.holds`, `getPendingEvent`(`Abi.Value`)가 정한다.
- 스레드의 연속(`cont`)은 상태에 두지 않는다. ABI 기계가 스레드마다 프로그램으로 가진다.
-/

namespace Jeongbon.Abi

/-! ## 표 -/

def TABLE_MAX_LENGTH : Nat := 2 ^ 28 - 1

/-- `Table`: 0번 칸은 비워 둔다 -/
structure Table where
  arr : List (Option Nat) := [none]
  free : List Nat := []

namespace Table

def get (t : Table) (i : Nat) : Option Nat := (t.arr[i]?).bind id

def add (t : Table) (e : Nat) : Option (Nat × Table) :=
  match t.free.getLast? with
  | some i => some (i, { arr := t.arr.set i (some e), free := t.free.dropLast })
  | none =>
    let i := t.arr.length
    if i > TABLE_MAX_LENGTH then none else some (i, { t with arr := t.arr ++ [some e] })

def remove (t : Table) (i : Nat) : Option (Nat × Table) :=
  (t.get i).map fun e => (e, { arr := t.arr.set i none, free := t.free ++ [i] })

/-- 들어 있는 객체들 (순서대로) -/
def elems (t : Table) : List Nat := t.arr.filterMap id

end Table

/-! ## 객체 -/

inductive TaskState where
  | INITIAL | STARTED | PENDING_CANCEL | CANCEL_DELIVERED | RESOLVED
  deriving DecidableEq, Repr

inductive SubtaskState where
  | STARTING | STARTED | RETURNED | CANCELLED_BEFORE_STARTED | CANCELLED_BEFORE_RETURNED
  deriving DecidableEq, Repr

def SubtaskState.toNat : SubtaskState → Nat
  | .STARTING => 0 | .STARTED => 1 | .RETURNED => 2
  | .CANCELLED_BEFORE_STARTED => 3 | .CANCELLED_BEFORE_RETURNED => 4

def SubtaskState.resolved : SubtaskState → Bool
  | .STARTING | .STARTED => false
  | _ => true

inductive EndState where
  | IDLE | COPYING | CANCELLING_COPY | DONE
  deriving DecidableEq, Repr

/-- `EventCode` -/
def EventCode.NONE : Nat := 0
def EventCode.SUBTASK : Nat := 1
def EventCode.STREAM_READ : Nat := 2
def EventCode.STREAM_WRITE : Nat := 3
def EventCode.FUTURE_READ : Nat := 4
def EventCode.FUTURE_WRITE : Nat := 5
def EventCode.TASK_CANCELLED : Nat := 6

/-- 대기 중인 사건 (`set_pending_event`에 건넨 클로저) -/
inductive Pending where
  /-- `canon_lower`의 `subtask_event` (하위 태스크의 핸들 번호) -/
  | subtask (index : Nat)
  /-- `StreamEnd.notify(progress)`의 `stream_event` -/
  | stream (progress : Nat)
  /-- `FutureEnd.notify(progress)`의 `future_event` -/
  | future (progress : Nat)

structure Waitable where
  pending : Option Pending := none
  wset : Option Nat := none
  hasSyncWaiter : Bool := false

/-- 정의(`canon`) 하나가 쓰는 코어 쪽 선택 사항 -/
structure Canon where
  /-- 선택 사항 (메모리 주소는 `cx.mem`) -/
  cx : Opts
  /-- `realloc`인 코어 export 이름 -/
  realloc : Option String := none
  /-- `post-return`인 코어 export 이름 -/
  postReturn : Option String := none
  /-- `callback`인 코어 export 이름 -/
  callback : Option String := none

/-- 버퍼. 게스트 버퍼는 이 인스턴스의 메모리 조각이고, 바깥 버퍼는 성분 바깥(호스트)이 가진 값 목록이다. -/
inductive Buffer where
  /-- `ReadableGuestBuffer`·`WritableGuestBuffer`. `c`: 버퍼를 연 `canon` 정의 (바깥이 쓸 때 그 `realloc`을 쓴다) -/
  | guest (t : Option ValType) (c : Canon) (cx : Opts) (ptr progress length : Nat)
  /-- 바깥의 버퍼: 읽을 수 있는 버퍼면 아직 줄 값들, 쓸 수 있는 버퍼면 받은 값들 -/
  | host (vals : List Val) (progress length : Nat)

def Buffer.remain : Buffer → Nat
  | .guest _ _ _ _ p l | .host _ p l => l - p

def Buffer.progress : Buffer → Nat
  | .guest _ _ _ _ p _ | .host _ p _ => p

/-- 스트림·퓨처의 한쪽 끝 (`End`) -/
structure End where
  t : Option ValType
  stream : Bool
  readable : Bool
  state : EndState := .IDLE
  other : Option Nat := none
  buffer : Option Buffer := none
  /-- `owner`가 이 인스턴스인가 (아니면 바깥) -/
  owned : Bool := false
  index : Option Nat := none
  /-- 바깥이 이 끝으로 읽었고 아직 사건으로 받지 않은 값 (바깥 버퍼에 쌓인 것) -/
  got : List Val := []
  /-- 바깥이 버린 끝 (다시 쓰지 못한다) -/
  dropped : Bool := false
  w : Waitable := {}

/-- 바깥이 쓸 수 있는 끝 -/
def End.outside (e : End) : Bool := !e.owned && !e.dropped

def End.eventCode (e : End) : Nat :=
  match e.stream, e.readable with
  | true, true => EventCode.STREAM_READ
  | true, false => EventCode.STREAM_WRITE
  | false, true => EventCode.FUTURE_READ
  | false, false => EventCode.FUTURE_WRITE

/-- 스레드의 대기 조건 (`wait_until`에 건넨 클로저) -/
inductive Ready where
  | always
  /-- `enter_implicit_thread`: `not has_backpressure()` -/
  | noBackpressure (task : Nat)
  /-- `Waitable.has_pending_event` -/
  | waitable (w : Nat)
  /-- `WaitableSet.has_pending_event` -/
  | wset (s : Nat)
  /-- `wait_from_callback`의 `ready` -/
  | callback (thread s : Nat)
  /-- `inst.exclusive_thread is None` -/
  | exclusiveFree
  /-- `subtask.resolved` -/
  | resolved (sub : Nat)

inductive ThreadStatus where
  | running | blocked | exited
  deriving DecidableEq

/-- 태스크가 끝날 때 결과를 받는 쪽 (`on_resolve`) -/
inductive Resolver where
  /-- 바깥이 부른 성분 export: 성분 사건 `ret`(취소면 `cancelled`)을 낸다 -/
  | exported (caller : Nat)
  /-- 호스트가 부른 게스트 함수(`realloc`, 소멸자): 결과를 태스크 객체에 남긴다 -/
  | internal

structure TaskObj where
  /-- 불리는 코어 export 이름 -/
  callee : String
  ft : FuncType
  canon : Canon
  /-- `on_start`가 줄 인자 (내린 뒤에는 비운다) -/
  args : List Val
  resolver : Resolver
  state : TaskState := .INITIAL
  numBorrows : Nat := 0
  thread : Option Nat := none
  /-- `on_resolve`가 받은 결과 (`some none`: 취소) -/
  result : Option (Option (List Val)) := none

/-- 스레드 몸체 (Python의 `thread_func`과 루프의 이어지는 자리). 뜻은 `Abi.Protocol.bodyOf`. -/
inductive Body where
  /-- `canon_lift`의 `thread_func` -/
  | lift (task : Nat)
  /-- `canon_lift`의 콜백 루프: 코어가 돌려준 `packed`부터 -/
  | callbackLoop (task packed : Nat)
  /-- `thread.new-indirect`의 `thread_func`: 함수 참조 `fa`를 인자 `arg`로 부른다 -/
  | indirect (task fa : Nat) (arg : CoreValType × Nat)

structure ThreadObj where
  task : Nat
  body : Body
  /-- 이 스레드가 쓰는 코어 스레드 번호 -/
  tid : Nat := 0
  status : ThreadStatus := .blocked
  ready : Option Ready := none
  index : Option Nat := none
  storage : Nat × Nat := (0, 0)
  cancellable : Bool := false

/-- `canon_lower` 호출 하나의 자리: `on_start`·`on_resolve` 클로저가 붙잡은 것 -/
structure LowerSite where
  name : String
  ft : FuncType
  canon : Canon
  /-- 아직 꺼내지 않은 평탄 인자 (`CoreValueIter`) -/
  flatArgs : List (CoreValType × Nat)
  maxParams : Nat
  maxResults : Nat

/-- `Subtask` -/
structure SubtaskObj where
  w : Waitable := {}
  state : SubtaskState := .STARTING
  /-- `lenders` (`none`: 해결을 전했다) -/
  lenders : Option (List Nat) := some []
  cancelReq : Bool := false
  flat : List Nat := []
  site : LowerSite
  /-- 비동기로 돌려준 뒤의 핸들 번호 (`maybe_on_progress`가 `on_progress`가 된 뒤) -/
  progress : Option Nat := none

inductive Obj where
  /-- `ResourceHandle` -/
  | res (rt rep : Nat) (own : Bool) (scope : Option Nat) (lends : Nat)
  /-- `ErrorContext` (`debug_message`) -/
  | errorContext (msg : Val)
  /-- `WaitableSet` -/
  | wset (elems : List Nat) (numWaiting : Nat)
  | subtask (x : SubtaskObj)
  /-- `End` -/
  | send (e : End)
  | task (t : TaskObj)
  | thread (t : ThreadObj)

/-! ## 상태 -/

/-- 호스트 상태: 성분 인스턴스(`ComponentInstance`)와 스토어(`Store`)의 자료 -/
structure HState where
  objs : List Obj := []
  handles : Table := {}
  threads : Table := {}
  mayLeave : Bool := true
  backpressure : Int := 0
  numWaitingToEnter : Nat := 0
  exclusive : Option Nat := none
  lockdown : Bool := false
  /-- `DETERMINISTIC_PROFILE` -/
  deterministic : Bool := false

namespace HState

def obj (s : HState) (o : Nat) : Option Obj := s.objs[o]?

def setObj (s : HState) (o : Nat) (x : Obj) : HState := { s with objs := s.objs.set o x }

def newObj (s : HState) (x : Obj) : Nat × HState := (s.objs.length, { s with objs := s.objs ++ [x] })

def waitable? (s : HState) (o : Nat) : Option Waitable :=
  match s.obj o with
  | some (.subtask x) => some x.w
  | some (.send e) => some e.w
  | _ => none

def setWaitable (s : HState) (o : Nat) (w : Waitable) : HState :=
  match s.obj o with
  | some (.subtask x) => s.setObj o (.subtask { x with w := w })
  | some (.send e) => s.setObj o (.send { e with w := w })
  | _ => s

def hasPendingEvent (s : HState) (o : Nat) : Bool := ((s.waitable? o).bind (·.pending)).isSome

def wsetHasPending (s : HState) (o : Nat) : Bool :=
  match s.obj o with
  | some (.wset es _) => es.any s.hasPendingEvent
  | _ => false

def task? (s : HState) (o : Nat) : Option TaskObj :=
  match s.obj o with
  | some (.task t) => some t
  | _ => none

def thread? (s : HState) (o : Nat) : Option ThreadObj :=
  match s.obj o with
  | some (.thread t) => some t
  | _ => none

def needsExclusive (t : TaskObj) : Bool := !t.canon.cx.async_ || t.canon.callback.isSome

def hasBackpressure (s : HState) (task : Nat) : Bool :=
  match s.task? task with
  | some t => s.backpressure > 0 || (needsExclusive t && s.exclusive.isSome)
  | none => false

def hasPendingCancel (s : HState) (task : Nat) : Bool :=
  (s.task? task).any (·.state == .PENDING_CANCEL)

def subtaskResolved (s : HState) (o : Nat) : Bool :=
  match s.obj o with
  | some (.subtask x) => x.state.resolved
  | _ => false

/-- 바깥이 이미 건네기로 한 스트림·퓨처 끝: 아직 내리지 않은 export 인자나, 바깥 쪽 쓰는 끝의 버퍼에 있다 -/
def promised (s : HState) (e : Nat) : Bool :=
  s.objs.any fun
    | .task t => (Val.endsList t.args).contains e
    | .send x => !x.readable && match x.buffer with
      | some (.host vs _ _) => (Val.endsList vs).contains e
      | _ => false
    | _ => false

end HState

/-- 대기 조건의 뜻 -/
def Ready.holds (s : HState) : Ready → Bool
  | .always => true
  | .noBackpressure t => !s.hasBackpressure t
  | .waitable w => s.hasPendingEvent w
  | .wset w => s.wsetHasPending w
  | .callback th w => s.exclusive.isNone &&
      (s.wsetHasPending w || ((s.thread? th).map (·.task)).any s.hasPendingCancel)
  | .exclusiveFree => s.exclusive.isNone
  | .resolved o => s.subtaskResolved o

/-- `Thread.ready()` -/
def HState.threadReady (s : HState) (th : Nat) : Bool :=
  match s.thread? th with
  | some t => t.status == .blocked && t.ready.any (Ready.holds s)
  | none => false

end Jeongbon.Abi
