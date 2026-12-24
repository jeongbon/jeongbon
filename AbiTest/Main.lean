import Jeongbon.Trusted.Abi.Protocol

/-!
# ABI 기계 재생기 (신뢰 밖, design.md 8.5 "대조 방법")

`scripts/abi_trace.py`가 Python 참조 정의로 무작위 시나리오를 돌려 남긴 기록을, ABI 기계(`MStep`)로 재생한다.
기록 한 줄이 고르기 하나 또는 관측 하나다. 관측(코어 호출의 인자, import의 응답, 성분 사건, 메모리, 준비된
스레드 집합)이 다르면 실패다. 객체 번호는 종류마다 태어난 차례로 맞춘다.
-/

namespace Jeongbon.Abi.Replay
open Jeongbon.Abi

/-! ## 경계 (abi_trace.py의 `EXPORTS`, `IMPORTS`와 같다) -/

def impl : ResourceType → Option Nat := fun r => if r = 0 then some 4 else none
def cx0 : Opts := { direction := .lift, implRep := impl }
def cS : Canon := { cx := cx0, realloc := some "realloc" }
def cA : Canon := { cx := { cx0 with async_ := true }, realloc := some "realloc" }
def cC : Canon := { cx := { cx0 with async_ := true, callback := true }, realloc := some "realloc", callback := some "cb" }

def exportsL : List (String × FuncType × Canon) := [
  ("syn", ⟨[.u32, .u32], [.u32], false⟩, cS),
  ("str", ⟨[.string], [.string], false⟩, { cS with postReturn := some "post" }),
  ("asy", ⟨[.u32], [.u32], true⟩, cS),
  ("ast", ⟨[.u32, .stream (some .u8)], [.u32], true⟩, cA),
  ("acb", ⟨[.string], [.u32], true⟩, cC),
  ("bor", ⟨[.borrow 0, .own 0], [.own 0], false⟩, cS),
  ("bo2", ⟨[.borrow 1], [.u32], true⟩, cA),
  ("fut", ⟨[.future (some .u32)], [.stream (some .u8)], true⟩, cC),
  ("spl", ⟨List.replicate 17 .u32, [.string], true⟩, cA)]

def importsL : List (String × FuncType × Canon) := [
  ("i_s", ⟨[.u32, .string], [.u32], false⟩, cS),
  ("i_ss", ⟨[.u32], [.string], false⟩, cS),
  ("i_a", ⟨[.u32], [.u32], true⟩, cS),
  ("i_aa", ⟨[.u32, .string], [.string], true⟩, cA),
  ("i_st", ⟨[.stream (some .u8), .own 0], [.future (some .u32)], true⟩, cA),
  ("i_bo", ⟨[.borrow 0], [], true⟩, cA),
  ("i_bs", ⟨[.borrow 1], [.stream none], true⟩, cS)]

def endTypes : List (String × Bool × Option ValType) := [
  ("su8", true, some .u8), ("snone", true, none), ("sstr", true, some .string), ("fu32", false, some .u32)]

def builtins : List (String × Import) :=
  [("new0", .resourceNew 0), ("drop0", .resourceDrop 0 .u32 (some "dtor")), ("drop1", .resourceDrop 1 .u32 none),
   ("rep0", .resourceRep 0 .i32), ("ctxget0", .contextGet .i32 0), ("ctxget1", .contextGet .i32 1),
   ("ctxset0", .contextSet 0), ("ctxset1", .contextSet 1), ("bpinc", .backpressureInc), ("bpdec", .backpressureDec),
   ("ret_u32", .taskReturn [.u32] cA), ("ret_str", .taskReturn [.string] cA),
   ("ret_su8", .taskReturn [.stream (some .u8)] cA), ("taskcancel", .taskCancel),
   ("wsnew", .waitableSetNew), ("wswait", .waitableSetWait cS), ("wspoll", .waitableSetPoll cS),
   ("wsdrop", .waitableSetDrop), ("join", .waitableJoin), ("subcancel", .subtaskCancel false),
   ("subcancel_a", .subtaskCancel true), ("subdrop", .subtaskDrop), ("tidx", .threadIndex),
   ("tnew", .threadNewIndirect 0 false), ("tlater", .threadResumeLater), ("tsuspend", .threadSuspend),
   ("tyield", .threadYield), ("tsr", .threadSuspendThenResume), ("tyr", .threadYieldThenResume),
   ("tsp", .threadSuspendThenPromote), ("typ", .threadYieldThenPromote),
   ("ecnew", .errorContextNew cS), ("ecmsg", .errorContextDebugMessage cS), ("ecdrop", .errorContextDrop)] ++
  endTypes.flatMap fun (n, st, t) =>
    [(s!"new_{n}", .endsNew st t), (s!"fwd_{n}", .forward st t)] ++
    [("r", true), ("w", false)].flatMap fun (rn, r) =>
      [(s!"copy_{rn}_{n}", .copy st r t cS), (s!"copya_{rn}_{n}", .copy st r t cA),
       (s!"ccopy_{rn}_{n}", .cancelCopy st r t false), (s!"ccopya_{rn}_{n}", .cancelCopy st r t true),
       (s!"dropend_{rn}_{n}", .dropEnd st r t)]

def iface : Iface where
  exports n := (exportsL.lookup n).map fun (ft, c) => ⟨n, ft, c⟩
  imports n := match importsL.lookup n with
    | some (ft, c) => some (.func n ft c)
    | none => builtins.lookup n

/-! ## 재생 상태 -/

structure St where
  m : Mach := {}
  mem : Array Nat := #[]
  /-- 태어난 차례의 객체 번호 -/
  threads : Array Nat := #[]
  callers : Array Nat := #[]

abbrev M := StateT St (Except String)

def getM : M Mach := do pure (← get).m
def setM (m : Mach) : M Unit := _root_.modify fun s => { s with m := m }

def kth (p : Obj → Bool) (s : HState) (k : Nat) : Option Nat :=
  ((List.range s.objs.length).filter fun i => (s.objs[i]?).any p)[k]?
def isSub : Obj → Bool | .subtask _ => true | _ => false
def isSend : Obj → Bool | .send _ => true | _ => false

partial def mapEnds (f : Nat → Nat) : Val → Val
  | .stream e => .stream (f e)
  | .future e => .future (f e)
  | .list vs => .list (vs.map (mapEnds f))
  | v => v

def endObj (hs : HState) (k : Nat) : Nat := (kth isSend hs k).getD 1000000
def subObj (hs : HState) (k : Nat) : Nat := (kth isSub hs k).getD 1000000

/-- 지금 도는 칸이 기다리는 것 -/
def cur : M (Option (Nat × Option (Prog Unit × Canon))) := do
  let m ← getM
  pure (m.active.map fun a => (a, (m.slot a).prog))

def readyList : M (List Nat) := do
  let s ← get
  pure ((List.range s.threads.size).filter fun i => s.m.hs.threadReady s.threads[i]!)

/-- 고를 것이 없는 걸음을 끝까지 밟는다 -/
partial def auto : M Unit := do
  let m ← getM
  if m.dead then return
  let some a := m.active | return
  let some (p, c) := (m.slot a).prog | return
  match p with
  | .read _ p n k =>
    let mem := (← get).mem
    if p + n > mem.size then throw s!"메모리 밖 읽기 {p} {n}"
    setM (m.run a (k ((List.range n).map fun i => mem[p + i]!)) c); auto
  | .write _ p bs k =>
    if p + bs.length > (← get).mem.size then throw s!"메모리 밖 쓰기 {p}"
    _root_.modify fun s => { s with mem := (List.range bs.length).foldl (fun a i => a.set! (p + i) bs[i]!) s.mem }
    setM (m.run a k c); auto
  | .size _ k => setM (m.run a (k (← get).mem.size) c); auto
  -- 시험의 테이블: 길이 4, 3번 칸은 비었고 2번 칸의 함수는 타입이 다르다
  | .tableSize _ k => setM (m.run a (k 4) c); auto
  | .tableGet _ i k => setM (m.run a (k (if i = 3 then none else some i)) c); auto
  | .takes fa _ k => setM (m.run a (k (fa ≠ 2)) c); auto
  | .realloc o os al ns k => setM (m.run a ((reallocInvoke c o os al ns).bind k) c); auto
  | .get k => setM (m.run a (k m.hs) c); auto
  | .put s k => setM ({ m with hs := s }.run a k c); auto
  | .self k => setM (m.run a (k a) c); auto
  | .spawn th k =>
    let some t := m.hs.thread? th | throw "spawn: 스레드가 없다"
    let some task := m.hs.task? t.task | throw "spawn: 태스크가 없다"
    let n := 1000 + (← get).threads.size
    _root_.modify fun s => { s with threads := s.threads.push th }
    setM (({ m with hs := m.hs.setObj th (.thread { t with tid := n, status := .blocked }) }.setSlot th
          { prog := some (bodyOf t.body, task.canon), stack := [] }).run a k c)
    auto
  | .resume th k => setM { (m.run a k c).wake th with active := some th, chain := a :: m.chain }; auto
  | .block sw k =>
    let m' := (m.run a k c).modThread a fun t => { t with status := .blocked }
    setM (match sw with
      | some o => { m'.wake o with active := some o }
      | none => m'.popChain)
    auto
  | .goto b => setM (m.run a (bodyOf b) c); auto
  | .waitResolved task k =>
    if ((m.hs.task? task).map (·.state)) = some .RESOLVED then setM (m.run a k c); auto
    else if m.hs.threads.elems.all fun th => !m.hs.threadReady th then setM { m with dead := true }
  | .ret () =>
    setM (if (m.slot a).stack.isEmpty then
          ((m.setProg a none).modThread a fun t => { t with status := .exited }).popChain
         else m.setProg a none)
    auto
  | .trap => setM { m with dead := true }
  | .pick .. | .call .. | .callRef .. | .answer .. | .emit .. | .recv .. | .turn .. => return

def progName : Prog Unit → String
  | .pick .. => "고르기" | .call n .. => s!"코어 호출 {n}" | .callRef .. => "간접 호출" | .answer .. => "응답"
  | .emit .. => "성분 사건" | .recv .. => "바깥 값" | .turn .. => "바깥 차례" | .waitResolved .. => "해결 대기" | _ => "?"

def bad {α : Type} (s : String) : M α := do
  let m ← getM
  let c ← cur
  let w := if m.dead then "trap" else match c with
    | none => "쉼"
    | some (_, none) => "게스트 코드"
    | some (_, some (p, _)) => progName p
  throw s!"{s} (기계: {w})"

def eqN (what : String) (a b : List Nat) : M Unit := do if a ≠ b then bad s!"{what}: 기계 {a}, 참조 {b}"

def checkVals (what : String) (vs ws : List Val) : M Unit := do
  let hs := (← getM).hs
  let ws := ws.map (mapEnds (endObj hs))
  let sh (v : List Val) := reprStr' v
  if sh vs ≠ sh ws then bad s!"{what}: 기계 {sh vs}, 참조 {sh ws}"
where
  reprStr' (v : List Val) : String := " ".intercalate (v.map one)
  one : Val → String
    | .int i => s!"i{i}" | .handle h => s!"h{h}" | .stream e => s!"t{e}" | .future e => s!"f{e}"
    | .string s h n => s!"s{(s.toList.map Char.toNat)}:{repr h}:{n}"
    | .record [] => "u"
    | _ => "?"

/-- 바깥이 칸 하나를 시작한다 -/
def outsideRun (prog : Prog Unit) (c : Canon) : M Unit := do
  let m ← getM
  let some ch := m.outside | bad "바깥 차례가 아니다"
  let tid := match m.active with | some a => m.tid a | none => 500000
  let (a, m') := m.newSlot 0 tid
  setM { m'.run a prog c with active := some a, chain := ch }

def getSub (k : Nat) : M (Nat × SubtaskObj) := do
  let hs := (← getM).hs
  let o := subObj hs k
  match hs.obj o with
  | some (.subtask x) => pure (o, x)
  | _ => bad s!"하위 태스크 {k}가 없다"

def getOut (k : Nat) : M (Nat × End) := do
  let hs := (← getM).hs
  let o := endObj hs k
  match hs.obj o with
  | some (.send x) => if !x.outside || hs.promised o then bad s!"끝 {k}는 바깥 것이 아니다" else pure (o, x)
  | _ => bad s!"끝 {k}가 없다"

/-- `OutsideEnd`와 `promised`의 검사 -/
def checkGiven (vs : List Val) : M Unit := do
  let hs := (← getM).hs
  for e in Val.endsList vs do
    match hs.obj e with
    | some (.send x) => unless x.readable && x.state == .IDLE && x.outside && !hs.promised e do bad "건넬 수 없는 끝"
    | _ => bad "끝이 아니다"

def nats (xs : List String) : List Nat := xs.map String.toNat!

def parseVal (s : String) : Val :=
  let r := (s.drop 1).toString
  match s.front with
  | 'i' => .int r.toInt!
  | 'h' => .handle r.toNat!
  | 't' => .stream r.toNat!
  | 'f' => .future r.toNat!
  | 'u' => .record []
  | _ => match r.splitOn ":" with
    | [cs, h, n] =>
      let cs := if cs = "" then [] else (cs.splitOn ",").map fun c => Char.ofNat c.toNat!
      .string (String.ofList cs)
        (match h with | "0" => .UTF8 | "1" => .UTF16 | "2" => .DYNAMIC_LATIN1 | _ => .DYNAMIC_UTF16) n.toNat!
    | _ => .record []

def optType : String → Option ValType := fun n => (endTypes.lookup n).bind (·.2)

def coreFinish (r : Option (List Nat)) : M Unit := do
  let m ← getM
  let some (a, none) ← cur | bad "코어 반환"
  match (m.slot a).stack with
  | fr :: rest => setM (m.setSlot a { prog := some (fr.k r, fr.canon), stack := rest })
  | [] => bad "코어 반환: 부른 쪽이 없다"

def emitted : M CEvent := do
  let m ← getM
  let some (a, some (.emit e k, c)) ← cur | bad "성분 사건"
  setM (m.run a k c)
  pure e

def act (w : List String) : M Unit := do
  auto
  let m ← getM
  match w with
  | ["trap"] => if !m.dead then bad "참조는 trap"
  | _ => if m.dead then bad s!"참조: {w}"
  match w with
  | ["trap"] => pure ()
  | ["coin", n] =>
    let some (a, some (.pick _ k, c)) ← cur | bad "고르기"
    setM (m.run a (k n.toNat!) c)
  | "ecall" :: f :: xs =>
    let some (a, some (.call g ys _ k, c)) ← cur | bad s!"코어 호출 {f}"
    if f ≠ g then bad s!"코어 호출: 참조 {f}"
    eqN f (ys.map (·.2)) (nats xs)
    setM (m.setSlot a { prog := none, stack := ⟨k, c⟩ :: (m.slot a).stack })
  | "ecalli" :: i :: xs =>
    let some (a, some (.callRef j ys k, c)) ← cur | bad "간접 호출"
    eqN "간접 호출" (j :: ys.map (·.2)) (i.toNat! :: nats xs)
    setM (m.setSlot a { prog := none, stack := ⟨k, c⟩ :: (m.slot a).stack })
  | "gcall" :: f :: xs =>
    let some (a, none) ← cur | bad s!"게스트의 {f} 호출"
    let fr :: _ := (m.slot a).stack | bad "게스트가 아니다"
    let xs := (nats xs).map fun x => (CoreValType.i32, x)
    match iface.imports f with
    | none => bad s!"모르는 import {f}"
    | some (.func n ft c) => setM (m.run a (lowerCall n ft c xs) c)
    | some b => setM (m.run a (builtin b xs) fr.canon)
  | "ans" :: xs =>
    let some (a, some (.answer ys k, c)) ← cur | bad "응답"
    eqN "응답" (ys.map (·.2)) (nats xs)
    setM (m.run a k c)
  | "gret" :: xs => coreFinish (some (nats xs))
  | ["gfail"] => coreFinish none
  | "poke" :: p :: bs =>
    let p := p.toNat!
    _root_.modify fun s => { s with mem := (List.range bs.length).foldl (fun a i => a.set! (p + i) bs[i]!.toNat!) s.mem }
  | "mem" :: bs => eqN "메모리" (← get).mem.toList (nats bs)
  | "start" :: name :: vs =>
    let some ch := m.outside | bad "바깥 차례가 아니다"
    let some ex := iface.exports name | bad "export"
    let args := vs.map (fun v => mapEnds (endObj m.hs) (parseVal v))
    checkGiven args
    let tid := match m.active with | some a => m.tid a | none => 500000
    let tobj : TaskObj := { callee := ex.core, ft := ex.ft, canon := ex.canon, args := args,
                             resolver := .exported (m.hs.objs.length + 1) }
    let (task, hs) := m.hs.newObj (.task tobj)
    let (c, m') := { m with hs := hs }.newSlot task tid
    _root_.modify fun s => { s with callers := s.callers.push c }
    setM { m'.run c (invoke task) ex.canon with active := some c, chain := ch }
  | ["cancel", c] =>
    let some ch := m.outside | bad "바깥 차례가 아니다"
    let c := (← get).callers[c.toNat!]!
    let some t := m.hs.thread? c | bad "취소"
    let some task := m.hs.task? t.task | bad "취소"
    if (m.slot c).prog.isSome || !(task.state = .INITIAL || task.state = .STARTED) then bad "취소할 수 없다"
    setM { m.run c (requestCancellation t.task) defaultCanon with active := some c, chain := ch }
  | "tick" :: th :: rd =>
    eqN "준비된 스레드" (← readyList) (nats rd)
    if m.active.isSome then bad "쉬는 중이 아니다"
    let th := (← get).threads[th.toNat!]!
    setM { m.wake th with active := some th, chain := [] }
  | "sched" :: th :: rd =>
    let some (a, some (.waitResolved _ _, _)) ← cur | bad "해결 대기"
    let s ← get
    eqN "준비된 스레드" ((List.range s.threads.size).filter fun i =>
      m.hs.threads.elems.contains s.threads[i]! && m.hs.threadReady s.threads[i]!) (nats rd)
    let th := s.threads[th.toNat!]!
    setM { m.wake th with active := some th, chain := a :: m.chain }
  | "quiet" :: rd =>
    if m.active.isSome then bad "쉬는 중이 아니다"
    eqN "준비된 스레드" (← readyList) (nats rd)
  | ["done"] =>
    let some (a, some (.turn d k, c)) ← cur | bad "바깥 차례 끝"
    if !d m.hs then bad "아직 끝낼 수 없다"
    setM (m.run a k c)
  | ["impstart", k] =>
    let (o, x) ← getSub k.toNat!
    if x.state ≠ .STARTING then bad "impstart"
    outsideRun (onStart o) x.site.canon
  | "impret" :: k :: vs =>
    let (o, x) ← getSub k.toNat!
    if x.state ≠ .STARTED then bad "impret"
    let vs := vs.map fun v => mapEnds (endObj m.hs) (parseVal v)
    checkGiven vs
    outsideRun (onResolve o (some vs)) x.site.canon
  | ["impcancelled", k] =>
    let (o, x) ← getSub k.toNat!
    if !x.cancelReq || x.state.resolved then bad "impcancelled"
    outsideRun (onResolve o none) x.site.canon
  | ["newends", n] =>
    if m.outside.isNone then bad "바깥 차례가 아니다"
    let some (stream, t) := endTypes.lookup n | bad "끝 타입"
    let r : End := { t := t, stream := stream, readable := true, other := some (m.hs.objs.length + 1) }
    let w : End := { t := t, stream := stream, readable := false, other := some m.hs.objs.length }
    setM { m with hs := ((m.hs.newObj (.send r)).2.newObj (.send w)).2 }
  | "wr" :: e :: vs =>
    let (o, x) ← getOut e.toNat!
    if x.readable || x.state ≠ .IDLE then bad "wr"
    outsideRun (endCopy o (.host (vs.map parseVal) 0 vs.length)) defaultCanon
  | ["rd", e, n] =>
    let (o, x) ← getOut e.toNat!
    if !x.readable || x.state ≠ .IDLE then bad "rd"
    outsideRun (endCopy o (.host [] 0 n.toNat!)) defaultCanon
  | ["ccopy", e] =>
    let (o, x) ← getOut e.toNat!
    if x.state ≠ .COPYING then bad "ccopy"
    outsideRun (endCancel o) defaultCanon
  | ["dropend", e] =>
    let (o, _) ← getOut e.toNat!
    outsideRun (do endDrop o; Jeongbon.Abi.modEnd o fun x => { x with dropped := true }) defaultCanon
  | ["take", e] =>
    let (o, _) ← getOut e.toNat!
    if !m.hs.hasPendingEvent o then bad "take"
    outsideRun (outsideTakeEvent o) defaultCanon
  | "pend" :: es =>
    -- 바깥 끝 가운데 사건이 있는 것들
    let n := (m.hs.objs.filter isSend).length
    eqN "사건이 있는 끝" ((List.range n).filter fun k => m.hs.hasPendingEvent (endObj m.hs k)) (nats es)
  | ["host", v] =>
    let some (a, some (.recv _ k, c)) ← cur | bad "바깥 값"
    setM (m.run a (k (.hostString (parseVal v))) c)
  -- 성분 사건
  | "ret" :: c :: vs => match ← emitted with
    | .ret d ws =>
      if (← get).callers[c.toNat!]? ≠ some d then bad "ret: 다른 호출"
      checkVals "ret" ws (vs.map parseVal)
    | _ => bad "ret"
  | ["cancelled", c] => match ← emitted with
    | .cancelled d => if (← get).callers[c.toNat!]? ≠ some d then bad "cancelled: 다른 호출"
    | _ => bad "cancelled"
  | "importcall" :: k :: name :: vs => match ← emitted with
    | .importCall s n ws =>
      if s ≠ subObj m.hs k.toNat! || n ≠ name then bad "importcall"
      checkVals "importcall" ws (vs.map parseVal)
    | _ => bad "importcall"
  | ["importcancel", k] => match ← emitted with
    | .importCancel s => if s ≠ subObj m.hs k.toNat! then bad "importcancel"
    | _ => bad "importcancel"
  | "copied" :: e :: code :: pl :: vs => match ← emitted with
    | .copied o c p ws =>
      eqN "copied" [o, c, p] [endObj m.hs e.toNat!, code.toNat!, pl.toNat!]
      checkVals "copied" ws (vs.map parseVal)
    | _ => bad "copied"
  | _ => bad s!"모르는 줄 {w}"

structure Tally where
  ok : Nat := 0
  bad : Nat := 0
  steps : Nat := 0

partial def loop (h : IO.FS.Stream) (st : Option St) (id : String) (n : Nat) (t : Tally) : IO Tally := do
  let l ← h.getLine
  if l.isEmpty then return t
  let w := (l.trimAscii.toString.splitOn " ").filter (· ≠ "")
  match w with
  | ["scenario", i, memSize] => loop h (some { mem := Array.replicate memSize.toNat! 0 }) i 1 t
  | ["end"] => loop h none id 0 (if st.isSome then { t with ok := t.ok + 1 } else t)
  | [] => loop h st id n t
  | _ => match st with
    | none => loop h none id n t
    | some s => match (act w).run s with
      | .ok (_, s') => loop h (some s') id (n + 1) { t with steps := t.steps + 1 }
      | .error e =>
        if t.bad < 25 then IO.println s!"다름: 시나리오 {id} 줄 {n} `{l.trimAscii}`: {e}"
        loop h none id n { t with bad := t.bad + 1 }

end Jeongbon.Abi.Replay

open Jeongbon.Abi.Replay in
def main (args : List String) : IO UInt32 := do
  let [f] := args | do IO.println "쓰는 법: abitest <기록 파일>"; return 2
  let h ← IO.FS.Handle.mk f .read
  let t ← loop (.ofHandle h) none "" 0 {}
  IO.println s!"시나리오: 맞음 {t.ok}, 다름 {t.bad} (걸음 {t.steps})"
  return if t.bad = 0 && t.ok > 0 then 0 else 1
