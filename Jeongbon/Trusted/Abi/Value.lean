import Jeongbon.Trusted.Abi.State

/-!
# Canonical ABI: 효과 프로그램과 값 층의 바탕 (신뢰 대상, design.md 8.5)

원천과 옮기는 원칙은 `Abi.Types` 머리에 있다.
-/

namespace Jeongbon.Abi
/-! ## 효과를 드러낸 프로그램 -/

/-- 핸들 표 동작 (`lift_own`, `lower_borrow` 등). 응답 `none`은 trap이다. 뜻은 `HState.apply`. -/
inductive HandleOp where
  /-- `lift_own` -/
  | liftOwn (rt i : Nat)
  /-- `lift_borrow`: 하위 태스크 객체 `scope`가 핸들을 빌린다 (`add_lender`) -/
  | liftBorrow (scope rt i : Nat)
  /-- `lower_own` -/
  | addOwn (rt rep : Nat)
  /-- `lower_borrow`: 태스크 객체 `scope`의 빌림 핸들 -/
  | addBorrow (scope rt rep : Nat)
  /-- `canon resource.rep` -/
  | rep (rt i : Nat)
  /-- `canon resource.drop`의 앞 검사: 소유 핸들이면 1, 빌림이면 0 -/
  | isOwn (rt i : Nat)
  /-- `canon resource.drop`: 핸들을 지우고 `rep`을 돌려준다 -/
  | drop (rt i : Nat)
  /-- `Task.return_`의 `trap_if(self.num_borrows > 0)` -/
  | endTask (scope : Nat)
  /-- `Subtask.deliver_resolve`: 빌려 준 핸들을 돌려받는다 -/
  | endSubtask (scope : Nat)
  /-- `lift_error_context`: 객체 번호 -/
  | liftErrorContext (i : Nat)
  /-- `lower_error_context`: 객체 번호를 표에 넣는다 -/
  | lowerErrorContext (v : Nat)
  /-- `lift_stream`·`lift_future` (`lift_async_value`): 끝 객체 번호 -/
  | liftStream (t : Option ValType) (i : Nat)
  | liftFuture (t : Option ValType) (i : Nat)
  /-- `lower_stream`·`lower_future` (`lower_async_value`) -/
  | lowerStream (t : Option ValType) (e : Nat)
  | lowerFuture (t : Option ValType) (e : Nat)

namespace HState

def modLends (s : HState) (d : Int) (o : Nat) : HState :=
  match s.obj o with
  | some (.res rt rep own sc n) => s.setObj o (.res rt rep own sc (n + d).toNat)
  | _ => s

def modTask (s : HState) (o : Nat) (f : TaskObj → TaskObj) : HState :=
  match s.obj o with
  | some (.task t) => s.setObj o (.task (f t))
  | _ => s

def addHandle (s : HState) (x : Obj) : Option (Nat × HState) :=
  let (o, s) := s.newObj x
  (s.handles.add o).map fun (i, h) => (i, { s with handles := h })

def liftEnd (s : HState) (stream : Bool) (t : Option ValType) (i : Nat) : Option (Nat × HState) :=
  match s.handles.remove i with
  | some (o, h) => match s.obj o with
    | some (.send e) =>
      if e.stream == stream && e.readable && ValType.beqOpt e.t t && e.state == .IDLE && e.w.wset.isNone then
        some (o, { s with handles := h }.setObj o (.send { e with owned := false, index := none }))
      else none
    | _ => none
  | none => none

def lowerEnd (s : HState) (e : Nat) : Option (Nat × HState) :=
  match s.obj e with
  | some (.send x) => (s.handles.add e).map fun (i, h) =>
      (i, { s with handles := h }.setObj e (.send { x with owned := true, index := some i }))
  | _ => none

/-- 핸들 동작의 뜻. `none`은 trap. -/
def apply (s : HState) : HandleOp → Option (Nat × HState)
  | .liftOwn rt i => match s.handles.remove i with
    | some (o, h) => match s.obj o with
      | some (.res rt' rep own _ lends) =>
        if rt' = rt ∧ lends = 0 ∧ own then some (rep, { s with handles := h }) else none
      | _ => none
    | none => none
  | .liftBorrow sc rt i => match s.handles.get i with
    | some o => match s.obj o, s.obj sc with
      | some (.res rt' rep _ _ _), some (.subtask x) =>
        match x.lenders with
        | some ls => if rt' = rt then some (rep, (s.modLends 1 o).setObj sc (.subtask { x with lenders := some (ls ++ [o]) }))
          else none
        | none => none
      | _, _ => none
    | none => none
  | .addOwn rt rep => s.addHandle (.res rt rep true none 0)
  | .addBorrow sc rt rep => (s.addHandle (.res rt rep false (some sc) 0)).map fun (i, s) =>
      (i, s.modTask sc fun t => { t with numBorrows := t.numBorrows + 1 })
  | .rep rt i => match (s.handles.get i).bind s.obj with
    | some (.res rt' rep _ _ _) => if rt' = rt then some (rep, s) else none
    | _ => none
  | .isOwn rt i => match (s.handles.get i).bind s.obj with
    | some (.res rt' _ own _ lends) => if rt' = rt ∧ lends = 0 then some (if own then 1 else 0, s) else none
    | _ => none
  | .drop rt i => match s.handles.remove i with
    | some (o, h) => match s.obj o with
      | some (.res rt' rep own sc lends) =>
        if rt' = rt ∧ lends = 0 then
          let s := { s with handles := h }
          match own, sc with
          | false, some j => some (rep, s.modTask j fun t => { t with numBorrows := t.numBorrows - 1 })
          | _, _ => some (rep, s)
        else none
      | _ => none
    | none => none
  | .endTask sc => if ((s.task? sc).map (·.numBorrows)).getD 0 > 0 then none else some (0, s)
  | .endSubtask sc => match s.obj sc with
    | some (.subtask x) => match x.lenders with
      | some ls => some (0, (ls.foldl (fun s o => s.modLends (-1) o) s).setObj sc (.subtask { x with lenders := none }))
      | none => none
    | _ => none
  | .liftErrorContext i => match s.handles.get i with
    | some o => match s.obj o with
      | some (.errorContext _) => some (o, s)
      | _ => none
    | none => none
  | .lowerErrorContext v => (s.handles.add v).map fun (i, h) => (i, { s with handles := h })
  | .liftStream t i => s.liftEnd true t i
  | .liftFuture t i => s.liftEnd false t i
  | .lowerStream _ e => s.lowerEnd e
  | .lowerFuture _ e => s.lowerEnd e

end HState

/-- 호스트 쪽 효과를 드러낸 프로그램 -/
inductive Prog (α : Type) where
  | ret (a : α)
  | trap
  /-- `memory[ptr : ptr+n]` 읽기 -/
  | read (mem ptr n : Nat) (k : List Nat → Prog α)
  /-- `memory[ptr : ptr+|bs|] = bs` -/
  | write (mem ptr : Nat) (bs : List Nat) (k : Prog α)
  /-- `len(memory)` -/
  | size (mem : Nat) (k : Nat → Prog α)
  /-- 게스트의 `realloc(old, old_size, align, new_size)` 호출 -/
  | realloc (old oldSize align newSize : Nat) (k : Nat → Prog α)
  /-- 같은 호출을 정의 `c`의 `realloc`으로: 버퍼에 쓰는 쪽과 버퍼를 연 쪽의 정의가 다를 때 -/
  | reallocBy (c : Canon) (old oldSize align newSize : Nat) (k : Nat → Prog α)
  /-- 조건 `P`를 만족하는 값 하나를 고른다 (NaN 비트) -/
  | pick (P : Nat → Prop) (k : Nat → Prog α)
  /-- 호스트 상태 읽기 -/
  | get (k : HState → Prog α)
  /-- 호스트 상태 쓰기 -/
  | put (s : HState) (k : Prog α)
  /-- `current_thread()`: 지금 도는 스레드(또는 바깥 호출자)의 객체 번호 -/
  | self (k : Nat → Prog α)
  /-- `cont_new(thread_func)`: 스레드 객체 `th`의 몸체(그 태스크의 `canon_lift` 스레드 함수)를 준비한다.
  코어 스레드 번호는 기계가 쓰이지 않은 것으로 고른다. -/
  | spawn (th : Nat) (k : Prog α)
  /-- `Thread.resume`: `th`를 돌리고, 그것이(또는 그것이 넘겨준 스레드가) 막히거나 끝나면 돌아온다 -/
  | resume (th : Nat) (k : Prog α)
  /-- `block(switch_to)`: 지금 스레드가 막힌다. 다시 돌게 되면 `k`를 잇는다. -/
  | block (switchTo : Option Nat) (k : Prog α)
  /-- 지금 프로그램을 몸체 `b`로 바꾼다 (Python의 루프를 잇는 자리) -/
  | goto (b : Body)
  /-- `canon_lift`의 동기 대기: 태스크 `task`가 해결될 때까지 준비된 스레드를 하나씩 골라 돌린다
  (없으면 trap). 해결되면 `k`를 잇는다. -/
  | waitResolved (task : Nat) (k : Prog α)
  /-- 코어 export 호출 (`call_and_trap_on_throw`). 응답 `none`은 코어의 trap이나 예외다.
  `mayLeave`가 거짓이면 호출 동안 코어가 import를 부르면 trap이다. -/
  | call (name : String) (args : List (CoreValType × Nat)) (mayLeave : Bool) (k : Option (List Nat) → Prog α)
  /-- 코어 테이블(주소 `table`)의 길이, `idx`번 칸의 함수 참조(함수가 아니면 `none`),
  함수 타입이 `[p] → []`인가 (`thread.new-indirect`) -/
  | tableSize (table : Nat) (k : Nat → Prog α)
  | tableGet (table idx : Nat) (k : Option Nat → Prog α)
  | takes (fa : Nat) (p : CoreValType) (k : Bool → Prog α)
  /-- 함수 참조 `fa` 호출. 응답 `none`은 trap이나 예외다. -/
  | callRef (fa : Nat) (args : List (CoreValType × Nat)) (k : Option (List Nat) → Prog α)
  /-- 진행 중인 코어 import 호출에 결과를 돌려준다 -/
  | answer (results : List (CoreValType × Nat)) (k : Prog α)
  /-- 성분 사건을 낸다 -/
  | emit (e : CEvent) (k : Prog α)
  /-- 바깥이 고른 성분 사건 하나를 받는다 (`P`를 만족하는 것) -/
  | recv (P : CEvent → Prop) (k : CEvent → Prog α)
  /-- 바깥 차례: 호스트의 코드가 돈다(import 함수의 몸체, `on_start`·`on_resolve`·`on_cancel`, 스트림의 바깥 쪽).
  바깥은 쉬는 동안과 같은 입력을 몇 번이든 줄 수 있고, `done`이 참일 때 차례를 끝낸다. -/
  | turn (done : HState → Bool) (k : Prog α)

namespace Prog

def bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .trap, _ => .trap
  | .read a p n k, f => .read a p n fun bs => bind (k bs) f
  | .write a p bs k, f => .write a p bs (bind k f)
  | .size a k, f => .size a fun n => bind (k n) f
  | .realloc a b c d k, f => .realloc a b c d fun n => bind (k n) f
  | .reallocBy o a b c d k, f => .reallocBy o a b c d fun n => bind (k n) f
  | .pick P k, f => .pick P fun n => bind (k n) f
  | .get k, f => .get fun s => bind (k s) f
  | .put s k, f => .put s (bind k f)
  | .self k, f => .self fun n => bind (k n) f
  | .spawn th k, f => .spawn th (bind k f)
  | .resume th k, f => .resume th (bind k f)
  | .block o k, f => .block o (bind k f)
  | .goto b, _ => .goto b
  | .waitResolved t k, f => .waitResolved t (bind k f)
  | .call n a m k, f => .call n a m fun r => bind (k r) f
  | .tableSize t k, f => .tableSize t fun r => bind (k r) f
  | .tableGet t i k, f => .tableGet t i fun r => bind (k r) f
  | .takes g p k, f => .takes g p fun r => bind (k r) f
  | .callRef g a k, f => .callRef g a fun r => bind (k r) f
  | .answer rs k, f => .answer rs (bind k f)
  | .emit e k, f => .emit e (bind k f)
  | .recv P k, f => .recv P fun e => bind (k e) f
  | .turn d k, f => .turn d (bind k f)

/-- 이 프로그램의 `realloc`은 정의 `c`의 것이다 (`LiftLowerContext`가 붙잡은 `opts.realloc`) -/
def via {α : Type} (o : Canon) : Prog α → Prog α
  | .ret a => .ret a
  | .trap => .trap
  | .read a p n k => .read a p n fun bs => via o (k bs)
  | .write a p bs k => .write a p bs (via o k)
  | .size a k => .size a fun n => via o (k n)
  | .realloc a b c d k => .reallocBy o a b c d fun n => via o (k n)
  | .reallocBy o' a b c d k => .reallocBy o' a b c d fun n => via o (k n)
  | .pick P k => .pick P fun n => via o (k n)
  | .get k => .get fun s => via o (k s)
  | .put s k => .put s (via o k)
  | .self k => .self fun n => via o (k n)
  | .spawn th k => .spawn th (via o k)
  | .resume th k => .resume th (via o k)
  | .block t k => .block t (via o k)
  | .goto b => .goto b
  | .waitResolved t k => .waitResolved t (via o k)
  | .call n a m k => .call n a m fun r => via o (k r)
  | .tableSize t k => .tableSize t fun r => via o (k r)
  | .tableGet t i k => .tableGet t i fun r => via o (k r)
  | .takes g p k => .takes g p fun r => via o (k r)
  | .callRef g a k => .callRef g a fun r => via o (k r)
  | .answer rs k => .answer rs (via o k)
  | .emit e k => .emit e (via o k)
  | .recv P k => .recv P fun e => via o (k e)
  | .turn d k => .turn d (via o k)

instance : Monad Prog where
  pure := .ret
  bind := bind

end Prog

open Prog

def trapIf (c : Prop) [Decidable c] : Prog Unit := if c then .trap else .ret ()
def readMem (mem ptr n : Nat) : Prog (List Nat) := .read mem ptr n .ret
def writeMem (mem ptr : Nat) (bs : List Nat) : Prog Unit := .write mem ptr bs (.ret ())
def memLen (mem : Nat) : Prog Nat := .size mem .ret
def outsideTurn (done : HState → Bool := fun _ => true) : Prog Unit := .turn done (.ret ())
def getState : Prog HState := .get .ret
def putState (s : HState) : Prog Unit := .put s (.ret ())
def handleOp (op : HandleOp) : Prog Nat :=
  .get fun s => match s.apply op with
    | some (r, s') => .put s' (.ret r)
    | none => .trap
/-- 새 객체 -/
def newObj (x : Obj) : Prog Nat := .get fun s => let (o, s') := s.newObj x; .put s' (.ret o)

/-! ## 정수와 바이트 -/

def alignTo (ptr alignment : Nat) : Nat := (ptr + alignment - 1) / alignment * alignment

/-- `int.from_bytes(bs, 'little')` -/
def fromBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * fromBytes bs

/-- `int.to_bytes(v, n, 'little')` (부호 있는 값은 2의 보수) -/
def toBytes (v : Int) : Nat → List Nat
  | 0 => []
  | n + 1 => (v % 256).toNat :: toBytes (v / 256) n

def toSigned (i bits : Nat) : Int := if i ≥ 2 ^ (bits - 1) then (i : Int) - 2 ^ bits else i

def loadInt (mem ptr nbytes : Nat) (signed : Bool := false) : Prog Int := do
  let bs ← readMem mem ptr nbytes
  let u := fromBytes bs
  pure (if signed then toSigned u (8 * nbytes) else u)

def storeInt (mem : Nat) (v : Int) (ptr nbytes : Nat) : Prog Unit := writeMem mem ptr (toBytes v nbytes)

/-! ## 부동소수점 -/

def CANONICAL_FLOAT32_NAN : Nat := 0x7fc00000
def CANONICAL_FLOAT64_NAN : Nat := 0x7ff8000000000000

/-- 비트 패턴이 NaN인가 (지수가 모두 1이고 가수가 0이 아님) -/
def isNan (totalBits expBits b : Nat) : Bool :=
  let fracBits := totalBits - expBits - 1
  (b / 2 ^ fracBits) % 2 ^ expBits == 2 ^ expBits - 1 && b % 2 ^ fracBits != 0

def canonicalizeNan32 (b : Nat) : Nat := if isNan 32 8 b then CANONICAL_FLOAT32_NAN else b
def canonicalizeNan64 (b : Nat) : Nat := if isNan 64 11 b then CANONICAL_FLOAT64_NAN else b
def decodeI32AsFloat (i : Nat) : Nat := canonicalizeNan32 i
def decodeI64AsFloat (i : Nat) : Nat := canonicalizeNan64 i

/-- `random_nan_bits(total, exp)`가 낼 수 있는 비트: 지수가 모두 1이고, 가수의 아래
`fraction_bits - 1`비트 가운데 하나 이상이 1 -/
def RandomNanBits (totalBits expBits b : Nat) : Prop :=
  let fracBits := totalBits - expBits - 1
  b < 2 ^ totalBits ∧ (b / 2 ^ fracBits) % 2 ^ expBits = 2 ^ expBits - 1 ∧
    b % 2 ^ (fracBits - 1) ≠ 0

def maybeScrambleNan (cx : Opts) (totalBits expBits canon : Nat) (b : Nat) : Prog Nat :=
  if isNan totalBits expBits b then
    if cx.deterministic then pure canon else .pick (RandomNanBits totalBits expBits) .ret
  else pure b

def encodeFloatAsI32 (cx : Opts) (f : Nat) : Prog Nat := maybeScrambleNan cx 32 8 CANONICAL_FLOAT32_NAN f
def encodeFloatAsI64 (cx : Opts) (f : Nat) : Prog Nat := maybeScrambleNan cx 64 11 CANONICAL_FLOAT64_NAN f

def convertI32ToChar (i : Nat) : Prog Char :=
  if i < 0x110000 ∧ ¬ (0xD800 ≤ i ∧ i ≤ 0xDFFF) then .ret (Char.ofNat i) else .trap

/-! ## 문자열 부호화 -/

/-- UTF-8 부호화 -/
def utf8EncodeChar (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

def utf8Encode (s : String) : List Nat := s.toList.flatMap utf8EncodeChar

/-- UTF-16LE 부호화 -/
def utf16EncodeChar (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x10000 then [n % 256, n / 256]
  else
    let m := n - 0x10000
    let hi := 0xD800 + m / 1024
    let lo := 0xDC00 + m % 1024
    [hi % 256, hi / 256, lo % 256, lo / 256]

def utf16Encode (s : String) : List Nat := s.toList.flatMap utf16EncodeChar

/-- Latin-1 부호화 (모든 문자가 256 미만일 때만 쓰인다) -/
def latin1Encode (s : String) : List Nat := s.toList.map Char.toNat

def mkChar (n : Nat) : Option Char :=
  if n < 0x110000 ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF) then some (Char.ofNat n) else none

/-- 엄격한 UTF-8 복호화 (Python `bytes.decode('utf-8')`): 가장 짧은 꼴, 대리 코드 없음, 0x10FFFF 이하 -/
def utf8Decode : List Nat → Option (List Char)
  | [] => some []
  | b0 :: r =>
    let cont (b : Nat) : Bool := 0x80 ≤ b && b < 0xC0
    if b0 < 0x80 then (mkChar b0).bind fun c => (utf8Decode r).map (c :: ·)
    else if 0xC2 ≤ b0 ∧ b0 < 0xE0 then
      match r with
      | b1 :: r' => if cont b1 then
          (mkChar ((b0 - 0xC0) * 64 + (b1 - 0x80))).bind fun c => (utf8Decode r').map (c :: ·)
          else none
      | _ => none
    else if 0xE0 ≤ b0 ∧ b0 < 0xF0 then
      match r with
      | b1 :: b2 :: r' =>
        let n := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
        if cont b1 && cont b2 && decide (0x800 ≤ n) then
          (mkChar n).bind fun c => (utf8Decode r').map (c :: ·)
        else none
      | _ => none
    else if 0xF0 ≤ b0 ∧ b0 < 0xF5 then
      match r with
      | b1 :: b2 :: b3 :: r' =>
        let n := (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
        if cont b1 && cont b2 && cont b3 && decide (0x10000 ≤ n) then
          (mkChar n).bind fun c => (utf8Decode r').map (c :: ·)
        else none
      | _ => none
    else none

/-- 엄격한 UTF-16LE 복호화 (짝 없는 대리 코드는 오류) -/
def utf16Decode : List Nat → Option (List Char)
  | [] => some []
  | [_] => none
  | a :: b :: r =>
    let u := a + 256 * b
    if 0xD800 ≤ u ∧ u < 0xDC00 then
      match r with
      | c :: d :: r' =>
        let v := c + 256 * d
        if 0xDC00 ≤ v ∧ v < 0xE000 then
          (mkChar (0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00))).bind fun ch =>
            (utf16Decode r').map (ch :: ·)
        else none
      | _ => none
    else (mkChar u).bind fun ch => (utf16Decode r).map (ch :: ·)

def latin1Decode (bs : List Nat) : Option (List Char) := bs.mapM mkChar

/-! ## 정렬과 크기 -/

def discriminantType (n : Nat) : ValType :=
  if n ≤ 256 then .u8 else if n ≤ 65536 then .u16 else .u32

def discriminantSize (n : Nat) : Nat :=
  if n ≤ 256 then 1 else if n ≤ 65536 then 2 else 4

def alignmentFlags (n : Nat) : Nat := if n ≤ 8 then 1 else if n ≤ 16 then 2 else 4
def elemSizeFlags (n : Nat) : Nat := if n ≤ 8 then 1 else if n ≤ 16 then 2 else 4

mutual
def alignment (cx : Opts) : ValType → Nat
  | .bool | .s8 | .u8 => 1
  | .s16 | .u16 => 2
  | .s32 | .u32 | .f32 | .char | .errorContext => 4
  | .s64 | .u64 | .f64 => 8
  | .string => cx.ptrSize
  | .list t l => match l with
    | some _ => alignment cx t
    | none => cx.ptrSize
  | .record fields => alignmentRecord cx fields
  | .tuple ts => alignmentTuple cx ts
  | .variant cases => max (discriminantSize cases.length) (maxCaseAlignment cx cases)
  | .enum labels => discriminantSize labels.length
  | .option t => max 1 (alignment cx t)
  | .result ok err => max 1 (max (alignmentOpt cx ok) (alignmentOpt cx err))
  | .map _ _ => cx.ptrSize
  | .flags labels => alignmentFlags labels.length
  | .own _ | .stream _ | .future _ => 4
  | .borrow rt => (passRepNotHandle cx rt).getD 4
def alignmentRecord (cx : Opts) : List (String × ValType) → Nat
  | [] => 1
  | (_, t) :: fs => max (alignment cx t) (alignmentRecord cx fs)
def alignmentTuple (cx : Opts) : List ValType → Nat
  | [] => 1
  | t :: ts => max (alignment cx t) (alignmentTuple cx ts)
def maxCaseAlignment (cx : Opts) : List (String × Option ValType) → Nat
  | [] => 1
  | (_, t) :: cs => max (alignmentOpt cx t) (maxCaseAlignment cx cs)
def alignmentOpt (cx : Opts) : Option ValType → Nat
  | none => 1
  | some t => alignment cx t
end

mutual
def elemSize (cx : Opts) : ValType → Nat
  | .bool | .s8 | .u8 => 1
  | .s16 | .u16 => 2
  | .s32 | .u32 | .f32 | .char | .errorContext => 4
  | .s64 | .u64 | .f64 => 8
  | .string => 2 * cx.ptrSize
  | .list t l => match l with
    | some n => n * elemSize cx t
    | none => 2 * cx.ptrSize
  | .record fields => alignTo (elemSizeFields cx fields 0) (alignmentRecord cx fields)
  | .tuple ts => alignTo (elemSizeTuple cx ts 0) (alignmentTuple cx ts)
  | .variant cases =>
    let s := alignTo (discriminantSize cases.length) (maxCaseAlignment cx cases)
    alignTo (s + maxCaseSize cx cases) (max (discriminantSize cases.length) (maxCaseAlignment cx cases))
  | .enum labels => discriminantSize labels.length
  | .option t =>
    let s := alignTo 1 (alignment cx t)
    alignTo (s + elemSize cx t) (max 1 (alignment cx t))
  | .result ok err =>
    let a := max (alignmentOpt cx ok) (alignmentOpt cx err)
    alignTo (alignTo 1 a + max (elemSizeOpt cx ok) (elemSizeOpt cx err)) (max 1 a)
  | .map _ _ => 2 * cx.ptrSize
  | .flags labels => elemSizeFlags labels.length
  | .own _ | .stream _ | .future _ => 4
  | .borrow rt => (passRepNotHandle cx rt).getD 4
/-- 필드를 차례로 놓은 끝 위치 (`elem_size_record`의 반복) -/
def elemSizeFields (cx : Opts) : List (String × ValType) → Nat → Nat
  | [], s => s
  | (_, t) :: fs, s => elemSizeFields cx fs (alignTo s (alignment cx t) + elemSize cx t)
def elemSizeTuple (cx : Opts) : List ValType → Nat → Nat
  | [], s => s
  | t :: ts, s => elemSizeTuple cx ts (alignTo s (alignment cx t) + elemSize cx t)
def maxCaseSize (cx : Opts) : List (String × Option ValType) → Nat
  | [] => 0
  | (_, t) :: cs => max (elemSizeOpt cx t) (maxCaseSize cx cs)
def elemSizeOpt (cx : Opts) : Option ValType → Nat
  | none => 0
  | some t => elemSize cx t
end

/-! ## 평탄화 -/

def join : CoreValType → CoreValType → CoreValType
  | a, b => if a = b then a
    else if (a = .i32 ∧ b = .f32) ∨ (a = .f32 ∧ b = .i32) then .i32 else .i64

/-- 갈래의 평탄 타입들을 자리마다 합친다 (`flatten_variant`의 안쪽 반복) -/
def joinFlat : List CoreValType → List CoreValType → List CoreValType
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => join a b :: joinFlat as bs

mutual
def flattenType (cx : Opts) : ValType → List CoreValType
  | .bool | .u8 | .u16 | .u32 | .s8 | .s16 | .s32 | .char | .errorContext => [.i32]
  | .s64 | .u64 => [.i64]
  | .f32 => [.f32]
  | .f64 => [.f64]
  | .string => [cx.ptrType, cx.ptrType]
  | .list t l => match l with
    | some n => (List.replicate n (flattenType cx t)).flatten
    | none => [cx.ptrType, cx.ptrType]
  | .record fields => flattenFields cx fields
  | .tuple ts => flattenTuple cx ts
  -- 판별자 타입(u8·u16·u32)은 언제나 `[i32]`로 펴진다.
  | .variant cases => [.i32] ++ flattenCases cx cases
  | .enum _ => [.i32]
  | .option t => [.i32] ++ joinFlat [] (flattenType cx t)
  | .result ok err => [.i32] ++ joinFlat (flattenOpt cx ok) (flattenOpt cx err)
  | .map _ _ => [cx.ptrType, cx.ptrType]
  | .flags _ | .own _ | .stream _ | .future _ => [.i32]
  | .borrow rt => match passRepNotHandle cx rt with
    | some 8 => [.i64]
    | some _ => [.i32]
    | none => [.i32]
def flattenFields (cx : Opts) : List (String × ValType) → List CoreValType
  | [] => []
  | (_, t) :: fs => flattenType cx t ++ flattenFields cx fs
def flattenTuple (cx : Opts) : List ValType → List CoreValType
  | [] => []
  | t :: ts => flattenType cx t ++ flattenTuple cx ts
def flattenCases (cx : Opts) : List (String × Option ValType) → List CoreValType
  | [] => []
  | (_, t) :: cs => joinFlat (flattenOpt cx t) (flattenCases cx cs)
def flattenOpt (cx : Opts) : Option ValType → List CoreValType
  | none => []
  | some t => flattenType cx t
end

def flattenTypes (cx : Opts) (ts : List ValType) : List CoreValType := ts.flatMap (flattenType cx)

def MAX_FLAT_PARAMS : Nat := 16
def MAX_FLAT_ASYNC_PARAMS : Nat := 4
def MAX_FLAT_RESULTS : Nat := 1


structure CoreFuncType where
  params : List CoreValType
  results : List CoreValType

def flattenFunctype (cx : Opts) (ft : FuncType) : CoreFuncType :=
  let flatParams := flattenTypes cx.reverseDirection ft.params
  let flatResults := flattenTypes cx ft.result
  if !cx.async_ then
    let fp := if flatParams.length > MAX_FLAT_PARAMS then [cx.ptrType] else flatParams
    if flatResults.length > MAX_FLAT_RESULTS then
      match cx.direction with
      | .lift => ⟨fp, [cx.ptrType]⟩
      | .lower => ⟨fp ++ [cx.ptrType], []⟩
    else ⟨fp, flatResults⟩
  else
    match cx.direction with
    | .lift =>
      ⟨if flatParams.length > MAX_FLAT_PARAMS then [cx.ptrType] else flatParams,
       if cx.callback then [.i32] else []⟩
    | .lower =>
      let fp := if flatParams.length > MAX_FLAT_ASYNC_PARAMS then [cx.ptrType] else flatParams
      ⟨if flatResults.length > 0 then fp ++ [cx.ptrType] else fp, [.i32]⟩

end Jeongbon.Abi
