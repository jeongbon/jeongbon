/-!
# Canonical ABI: 타입과 값 (신뢰 대상, design.md 8.5)

원천: Component Model 저장소 `design/mvp/canonical-abi/definitions.py`
(커밋 68b630b3, `tools/component-model/src`). 함수 하나를 Lean 정의 하나로, 같은 이름(카멜 표기)으로 옮긴다.

옮기면서 정한 것:
- 호스트 쪽 효과(선형 메모리 조각 읽기·쓰기, 메모리 길이, `realloc` 호출, NaN 비트 고르기, 핸들 표)는
  동작으로 드러낸 프로그램 `Prog`로 쓴다. 효과 하나가 Python의 메모리 접근 식 하나다.
  동작마다의 응답은 실행이 정한다(코어 사건과의 대응은 `Abi.Protocol`).
- `assert`는 호출하는 쪽이 지키는 전제라 옮기지 않는다. `trap_if`는 `Prog.trap`이다.
- 특수화된 타입(tuple, enum, option, result, map)은 `despecialize`를 거친 것과 같게 경우마다 쓴다.
  구조적 재귀가 되도록 하기 위해서다.
- 코어 값은 `Nat`이다: 정수는 부호 없는 값, 부동소수점은 비트 패턴.
- 부동소수점 성분 값은 비트 패턴이고 NaN은 정규 NaN 하나다(`canonicalize_nan`).
- 문자열 값은 Python과 같이 (문자열, 힌트, 코드 단위 수)다. 힌트와 코드 단위 수가 `realloc` 크기를 정한다.
-/

namespace Jeongbon.Abi

/-! ## 타입 -/

/-- `resource` 타입은 번호로 가리킨다. 내부 표현(`rep`)의 크기와 구현 인스턴스는 `Opts`가 안다. -/
abbrev ResourceType := Nat

inductive ValType where
  | bool | s8 | u8 | s16 | u16 | s32 | u32 | s64 | u64 | f32 | f64 | char | string
  | errorContext
  | list (t : ValType) (l : Option Nat)
  | record (fields : List (String × ValType))
  | tuple (ts : List ValType)
  | variant (cases : List (String × Option ValType))
  | enum (labels : List String)
  | option (t : ValType)
  | result (ok error : Option ValType)
  | map (k v : ValType)
  | flags (labels : List String)
  | own (rt : ResourceType)
  | borrow (rt : ResourceType)
  | stream (t : Option ValType)
  | future (t : Option ValType)

mutual
/-- 타입의 구조적 같음 (Python dataclass의 `==`) -/
def ValType.beq : ValType → ValType → Bool
  | .bool, .bool | .s8, .s8 | .u8, .u8 | .s16, .s16 | .u16, .u16 | .s32, .s32 | .u32, .u32
  | .s64, .s64 | .u64, .u64 | .f32, .f32 | .f64, .f64 | .char, .char | .string, .string
  | .errorContext, .errorContext => true
  | .list a l, .list b m => ValType.beq a b && l == m
  | .record fs, .record gs => ValType.beqFields fs gs
  | .tuple as, .tuple bs => ValType.beqList as bs
  | .variant cs, .variant ds => ValType.beqCases cs ds
  | .enum ls, .enum ms => ls == ms
  | .option a, .option b => ValType.beq a b
  | .result a b, .result c d => ValType.beqOpt a c && ValType.beqOpt b d
  | .map a b, .map c d => ValType.beq a c && ValType.beq b d
  | .flags ls, .flags ms => ls == ms
  | .own a, .own b | .borrow a, .borrow b => a == b
  | .stream a, .stream b | .future a, .future b => ValType.beqOpt a b
  | _, _ => false
def ValType.beqOpt : Option ValType → Option ValType → Bool
  | none, none => true
  | some a, some b => ValType.beq a b
  | _, _ => false
def ValType.beqList : List ValType → List ValType → Bool
  | [], [] => true
  | a :: as, b :: bs => ValType.beq a b && ValType.beqList as bs
  | _, _ => false
def ValType.beqFields : List (String × ValType) → List (String × ValType) → Bool
  | [], [] => true
  | (l, a) :: as, (m, b) :: bs => l == m && ValType.beq a b && ValType.beqFields as bs
  | _, _ => false
def ValType.beqCases : List (String × Option ValType) → List (String × Option ValType) → Bool
  | [], [] => true
  | (l, a) :: as, (m, b) :: bs => l == m && ValType.beqOpt a b && ValType.beqCases as bs
  | _, _ => false
end

/-- `despecialize` (한 단계) -/
def despecialize : ValType → ValType
  | .tuple ts => .record ((List.range ts.length).zip ts |>.map fun (i, t) => (toString i, t))
  | .enum labels => .variant (labels.map fun l => (l, none))
  | .option t => .variant [("none", none), ("some", some t)]
  | .result ok err => .variant [("ok", ok), ("error", err)]
  | .map k v => .list (.record [("0", k), ("1", v)]) none
  | t => t

/-! ## 값 -/

inductive StringHint where
  | UTF8 | UTF16 | DYNAMIC_LATIN1 | DYNAMIC_UTF16
  deriving DecidableEq, Repr

/-- 성분 값. tuple·enum·option·result·map의 값은 특수화를 푼 타입(record·variant·list)의 값이다. -/
inductive Val where
  | bool (b : Bool)
  | int (i : Int)
  | float (bits : Nat)
  | char (c : Char)
  | string (s : String) (hint : StringHint) (codeUnits : Nat)
  | errorContext (h : Nat)
  | list (vs : List Val)
  | record (fs : List (String × Val))
  | variant (label : String) (v : Option Val)
  | flags (fs : List (String × Bool))
  | handle (rep : Nat)
  | stream (e : Nat)
  | future (e : Nat)

mutual
/-- 값에 든 스트림·퓨처 끝의 객체 번호 -/
def Val.ends : Val → List Nat
  | .stream e | .future e => [e]
  | .list vs => Val.endsList vs
  | .record fs => Val.endsFields fs
  | .variant _ v => match v with
    | some v => Val.ends v
    | none => []
  | _ => []
def Val.endsList : List Val → List Nat
  | [] => []
  | v :: vs => Val.ends v ++ Val.endsList vs
def Val.endsFields : List (String × Val) → List Nat
  | [] => []
  | (_, v) :: fs => Val.ends v ++ Val.endsFields fs
end

/-! ## 선택 사항 -/

inductive Encoding where
  | utf8 | utf16 | latin1utf16
  deriving DecidableEq, Repr

inductive Direction where
  | lift | lower
  deriving DecidableEq, Repr

/-- 들어올리기·내리기 문맥 (`LiftLowerContext`와 `CanonicalOptions`에서 값 층이 쓰는 것) -/
structure Opts where
  stringEncoding : Encoding := .utf8
  /-- 메모리의 주소 타입이 i64인가 (`ptr_size`가 8) -/
  mem64 : Bool := false
  direction : Direction
  /-- `pass_rep_not_handle`: 이 문맥의 인스턴스가 자원 타입 `rt`를 구현하면 그 `rep`의 크기(4 또는 8) -/
  implRep : ResourceType → Option Nat := fun _ => none
  /-- 결정성 프로필 (`DETERMINISTIC_PROFILE`) -/
  deterministic : Bool := false
  async_ : Bool := false
  callback : Bool := false
  /-- `borrow_scope`: 이 들어올리기·내리기가 속한 태스크(`canon lift`) 또는 하위 태스크(`canon lower`)의 번호 -/
  scope : Nat := 0
  /-- 이 문맥의 메모리 주소 (`memory` 선택 사항) -/
  mem : Nat := 0

def Opts.ptrSize (cx : Opts) : Nat := if cx.mem64 then 8 else 4

inductive CoreValType where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

def Opts.ptrType (cx : Opts) : CoreValType := if cx.mem64 then .i64 else .i32

def Opts.reverseDirection (cx : Opts) : Opts :=
  { cx with direction := match cx.direction with | .lift => .lower | .lower => .lift }

/-- `pass_rep_not_handle` -/
def passRepNotHandle (cx : Opts) (rt : ResourceType) : Option Nat :=
  if cx.direction = .lower then cx.implRep rt else none

/-- 성분 수준 사건 (성분 바깥에서 보이는 것). 코어 사건과의 대응은 `Abi.Protocol`.
`c`는 바깥 호출자, `sub`는 하위 태스크, `e`는 스트림·퓨처 끝의 객체 번호다. -/
inductive CEvent where
  | instantiate
  | instantiated
  | instantiateFailed
  | terminate
  /-- 바깥: 성분 export 호출 -/
  | call (c : Nat) (name : String) (args : List Val)
  /-- 성분: export 반환 (`on_resolve(result)`) -/
  | ret (c : Nat) (results : List Val)
  /-- 바깥: 진행 중인 export 호출의 취소 요청 -/
  | cancel (c : Nat)
  /-- 성분: export 호출이 취소로 끝남 (`on_resolve(None)`) -/
  | cancelled (c : Nat)
  /-- 성분: trap. 이후 인스턴스는 쓸 수 없다. -/
  | trap
  /-- 성분: import 함수가 인자를 받음 (`on_start`) -/
  | importCall (sub : Nat) (name : String) (args : List Val)
  /-- 바깥: import 함수의 반환 (`on_resolve(result)`) -/
  | importRet (sub : Nat) (results : List Val)
  /-- 성분: import 호출의 취소 요청 (`on_cancel`) -/
  | importCancel (sub : Nat)
  /-- 바깥: import 호출이 취소로 끝남 (`on_resolve(None)`) -/
  | importCancelled (sub : Nat)
  /-- 바깥: 새 스트림·퓨처 (읽는 끝 `r`, 쓰는 끝 `w`) -/
  | newEnds (stream : Bool) (t : Option ValType) (r w : Nat)
  /-- 바깥: 새 오류 문맥 (객체 번호 `o`) -/
  | newErrorContext (msg : Val) (o : Nat)
  /-- 바깥: 자기 끝 `e`로 값을 쓰기 시작 / 최대 `n`개 읽기 시작 -/
  | write (e : Nat) (vals : List Val)
  | read (e : Nat) (n : Nat)
  /-- 바깥: 자기 끝의 복사 취소 / 끝 버리기 -/
  | cancelCopy (e : Nat)
  | dropEnd (e : Nat)
  /-- 바깥: 호스트가 정하는 문자열 (`host_defined_transformation`) -/
  | hostString (v : Val)
  /-- 성분 쪽에서 본 바깥 끝의 사건: 사건 코드, 결과, 읽은 값 -/
  | copied (e : Nat) (code payload : Nat) (vals : List Val)

/-- 성분 함수 타입: 매개변수 이름은 값 층에서 쓰이지 않는다. -/
structure FuncType where
  params : List ValType
  result : List ValType
  async_ : Bool := false

end Jeongbon.Abi
