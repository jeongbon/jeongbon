import Jeongbon.Trusted.Abi.Value

/-!
# Canonical ABI: 적재·저장·평탄 들어올리기·평탄 내리기 (신뢰 대상, design.md 8.5)

원천: `definitions.py`의 Loading, Storing, Flat Lifting, Flat Lowering, Lifting and Lowering Values 절.

옮기면서 정한 것 (`Value.lean` 머리의 것 외):
- 평탄 값 반복자(`CoreValueIter`)는 상태 `(가진 타입, 값)` 목록이다. `next(want)`는 맨 앞을 꺼내
  가진 타입에서 원하는 타입으로 바꾼다(`CoerceValueIter`의 변환, 같은 타입이면 그대로).
  변환은 효과가 없으므로, variant 안쪽 반복자는 바깥 값을 미리 바꿔 둔 목록으로 같게 표현된다.
- 값과 타입이 맞지 않으면(Python에서는 `assert`나 예외) trap으로 둔다. 타입이 맞는 호출에서는 생기지 않는다.
-/

namespace Jeongbon.Abi

open Prog

/-! ## 문자열 -/

def REALLOC_I32_MAX : Nat := 2 ^ 32 - 1
def MAX_STRING_BYTE_LENGTH : Nat := 2 ^ 28 - 1
def MAX_LIST_BYTE_LENGTH : Nat := 2 ^ 28 - 1

def utf16Tag (cx : Opts) : Nat := 2 ^ (cx.ptrSize * 8 - 1)

def loadStringFromRange (cx : Opts) (ptr taggedCodeUnits : Nat) : Prog Val := do
  let tag := utf16Tag cx
  let (alignment, codeUnits, byteLength, decode, hint) :
      Nat × Nat × Nat × (List Nat → Option (List Char)) × StringHint :=
    match cx.stringEncoding with
    | .utf8 => (1, taggedCodeUnits, taggedCodeUnits, utf8Decode, .UTF8)
    | .utf16 => (2, taggedCodeUnits, 2 * taggedCodeUnits, utf16Decode, .UTF16)
    | .latin1utf16 =>
      if taggedCodeUnits &&& tag != 0 then
        let cu := taggedCodeUnits ^^^ tag
        (2, cu, 2 * cu, utf16Decode, .DYNAMIC_UTF16)
      else (2, taggedCodeUnits, taggedCodeUnits, latin1Decode, .DYNAMIC_LATIN1)
  trapIf (byteLength > MAX_STRING_BYTE_LENGTH)
  trapIf (ptr ≠ alignTo ptr alignment)
  let len ← memLen cx.mem
  trapIf (ptr + byteLength > len)
  let bs ← readMem cx.mem ptr byteLength
  match decode bs with
  | some cs => pure (.string (String.ofList cs) hint codeUnits)
  | none => .trap

def loadString (cx : Opts) (ptr : Nat) : Prog Val := do
  let begin ← loadInt cx.mem ptr cx.ptrSize
  let taggedCodeUnits ← loadInt cx.mem (ptr + cx.ptrSize) cx.ptrSize
  loadStringFromRange cx begin.toNat taggedCodeUnits.toNat

/-- `LiftLowerContext.reallocate cx` -/
def reallocate (cx : Opts) (old oldByteLength alignment newByteLength : Nat) : Prog Nat := do
  let ptr ← Prog.realloc old oldByteLength alignment newByteLength .ret
  trapIf (ptr ≠ alignTo ptr alignment)
  let len ← memLen cx.mem
  trapIf (ptr + newByteLength > len)
  pure ptr

def allocate (cx : Opts) (alignment byteLength : Nat) : Prog Nat := reallocate cx 0 0 alignment byteLength

def storeStringCopy (cx : Opts) (src : String) (srcCodeUnits dstCodeUnitSize dstAlignment : Nat)
    (dstEncode : String → List Nat) : Prog (Nat × Nat) := do
  let dstByteLength := dstCodeUnitSize * srcCodeUnits
  let ptr ← allocate cx dstAlignment dstByteLength
  let encoded := dstEncode src
  writeMem cx.mem ptr encoded
  pure (ptr, srcCodeUnits)

/-- `store_string_to_utf8`의 반복: `i`번째 코드 포인트부터 -/
def storeStringToUtf8Loop (cx : Opts) (src : String) (srcCodeUnits worstCaseSize ptr : Nat) :
    Nat → List Char → Prog (Nat × Nat)
  | _, [] => pure (ptr, srcCodeUnits)
  | i, c :: cs =>
    if c.toNat < 2 ^ 7 then do
      writeMem cx.mem (ptr + i) [c.toNat]
      storeStringToUtf8Loop cx src srcCodeUnits worstCaseSize ptr (i + 1) cs
    else do
      let ptr ← reallocate cx ptr srcCodeUnits 1 worstCaseSize
      let encoded := utf8Encode src
      writeMem cx.mem (ptr + i) (encoded.drop i)
      let ptr ← if worstCaseSize > encoded.length then reallocate cx ptr worstCaseSize 1 encoded.length
        else pure ptr
      pure (ptr, encoded.length)

def storeStringToUtf8 (cx : Opts) (src : String) (srcCodeUnits worstCaseSize : Nat) : Prog (Nat × Nat) := do
  let ptr ← allocate cx 1 srcCodeUnits
  storeStringToUtf8Loop cx src srcCodeUnits worstCaseSize ptr 0 src.toList

def storeUtf16ToUtf8 (cx : Opts) (src : String) (srcCodeUnits : Nat) : Prog (Nat × Nat) :=
  storeStringToUtf8 cx src srcCodeUnits (srcCodeUnits * 3)

def storeLatin1ToUtf8 (cx : Opts) (src : String) (srcCodeUnits : Nat) : Prog (Nat × Nat) :=
  storeStringToUtf8 cx src srcCodeUnits (srcCodeUnits * 2)

def storeUtf8ToUtf16 (cx : Opts) (src : String) (srcCodeUnits : Nat) : Prog (Nat × Nat) := do
  let worstCaseSize := 2 * srcCodeUnits
  let ptr ← allocate cx 2 worstCaseSize
  let encoded := utf16Encode src
  writeMem cx.mem ptr encoded
  let ptr ← if encoded.length < worstCaseSize then reallocate cx ptr worstCaseSize 2 encoded.length
    else pure ptr
  pure (ptr, encoded.length / 2)

/-- `cx.opts.memory[ptr + 2*j] = cx.opts.memory[ptr + j]; cx.opts.memory[ptr + 2*j + 1] = 0`를
`j = n-1`부터 0까지 -/
def widenLatin1 (cx : Opts) (ptr : Nat) : Nat → Prog Unit
  | 0 => pure ()
  | j + 1 => do
    let b ← readMem cx.mem (ptr + j) 1
    writeMem cx.mem (ptr + 2 * j) b
    writeMem cx.mem (ptr + 2 * j + 1) [0]
    widenLatin1 cx ptr j

/-- `store_string_to_latin1_or_utf16`의 반복 -/
def storeLatin1OrUtf16Loop (cx : Opts) (src : String) (srcCodeUnits ptr : Nat) :
    Nat → List Char → Prog (Nat × Nat)
  | dstByteLength, [] => do
    let ptr ← if dstByteLength < srcCodeUnits then reallocate cx ptr srcCodeUnits 2 dstByteLength
      else pure ptr
    pure (ptr, dstByteLength)
  | dstByteLength, c :: cs =>
    if c.toNat < 2 ^ 8 then do
      writeMem cx.mem (ptr + dstByteLength) [c.toNat]
      storeLatin1OrUtf16Loop cx src srcCodeUnits ptr (dstByteLength + 1) cs
    else do
      let worstCaseSize := 2 * srcCodeUnits
      let ptr ← reallocate cx ptr srcCodeUnits 2 worstCaseSize
      widenLatin1 cx ptr dstByteLength
      let encoded := utf16Encode src
      writeMem cx.mem (ptr + 2 * dstByteLength) (encoded.drop (2 * dstByteLength))
      let ptr ← if worstCaseSize > encoded.length then reallocate cx ptr worstCaseSize 2 encoded.length
        else pure ptr
      pure (ptr, encoded.length / 2 ||| utf16Tag cx)

def storeStringToLatin1OrUtf16 (cx : Opts) (src : String) (srcCodeUnits : Nat) : Prog (Nat × Nat) := do
  let ptr ← allocate cx 2 srcCodeUnits
  storeLatin1OrUtf16Loop cx src srcCodeUnits ptr 0 src.toList

/-- `cx.opts.memory[ptr + i] = cx.opts.memory[ptr + 2*i]`를 `i = 0`부터 -/
def narrowUtf16 (cx : Opts) (ptr : Nat) : Nat → Nat → Prog Unit
  | _, 0 => pure ()
  | i, n + 1 => do
    let b ← readMem cx.mem (ptr + 2 * i) 1
    writeMem cx.mem (ptr + i) b
    narrowUtf16 cx ptr (i + 1) n

def storeProbablyUtf16ToLatin1OrUtf16 (cx : Opts) (src : String) (srcCodeUnits : Nat) :
    Prog (Nat × Nat) := do
  let srcByteLength := 2 * srcCodeUnits
  let ptr ← allocate cx 2 srcByteLength
  let encoded := utf16Encode src
  writeMem cx.mem ptr encoded
  if src.toList.any (fun c => c.toNat ≥ 2 ^ 8) then
    pure (ptr, encoded.length / 2 ||| utf16Tag cx)
  else do
    let latin1Size := encoded.length / 2
    narrowUtf16 cx ptr 0 latin1Size
    let ptr ← reallocate cx ptr srcByteLength 2 latin1Size
    pure (ptr, latin1Size)

def storeStringIntoRange (cx : Opts) (src : String) (srcHint : StringHint) (srcCodeUnits : Nat) :
    Prog (Nat × Nat) :=
  match cx.stringEncoding, srcHint with
  | .utf8, .UTF8 => storeStringCopy cx src srcCodeUnits 1 1 utf8Encode
  | .utf8, .UTF16 => storeUtf16ToUtf8 cx src srcCodeUnits
  | .utf8, .DYNAMIC_LATIN1 => storeLatin1ToUtf8 cx src srcCodeUnits
  | .utf8, .DYNAMIC_UTF16 => storeUtf16ToUtf8 cx src srcCodeUnits
  | .utf16, .UTF8 => storeUtf8ToUtf16 cx src srcCodeUnits
  | .utf16, _ => storeStringCopy cx src srcCodeUnits 2 2 utf16Encode
  | .latin1utf16, .UTF8 => storeStringToLatin1OrUtf16 cx src srcCodeUnits
  | .latin1utf16, .UTF16 => storeStringToLatin1OrUtf16 cx src srcCodeUnits
  | .latin1utf16, .DYNAMIC_LATIN1 => storeStringCopy cx src srcCodeUnits 1 2 latin1Encode
  | .latin1utf16, .DYNAMIC_UTF16 => storeProbablyUtf16ToLatin1OrUtf16 cx src srcCodeUnits

/-! ## 적재 -/

def unpackFlagsFromInt (i : Nat) : List String → List (String × Bool)
  | [] => []
  | l :: ls => (l, i % 2 == 1) :: unpackFlagsFromInt (i / 2) ls

/-- 판별자 `k`번째 갈래 (`cases[k]`) -/
def caseAt {β : Type} : List (String × β) → Nat → Option (String × β)
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, k + 1 => caseAt cs k

def tupleFields (ts : List ValType) : List (String × ValType) :=
  (List.range ts.length).zip ts |>.map fun (i, t) => (toString i, t)

mutual
def load (cx : Opts) (ptr : Nat) : ValType → Prog Val
  | .bool => do let i ← loadInt cx.mem ptr 1; pure (.bool (i ≠ 0))
  | .u8 => .int <$> loadInt cx.mem ptr 1
  | .u16 => .int <$> loadInt cx.mem ptr 2
  | .u32 => .int <$> loadInt cx.mem ptr 4
  | .u64 => .int <$> loadInt cx.mem ptr 8
  | .s8 => .int <$> loadInt cx.mem ptr 1 true
  | .s16 => .int <$> loadInt cx.mem ptr 2 true
  | .s32 => .int <$> loadInt cx.mem ptr 4 true
  | .s64 => .int <$> loadInt cx.mem ptr 8 true
  | .f32 => do let i ← loadInt cx.mem ptr 4; pure (.float (decodeI32AsFloat i.toNat))
  | .f64 => do let i ← loadInt cx.mem ptr 8; pure (.float (decodeI64AsFloat i.toNat))
  | .char => do let i ← loadInt cx.mem ptr 4; .char <$> convertI32ToChar i.toNat
  | .string => loadString cx ptr
  | .errorContext => do
    let i ← loadInt cx.mem ptr 4
    .errorContext <$> handleOp (.liftErrorContext i.toNat)
  | .list t l => match l with
    | some n =>
      .list <$> (List.range n).mapM fun i => load cx (ptr + i * elemSize cx t) t
    | none => do
      let begin ← loadInt cx.mem ptr cx.ptrSize
      let length ← loadInt cx.mem (ptr + cx.ptrSize) cx.ptrSize
      let (ptr, length) := (begin.toNat, length.toNat)
      trapIf (length * elemSize cx t > MAX_LIST_BYTE_LENGTH)
      trapIf (ptr ≠ alignTo ptr (alignment cx t))
      let len ← memLen cx.mem
      trapIf (ptr + length * elemSize cx t > len)
      .list <$> (List.range length).mapM fun i => load cx (ptr + i * elemSize cx t) t
  | .record fields => .record <$> loadFields cx ptr fields
  | .tuple ts => .record <$> loadTuple cx ptr 0 ts
  | .variant cases => do
    let ds := discriminantSize cases.length
    let caseIndex ← loadInt cx.mem ptr ds
    let ptr := alignTo (ptr + ds) (maxCaseAlignment cx cases)
    loadCase cx ptr cases caseIndex.toNat
  | .enum labels => do
    let ds := discriminantSize labels.length
    let caseIndex ← loadInt cx.mem ptr ds
    match caseAt (labels.map fun l => (l, ())) caseIndex.toNat with
    | some (l, _) => pure (.variant l none)
    | none => .trap
  | .option t => do
    let caseIndex ← loadInt cx.mem ptr 1
    let ptr := alignTo (ptr + 1) (max 1 (alignment cx t))
    match caseIndex.toNat with
    | 0 => pure (.variant "none" none)
    | 1 => do let v ← load cx ptr t; pure (.variant "some" (some v))
    | _ => .trap
  | .result ok err => do
    let caseIndex ← loadInt cx.mem ptr 1
    let ptr := alignTo (ptr + 1) (max (alignmentOpt cx ok) (alignmentOpt cx err))
    match caseIndex.toNat with
    | 0 => .variant "ok" <$> loadOpt cx ptr ok
    | 1 => .variant "error" <$> loadOpt cx ptr err
    | _ => .trap
  | .map k v => do
    let begin ← loadInt cx.mem ptr cx.ptrSize
    let length ← loadInt cx.mem (ptr + cx.ptrSize) cx.ptrSize
    let et : ValType := .tuple [k, v]
    let (ptr, length) := (begin.toNat, length.toNat)
    trapIf (length * elemSize cx et > MAX_LIST_BYTE_LENGTH)
    trapIf (ptr ≠ alignTo ptr (alignment cx et))
    let len ← memLen cx.mem
    trapIf (ptr + length * elemSize cx et > len)
    .list <$> (List.range length).mapM fun i => do
      let p := ptr + i * elemSize cx et
      let kv ← load cx p k
      let p2 := alignTo (p + elemSize cx k) (alignment cx v)
      let vv ← load cx p2 v
      pure (.record [("0", kv), ("1", vv)])
  | .flags labels => do
    let i ← loadInt cx.mem ptr (elemSizeFlags labels.length)
    pure (.flags (unpackFlagsFromInt i.toNat labels))
  | .own rt => do let i ← loadInt cx.mem ptr 4; .handle <$> handleOp (.liftOwn rt i.toNat)
  | .borrow rt => do let i ← loadInt cx.mem ptr 4; .handle <$> handleOp (.liftBorrow cx.scope rt i.toNat)
  | .stream t => do let i ← loadInt cx.mem ptr 4; .stream <$> handleOp (.liftStream t i.toNat)
  | .future t => do let i ← loadInt cx.mem ptr 4; .future <$> handleOp (.liftFuture t i.toNat)
def loadFields (cx : Opts) (ptr : Nat) : List (String × ValType) → Prog (List (String × Val))
  | [] => pure []
  | (l, t) :: fs => do
    let ptr := alignTo ptr (alignment cx t)
    let v ← load cx ptr t
    let rest ← loadFields cx (ptr + elemSize cx t) fs
    pure ((l, v) :: rest)
def loadTuple (cx : Opts) (ptr i : Nat) : List ValType → Prog (List (String × Val))
  | [] => pure []
  | t :: ts => do
    let ptr := alignTo ptr (alignment cx t)
    let v ← load cx ptr t
    let rest ← loadTuple cx (ptr + elemSize cx t) (i + 1) ts
    pure ((toString i, v) :: rest)
def loadCase (cx : Opts) (ptr : Nat) : List (String × Option ValType) → Nat → Prog Val
  | [], _ => .trap
  | (l, t) :: _, 0 => .variant l <$> loadOpt cx ptr t
  | _ :: cs, k + 1 => loadCase cx ptr cs k
def loadOpt (cx : Opts) (ptr : Nat) : Option ValType → Prog (Option Val)
  | none => pure none
  | some t => some <$> load cx ptr t
end

/-! ## 저장 -/

def packFlagsIntoInt (v : List (String × Bool)) : List String → Nat
  | [] => 0
  | l :: ls => (if (v.lookup l).getD false then 1 else 0) + 2 * packFlagsIntoInt v ls

/-- `match_case`: 갈래 이름의 번호 -/
def caseIndex {β : Type} (label : String) : List (String × β) → Option Nat
  | [] => none
  | (l, _) :: cs => if l = label then some 0 else (caseIndex label cs).map (· + 1)

/-- 번호를 붙여 차례로 (`for i,e in enumerate(v)`) -/
def forIdx {α : Type} (xs : List α) (f : Nat → α → Prog Unit) : Prog Unit :=
  ((List.range xs.length).zip xs).forM fun (i, x) => f i x

mutual
def store (cx : Opts) (ptr : Nat) : ValType → Val → Prog Unit
  | .bool, .bool b => storeInt cx.mem (if b then 1 else 0) ptr 1
  | .u8, .int i | .s8, .int i => storeInt cx.mem i ptr 1
  | .u16, .int i | .s16, .int i => storeInt cx.mem i ptr 2
  | .u32, .int i | .s32, .int i => storeInt cx.mem i ptr 4
  | .u64, .int i | .s64, .int i => storeInt cx.mem i ptr 8
  | .f32, .float f => do let b ← encodeFloatAsI32 cx f; storeInt cx.mem b ptr 4
  | .f64, .float f => do let b ← encodeFloatAsI64 cx f; storeInt cx.mem b ptr 8
  | .char, .char c => storeInt cx.mem c.toNat ptr 4
  | .string, .string s hint cu => do
    let (begin, taggedCodeUnits) ← storeStringIntoRange cx s hint cu
    storeInt cx.mem begin ptr cx.ptrSize
    storeInt cx.mem taggedCodeUnits (ptr + cx.ptrSize) cx.ptrSize
  | .errorContext, .errorContext h => do
    let i ← handleOp (.lowerErrorContext h)
    storeInt cx.mem i ptr 4
  | .list t l, .list vs => match l with
    | some _ => forIdx vs fun i v => store cx (ptr + i * elemSize cx t) t v
    | none => do
      let byteLength := vs.length * elemSize cx t
      let begin ← allocate cx (alignment cx t) byteLength
      forIdx vs fun i v => store cx (begin + i * elemSize cx t) t v
      storeInt cx.mem begin ptr cx.ptrSize
      storeInt cx.mem vs.length (ptr + cx.ptrSize) cx.ptrSize
  | .record fields, .record fs => storeFields cx ptr fields fs
  | .tuple ts, .record fs => storeTuple cx ptr 0 ts fs
  | .variant cases, .variant label v => match caseIndex label cases with
    | some k => do
      let ds := discriminantSize cases.length
      storeInt cx.mem k ptr ds
      storeCase cx (alignTo (ptr + ds) (maxCaseAlignment cx cases)) cases k v
    | none => .trap
  | .enum labels, .variant label _ => match caseIndex label (labels.map fun l => (l, ())) with
    | some k => storeInt cx.mem k ptr (discriminantSize labels.length)
    | none => .trap
  | .option t, .variant label v => do
    let ptr' := alignTo (ptr + 1) (max 1 (alignment cx t))
    match label, v with
    | "none", none => storeInt cx.mem 0 ptr 1
    | "some", some x => do storeInt cx.mem 1 ptr 1; store cx ptr' t x
    | _, _ => .trap
  | .result ok err, .variant label v => do
    let ptr' := alignTo (ptr + 1) (max (alignmentOpt cx ok) (alignmentOpt cx err))
    match label with
    | "ok" => do storeInt cx.mem 0 ptr 1; storeOpt cx ptr' ok v
    | "error" => do storeInt cx.mem 1 ptr 1; storeOpt cx ptr' err v
    | _ => .trap
  | .map k v, .list vs => do
    let et : ValType := .tuple [k, v]
    let byteLength := vs.length * elemSize cx et
    let begin ← allocate cx (alignment cx et) byteLength
    forIdx vs fun i e => match e with
      | .record [("0", kv), ("1", vv)] => do
        let p := begin + i * elemSize cx et
        store cx p k kv
        store cx (alignTo (p + elemSize cx k) (alignment cx v)) v vv
      | _ => .trap
    storeInt cx.mem begin ptr cx.ptrSize
    storeInt cx.mem vs.length (ptr + cx.ptrSize) cx.ptrSize
  | .flags labels, .flags fs => storeInt cx.mem (packFlagsIntoInt fs labels) ptr (elemSizeFlags labels.length)
  | .own rt, .handle rep => do let i ← handleOp (.addOwn rt rep); storeInt cx.mem i ptr 4
  | .borrow rt, .handle rep => match passRepNotHandle cx rt with
    | some n => storeInt cx.mem rep ptr n
    | none => do let i ← handleOp (.addBorrow cx.scope rt rep); storeInt cx.mem i ptr 4
  | .stream t, .stream e => do let i ← handleOp (.lowerStream t e); storeInt cx.mem i ptr 4
  | .future t, .future e => do let i ← handleOp (.lowerFuture t e); storeInt cx.mem i ptr 4
  | _, _ => .trap
def storeFields (cx : Opts) (ptr : Nat) :
    List (String × ValType) → List (String × Val) → Prog Unit
  | [], _ => pure ()
  | (l, t) :: fs, vs => do
    let ptr := alignTo ptr (alignment cx t)
    match vs.lookup l with
    | some v => do store cx ptr t v; storeFields cx (ptr + elemSize cx t) fs vs
    | none => .trap
def storeTuple (cx : Opts) (ptr i : Nat) : List ValType → List (String × Val) → Prog Unit
  | [], _ => pure ()
  | t :: ts, vs => do
    let ptr := alignTo ptr (alignment cx t)
    match vs.lookup (toString i) with
    | some v => do store cx ptr t v; storeTuple cx (ptr + elemSize cx t) (i + 1) ts vs
    | none => .trap
def storeCase (cx : Opts) (ptr : Nat) :
    List (String × Option ValType) → Nat → Option Val → Prog Unit
  | [], _, _ => .trap
  | (_, t) :: _, 0, v => storeOpt cx ptr t v
  | _ :: cs, k + 1, v => storeCase cx ptr cs k v
def storeOpt (cx : Opts) (ptr : Nat) : Option ValType → Option Val → Prog Unit
  | none, none => pure ()
  | some t, some v => store cx ptr t v
  | _, _ => .trap
end

/-! ## 평탄 들어올리기 -/

/-- 평탄 값 반복자: `(가진 타입, 값)` 목록 -/
abbrev Iter := List (CoreValType × Nat)

def wrapI64ToI32 (i : Nat) : Nat := i % 2 ^ 32

/-- `CoerceValueIter.next`의 변환 -/
def coerce : CoreValType → CoreValType → Nat → Nat
  | .i32, .f32, x => decodeI32AsFloat x
  | .i64, .i32, x => wrapI64ToI32 x
  | .i64, .f32, x => decodeI32AsFloat (wrapI64ToI32 x)
  | .i64, .f64, x => decodeI64AsFloat x
  | _, _, x => x

abbrev LiftM := StateT Iter Prog

def next (want : CoreValType) : LiftM Nat := fun vi =>
  match vi with
  | (hv, x) :: vi' => .ret (coerce hv want x, vi')
  | [] => .trap

def liftM {α : Type} (p : Prog α) : LiftM α := fun vi => p.bind fun a => .ret (a, vi)

def liftFlatUnsigned (coreWidth tWidth : Nat) : LiftM Val := do
  let i ← next (if coreWidth = 32 then .i32 else .i64)
  pure (.int (i % 2 ^ tWidth))

def liftFlatSigned (coreWidth tWidth : Nat) : LiftM Val := do
  let i ← next (if coreWidth = 32 then .i32 else .i64)
  let i := i % 2 ^ tWidth
  pure (.int (toSigned i tWidth))

/-- variant 안쪽 반복자: 바깥에서 `flatTypes` 길이만큼 꺼내 갈래의 타입으로 바꿔 둔다. -/
def takeCoerced (flatTypes : List CoreValType) : LiftM Iter := fun vi =>
  if flatTypes.length ≤ vi.length then
    .ret ((flatTypes.zip vi).map (fun (hv, (h0, x)) => (hv, coerce h0 hv x)),
      vi.drop flatTypes.length)
  else .trap

mutual
def liftFlat (cx : Opts) : ValType → LiftM Val
  | .bool => do let i ← next .i32; pure (.bool (i ≠ 0))
  | .u8 => liftFlatUnsigned 32 8
  | .u16 => liftFlatUnsigned 32 16
  | .u32 => liftFlatUnsigned 32 32
  | .u64 => liftFlatUnsigned 64 64
  | .s8 => liftFlatSigned 32 8
  | .s16 => liftFlatSigned 32 16
  | .s32 => liftFlatSigned 32 32
  | .s64 => liftFlatSigned 64 64
  | .f32 => do let f ← next .f32; pure (.float (canonicalizeNan32 f))
  | .f64 => do let f ← next .f64; pure (.float (canonicalizeNan64 f))
  | .char => do let i ← next .i32; liftM (.char <$> convertI32ToChar i)
  | .string => do
    let ptr ← next cx.ptrType
    let packedLength ← next cx.ptrType
    liftM (loadStringFromRange cx ptr packedLength)
  | .errorContext => do let i ← next .i32; liftM (.errorContext <$> handleOp (.liftErrorContext i))
  | .list t l => match l with
    | some n => .list <$> (List.range n).mapM fun _ => liftFlat cx t
    | none => do
      let ptr ← next cx.ptrType
      let length ← next cx.ptrType
      liftM do
        trapIf (length * elemSize cx t > MAX_LIST_BYTE_LENGTH)
        trapIf (ptr ≠ alignTo ptr (alignment cx t))
        let len ← memLen cx.mem
        trapIf (ptr + length * elemSize cx t > len)
        .list <$> (List.range length).mapM fun i => load cx (ptr + i * elemSize cx t) t
  | .record fields => .record <$> liftFlatFields cx fields
  | .tuple ts => .record <$> liftFlatTuple cx 0 ts
  | .variant cases => do
    let caseIndex ← next .i32
    let flatTypes := flattenCases cx cases
    let inner ← takeCoerced flatTypes
    liftM (liftCase cx inner cases caseIndex)
  | .enum labels => do
    let caseIndex ← next .i32
    match caseAt (labels.map fun l => (l, ())) caseIndex with
    | some (l, _) => pure (.variant l none)
    | none => liftM .trap
  | .option t => do
    let caseIndex ← next .i32
    let inner ← takeCoerced (joinFlat [] (flattenType cx t))
    match caseIndex with
    | 0 => pure (.variant "none" none)
    | 1 => liftM ((fun v => .variant "some" (some v)) <$> ((liftFlat cx t).run' inner))
    | _ => liftM .trap
  | .result ok err => do
    let caseIndex ← next .i32
    let inner ← takeCoerced (joinFlat (flattenOpt cx ok) (flattenOpt cx err))
    match caseIndex with
    | 0 => liftM (.variant "ok" <$> (liftFlatOpt cx ok).run' inner)
    | 1 => liftM (.variant "error" <$> (liftFlatOpt cx err).run' inner)
    | _ => liftM .trap
  | .map k v => do
    let ptr ← next cx.ptrType
    let length ← next cx.ptrType
    let et : ValType := .tuple [k, v]
    liftM do
      trapIf (length * elemSize cx et > MAX_LIST_BYTE_LENGTH)
      trapIf (ptr ≠ alignTo ptr (alignment cx et))
      let len ← memLen cx.mem
      trapIf (ptr + length * elemSize cx et > len)
      .list <$> (List.range length).mapM fun i => do
        let p := ptr + i * elemSize cx et
        let kv ← load cx p k
        let vv ← load cx (alignTo (p + elemSize cx k) (alignment cx v)) v
        pure (.record [("0", kv), ("1", vv)])
  | .flags labels => do let i ← next .i32; pure (.flags (unpackFlagsFromInt i labels))
  | .own rt => do let i ← next .i32; liftM (.handle <$> handleOp (.liftOwn rt i))
  | .borrow rt => do let i ← next .i32; liftM (.handle <$> handleOp (.liftBorrow cx.scope rt i))
  | .stream t => do let i ← next .i32; liftM (.stream <$> handleOp (.liftStream t i))
  | .future t => do let i ← next .i32; liftM (.future <$> handleOp (.liftFuture t i))
def liftFlatFields (cx : Opts) : List (String × ValType) → LiftM (List (String × Val))
  | [] => pure []
  | (l, t) :: fs => do
    let v ← liftFlat cx t
    let rest ← liftFlatFields cx fs
    pure ((l, v) :: rest)
def liftFlatTuple (cx : Opts) (i : Nat) : List ValType → LiftM (List (String × Val))
  | [] => pure []
  | t :: ts => do
    let v ← liftFlat cx t
    let rest ← liftFlatTuple cx (i + 1) ts
    pure ((toString i, v) :: rest)
/-- 고른 갈래의 값을 안쪽 반복자에서 들어올린다. -/
def liftCase (cx : Opts) (inner : Iter) : List (String × Option ValType) → Nat → Prog Val
  | [], _ => .trap
  | (l, t) :: _, 0 => .variant l <$> (liftFlatOpt cx t).run' inner
  | _ :: cs, k + 1 => liftCase cx inner cs k
def liftFlatOpt (cx : Opts) : Option ValType → LiftM (Option Val)
  | none => pure none
  | some t => some <$> liftFlat cx t
end

/-! ## 평탄 내리기 -/

def lowerFlatSigned (i : Int) (coreBits : Nat) : List Nat :=
  [(if i < 0 then i + 2 ^ coreBits else i).toNat]

/-- `lower_flat_variant`의 갈래 값 변환: 가진 타입에서 합친 타입으로 -/
def lowerCoerce (cx : Opts) : CoreValType → CoreValType → Nat → Prog Nat
  | .f32, .i32, fv => encodeFloatAsI32 cx fv
  | .i32, .i64, fv => pure fv
  | .f32, .i64, fv => encodeFloatAsI32 cx fv
  | .f64, .i64, fv => encodeFloatAsI64 cx fv
  | _, _, fv => pure fv

def lowerCoerceAll (cx : Opts) : List (Nat × CoreValType) → List CoreValType → Prog (List Nat)
  | [], _ => pure []
  | (fv, hv) :: ps, want :: ws => do
    let x ← lowerCoerce cx hv want fv
    let rest ← lowerCoerceAll cx ps ws
    pure (x :: rest)
  | _ :: _, [] => .trap

/-- 갈래 값의 평탄 값을 합친 타입들에 맞춰 바꾸고 0으로 채운다. -/
def padVariant (cx : Opts) (caseIndex : Nat) (payload : List Nat) (hv : List CoreValType)
    (flatTypes : List CoreValType) : Prog (List Nat) := do
  let p ← lowerCoerceAll cx (payload.zip hv) flatTypes
  pure ([caseIndex] ++ p ++ List.replicate (flatTypes.length - p.length) 0)

mutual
def lowerFlat (cx : Opts) : ValType → Val → Prog (List Nat)
  | .bool, .bool b => pure [if b then 1 else 0]
  | .u8, .int i | .u16, .int i | .u32, .int i | .u64, .int i => pure [i.toNat]
  | .s8, .int i | .s16, .int i | .s32, .int i => pure (lowerFlatSigned i 32)
  | .s64, .int i => pure (lowerFlatSigned i 64)
  | .f32, .float f => do let b ← maybeScrambleNan cx 32 8 CANONICAL_FLOAT32_NAN f; pure [b]
  | .f64, .float f => do let b ← maybeScrambleNan cx 64 11 CANONICAL_FLOAT64_NAN f; pure [b]
  | .char, .char c => pure [c.toNat]
  | .string, .string s hint cu => do
    let (ptr, packedLength) ← storeStringIntoRange cx s hint cu
    pure [ptr, packedLength]
  | .errorContext, .errorContext h => do let i ← handleOp (.lowerErrorContext h); pure [i]
  | .list t l, .list vs => match l with
    | some _ => vs.flatMapM fun v => lowerFlat cx t v
    | none => do
      let ptr ← allocate cx (alignment cx t) (vs.length * elemSize cx t)
      forIdx vs fun i v => store cx (ptr + i * elemSize cx t) t v
      pure [ptr, vs.length]
  | .record fields, .record fs => lowerFlatFields cx fields fs
  | .tuple ts, .record fs => lowerFlatTuple cx 0 ts fs
  | .variant cases, .variant label v => match caseIndex label cases with
    | some k => do
      let (payload, hv) ← lowerCase cx cases k v
      padVariant cx k payload hv (flattenCases cx cases)
    | none => .trap
  | .enum labels, .variant label _ => match caseIndex label (labels.map fun l => (l, ())) with
    | some k => pure [k]
    | none => .trap
  | .option t, .variant label v => do
    let flatTypes := joinFlat [] (flattenType cx t)
    match label, v with
    | "none", none => padVariant cx 0 [] [] flatTypes
    | "some", some x => do
      let payload ← lowerFlat cx t x
      padVariant cx 1 payload (flattenType cx t) flatTypes
    | _, _ => .trap
  | .result ok err, .variant label v => do
    let flatTypes := joinFlat (flattenOpt cx ok) (flattenOpt cx err)
    match label with
    | "ok" => do
      let payload ← lowerFlatOpt cx ok v
      padVariant cx 0 payload (flattenOpt cx ok) flatTypes
    | "error" => do
      let payload ← lowerFlatOpt cx err v
      padVariant cx 1 payload (flattenOpt cx err) flatTypes
    | _ => .trap
  | .map k v, .list vs => do
    let et : ValType := .tuple [k, v]
    let ptr ← allocate cx (alignment cx et) (vs.length * elemSize cx et)
    forIdx vs fun i e => match e with
      | .record [("0", kv), ("1", vv)] => do
        let p := ptr + i * elemSize cx et
        store cx p k kv
        store cx (alignTo (p + elemSize cx k) (alignment cx v)) v vv
      | _ => .trap
    pure [ptr, vs.length]
  | .flags labels, .flags fs => pure [packFlagsIntoInt fs labels]
  | .own rt, .handle rep => do let i ← handleOp (.addOwn rt rep); pure [i]
  | .borrow rt, .handle rep => match passRepNotHandle cx rt with
    | some _ => pure [rep]
    | none => do let i ← handleOp (.addBorrow cx.scope rt rep); pure [i]
  | .stream t, .stream e => do let i ← handleOp (.lowerStream t e); pure [i]
  | .future t, .future e => do let i ← handleOp (.lowerFuture t e); pure [i]
  | _, _ => .trap
def lowerFlatFields (cx : Opts) : List (String × ValType) → List (String × Val) → Prog (List Nat)
  | [], _ => pure []
  | (l, t) :: fs, vs => match vs.lookup l with
    | some v => do
      let a ← lowerFlat cx t v
      let b ← lowerFlatFields cx fs vs
      pure (a ++ b)
    | none => .trap
def lowerFlatTuple (cx : Opts) (i : Nat) : List ValType → List (String × Val) → Prog (List Nat)
  | [], _ => pure []
  | t :: ts, vs => match vs.lookup (toString i) with
    | some v => do
      let a ← lowerFlat cx t v
      let b ← lowerFlatTuple cx (i + 1) ts vs
      pure (a ++ b)
    | none => .trap
/-- 고른 갈래의 평탄 값과 그 타입들 -/
def lowerCase (cx : Opts) : List (String × Option ValType) → Nat → Option Val →
    Prog (List Nat × List CoreValType)
  | [], _, _ => .trap
  | (_, t) :: _, 0, v => do let p ← lowerFlatOpt cx t v; pure (p, flattenOpt cx t)
  | _ :: cs, k + 1, v => lowerCase cx cs k v
def lowerFlatOpt (cx : Opts) : Option ValType → Option Val → Prog (List Nat)
  | none, none => pure []
  | some t, some v => lowerFlat cx t v
  | _, _ => .trap
end

/-! ## 값 목록 -/

def liftFlatValues (cx : Opts) (maxFlat : Nat) (ts : List ValType) : LiftM (List Val) := do
  let flatTypes := flattenTypes cx ts
  if flatTypes.length > maxFlat then do
    let ptr ← next cx.ptrType
    let tupleType : ValType := .tuple ts
    liftM do
      trapIf (ptr ≠ alignTo ptr (alignment cx tupleType))
      let len ← memLen cx.mem
      trapIf (ptr + elemSize cx tupleType > len)
      let fs ← loadTuple cx ptr 0 ts
      pure (fs.map (·.2))
  else ts.mapM (liftFlat cx)

/-- `lower_flat_values`. `outParam`이 있으면 결과를 그 주소에 쓴다. -/
def lowerFlatValues (cx : Opts) (maxFlat : Nat) (vs : List Val) (ts : List ValType)
    (outParam : Option Iter := none) : Prog (List Nat) := do
  let flatTypes := flattenTypes cx ts
  if flatTypes.length > maxFlat then
    let tupleType : ValType := .tuple ts
    let tupleValue : List (String × Val) := (List.range vs.length).zip vs |>.map fun (i, v) => (toString i, v)
    match outParam with
    | none => do
      let ptr ← allocate cx (alignment cx tupleType) (elemSize cx tupleType)
      storeTuple cx ptr 0 ts tupleValue
      pure [ptr]
    | some op => do
      let (ptr, _) ← (next cx.ptrType).run op
      trapIf (ptr ≠ alignTo ptr (alignment cx tupleType))
      let len ← memLen cx.mem
      trapIf (ptr + elemSize cx tupleType > len)
      storeTuple cx ptr 0 ts tupleValue
      pure []
  else
    (List.zip vs ts).flatMapM fun (v, t) => lowerFlat cx t v

end Jeongbon.Abi
