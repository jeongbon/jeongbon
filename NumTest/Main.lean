import Jeongbon.Num.Ops

/-!
수 의미론의 바깥 시험. 한 줄 = `연산 인자… = 기대값` (비트 패턴 10진수, `trap`, `nan:canonical`, `nan:arithmetic`).
신뢰 대상 연산과 같다고 증명된 쌍둥이(`Jeongbon.Num.Ops`)를 돌려 기대값과 견준다.
-/

open Jeongbon.Wasm Jeongbon.Num

/-- 비결정성을 끈다: NaN은 표준 NaN 하나 -/
local instance : «$ND.Impl» := ⟨false⟩

inductive R where
  | undef | trap | val (t : numtype) (n : Nat)

def ofL (t : numtype) : Option (List (num_ t)) → R
  | none => .undef
  | some [] => .trap
  | some (v :: _) => .val t (nenc t v)

def ofU : Option u32 → R
  | none => .undef
  | some ⟨n⟩ => .val .I32 n

def sxs : List (String × sx) := [("_s", .S), ("_u", .U)]

/-- `이름_s`, `이름_u` -/
def sgn (n : String) (f : sx → α) : List (String × α) := sxs.map fun (s, x) => (n ++ s, f x)

def iun (J : Inn) : List (String × unop_.inst0 J) :=
  [("clz", .CLZ), ("ctz", .CTZ), ("popcnt", .POPCNT), ("extend8_s", .EXTEND ⟨8⟩), ("extend16_s", .EXTEND ⟨16⟩), ("extend32_s", .EXTEND ⟨32⟩)]
def fun1 (F : Fnn) : List (String × unop_.inst1 F) :=
  [("abs", .ABS), ("neg", .NEG), ("sqrt", .SQRT), ("ceil", .CEIL), ("floor", .FLOOR), ("trunc", .TRUNC), ("nearest", .NEAREST)]
def ibin (J : Inn) : List (String × binop_.inst0 J) :=
  [("add", .ADD), ("sub", .SUB), ("mul", .MUL), ("and", .AND), ("or", .OR), ("xor", .XOR), ("shl", .SHL), ("rotl", .ROTL), ("rotr", .ROTR)]
  ++ sgn "div" .DIV ++ sgn "rem" .REM ++ sgn "shr" .SHR
def fbin (F : Fnn) : List (String × binop_.inst1 F) :=
  [("add", .ADD), ("sub", .SUB), ("mul", .MUL), ("div", .DIV), ("min", .MIN), ("max", .MAX), ("copysign", .COPYSIGN)]
def irel (J : Inn) : List (String × relop_.inst0 J) :=
  [("eq", .EQ), ("ne", .NE)] ++ sgn "lt" .LT ++ sgn "gt" .GT ++ sgn "le" .LE ++ sgn "ge" .GE
def frel (F : Fnn) : List (String × relop_.inst1 F) :=
  [("eq", .EQ), ("ne", .NE), ("lt", .LT), ("gt", .GT), ("le", .LE), ("ge", .GE)]

def un (t : numtype) (tn : String) (l : List (String × unop_ t)) : List (String × (List Nat → R)) :=
  l.map fun (n, o) => (tn ++ "." ++ n, fun a => ofL t (T.Wasm.«$unop_» t o (ndec t a[0]!)))
def bin (t : numtype) (tn : String) (l : List (String × binop_ t)) : List (String × (List Nat → R)) :=
  l.map fun (n, o) => (tn ++ "." ++ n, fun a => ofL t (T.Wasm.«$binop_» t o (ndec t a[0]!) (ndec t a[1]!)))
def rel (t : numtype) (tn : String) (l : List (String × relop_ t)) : List (String × (List Nat → R)) :=
  l.map fun (n, o) => (tn ++ "." ++ n, fun a => ofU (T.Wasm.«$relop_» t o (ndec t a[0]!) (ndec t a[1]!)))
def cvt (s t : numtype) (sn tn : String) (l : List (String × cvtop__ s t)) : List (String × (List Nat → R)) :=
  l.map fun (n, o) => (tn ++ "." ++ (if n.endsWith "_s" || n.endsWith "_u" then (n.dropEnd 2).toString ++ "_" ++ sn ++ (n.takeEnd 2).toString else n ++ "_" ++ sn),
    fun a => ofL t (T.Wasm.«$cvtop__» s t o (ndec s a[0]!)))

def ops : Std.HashMap String (List Nat → R) := .ofList <|
  un .I32 "i32" (iun .I32) ++ un .I64 "i64" (iun .I64) ++ un .F32 "f32" (fun1 .F32) ++ un .F64 "f64" (fun1 .F64)
  ++ bin .I32 "i32" (ibin .I32) ++ bin .I64 "i64" (ibin .I64) ++ bin .F32 "f32" (fbin .F32) ++ bin .F64 "f64" (fbin .F64)
  ++ rel .I32 "i32" (irel .I32) ++ rel .I64 "i64" (irel .I64) ++ rel .F32 "f32" (frel .F32) ++ rel .F64 "f64" (frel .F64)
  ++ [("i32.eqz", fun a => ofU («$testop_» .I32 .EQZ (ndec .I32 a[0]!))), ("i64.eqz", fun a => ofU («$testop_» .I64 .EQZ (ndec .I64 a[0]!)))]
  ++ cvt .I32 .I64 "i32" "i64" (sgn "extend" .EXTEND) ++ cvt .I64 .I32 "i64" "i32" [("wrap", .WRAP)]
  ++ cvt .I32 .F32 "i32" "f32" (("reinterpret", .REINTERPRET) :: sgn "convert" .CONVERT)
  ++ cvt .I64 .F64 "i64" "f64" (("reinterpret", .REINTERPRET) :: sgn "convert" .CONVERT)
  ++ cvt .I32 .F64 "i32" "f64" (sgn "convert" .CONVERT) ++ cvt .I64 .F32 "i64" "f32" (sgn "convert" .CONVERT)
  ++ cvt .F32 .I32 "f32" "i32" (("reinterpret", .REINTERPRET) :: sgn "trunc" .TRUNC ++ sgn "trunc_sat" .TRUNC_SAT)
  ++ cvt .F64 .I64 "f64" "i64" (("reinterpret", .REINTERPRET) :: sgn "trunc" .TRUNC ++ sgn "trunc_sat" .TRUNC_SAT)
  ++ cvt .F32 .I64 "f32" "i64" (sgn "trunc" .TRUNC ++ sgn "trunc_sat" .TRUNC_SAT)
  ++ cvt .F64 .I32 "f64" "i32" (sgn "trunc" .TRUNC ++ sgn "trunc_sat" .TRUNC_SAT)
  ++ cvt .F32 .F64 "f32" "f64" [("promote", .PROMOTE)] ++ cvt .F64 .F32 "f64" "f32" [("demote", .DEMOTE)]

/-- 산술 NaN인가 (지수 전부 1, 가수 맨 위 비트 1) -/
def isArith (t : numtype) (n : Nat) : Bool :=
  match t with
  | .F32 => n % 2 ^ 31 ≥ 0x7fc00000
  | .F64 => n % 2 ^ 63 ≥ 0x7ff8000000000000
  | _ => false
def isCanon (t : numtype) (n : Nat) : Bool :=
  match t with
  | .F32 => n % 2 ^ 31 = 0x7fc00000
  | .F64 => n % 2 ^ 63 = 0x7ff8000000000000
  | _ => false

def R.ok (r : R) (e : String) : Bool :=
  match r with
  | .undef => false
  | .trap => e == "trap"
  | .val t n => if e == "nan:canonical" then isCanon t n else if e == "nan:arithmetic" then isArith t n else e.toNat? == some n

def R.str : R → String
  | .undef => "undef" | .trap => "trap" | .val _ n => toString n

partial def loop (h : IO.FS.Stream) (ok bad unk : Nat) : IO (Nat × Nat × Nat) := do
  let l ← h.getLine
  if l.isEmpty then return (ok, bad, unk)
  match (l.trimAscii.toString.splitOn " ") with
  | [] => loop h ok bad unk
  | op :: rest =>
    let some f := ops[op]? | do IO.println s!"모르는 연산: {op}"; loop h ok bad (unk + 1)
    let args := (rest.takeWhile (· != "=")).map String.toNat!
    let e := rest.getLast!
    let r := f args
    if r.ok e then loop h (ok + 1) bad unk
    else
      if bad < 40 then IO.println s!"다름: {l.trimAscii} (계산: {r.str})"
      loop h ok (bad + 1) unk

def main (args : List String) : IO UInt32 := do
  let h ← match args with
    | [f] => IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk f .read
    | _ => IO.getStdin
  let (ok, bad, unk) ← loop h 0 0 0
  IO.println s!"맞음 {ok}, 다름 {bad}, 모르는 연산 {unk}"
  return if bad + unk = 0 && ok > 0 then 0 else 1
