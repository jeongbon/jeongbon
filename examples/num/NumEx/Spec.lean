import Jeongbon.Trusted.Wasm.Seq

/-!
# num 예제의 명세 (신뢰 대상): 64비트 정수와 실수

- `mul(a, b)`는 언제나 `(a * b) mod 2^64`를 낸다.
- `addf(a, b)`는 IEEE 754 배정밀도의 합이다. NaN은 표준이 허용하는 것 가운데 하나다 (`_nd`: 표준의 비결정 방식).
-/

namespace NumEx
open Jeongbon Jeongbon.Wasm

/-- 맞는 결과 -/
def ok (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "mul", [.CONST .I64 a, .CONST .I64 b] => vs = [.CONST .I64 (uN.«%» ((a.1 * b.1) % 2^64))]
  | "addf", [.CONST .F64 a, .CONST .F64 b] => ∃ (_nd : «$ND.Impl») (r : _), r ∈ «$fadd_» 64 a b ∧ vs = [.CONST .F64 r]
  | _, _ => False

def seq : SeqSpec where
  names := ["mul", "addf"]
  A := Unit
  init := ()
  ok _ := ok

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end NumEx
