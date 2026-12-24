import Jeongbon.Trusted.Wasm.Seq

/-!
# add 예제의 명세 (신뢰 대상): 상태 없는 가장 작은 모듈

`add(a, b)`는 언제나 `(a + b) mod 2^32`를 낸다.
-/

namespace AddEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

/-- 맞는 결과 -/
def ok (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "add", [.CONST .I32 a, .CONST .I32 b] => vs = [i32v ((a.1 + b.1) % 2^32)]
  | _, _ => False

def seq : SeqSpec where
  names := ["add"]
  A := Unit
  init := ()
  ok _ := ok

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end AddEx
