import Jeongbon.Trusted.Wasm.Seq

/-!
# mathkit의 명세 (신뢰 대상): 작은 수학 라이브러리

- `gcd(a, b)`: 최대공약수. `lcm(a, b)`: 최소공배수를 2^32로 나눈 나머지.
- `mean(a, b)`: 두 수의 평균 (버림). 힙을 쓰므로 메모리가 모자라면 trap해도 된다.
-/

namespace MathKit
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

/-- 맞는 결과 -/
def ok (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "gcd", [.CONST .I32 a, .CONST .I32 b] => vs = [i32v (Nat.gcd a.1 b.1)]
  | "lcm", [.CONST .I32 a, .CONST .I32 b] => vs = [i32v (Nat.lcm a.1 b.1 % 2^32)]
  | "mean", [.CONST .I32 a, .CONST .I32 b] => vs = [i32v ((a.1 + b.1) / 2)]
  | _, _ => False

def seq : SeqSpec where
  names := ["gcd", "lcm", "mean"]
  A := Unit
  init := ()
  ok _ := ok
  mayTrap _ nm _ := nm = "mean"

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["src/lib.rs", "src/alloc.rs", "Cargo.toml", "Cargo.lock"] }

end MathKit
