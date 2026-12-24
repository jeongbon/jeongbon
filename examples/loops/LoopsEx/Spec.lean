import Jeongbon.Trusted.Wasm.Seq

/-!
# loops 예제의 명세 (신뢰 대상)

- `sumsq(a, b)` = `a² + b²`, `fib(n)` = n번째 피보나치 수, `sum(n)` = 1부터 n까지의 합 (모두 2^32로 나눈 나머지)
- `max3(a, b, c)` = 부호 있는 정수로 본 최댓값
-/

namespace LoopsEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

def fibN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fibN (k + 1) + fibN k

/-- 1부터 k까지의 합 -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- 32비트 값을 부호 있는 정수로 -/
def sgn (a : Nat) : Int := if a < 2^31 then a else (a : Int) - 2^32

/-- 부를 때 지킬 것 -/
def req (nm : String) (args : List val) : Prop :=
  -- `n = u32::MAX`이면 `while i <= n`이 끝나지 않는다
  nm = "sum" → args ≠ [i32v (2^32 - 1)]

/-- 맞는 결과 -/
def ok (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "sumsq", [.CONST .I32 a, .CONST .I32 b] => vs = [i32v ((a.1 * a.1 + b.1 * b.1) % 2^32)]
  | "fib", [.CONST .I32 n] => vs = [i32v (fibN n.1 % 2^32)]
  | "sum", [.CONST .I32 n] => vs = [i32v (tri n.1 % 2^32)]
  | "max3", [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c] =>
    ∃ r, vs = [i32v r] ∧ sgn r = max (max (sgn a.1) (sgn b.1)) (sgn c.1)
  | _, _ => False

/-- `fib(n)`은 깊이 `n`까지 재귀한다: 엔진이 보장하는 깊이(1000)를 넘으면 스택 고갈로 trap해도 된다 -/
def mayTrap (nm : String) (args : List val) : Prop :=
  nm = "fib" ∧ ∃ n, 1000 ≤ n ∧ args = [i32v n]

def seq : SeqSpec where
  names := ["sumsq", "fib", "sum", "max3"]
  A := Unit
  init := ()
  req _ := req
  ok _ := ok
  mayTrap _ := mayTrap

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end LoopsEx
