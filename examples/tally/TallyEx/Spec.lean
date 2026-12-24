import Jeongbon.Trusted.Wasm.Seq

/-!
# tally 예제의 명세 (신뢰 대상, C 코드)

모듈의 상태는 지금까지 적은 수들이다. 자리는 256개다.

- `add(x)`: 수를 적고 1을 낸다. 꽉 찼으면 적지 않고 0을 낸다.
- `sum()`: 모두의 합. `largest()`: 가장 큰 수, 비었으면 0. `reset()`: 비운다.
-/

namespace TallyEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

/-- 적을 수 있는 수의 개수 -/
def CAP : Nat := 256

/-- 맞는 결과 -/
def ok (l : List Nat) (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "add", _ => vs = [i32v (if l.length < CAP then 1 else 0)]
  | "sum", _ => vs = [i32v (l.sum % 2^32)]
  | "largest", _ => vs = [i32v (l.foldl max 0)]
  | _, _ => vs = []

/-- 부른 뒤의 상태 -/
def next (l : List Nat) (nm : String) (args _ : List val) : List Nat :=
  match nm, args with
  | "add", [.CONST .I32 x] => if l.length < CAP then l ++ [x.1] else l
  | "reset", _ => []
  | _, _ => l

def seq : SeqSpec where
  names := ["add", "sum", "largest", "reset"]
  A := List Nat
  init := []
  ok := ok
  next := next

def spec := seqSpec seq { lang := .c "zig-0.17.1", files := ["src/tally.c"] }

end TallyEx
