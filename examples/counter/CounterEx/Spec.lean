import Jeongbon.Trusted.Wasm.Conc

/-!
# counter 예제의 명세 (신뢰 대상)

여러 스레드가 아무 때나 함께 불러도 된다. 호출마다 한순간에 일어난 것처럼 보인다.
- `incr()`: 수를 하나 늘리고(2^32에서 0으로 돌아간다) 늘어난 값을 돌려준다
- `get()`: 지금 수를 돌려준다
처음 수는 0이다. trap은 없고, 부른 호출은 모두 끝난다.
-/

namespace CounterEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

def next (a : Nat) (nm : String) : Nat := if nm = "incr" then (a + 1) % 2^32 else a

def counter : ConcSpec where
  names := ["incr", "get"]
  A := Nat
  init := 0
  ok a nm _ vs := vs = [i32v (next a nm)]
  next a nm _ _ := next a nm

def spec := concSpec counter { lang := .rust "1.100.1", files := ["src/lib.rs", ".cargo/config.toml", "Cargo.toml", "Cargo.lock"] }

end CounterEx
