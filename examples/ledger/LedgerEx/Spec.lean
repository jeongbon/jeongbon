import Jeongbon.Trusted.Wasm.Conc

/-!
# ledger 예제의 명세 (신뢰 대상)

여러 스레드가 아무 때나 함께 불러도 된다. 호출마다 한순간에 일어난 것처럼 보인다.
- `add(n)`: 합계에 `n`을 더하고(2^32에서 0으로 돌아간다) 새 합계를 돌려준다
- `total()`: 지금 합계를 돌려준다
처음 합계는 0이다. trap은 없고, 부른 호출은 모두 끝난다. 자는 스레드가 깨어나지 못하는 일도 없다.
-/

namespace LedgerEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

def next (a : Nat) (args : List val) : Nat :=
  match args with
  | [.CONST .I32 (uN.«%» n)] => (a + n) % 2^32
  | _ => a

def ledger : ConcSpec where
  names := ["add", "total"]
  A := Nat
  init := 0
  ok a _ args vs := vs = [i32v (next a args)]
  next a _ args _ := next a args

def spec := concSpec ledger { lang := .rust "1.100.1", files := ["src/lib.rs", ".cargo/config.toml", "Cargo.toml", "Cargo.lock"] }

end LedgerEx
