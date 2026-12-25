import Jeongbon.Trusted.Wasm.Conc

/-!
# memo 예제의 명세 (신뢰 대상)

스레드마다 인스턴스를 따로 만든다. 메모리는 모든 인스턴스가 함께 쓰고 전역 변수는 인스턴스의 것이다.
- `tick()`: 모든 스레드가 지금까지 `tick`을 부른 수를 돌려준다 (이번 것까지, 2^32에서 0으로 돌아간다)
- `cube(n)`: n의 세제곱을 2^32로 나눈 나머지를 돌려준다
trap은 없고, 부른 호출은 모두 끝난다.
-/

namespace MemoEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

def next (a : Nat) (nm : String) : Nat := if nm = "tick" then (a + 1) % 2^32 else a

def memo : ConcSpec where
  names := ["tick", "cube"]
  A := Nat
  init := 0
  ok a nm args vs :=
    (nm = "tick" ∧ vs = [i32v (next a nm)]) ∨
    (nm = "cube" ∧ ∃ n, args = [i32v n] ∧ vs = [i32v (n ^ 3 % 2^32)])
  next a nm _ _ := next a nm

/-- 공유 메모리: 처음 두 쪽, 많아야 열여섯 쪽 -/
def shared : memtype := .«%%PAGE%» .I32 (.«[%..%]» (.«%» 2) (some (.«%» 16))) .SHARED

def spec := instSpec memo shared { lang := .rust "1.100.1", files := ["src/lib.rs", ".cargo/config.toml", "Cargo.toml", "Cargo.lock"] }

end MemoEx
