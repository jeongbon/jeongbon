import Jeongbon.Trusted.Wasm.Wasi

/-!
# hello 예제의 명세 (신뢰 대상)

`_start()`를 부르면 표준 출력에 `Hello, world!`와 줄바꿈이 더해진다.
바깥이 쓰기에 실패한 적이 있으면 그 글의 앞부분만 더해졌을 수 있다. 다른 곳에는 아무것도 쓰지 않는다.
-/

namespace HelloEx
open Jeongbon Jeongbon.Wasm Jeongbon.Wasm.Wasi

def msg : List Nat := "Hello, world!\n".toList.map Char.toNat

/-- 부르기 전 세상 `w`, 돌아온 때의 세상 `w'` -/
def printed (w w' : Wasi.World) : Prop :=
  w'.err = w.err ∧ ∃ k, k ≤ msg.length ∧ w'.out = w.out ++ msg.take k ∧ (w'.failed = false → k = msg.length)

def prog : ImpSpec where
  W := Wasi.World
  init := {}
  imports := Wasi.table
  names := ["_start"]
  req _ _ args := args = []
  ok w _ _ w' vs := vs = [] ∧ printed w w'

def spec := impSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end HelloEx
