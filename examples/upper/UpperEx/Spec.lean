import Jeongbon.Trusted.Wasm.Wasi

/-!
# upper 예제의 명세 (신뢰 대상)

`_start()`는 표준 입력을 끝까지 읽어, 영어 소문자를 대문자로 바꾼 글을 표준 출력에 쓴다.
- 돌아왔으면 입력의 끝을 보았고, 읽은 것을 빠짐없이 바꿔 썼다.
- 바깥이 읽기나 쓰기에 실패했을 때만 `proc_exit(1)`로 끝낸다. 그때까지 쓴 것은 바뀐 글의 앞부분이다.
- 표준 오류에는 아무것도 쓰지 않는다. 입력이 끝나지 않으면 끝없이 돌아도 된다. trap은 없다.
-/

namespace UpperEx
open Jeongbon Jeongbon.Wasm Jeongbon.Wasm.Wasi

def up (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

def prog : ImpSpec where
  W := Wasi.World
  init := {}
  imports := Wasi.table fun w c => c = 1 ∧ w.failed = true ∧ w.err = [] ∧ w.out <+: w.inp.map up
  names := ["_start"]
  req _ _ args := args = []
  ok _ _ _ w' vs := vs = [] ∧ w'.eof = true ∧ w'.err = [] ∧ w'.out = w'.inp.map up

def spec := impSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end UpperEx
