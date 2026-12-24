import Jeongbon.Trusted.Abi.Comp

/-!
# greet 예제의 명세 (신뢰 대상)

컴포넌트 `greet: func(name: string) -> string`: 이름을 받아 `Hello, 이름!`을 돌려준다.
메모리가 모자라면 trap해도 된다.
-/

namespace GreetEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

/-- 성분 export `greet`: 코어 export 셋(본체, `realloc`, `post-return`)으로 이루어진다 -/
def greet : Export where
  core := "greet"
  ft := ⟨[.string], [.string], false⟩
  canon := { cx := { direction := .lift }, realloc := some "cabi_realloc", postReturn := some "cabi_post_greet" }

def comp : CompSpec where
  iface := { exports := fun nm => if nm = "greet" then some greet else none, imports := fun _ => none }
  A := Unit
  init := ()
  -- 부르는 쪽의 문자열은 UTF-8이다
  req _ _ args := ∃ name n, args = [.string name .UTF8 n]
  ok _ _ args rs := ∃ name h n h' n', args = [.string name h n] ∧ rs = [.string ("Hello, " ++ name ++ "!") h' n']
  mayTrap _ _ _ := True

def spec := compSpec comp { lang := .rust "1.100.1", files := ["src/lib.rs", "src/abi.rs", "src/alloc.rs", "Cargo.toml", "Cargo.lock"] }

end GreetEx
