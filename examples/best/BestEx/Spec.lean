import Jeongbon.Trusted.Abi.Comp

/-!
# best 예제의 명세 (신뢰 대상)

컴포넌트 `best: func(items: list<record { name: string, price: u32, qty: u32 }>) -> option<record { … }>`:
값(단가 × 수량)이 가장 큰 물건을 돌려준다. 같으면 앞의 것이다. 목록이 비면 `none`이다.
메모리가 모자라면 trap해도 된다.
-/

namespace BestEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

/-- 물건 하나. `enc`는 부르는 쪽이 글을 담은 방식과 단위 수로, 결과의 뜻과 무관하다 -/
structure Item where
  name : String
  enc : StringHint × Nat
  price : Nat
  qty : Nat

def Item.val (x : Item) : Val := .record [("name", .string x.name x.enc.1 x.enc.2), ("price", .int x.price), ("qty", .int x.qty)]
def Item.worth (x : Item) : Nat := x.price * x.qty

def item : ValType := .record [("name", .string), ("price", .u32), ("qty", .u32)]

def best : Export where
  core := "best"
  ft := ⟨[.list item none], [.option item], false⟩
  canon := { cx := { direction := .lift }, realloc := some "cabi_realloc", postReturn := some "cabi_post_best" }

/-- `x`는 `xs`에서 값이 가장 큰 것 가운데 맨 앞의 것이다 -/
def IsBest (xs : List Item) (x : Item) : Prop :=
  ∃ i : Nat, xs[i]? = some x ∧ ∀ (j : Nat) (y : Item), xs[j]? = some y → y.worth ≤ x.worth ∧ (j < i → y.worth < x.worth)

def comp : CompSpec where
  iface := { exports := fun nm => if nm = "best" then some best else none, imports := fun _ => none }
  A := Unit
  init := ()
  req _ _ _ := True
  ok _ _ args rs := ∃ xs : List Item, args = [.list (xs.map Item.val)] ∧
    (xs = [] ∧ rs = [.variant "none" none] ∨ ∃ x enc, IsBest xs x ∧ rs = [.variant "some" (some { x with enc := enc }.val)])
  mayTrap _ _ _ := True

def spec := compSpec comp { lang := .rust "1.100.1", files := ["src/lib.rs", "src/abi.rs", "src/alloc.rs", "Cargo.toml", "Cargo.lock"] }

end BestEx
