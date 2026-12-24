import Jeongbon.Trusted.Wasm.Seq

/-!
# cart 예제의 명세 (신뢰 대상)

모듈의 상태는 장바구니에 든 품목 (가격, 수량)들과 수 목록이다.

- `add(price, qty)`: 품목을 더한다. `total()`: 모든 품목의 가격 × 수량의 합. `clear()`: 비운다.
- `push(x)`: 수를 더한다. `sort()`: 오름차순으로 정렬한다. `get(i)`: `i`번째 수, 없으면 0.
- `build_sum(n)`: `0 + 1 + … + (n-1)`. `count_byte(b)`: 문장 `TEXT`에 든 바이트 `b`의 수.
-/

namespace CartEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)
def i64v (a : Nat) : val := .CONST .I64 (uN.«%» a)

structure St where
  items : List (Nat × Nat)
  nums : List Nat

def TEXT : String := "proofs are programs and programs are proofs"

/-- 맞는 결과 -/
def ok (s : St) (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "total", [] => vs = [i64v ((s.items.map fun i => i.1 * i.2).sum % 2^64)]
  | "get", [.CONST .I32 i] => vs = [i32v (s.nums.getD i.1 0)]
  | "build_sum", [.CONST .I32 n] => vs = [i32v ((List.range n.1).sum % 2^32)]
  | "count_byte", [.CONST .I32 b] => vs = [i32v ((TEXT.toUTF8.toList.map (·.toNat)).count b.1)]
  | _, _ => vs = []

/-- 부른 뒤의 상태 -/
def next (s : St) (nm : String) (args _ : List val) : St :=
  match nm, args with
  | "add", [.CONST .I32 p, .CONST .I32 q] => { s with items := s.items ++ [(p.1, q.1)] }
  | "clear", _ => { s with items := [] }
  | "push", [.CONST .I32 x] => { s with nums := s.nums ++ [x.1] }
  | "sort", _ => { s with nums := s.nums.mergeSort (· ≤ ·) }
  | _, _ => s

/-- 메모리를 새로 얻는 함수는 메모리가 모자라면 trap해도 된다 -/
def mayTrap (_ : St) (nm : String) (_ : List val) : Prop := nm = "add" ∨ nm = "push" ∨ nm = "build_sum"

def seq : SeqSpec where
  names := ["add", "total", "clear", "push", "sort", "get", "build_sum", "count_byte"]
  A := St
  init := ⟨[], []⟩
  ok := ok
  next := next
  mayTrap := mayTrap

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["src/lib.rs", "src/alloc.rs", "Cargo.toml", "Cargo.lock"] }

end CartEx
