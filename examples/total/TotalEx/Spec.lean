import Jeongbon.Trusted.Abi.React

/-!
# total 예제의 명세 (신뢰 대상)

비동기 컴포넌트. export는 `total: async func(xs: stream<u32>) -> u32` 하나이다.
`total(xs)`는 바깥이 스트림을 닫을 때까지 읽고, 건네받은 값을 모두 더해 2^32로 나눈 나머지를 돌려준다.
바깥은 몇 개씩이든, 몇 번이든, 부르기 전이든 뒤든 쓸 수 있고, 쓰기를 취소할 수도 있다.
바깥은 스트림을 한 번에 하나만 만들고, 읽는 끝은 `total`에 건네기만 한다.
-/

namespace TotalEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def lifted : Canon := { cx := { direction := .lift, async_ := true, callback := true }, callback := some "[callback][async-lift]total" }
def reads : Canon := { cx := { direction := .lower } }
def total : Export where
  core := "[async-lift]total"
  ft := ⟨[.stream (some .u32)], [.u32], true⟩
  canon := lifted

/-- 코어 import: 이름, 코어 타입, 뜻 -/
def imps : List (String × (List valtype × List valtype) × Import) := [
  ("[export]$root.[stream-read-0]total", ([.I32, .I32, .I32], [.I32]), .copy true true (some .u32) reads),
  ("[export]$root.[stream-drop-readable-0]total", ([.I32], []), .dropEnd true true (some .u32)),
  ("[export]$root.[task-return]total", ([.I32], []), .taskReturn [.u32] lifted)]

/-- 스트림 하나 -/
structure Str where
  /-- 읽는 끝과 쓰는 끝 -/
  rd : Nat
  wr : Nat
  /-- 이 스트림을 받은 호출 -/
  call : Option Nat := none
  /-- 건너온 값 -/
  done : List Val := []
  /-- 바깥이 지금 쓰는 값 -/
  cur : Option (List Val) := none
  /-- 바깥이 쓰는 끝을 닫았다 -/
  closed : Bool := false
  /-- 부르기 전에 바깥이 스스로 닫힌 것을 보았다 -/
  seen : Bool := false

def int : Val → Nat
  | .int i => i.toNat
  | _ => 0
def sum (vs : List Val) : Nat := (vs.map int).sum

def prog : RSpec where
  iface := { exports := fun nm => if nm = "total" then some total else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := Option Str
  init := none
  req w e := match e, w with
    | .newEnds s t _ _, none => s = true ∧ t = some .u32
    | .call _ nm [.stream o], some x => nm = "total" ∧ o = x.rd ∧ x.call = none ∧ x.seen = false
    | .write e _, some x => e = x.wr
    | .cancelCopy e, some x => e = x.wr
    | .dropEnd e, some x => e = x.wr
    | _, _ => False
  ok w e := match e, w with
    -- 쓴 것보다 많이 건너갔다고 하지 않는다
    | .copied e _ p _, some x => e = x.wr → p / 16 ≤ (x.cur.getD []).length
    | .ret c rs, some x => x.call = some c ∧ x.closed = true ∧ rs = [.int (sum x.done % 2 ^ 32 : Nat)]
    | _, _ => False
  next w e := match e, w with
    | .newEnds _ _ a b, _ => some { rd := a, wr := b }
    | .call c _ _, some x => some { x with call := some c }
    | .write _ vs, some x => some { x with cur := some vs }
    | .copied e _ p _, some x => if e = x.wr then some { x with done := x.done ++ (x.cur.getD []).take (p / 16), cur := none } else some { x with seen := true }
    | .dropEnd _, some x => some { x with closed := true }
    | .ret _ _, _ => none
    | _, _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end TotalEx
