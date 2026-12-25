import Jeongbon.Trusted.Abi.React

/-!
# count 예제의 명세 (신뢰 대상)

비동기 컴포넌트. export는 `count: async func(n: u32) -> stream<u32>` 하나이다.
`count(n)`은 스트림 하나를 돌려주고, 거기에 0, 1, …, `n - 1`을 차례로 흘려 보낸 뒤 닫는다.
바깥은 몇 개씩이든 읽고, 읽기를 취소하고, 도중에 스트림을 버릴 수 있다. 앞서 받은 스트림들을 쥔 채로 언제든 다시 부를 수 있다.
-/

namespace CountEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def lifted : Canon := { cx := { direction := .lift, async_ := true, callback := true }, callback := some "[callback][async-lift]count" }
def writes : Canon := { cx := { direction := .lift } }
def count : Export where
  core := "[async-lift]count"
  ft := ⟨[.u32], [.stream (some .u32)], true⟩
  canon := lifted

/-- 코어 import: 이름, 코어 타입, 뜻 -/
def imps : List (String × (List valtype × List valtype) × Import) := [
  ("[export]$root.[stream-new-0]count", ([], [.I64]), .endsNew true (some .u32)),
  ("[export]$root.[stream-write-0]count", ([.I32, .I32, .I32], [.I32]), .copy true false (some .u32) writes),
  ("[export]$root.[stream-drop-writable-0]count", ([.I32], []), .dropEnd true false (some .u32)),
  ("[export]$root.[task-return]count", ([.I32], []), .taskReturn [.stream (some .u32)] lifted)]

/-- 바깥이 쥔 스트림 하나 -/
structure Str where
  /-- `count(n)`이 돌려준 스트림이다 -/
  n : Nat
  /-- 바깥이 받은 값 -/
  took : List Val := []
  /-- 바깥이 지금 읽으려는 개수 -/
  want : Option Nat := none
  /-- 바깥이 닫힌 것을 보았다 -/
  seen : Bool := false

structure St where
  /-- 아직 스트림을 돌려받지 못한 호출과 그 인자 -/
  calls : Nat → Option Nat := fun _ => none
  /-- 바깥이 쥔 스트림 (읽는 끝의 번호로) -/
  strs : Nat → Option Str := fun _ => none

def set {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j
/-- 0, 1, …, `n - 1` -/
def upto (n : Nat) : List Val := (List.range n).map fun i : Nat => .int i

def prog : RSpec where
  iface := { exports := fun nm => if nm = "count" then some count else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := St
  init := {}
  req w e := match e with
    | .call _ nm _ => nm = "count"
    | .read h _ | .cancelCopy h | .dropEnd h => (w.strs h).isSome
    | _ => False
  ok w e := match e with
    | .ret c [.stream _] => (w.calls c).isSome
    -- 받은 값은 0부터 차례이고, 닫혔다고 하면 모두 받은 것이다
    | .copied h _ p vs => ∃ x, w.strs h = some x ∧ p / 16 = vs.length ∧ vs.length ≤ x.want.getD 0 ∧ (∃ k ≤ x.n, x.took ++ vs = upto k) ∧ (p % 16 = 1 → x.took ++ vs = upto x.n)
    | _ => False
  next w e := match e with
    | .call c _ [.int n] => { w with calls := set w.calls c (some n.toNat) }
    | .ret c [.stream h] => match w.calls c with
      | some n => { calls := set w.calls c none, strs := set w.strs h (some { n := n }) }
      | none => w
    | .read h n => match w.strs h with
      | some x => { w with strs := set w.strs h (some { x with want := some n }) }
      | none => w
    | .copied h _ p vs => match w.strs h with
      | some x => { w with strs := set w.strs h (some { x with took := x.took ++ vs, want := none, seen := decide (p % 16 = 1) }) }
      | none => w
    | .dropEnd h => { w with strs := set w.strs h none }
    | _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end CountEx
