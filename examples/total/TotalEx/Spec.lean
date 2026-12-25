import Jeongbon.Trusted.Abi.React

/-!
# total 예제의 명세 (신뢰 대상)

비동기 컴포넌트. export는 `total: async func(xs: stream<u32>) -> u32` 하나이다.
`total(xs)`는 바깥이 스트림을 닫을 때까지 읽고, 건네받은 값을 모두 더해 2^32로 나눈 나머지를 돌려준다.
바깥은 스트림을 몇 개든 만들고, 언제든 여러 번 겹쳐 부를 수 있다. 몇 개씩이든, 몇 번이든, 부르기 전이든 뒤든 쓸 수 있고, 쓰기를 취소할 수도 있다.
읽는 끝은 `total`에 건네기만 한다.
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
  /-- 읽는 끝 -/
  rd : Nat
  /-- 건너온 값 -/
  done : List Val := []
  /-- 바깥이 지금 쓰는 값 -/
  cur : Option (List Val) := none
  /-- 바깥이 쓰는 끝을 닫았다 -/
  closed : Bool := false

structure St where
  /-- 아직 답하지 않은 호출과 거기 건넨 읽는 끝 -/
  calls : Nat → Option Nat := fun _ => none
  /-- 바깥이 만든 스트림 (쓰는 끝의 번호로) -/
  strs : Nat → Option Str := fun _ => none

def set {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

def int : Val → Nat
  | .int i => i.toNat
  | _ => 0
def sum (vs : List Val) : Nat := (vs.map int).sum

def prog : RSpec where
  iface := { exports := fun nm => if nm = "total" then some total else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := St
  init := {}
  req w e := match e with
    | .newEnds s t _ _ => s = true ∧ t = some .u32
    | .call _ nm _ => nm = "total"
    | .write e _ | .cancelCopy e | .dropEnd e => (w.strs e).isSome
    | _ => False
  ok w e := match e with
    -- 쓴 것보다 많이 건너갔다고 하지 않는다
    | .copied e _ p _ => ∀ x, w.strs e = some x → p / 16 ≤ (x.cur.getD []).length
    -- 건네받은 스트림이 닫혔고, 답은 거기 쓴 값 전부의 합이다
    | .ret c rs => ∃ o e x, w.calls c = some o ∧ w.strs e = some x ∧ x.rd = o ∧ x.closed = true ∧ rs = [.int (sum x.done % 2 ^ 32 : Nat)]
    | _ => False
  next w e := match e with
    | .newEnds _ _ a b => { w with strs := set w.strs b (some { rd := a }) }
    | .call c _ [.stream o] => { w with calls := set w.calls c (some o) }
    | .write e vs => match w.strs e with
      | some x => { w with strs := set w.strs e (some { x with cur := some vs }) }
      | none => w
    | .copied e _ p _ => match w.strs e with
      | some x => { w with strs := set w.strs e (some { x with done := x.done ++ (x.cur.getD []).take (p / 16), cur := none }) }
      | none => w
    | .dropEnd e => match w.strs e with
      | some x => { w with strs := set w.strs e (some { x with closed := true }) }
      | none => w
    | .ret c _ => { w with calls := set w.calls c none }
    | _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end TotalEx
