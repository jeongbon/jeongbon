import Jeongbon.Trusted.Abi.React

/-!
# double 예제의 명세 (신뢰 대상)

비동기 컴포넌트. export는 `double: async func(xs: stream<u32>) -> stream<u32>` 하나이다.
`double(xs)`는 스트림 하나를 돌려주고, `xs`로 받은 값을 받는 대로 두 배 하여 (2^32로 나눈 나머지) 차례로 흘려 보낸다.
돌려준 스트림이 닫히면 `xs`도 닫혔고, 거기 쓴 값이 모두 두 배로 나간 뒤이다.
바깥은 스트림을 몇 개든 만들고, 언제든 여러 번 겹쳐 부를 수 있다. 쓰기와 읽기를 몇 개씩이든 하고, 취소하고, 받던 스트림을 도중에 버릴 수 있다.
제가 만든 스트림의 읽는 끝은 `double`에 건네기만 하고, `double`이 돌려준 끝은 되돌려 건네지 않는다.
-/

namespace DoubleEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def lifted : Canon := { cx := { direction := .lift, async_ := true, callback := true }, callback := some "[callback][async-lift]double" }
def reads : Canon := { cx := { direction := .lower } }
def writes : Canon := { cx := { direction := .lift } }
def double : Export where
  core := "[async-lift]double"
  ft := ⟨[.stream (some .u32)], [.stream (some .u32)], true⟩
  canon := lifted

/-- 코어 import: 이름, 코어 타입, 뜻 -/
def imps : List (String × (List valtype × List valtype) × Import) := [
  ("[export]$root.[stream-read-0]double", ([.I32, .I32, .I32], [.I32]), .copy true true (some .u32) reads),
  ("[export]$root.[stream-drop-readable-0]double", ([.I32], []), .dropEnd true true (some .u32)),
  ("[export]$root.[stream-new-1]double", ([], [.I64]), .endsNew true (some .u32)),
  ("[export]$root.[stream-write-1]double", ([.I32, .I32, .I32], [.I32]), .copy true false (some .u32) writes),
  ("[export]$root.[stream-drop-writable-1]double", ([.I32], []), .dropEnd true false (some .u32)),
  ("[export]$root.[task-return]double", ([.I32], []), .taskReturn [.stream (some .u32)] lifted)]

/-- 바깥이 만들어 쓰는 스트림 하나 -/
structure In where
  /-- 읽는 끝 -/
  rd : Nat
  /-- 건너온 값 -/
  done : List Val := []
  /-- 바깥이 지금 쓰는 값 -/
  cur : Option (List Val) := none
  /-- 바깥이 쓰는 끝을 닫았다 -/
  closed : Bool := false

/-- `double(xs)`가 돌려준 스트림 하나 -/
structure Out where
  xs : Nat
  /-- 바깥이 받은 값 -/
  took : List Val := []
  /-- 바깥이 지금 읽으려는 개수 -/
  want : Option Nat := none
  /-- 바깥이 닫힌 것을 보았다 -/
  seen : Bool := false

structure St where
  /-- 아직 스트림을 돌려받지 못한 호출과 거기 건넨 읽는 끝 -/
  calls : Nat → Option Nat := fun _ => none
  /-- 바깥이 만든 스트림 (쓰는 끝의 번호로) -/
  ins : Nat → Option In := fun _ => none
  /-- 바깥이 돌려받은 스트림 (읽는 끝의 번호로) -/
  outs : Nat → Option Out := fun _ => none

def set {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

def dbl : Val → Val
  | .int i => .int (i.toNat * 2 % 2 ^ 32 : Nat)
  | v => v

def prog : RSpec where
  iface := { exports := fun nm => if nm = "double" then some double else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := St
  init := {}
  req w e := match e with
    | .newEnds s t _ _ => s = true ∧ t = some .u32
    | .call _ nm [.stream o] => nm = "double" ∧ w.outs o = none
    | .write e _ => (w.ins e).isSome
    | .read h _ => (w.outs h).isSome
    | .cancelCopy e | .dropEnd e => (w.ins e).isSome ∨ (w.outs e).isSome
    | _ => False
  ok w e := match e with
    | .ret c [.stream _] => (w.calls c).isSome
    | .copied e _ p vs =>
      -- 쓴 것보다 많이 건너갔다고 하지 않는다
      (∀ x, w.ins e = some x → p / 16 ≤ (x.cur.getD []).length) ∧
      -- 받은 값은 건네준 스트림에 쓴 값의 두 배이고, 닫혔다고 하면 그 스트림이 닫혔고 모두 받은 것이다
      ∀ y, w.outs e = some y → p / 16 = vs.length ∧ vs.length ≤ y.want.getD 0 ∧ ∃ i x, w.ins i = some x ∧ x.rd = y.xs ∧
        y.took ++ vs <+: (x.done ++ x.cur.getD []).map dbl ∧ (p % 16 = 1 → x.closed = true ∧ y.took ++ vs = x.done.map dbl)
    | _ => False
  next w e := match e with
    | .newEnds _ _ a b => { w with ins := set w.ins b (some { rd := a }) }
    | .call c _ [.stream o] => { w with calls := set w.calls c (some o) }
    | .ret c [.stream h] => match w.calls c with
      | some o => { w with calls := set w.calls c none, outs := set w.outs h (some { xs := o }) }
      | none => w
    | .write e vs => match w.ins e with
      | some x => { w with ins := set w.ins e (some { x with cur := some vs }) }
      | none => w
    | .read h n => match w.outs h with
      | some y => { w with outs := set w.outs h (some { y with want := some n }) }
      | none => w
    | .copied e _ p vs => match w.ins e, w.outs e with
      | some x, _ => { w with ins := set w.ins e (some { x with done := x.done ++ (x.cur.getD []).take (p / 16), cur := none }) }
      | none, some y => { w with outs := set w.outs e (some { y with took := y.took ++ vs, want := none, seen := decide (p % 16 = 1) }) }
      | none, none => w
    | .dropEnd e => match w.ins e with
      | some x => { w with ins := set w.ins e (some { x with closed := true }) }
      | none => { w with outs := set w.outs e none }
    | _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end DoubleEx
