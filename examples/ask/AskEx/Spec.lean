import Jeongbon.Trusted.Abi.React

/-!
# ask 예제의 명세 (신뢰 대상)

비동기 컴포넌트. export는 `ask: async func(q: future<u32>) -> future<u32>` 하나이다.
`ask(q)`는 퓨처 하나를 바로 돌려준다. `q`에 값 `x`가 오면 그 퓨처로 `2x + 1`을 (2^32로 나눈 나머지) 건네고, `q`가 값 없이 닫히면 0을 건넨다.
바깥은 퓨처를 몇 개든 만들고, 언제든 여러 번 겹쳐 부를 수 있다. 쓰기와 읽기를 취소하고, 받은 퓨처를 도중에 버릴 수 있다.
제가 만든 퓨처의 읽는 끝은 `ask`에 건네기만 하고, `ask`가 돌려준 끝은 되돌려 건네지 않는다.
핸들 표는 유한하므로, 지금까지 6천만 번 넘게 불렀으면 trap할 수 있다.
-/

namespace AskEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def lifted : Canon := { cx := { direction := .lift, async_ := true, callback := true }, callback := some "[callback][async-lift]ask" }
def reads : Canon := { cx := { direction := .lower, async_ := true } }
def writes : Canon := { cx := { direction := .lift, async_ := true } }
def readsW : Canon := { cx := { direction := .lower } }
def writesW : Canon := { cx := { direction := .lift } }
def ask : Export where
  core := "[async-lift]ask"
  ft := ⟨[.future (some .u32)], [.future (some .u32)], true⟩
  canon := lifted

/-- 코어 import: 이름, 코어 타입, 뜻 -/
def imps : List (String × (List valtype × List valtype) × Import) := [
  ("$root.[waitable-set-new]", ([], [.I32]), .waitableSetNew),
  ("$root.[waitable-set-drop]", ([.I32], []), .waitableSetDrop),
  ("$root.[waitable-join]", ([.I32, .I32], []), .waitableJoin),
  ("$root.[context-get-0]", ([], [.I32]), .contextGet .i32 0),
  ("$root.[context-set-0]", ([.I32], []), .contextSet 0),
  ("[export]$root.[future-new-1]ask", ([], [.I64]), .endsNew false (some .u32)),
  ("[export]$root.[task-return]ask", ([.I32], []), .taskReturn [.future (some .u32)] lifted),
  ("[export]$root.[async-lower][future-read-0]ask", ([.I32, .I32], [.I32]), .copy false true (some .u32) reads),
  ("[export]$root.[async-lower][future-write-1]ask", ([.I32, .I32], [.I32]), .copy false false (some .u32) writes),
  ("[export]$root.[future-read-0]ask", ([.I32, .I32], [.I32]), .copy false true (some .u32) readsW),
  ("[export]$root.[future-write-1]ask", ([.I32, .I32], [.I32]), .copy false false (some .u32) writesW),
  ("[export]$root.[future-drop-readable-0]ask", ([.I32], []), .dropEnd false true (some .u32)),
  ("[export]$root.[future-drop-writable-1]ask", ([.I32], []), .dropEnd false false (some .u32))]

/-- 바깥이 만들어 쓰는 퓨처 하나 -/
structure In where
  /-- 읽는 끝 -/
  rd : Nat
  /-- 건너간 값 -/
  done : Option Val := none
  /-- 바깥이 지금 쓰는 값 -/
  cur : Option Val := none
  /-- 바깥이 쓰는 끝을 닫았다 -/
  closed : Bool := false

/-- `ask(q)`가 돌려준 퓨처 하나 -/
structure Out where
  q : Nat
  /-- 바깥이 받은 값 -/
  took : Option Val := none
  /-- 바깥이 읽는 중 -/
  want : Bool := false

structure St where
  /-- 지금까지의 호출마다: 건넨 읽는 끝과, 퓨처를 돌려받았는가 -/
  calls : Nat → Option (Nat × Bool) := fun _ => none
  /-- 바깥이 만든 퓨처 (쓰는 끝의 번호로) -/
  ins : Nat → Option In := fun _ => none
  /-- 바깥이 돌려받은 퓨처 (읽는 끝의 번호로) -/
  outs : Nat → Option Out := fun _ => none

def set {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

/-- `x`에 대한 답 -/
def ans : Val → Val
  | .int i => .int ((i.toNat * 2 + 1) % 2 ^ 32 : Nat)
  | v => v

/-- 건넨 퓨처가 `x`일 때 `v`로 답해도 된다 -/
def Right (x : In) (v : Val) : Prop := (∃ u, (x.done = some u ∨ x.cur = some u) ∧ v = ans u) ∨ (x.closed = true ∧ x.done = none ∧ v = .int 0)

def prog : RSpec where
  iface := { exports := fun nm => if nm = "ask" then some ask else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := St
  init := {}
  req w e := match e with
    | .newEnds s t _ _ => s = false ∧ t = some .u32
    | .call _ nm [.future o] => nm = "ask" ∧ w.outs o = none
    | .write e _ => (w.ins e).isSome
    | .read h _ => (w.outs h).isSome
    | .cancelCopy e | .dropEnd e => (w.ins e).isSome ∨ (w.outs e).isSome
    | _ => False
  ok w e := match e with
    | .trap => ∃ l : List Nat, l.Nodup ∧ (∀ c ∈ l, (w.calls c).isSome) ∧ 60000000 ≤ l.length
    | .ret c [.future _] => ∃ o, w.calls c = some (o, false)
    -- 건네받은 값은 부를 때 준 퓨처에 맞는 답이다. 값 없이 끝나는 것은 바깥이 취소했을 때뿐이다
    | .copied e _ p vs => ∀ y, w.outs e = some y → (p = 2 ∧ vs = []) ∨ (p = 0 ∧ y.want = true ∧ ∃ v i x, vs = [v] ∧ w.ins i = some x ∧ x.rd = y.q ∧ Right x v)
    | _ => False
  next w e := match e with
    | .newEnds _ _ a b => { w with ins := set w.ins b (some { rd := a }) }
    | .call c _ [.future o] => { w with calls := set w.calls c (some (o, false)) }
    | .ret c [.future h] => match w.calls c with
      | some (o, _) => { w with calls := set w.calls c (some (o, true)), outs := set w.outs h (some { q := o }) }
      | none => w
    | .write e [v] => match w.ins e with
      | some x => { w with ins := set w.ins e (some { x with cur := some v }) }
      | none => w
    | .read h _ => match w.outs h with
      | some y => { w with outs := set w.outs h (some { y with want := true }) }
      | none => w
    | .copied e _ p vs => match w.ins e, w.outs e with
      | some x, _ => { w with ins := set w.ins e (some (if p = 0 then { x with done := x.cur, cur := none } else { x with cur := none })) }
      | none, some y => { w with outs := set w.outs e (some { y with took := if p = 0 then vs.head? else y.took, want := false }) }
      | none, none => w
    | .dropEnd e => match w.ins e with
      | some x => { w with ins := set w.ins e (some { x with closed := true }) }
      | none => { w with outs := set w.outs e none }
    | _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end AskEx
