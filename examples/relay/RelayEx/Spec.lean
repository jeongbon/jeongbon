import Jeongbon.Trusted.Abi.React

/-!
# relay 예제의 명세 (신뢰 대상)

비동기 컴포넌트. import는 `svc.ask: async func(u32) -> u32`, export는 `run: async func(x: u32) -> u32`이다.
`run(x)`는 `ask(x)`를 꼭 한 번 부르고, 답 `y`가 오면 `x + y`를 2^32로 나눈 나머지로 돌려준다.
답이 늦으면 스레드를 붙들지 않고 콜백으로 기다린다. 바깥은 `run`의 결과가 나오기 전에 `run`을 다시 부르지 않는다.
-/

namespace RelayEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def lifted : Canon := { cx := { direction := .lift, async_ := true, callback := true }, callback := some "[callback][async-lift]run" }
def lowered : Canon := { cx := { direction := .lower, async_ := true } }
def askT : FuncType := ⟨[.u32], [.u32], true⟩
def run : Export where
  core := "[async-lift]run"
  ft := ⟨[.u32], [.u32], true⟩
  canon := lifted

/-- 코어 import: 이름, 코어 타입, 뜻 -/
def imps : List (String × (List valtype × List valtype) × Import) := [
  ("svc.[async-lower]ask", ([.I32, .I32], [.I32]), .func "ask" askT lowered),
  ("[export]$root.[task-return]run", ([.I32], []), .taskReturn [.u32] lifted),
  ("$root.[context-set-0]", ([.I32], []), .contextSet 0),
  ("$root.[waitable-set-new]", ([], [.I32]), .waitableSetNew),
  ("$root.[waitable-join]", ([.I32, .I32], []), .waitableJoin),
  ("$root.[subtask-drop]", ([.I32], []), .subtaskDrop),
  ("$root.[waitable-set-drop]", ([.I32], []), .waitableSetDrop),
  ("$root.[context-get-0]", ([], [.I32]), .contextGet .i32 0)]

inductive Ph where
  /-- 쉰다 -/
  | idle
  /-- `run(x)`가 불렸다 (호출 `c`) -/
  | called (c x : Nat)
  /-- `ask(x)`의 답(하위 호출 `o`)을 기다린다 -/
  | asked (c x o : Nat)
  /-- 답 `y`가 왔다 -/
  | got (c x y : Nat)

def prog : RSpec where
  iface := { exports := fun nm => if nm = "run" then some run else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := Ph
  init := .idle
  req w e := match e with
    | .call _ nm _ => nm = "run" ∧ w = .idle
    | .importRet o _ => ∃ c x, w = .asked c x o
    | _ => False
  ok w e := match e with
    | .importCall _ nm args => nm = "ask" ∧ ∃ c x : Nat, w = .called c x ∧ args = [.int x]
    | .ret c rs => ∃ x y : Nat, w = .got c x y ∧ rs = [.int ((x + y) % 2 ^ 32 : Nat)]
    | _ => False
  next w e := match e, w with
    | .call c _ [.int x], _ => .called c x.toNat
    | .importCall o _ _, .called c x => .asked c x o
    | .importRet _ [.int y], .asked c x _ => .got c x y.toNat
    | .ret _ _, _ => .idle
    | _, _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end RelayEx
