import Jeongbon.Trusted.Abi.React

/-!
# crew 예제의 명세 (신뢰 대상)

스레드를 쓰는 비동기 컴포넌트. export는 `run: async func(x: u32) -> u32`이고, `x * x`를 2^32로 나눈 나머지를 돌려준다.
계산은 `thread.new-indirect`로 만든 스레드가 하고, 부른 스레드는 멈춰 서서 기다린다 (콜백을 쓰지 않는 "stackful" 꼴).
어떤 경우에도 trap하지 않는다. 바깥은 `run`의 결과가 나오기 전에 `run`을 다시 부르지 않는다.
-/

namespace CrewEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def lifted : Canon := { cx := { direction := .lift, async_ := true } }
def run : Export where
  core := "[async-lift-stackful]run"
  ft := ⟨[.u32], [.u32], true⟩
  canon := lifted

/-- 코어 import: 이름, 코어 타입, 뜻 -/
def imps : List (String × (List valtype × List valtype) × Import) := [
  ("$root.[thread-index]", ([], [.I32]), .threadIndex),
  ("$root.[thread-new-indirect-v0]", ([.I32, .I32], [.I32]), .threadNewIndirect 0 false),
  ("$root.[thread-suspend-then-resume]", ([.I32], [.I32]), .threadSuspendThenResume),
  ("[export]$root.[task-return]run", ([.I32], []), .taskReturn [.u32] lifted),
  ("$root.[thread-resume-later]", ([.I32], []), .threadResumeLater)]

inductive Ph where
  /-- 쉰다 -/
  | idle
  /-- `run(x)`가 불렸다 (호출 `c`) -/
  | called (c x : Nat)

def prog : RSpec where
  iface := { exports := fun nm => if nm = "run" then some run else none, imports := fun nm => (imps.find? (·.1 == nm)).map (·.2.2) }
  imports := imps.map fun i => (i.1, i.2.1.1, i.2.1.2)
  W := Ph
  init := .idle
  req w e := match e with
    | .call _ nm _ => nm = "run" ∧ w = .idle
    | _ => False
  ok w e := match e with
    | .ret c rs => ∃ x : Nat, w = .called c x ∧ rs = [.int (x * x % 2 ^ 32 : Nat)]
    | _ => False
  next w e := match e, w with
    | .call c _ [.int x], _ => .called c x.toNat
    | .ret _ _, _ => .idle
    | _, _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "build.rs", "Cargo.toml", "Cargo.lock"] }

end CrewEx
