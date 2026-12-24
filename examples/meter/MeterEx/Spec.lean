import Jeongbon.Trusted.Abi.React

/-!
# meter 예제의 명세 (신뢰 대상)

상태와 import가 있는 컴포넌트. import는 `clock.now: func() -> u32`, export는 `tick: func() -> u32`이다.
`tick`은 `now`를 꼭 한 번 부르고, 그 답에서 지난번 `tick` 때의 답(처음에는 0)을 뺀 값을 2^32로 나눈 나머지로 돌려준다.
바깥은 `tick`이 도는 동안 `tick`을 다시 부르지 않는다.
-/

namespace MeterEx
open Jeongbon Jeongbon.Wasm Jeongbon.Abi

def canon : Canon := { cx := { direction := .lift } }
def nowT : FuncType := ⟨[], [.u32], false⟩
def tick : Export where
  core := "tick"
  ft := ⟨[], [.u32], false⟩
  canon := canon

inductive Ph where
  /-- 쉰다 -/
  | idle
  /-- `tick`이 불렸다 (호출 `c`) -/
  | called (c : Nat)
  /-- `now`의 답(하위 호출 `o`)을 기다린다 -/
  | asked (c o : Nat)
  /-- `now`가 `t`를 돌려주었다 -/
  | got (c t : Nat)

structure St where
  /-- 지난번 답 -/
  last : Nat := 0
  ph : Ph := .idle

def prog : RSpec where
  iface := { exports := fun nm => if nm = "tick" then some tick else none, imports := fun nm => if nm = "clock.now" then some (.func "now" nowT canon) else none }
  imports := [("clock.now", [], [.I32])]
  W := St
  init := {}
  req w e := match e with
    | .call _ nm _ => nm = "tick" ∧ w.ph = .idle
    | .importRet o _ => ∃ c, w.ph = .asked c o
    | _ => False
  ok w e := match e with
    | .importCall _ nm _ => nm = "now" ∧ ∃ c, w.ph = .called c
    | .ret c rs => ∃ t : Nat, w.ph = .got c t ∧ rs = [.int (((t : Int) - w.last) % 2 ^ 32)]
    | _ => False
  next w e := match e, w.ph with
    | .call c _ _, _ => { w with ph := .called c }
    | .importCall o _ _, .called c => { w with ph := .asked c o }
    | .importRet _ [.int t], .asked c _ => { w with ph := .got c t.toNat }
    | .ret _ _, .got _ t => { last := t, ph := .idle }
    | _, _ => w

def spec := reactSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end MeterEx
