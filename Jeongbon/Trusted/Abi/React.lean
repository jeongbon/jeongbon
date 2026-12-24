import Jeongbon.Trusted.Vocab
import Jeongbon.Trusted.Wasm.Imp
import Jeongbon.Trusted.Abi.Protocol

/-!
# 표준 어휘: 바깥과 주고받는 컴포넌트의 명세 (신뢰 대상, design.md 5절, 8.5)

`CompSpec`은 export를 하나씩 부르는 컴포넌트만 말한다. 여기의 `RSpec`은 성분 사건(`CEvent`)마다의 약속으로 말해서
성분 import, 비동기 export, 취소, 스트림, 자원을 모두 같은 꼴로 다룬다. 명세를 쓰는 사람은 상태 `W` 하나와 세 가지를 적는다.

- `req w e`: 상태 `w`에서 바깥이 사건 `e`를 내도 되는가 (바깥이 지킬 것)
- `ok w e`: 상태 `w`에서 컴포넌트가 사건 `e`를 내도 되는가 (컴포넌트가 지킬 것)
- `next w e`: 그 뒤의 상태

나머지(코어 기록을 ABI 기계로 읽는 법, 가정과 주장의 꼴)는 `CompSpec`과 같다.
-/

namespace Jeongbon.Abi
open Jeongbon.Wasm

/-- 바깥이 내는 성분 사건 -/
def CEvent.outer : CEvent → Bool
  | .call _ _ _ | .cancel _ | .importRet _ _ | .importCancelled _ | .newEnds _ _ _ _ | .newErrorContext _ _
  | .write _ _ | .read _ _ | .cancelCopy _ | .dropEnd _ | .hostString _ => true
  | _ => false

structure RSpec where
  /-- 성분의 경계: export와 코어 import의 뜻 -/
  iface : Iface
  /-- 코어 import의 이름(`모듈.항목`)과 코어 타입 -/
  imports : List (String × List valtype × List valtype) := []
  W : Type
  init : W
  req : W → CEvent → Prop
  ok : W → CEvent → Prop
  next : W → CEvent → W
  depth : Nat := 1000
  /-- 결정성 프로필 -/
  deterministic : Bool := false

namespace RSpec

/-- 명세의 단계 -/
inductive Ph (W : Type) where
  | fresh
  | boot
  | up (w : W)
  /-- 허락된 trap으로 끝남 -/
  | over
  /-- 명세를 어겼다 -/
  | bad

variable (C : RSpec)

/-- 바깥이 인스턴스화 때 내놓는 것 -/
def provided : List HostExtern := C.imports.map fun (n, ps, rs) => .func n (ftype ps rs)

open Classical in
/-- 성분 사건 하나가 단계를 바꾸는 방식 -/
noncomputable def step : Ph C.W → CEvent → Ph C.W
  | q, .terminate => q
  | .fresh, .instantiate => .boot
  | .boot, .instantiated => .up C.init
  | q, .instantiated => q
  | .up w, .trap => if C.ok w .trap then .over else .bad
  | .up w, e => if e.outer = true ∨ C.ok w e then .up (C.next w e) else .bad
  | _, _ => .bad

/-- 읽기의 상태: 명세의 단계와 ABI 기계 -/
structure Rd where
  q : Ph C.W
  m : Mach

/-- 바깥에 허락된 것. 바깥은 컴포넌트의 코드가 하나도 돌고 있지 않을 때에만 컴포넌트의 코드를 돌리는 일,
곧 새 export 호출과 취소 요청을 한다 (기다리며 멈춘 비동기 호출은 있어도 된다). -/
def allow (q : Ph C.W) (m : Mach) (oe : Option Ev) (oc : Option CEvent) : Prop :=
  (∀ xs, oe = some (.instantiate xs) → xs = C.provided) ∧
  match oc with
  | some e =>
    (e = .instantiate → match q with | .fresh => True | _ => False) ∧
    ((∃ c nm args, e = .call c nm args) ∨ (∃ c, e = .cancel c) → m.active = none) ∧
    (e.outer = true → match q with | .up w => C.req w e | _ => False)
  | none => True

/-- 읽기의 한 걸음 -/
def CStep (x : C.Rd) (oe : Option Ev) (y : C.Rd) : Prop :=
  ∃ oc, MStep C.iface x.m oe oc y.m ∧ C.allow x.q x.m oe oc ∧ y.q = (match oc with | some e => C.step x.q e | none => x.q)

/-- `x`에서 코어 기록 `h`를 읽으면 `y`에 이를 수 있다 -/
inductive Run : C.Rd → List Ev → C.Rd → Prop
  | nil (x : C.Rd) : Run x [] x
  | snoc {x y z : C.Rd} {h : List Ev} {oe : Option Ev} : Run x h y → C.CStep y oe z → Run x (h ++ oe.toList) z

def start : C.Rd := ⟨.fresh, initMach C.deterministic⟩

/-- 가정: 바깥의 사건은 언제나 어떤 읽기에 들어맞는다. -/
def Host (w : World Ev) : Prop := ∀ h ev, w.allows h ev → ∃ x, C.Run C.start (h ++ [ev]) x

/-- 코어 모듈이 내는 사건 -/
def fromCore : Ev → Prop
  | .ret _ _ | .trap _ _ | .exn _ _ _ | .importCall _ _ _ | .instantiated | .instantiateFailed _ => True
  | _ => False

/-- 주장: 어떤 읽기도 명세를 어기지 않고, 코어가 낸 사건은 언제나 읽힌다. -/
def Ok (h : List Ev) : Prop :=
  (∀ x, C.Run C.start h x → x.q ≠ .bad) ∧
  ∀ h' ev, h = h' ++ [ev] → fromCore ev → ∀ x, C.Run C.start h' x → ∃ y, C.Run x [ev] y

end RSpec

/-- 표준 명세: 바깥과 주고받는 컴포넌트 -/
def reactSpec (C : RSpec) (build : Build) (I : Impl) : Spec (sem I) where
  assumptions := [.locked fun e => C.Host e.world, .locked fun e => C.depth < e.engine.minDepth]
  claims := [.locked (Always C.Ok), .locked NoDiverge]
  build := build

end Jeongbon.Abi
