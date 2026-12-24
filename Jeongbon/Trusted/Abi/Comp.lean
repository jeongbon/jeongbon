import Jeongbon.Trusted.Vocab
import Jeongbon.Trusted.Abi.Protocol

/-!
# 표준 어휘: 컴포넌트의 명세 (신뢰 대상, design.md 5절, 8.5)

컴포넌트를 상태가 있는 물건으로 보고, 바깥이 성분 export를 하나씩 부를 때 무엇을 내야 하는지를 성분 값(문자열, 목록, …)으로
적는 틀. 명세를 쓰는 사람은 `CompSpec` 하나만 채운다. 메모리, 포인터, `realloc`은 명세에 나오지 않는다.

검증 대상은 코어 모듈이고, 코어의 기록은 ABI 기계(`MStep`)가 읽는다. 읽으면서 두 가지를 따라간다: 기계의 상태와
명세의 단계(`Ph`). 한 기록을 읽는 길은 여럿일 수 있다.

- 가정(`CompHost`): 바깥이 내는 코어 사건은 Canonical ABI를 지키며 허락된 성분 입력을 하는 어떤 읽기에 들어맞는다.
- 주장(`CompOk`): 어떤 읽기에서도 성분의 출력(반환 값, trap)이 명세에 맞고, 코어가 낸 사건은 언제나 읽힌다.
-/

namespace Jeongbon.Abi
open Jeongbon.Wasm

structure CompSpec where
  /-- 성분의 경계: export와 코어 import의 뜻 -/
  iface : Iface
  A : Type
  init : A
  /-- 이 상태에서 이 인자로 불러도 되는가 (바깥이 지킬 것) -/
  req : A → String → List Val → Prop := fun _ _ _ => True
  /-- 이 결과가 맞는가 (컴포넌트가 지킬 것) -/
  ok : A → String → List Val → List Val → Prop
  next : A → String → List Val → List Val → A := fun a _ _ _ => a
  mayTrap : A → String → List Val → Prop := fun _ _ _ => False
  depth : Nat := 1000
  /-- 결정성 프로필 -/
  deterministic : Bool := false

/-- 명세의 단계 -/
inductive Ph (A : Type) where
  | fresh
  | boot
  | idle (a : A)
  /-- 성분 export 호출 `c`가 도는 중 -/
  | busy (c : Nat) (nm : String) (args : List Val) (a : A)
  /-- 허락된 trap으로 끝남 -/
  | over
  /-- 명세를 어겼다 -/
  | bad

namespace CompSpec
variable (C : CompSpec)

open Classical in
/-- 성분 사건 하나가 단계를 바꾸는 방식 -/
noncomputable def step : Ph C.A → CEvent → Ph C.A
  | q, .terminate => q
  | .fresh, .instantiate => .boot
  | .boot, .instantiated => .idle C.init
  | q, .instantiated => q
  | .idle a, .call c nm args => .busy c nm args a
  | .busy c nm args a, .ret c' rs => if c' = c ∧ C.ok a nm args rs then .idle (C.next a nm args rs) else .bad
  | .busy _ nm args a, .trap => if C.mayTrap a nm args then .over else .bad
  | _, _ => .bad

/-- 읽기의 상태: 명세의 단계와 ABI 기계 -/
structure Rd where
  q : Ph C.A
  m : Mach

/-- 바깥에 허락된 것. 바깥은 앞 호출이 다 끝난 뒤(post-return까지)에만 다음 성분 export를 부른다.
import가 없는 컴포넌트의 틀이라 그 밖의 성분 입력(취소, 스트림, import의 응답)은 없다. -/
def allow (q : Ph C.A) (m : Mach) (oe : Option Ev) (oc : Option CEvent) : Prop :=
  (∀ xs, oe = some (.instantiate xs) → xs = []) ∧
  match oc with
  | some .instantiate => match q with | .fresh => True | _ => False
  | some (.call _ nm args) => m.active = none ∧ match q with | .idle a => C.req a nm args | _ => False
  | some (.cancel _) | some (.importRet _ _) | some (.importCancelled _) | some (.newEnds _ _ _ _)
  | some (.newErrorContext _ _) | some (.write _ _) | some (.read _ _) | some (.cancelCopy _) | some (.dropEnd _)
  | some (.hostString _) => False
  | _ => True

/-- 읽기의 한 걸음 -/
def CStep (x : C.Rd) (oe : Option Ev) (y : C.Rd) : Prop :=
  ∃ oc, MStep C.iface x.m oe oc y.m ∧ C.allow x.q x.m oe oc ∧ y.q = (match oc with | some e => C.step x.q e | none => x.q)

/-- `x`에서 코어 기록 `h`를 읽으면 `y`에 이를 수 있다 -/
inductive Run : C.Rd → List Ev → C.Rd → Prop
  | nil (x : C.Rd) : Run x [] x
  | snoc {x y z : C.Rd} {h : List Ev} {oe : Option Ev} : Run x h y → C.CStep y oe z → Run x (h ++ oe.toList) z

def start : C.Rd := ⟨.fresh, initMach C.deterministic⟩

/-- 가정: 바깥의 사건은 언제나 어떤 읽기에 들어맞는다. -/
def CompHost (w : World Ev) : Prop := ∀ h ev, w.allows h ev → ∃ x, C.Run C.start (h ++ [ev]) x

/-- 코어 모듈이 내는 사건 -/
def fromCore : Ev → Prop
  | .ret _ _ | .trap _ _ | .exn _ _ _ | .importCall _ _ _ | .instantiated | .instantiateFailed _ => True
  | _ => False

/-- 주장: 어떤 읽기도 명세를 어기지 않고, 코어가 낸 사건은 언제나 읽힌다. -/
def CompOk (h : List Ev) : Prop :=
  (∀ x, C.Run C.start h x → x.q ≠ .bad) ∧
  ∀ h' ev, h = h' ++ [ev] → fromCore ev → ∀ x, C.Run C.start h' x → ∃ y, C.CStep x (some ev) y

end CompSpec

/-- 표준 명세: 컴포넌트 -/
def compSpec (C : CompSpec) (build : Build) (I : Impl) : Spec (sem I) where
  assumptions := [.locked fun e => C.CompHost e.world, .locked fun e => C.depth < e.engine.minDepth]
  claims := [.locked (Always C.CompOk), .locked NoDiverge]
  build := build

end Jeongbon.Abi
