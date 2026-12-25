import Jeongbon.Trusted.Wasm.Seq

/-!
# 표준 어휘: 여러 스레드가 함께 부르는 모듈의 명세 (신뢰 대상, design.md 5절)

여러 스레드가 겹쳐 불러도, 호출마다 "일어난 순간" 하나를 부름과 반환 사이에 잡아 한 줄로 세울 수 있고
그 줄이 차례로 부를 때의 명세를 따른다는 뜻(선형화 가능성). 명세를 쓰는 사람은 `ConcSpec` 하나만 채운다.

- `A`, `init`, `ok`, `next`: `SeqSpec`과 같다. 상태는 "일어난 순간"들의 줄을 따라간다.
- `req`: 이 인자로 불러도 되는가. 다른 스레드가 언제든 끼어들므로 상태에 기대지 않는다.
- `mayTrap`: 이 인자로 부르면 trap이 나도 되는가. 적지 않으면 trap은 허락되지 않는다.
- `depth`: 엔진이 보장한다고 가정하는 호출 깊이.
-/

namespace Jeongbon.Wasm

structure ConcSpec where
  /-- 부를 수 있는 export 이름 -/
  names : List String
  A : Type
  init : A
  req : String → List val → Prop := fun _ _ => True
  ok : A → String → List val → List val → Prop
  next : A → String → List val → List val → A := fun a _ _ _ => a
  mayTrap : String → List val → Prop := fun _ _ => False
  depth : Nat := 1000

/-- 스레드의 호출 상태: 쉼, 불렸고 아직 안 일어남, 일어났고 결과가 정해짐 -/
inductive CallSt where
  | idle
  | pend (nm : String) (args : List val)
  | done (vs : List val)

/-- 기록 `h`를 한 줄로 세울 수 있다: 상태 `a`와 스레드들의 호출 상태 `st`로 끝난다. -/
inductive LinRun (S : ConcSpec) : List Ev → S.A → (Nat → CallSt) → Prop
  | nil : LinRun S [] S.init (fun _ => .idle)
  | instantiate {h a st xs} : LinRun S h a st → LinRun S (h ++ [.instantiate xs]) a st
  | instantiated {h a st} : LinRun S h a st → LinRun S (h ++ [.instantiated]) a st
  | terminate {h a st} : LinRun S h a st → LinRun S (h ++ [.terminate]) a st
  | call {h a st t i nm args} : LinRun S h a st → st t = .idle →
      LinRun S (h ++ [.call t i nm args]) a (upd st t (.pend nm args))
  /-- 호출이 일어난 순간: 지금 상태에서 결과가 맞고, 상태가 다음으로 간다. 기록에는 보이지 않는다. -/
  | lin {h a st t nm args vs} : LinRun S h a st → st t = .pend nm args → S.ok a nm args vs →
      LinRun S h (S.next a nm args vs) (upd st t (.done vs))
  /-- 이미 일어난 호출이 정해진 결과를 돌려준다. -/
  | ret {h a st t vs} : LinRun S h a st → st t = .done vs → LinRun S (h ++ [.ret t vs]) a (upd st t .idle)
  /-- 아직 일어나지 않은 호출이 trap한다. 명세가 허락한 인자일 때만. -/
  | trap {h a st t nm args x} : LinRun S h a st → st t = .pend nm args → S.mayTrap nm args →
      LinRun S (h ++ [.trap t x]) a (upd st t .idle)

/-- 가정: 바깥은 import 없이 한 번 인스턴스화하고, 기다리는 호출이 없는 스레드마다 언제든 허락된 인자로
부를 수 있고, 언제든 끝낼 수 있다. 다른 스레드의 호출과 얼마든지 겹친다. -/
def ConcHost (S : ConcSpec) (w : World Ev) : Prop :=
  ∀ h ev, w.allows h ev →
    (ev = .instantiate [] ∧ ∀ ys, Event.instantiate ys ∉ h) ∨
    (∃ t i nm args, ev = .call t i nm args ∧ nm ∈ S.names ∧ pending h t = none ∧ S.req nm args) ∨
    ev = .terminate

/-- 주장: 기록을 한 줄로 세울 수 있다. 인스턴스화 실패, 잡히지 않은 예외는 없다(`LinRun`에 그 사건이 없다). -/
def ConcOk (S : ConcSpec) (h : List Ev) : Prop := ∃ a st, LinRun S h a st

/-- 주장: 더 나아갈 수 없어 끝난 실행에는 답을 못 받은 호출이 없다(교착이 없다). 바깥이 끝낸 실행은 뺀다. -/
def Answered (I : Impl) : Observable (sem I) → Prop :=
  fun os => ∀ o h, os o → o.beh = .finite h → Event.terminate ∈ h ∨ ∀ t, pending h t = none

/-- 표준 명세: 바깥은 `ConcHost`를 지키고, 엔진은 호출 깊이와 공정한 스케줄(계속 실행 가능한 스레드는 언젠가
실행된다)을 보장한다고 가정하고, `ConcOk`, 끝남, 교착 없음을 주장한다. -/
def concSpec (S : ConcSpec) (build : Build) (I : Impl) : Spec (sem I) where
  assumptions := [.locked fun e => ConcHost S e.world, .locked fun e => S.depth < e.engine.minDepth,
    .locked fun e => e.engine.fairness ≠ .none]
  claims := [.locked (Always (ConcOk S)), .locked NoDiverge, .locked (Answered I)]
  build := build

/-! ## 스레드마다 인스턴스를 따로 만드는 모듈

메모리 하나를 import하는 모듈이다. 첫 인스턴스화가 새 공유 메모리를 만들고, 그것이 끝난 뒤로는 어느 스레드든 같은
메모리(주소 0)를 주어 인스턴스를 더 만들 수 있다. 인스턴스 하나는 한 스레드만 부른다(전역 변수가 스레드의 것이다). -/

/-- 기록에서 인스턴스화한 횟수 -/
def instCount (h : List Ev) : Nat := h.countP fun | .instantiate _ => true | _ => false

/-- `i`번 인스턴스를 부른 호출이 trap한 적이 있다 -/
def Crashed (h : List Ev) (i : Nat) : Prop :=
  ∃ a t nm args b x d, h = a ++ .call t i nm args :: (b ++ .trap t x :: d) ∧ ∀ j nm' args', Event.call t j nm' args' ∉ b

/-- 가정: `mt` 꼴의 새 메모리로 한 번 인스턴스화하고, 그것이 끝난 뒤로는 그 메모리로 더 인스턴스화한다. `cap`이 `some n`이면
인스턴스를 모두 `n`개까지만 만든다(스레드마다 스택 자리를 갖는 모듈은 자리의 수가 정해져 있다). 기다리는 호출이 없는 스레드는
다른 스레드가 부른 적 없고 호출이 trap한 적 없는 인스턴스를 허락된 인자로 부를 수 있고, 언제든 끝낼 수 있다. -/
def InstHost (S : ConcSpec) (mt : memtype) (cap : Option Nat) (w : World Ev) : Prop :=
  ∀ h ev, w.allows h ev →
    (ev = .instantiate [.mem mt] ∧ ∀ ys, Event.instantiate ys ∉ h) ∨
    (ev = .instantiate [.addr (.MEM 0)] ∧ Event.instantiated ∈ h ∧ ∀ n, cap = some n → instCount h < n) ∨
    (∃ t i nm args, ev = .call t i nm args ∧ nm ∈ S.names ∧ pending h t = none ∧ S.req nm args ∧
      (∀ u nm' args', Event.call u i nm' args' ∈ h → u = t) ∧ ¬ Crashed h i) ∨
    ev = .terminate

/-- 표준 명세: 바깥이 `InstHost`를 지키는 것 말고는 `concSpec`과 같다. 상태 `A`는 모든 인스턴스가 함께 쓰는 하나다. -/
def instSpec (S : ConcSpec) (mt : memtype) (build : Build) (cap : Option Nat := none) (I : Impl) : Spec (sem I) :=
  { concSpec S build I with
    assumptions := [.locked fun e => InstHost S mt cap e.world, .locked fun e => S.depth < e.engine.minDepth,
      .locked fun e => e.engine.fairness ≠ .none] }

end Jeongbon.Wasm
