import Jeongbon.Trusted.Vocab
import Jeongbon.Trusted.Wasm.Sem

/-!
# 표준 어휘: 차례로 부르는 모듈의 명세 (신뢰 대상, design.md 5절)

모듈을 상태가 있는 물건으로 보고, 바깥이 한 번에 하나씩 부를 때 무엇을 내야 하는지를 적는 틀.
명세를 쓰는 사람은 `SeqSpec` 하나만 채운다.

- `A`: 명세가 보는 상태(예: 장바구니에 든 것들). 구현의 메모리와는 상관없이 명세가 고른다.
- `req`: 이 상태에서 이 인자로 불러도 되는가 (바깥이 지킬 것).
- `ok`: 이 상태에서 부른 결과로 이 값이 맞는가 (모듈이 지킬 것).
- `next`: 그 호출 뒤의 상태.
- `mayTrap`: 이 상태에서 이 인자로 부르면 trap(panic)이 나도 되는가. 적지 않으면 trap은 허락되지 않는다.
- `depth`: 엔진이 적어도 이만큼의 호출 깊이를 보장한다고 가정한다. 이보다 깊이 부르는 코드는 스택 고갈로 trap할 수 있으므로
  `mayTrap`으로 허락한 경우가 아니면 증명되지 않는다.
- `reqAcc`, `okAcc`, `nextAcc`: 호출 사이에 바깥이 메모리 등에 직접 접근하는 일에 대한 같은 세 가지.
  적지 않으면 바깥은 접근하지 않는다.
-/

namespace Jeongbon.Wasm

structure SeqSpec where
  /-- 부를 수 있는 export 이름 -/
  names : List String
  A : Type
  init : A
  req : A → String → List val → Prop := fun _ _ _ => True
  ok : A → String → List val → List val → Prop
  next : A → String → List val → List val → A := fun a _ _ _ => a
  mayTrap : A → String → List val → Prop := fun _ _ _ => False
  depth : Nat := 1000
  reqAcc : A → Access → Prop := fun _ _ => False
  okAcc : A → Access → Prop := fun _ _ => True
  nextAcc : A → Access → A := fun a _ => a

/-- 스레드마다 기다리는 호출(이름, 인자): 호출이 들어오면 생기고, 반환·trap·예외로 끝나면 없어진다. -/
def pendStep (p : Nat → Option (String × List val)) : Ev → Nat → Option (String × List val)
  | .call t _ nm args => upd p t (some (nm, args))
  | .ret t _ => upd p t none
  | .trap t _ => upd p t none
  | .exn t _ _ => upd p t none
  | _ => p

def pending (h : List Ev) : Nat → Option (String × List val) := h.foldl pendStep (fun _ => none)

/-- 사건 하나가 명세의 상태를 바꾸는 방식: 반환과 직접 접근만 바꾼다. -/
def SeqSpec.step (S : SeqSpec) (p : Nat → Option (String × List val)) (a : S.A) : Ev → S.A
  | .ret t vs =>
    match p t with
    | some (nm, args) => S.next a nm args vs
    | none => a
  | .access _ x => S.nextAcc a x
  | _ => a

def SeqSpec.run (S : SeqSpec) : (Nat → Option (String × List val)) → S.A → List Ev → S.A
  | _, a, [] => a
  | p, a, e :: h => S.run (pendStep p e) (S.step p a e) h

/-- 기록 `h` 뒤의 명세 상태 -/
def SeqSpec.after (S : SeqSpec) (h : List Ev) : S.A := S.run (fun _ => none) S.init h

/-- 기록에 trap·잡히지 않은 예외가 없다 -/
def Clean (h : List Ev) : Prop := (∀ t k, Event.trap t k ∉ h) ∧ (∀ t a x, Event.exn t a x ∉ h)

/-- 가정: 바깥은 import 없이 한 번 인스턴스화하고, 기다리는 호출이 없고 trap이 난 적이 없을 때만
허락된 인자로 부르거나 허락된 접근을 하고, 언제든 끝낼 수 있다. -/
def SeqHost (S : SeqSpec) (w : World Ev) : Prop :=
  ∀ h ev, w.allows h ev →
    (ev = .instantiate [] ∧ ∀ ys, Event.instantiate ys ∉ h) ∨
    (∃ t i nm args, ev = .call t i nm args ∧ nm ∈ S.names ∧ (∀ u, pending h u = none) ∧ Clean h ∧
      S.req (S.after h) nm args) ∨
    (∃ t x, ev = .access t x ∧ Event.instantiated ∈ h ∧ (∀ u, pending h u = none) ∧ Clean h ∧
      S.reqAcc (S.after h) x) ∨
    ev = .terminate

/-- 주장: 모든 반환은 기다리던 호출의 맞는 결과이고, 모든 직접 접근은 맞는 값을 본다.
trap은 명세가 허락한 호출에서만 나고, 잡히지 않은 예외와 인스턴스화 실패는 없다. -/
def SeqOk (S : SeqSpec) (h : List Ev) : Prop :=
  (∀ k t vs, h[k]? = some (.ret t vs) →
    ∃ nm args, pending (h.take k) t = some (nm, args) ∧ S.ok (S.after (h.take k)) nm args vs) ∧
  (∀ k t x, h[k]? = some (.access t x) → S.okAcc (S.after (h.take k)) x) ∧
  (∀ k t x, h[k]? = some (.trap t x) →
    ∃ nm args, pending (h.take k) t = some (nm, args) ∧ S.mayTrap (S.after (h.take k)) nm args) ∧
  (∀ t a x, Event.exn t a x ∉ h) ∧ (∀ x, Event.instantiateFailed x ∉ h)

/-- 표준 명세: 바깥은 `SeqHost`를 지키고 엔진은 호출 깊이를 보장한다고 가정하고, `SeqOk`와 끝남을 주장한다. -/
def seqSpec (S : SeqSpec) (build : Build) (I : Impl) : Spec (sem I) where
  assumptions := [.locked fun e => SeqHost S e.world, .locked fun e => S.depth < e.engine.minDepth]
  claims := [.locked (Always (SeqOk S)), .locked NoDiverge]
  build := build

end Jeongbon.Wasm
