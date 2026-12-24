import Jeongbon.Trusted.Run

/-!
# 명세와 최종 정리 (신뢰 대상)

design.md 4절, 8.1.
-/

namespace Jeongbon

/-- 조항. `locked`는 구현 단계에서 바뀔 수 없고, `allow`는 사용자가 허락한 조항이다.
뜻은 같다: 둘 다 성립해야 한다. 잠금은 감사기가 해시로 강제한다. -/
inductive Clause (α : Type) where
  | locked (p : α)
  | allow (p : α)

def Clause.prop {α : Type} : Clause α → α
  | .locked p => p
  | .allow p => p

/-! ## 지시 (대조하지 않고 빌드가 따른다) -/

inductive Lang where
  | rust (version : String)
  | c (version : String)
  | other (name version : String)

structure Dep where
  name : String
  version : String
  /-- 증명된 부품이면 그 바이너리와 증명서의 해시 -/
  hash : String := ""

structure Build where
  lang : Lang
  deps : List Dep := []
  files : List String := []

/-! ## 명세 -/

/-- 명세. 가정은 환경에 대한 술어, 주장은 관측에 대한 술어다. -/
structure Spec (S : Sem) where
  assumptions : List (Clause (Env S → Prop))
  claims : List (Clause (Observable S → Prop))
  build : Build

/-- 최종 정리의 문장 (4절).
- 바이트가 모듈로 디코드된다. 디코드는 관계이므로, 디코드되는 모든 모듈에 대해 아래가 성립해야 한다.
- 그 모듈은 검증을 통과한다.
- 가정을 모두 만족하고, 그 안에서 모듈의 관측이 비지 않는 환경이 있다.
  (가정끼리 모순이거나, 가정이 모듈의 모든 실행을 지워 버리면 증명할 수 없다.)
- 가정을 모두 만족하는 모든 환경에서, 관측은 모든 주장을 만족한다. -/
def Verified (S : Sem) (b : Bytes) (s : Spec S) : Prop :=
  (∃ m, S.decode (Bytes.toList b) m) ∧
  ∀ m, S.decode (Bytes.toList b) m → S.valid m ∧
    (∃ e, (∀ a ∈ s.assumptions, a.prop e) ∧ ∃ o, observe S m e o) ∧
    ∀ e, (∀ a ∈ s.assumptions, a.prop e) → ∀ c ∈ s.claims, c.prop (observe S m e)

end Jeongbon
