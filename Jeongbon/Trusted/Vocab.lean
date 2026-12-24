import Jeongbon.Trusted.Spec

/-!
# 표준 어휘 (신뢰 대상, design.md 5절)

명세가 주장을 쓸 때 쓰는 기본 낱말. 명세의 뜻이 이 정의에 기대므로 신뢰 대상이다.
- 안전성 주장은 기록의 유한한 앞부분에 대한 술어로 쓴다(`Always`).
- 끝남은 `NoDiverge`로 쓴다.
-/

namespace Jeongbon

/-- `t`는 결말 `b`의 기록의 유한한 앞부분이다. -/
def Behavior.Prefix {E : Type} : Behavior E → List E → Prop
  | .finite l, t => t <+: l
  | .silent l, t => t <+: l
  | .reacts f, t => ∃ n, t = (List.range n).map f

/-- 안전성 주장: 가능한 모든 관측에서 기록의 모든 유한한 앞부분이 `Q`를 만족한다. -/
def Always {S : Sem} (Q : List S.Ev → Prop) : Observable S → Prop :=
  fun os => ∀ o, os o → ∀ t, o.beh.Prefix t → Q t

/-- 끝없이 혼자 돌지 않는다: 어떤 실행도 외부 사건 없이 영원히 이어지지 않는다. -/
def NoDiverge {S : Sem} : Observable S → Prop :=
  fun os => ∀ o, os o → ∀ t, o.beh ≠ .silent t

end Jeongbon
