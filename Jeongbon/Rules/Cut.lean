import Jeongbon.Elab.Rules

/-!
# 루프 절단점 (무신뢰, design.md 8.8)

루프 머리의 상태를 매개변수 `x : α`로 묶는다: 상태 모양 `Z x`, 조건 `inv x`, 감소량 `μ x`.
처음 들어갈 때 `wp_loop_cut`으로 귀납을 걸고, 같은 머리로 돌아오면 귀납 가정 `ih`로 닫는다.
`α`는 기호 값들의 곱(`ℕ × ℕ × …`)이라 통합이 성분별로 된다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

/-- 절단점 힌트: 상태 모양, 조건, 감소량 -/
structure Cut (α : Type) where
  Z : α → state
  inv : α → Prop
  μ : α → Nat

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {R : Foot}

/-- 합류된 출구 사실. 정의로 감싸 `omega` 등이 경우 나누기를 하지 않게 한다(경로 폭발 방지).
검증 조건을 닫을 때 `JoinFact`를 펼친다. -/
def JoinFact (p : Prop) : Prop := p

theorem JoinFact.intro {p : Prop} (h : p) : JoinFact p := h
theorem JoinFact.elim {p : Prop} (h : JoinFact p) : p := h

/-- 엘라보레이터에 주는 절단점 힌트 (가정의 타입 안에 힌트 항을 담는다).
`k`는 루프 번호: 함수 본문에서 `loop`를 전위 순서로 센 것(0부터). 몸체가 같은 루프는 같은 번호다. -/
structure Hint {α : Type} (k : Nat) (c : Cut α) : Prop where
  mk ::

theorem wp_loop_cut {α : Type} (c : Cut α) {Φ : state → List instr → Prop} {V rest : List instr}
    {bt : blocktype} {body : List instr}
    (step : ∀ x, c.inv x → state.wf (c.Z x) →
      (∀ y, c.inv y → state.wf (c.Z y) → c.μ y < c.μ x → WPK R Φ (c.Z y) (V ++ [.LOOP bt body] ++ rest)) →
      WPK R Φ (c.Z x) (V ++ [.LOOP bt body] ++ rest))
    (x0 : α) (h0 : c.inv x0) {z : state} (hz : z = c.Z x0) (hw : state.wf z) :
    WPK R Φ z (V ++ [.LOOP bt body] ++ rest) := by
  subst hz
  induction h : c.μ x0 using Nat.strongRecOn generalizing x0 with
  | ind m ih =>
    exact step x0 h0 hw fun y hy hyw hlt => ih (c.μ y) (h ▸ hlt) y hy hyw rfl
end
end Jeongbon.Rules
