import Lean
/-!
# `kernel_rfl`: 커널 계산으로 닫는 등식

`a = b`를 `Eq.refl a` 하나로 닫되, 확인은 엘라보레이터가 아니라 커널이 한다.
엘라보레이터의 `rfl`은 정초 재귀(well-founded recursion)로 정의된 함수(디코더 등)를
펼치지 않지만, 커널은 펼친다. 쓰는 공리는 없다(`Eq.refl`뿐).
-/
open Lean Meta Elab Tactic

elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, a, _) := t.eq? | throwError "kernel_rfl: 등식이 아니다"
  if t.hasMVar || t.hasFVar then throwError "kernel_rfl: 닫힌 등식이어야 한다"
  let u ← getLevel ty
  let pf := mkApp2 (mkConst ``Eq.refl [u]) ty a
  let n ← mkAuxLemma [] t pf (cache := false)
  g.assign (mkConst n)
  replaceMainGoal []
