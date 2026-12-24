import Jeongbon.Logic.Run
import Jeongbon.Logic.Prog

/-!
# 의무 관측을 자원 열에서 읽기 (무신뢰, design.md 8.7)

자원 `Res`에 의무 묶음의 관측 `obs r o`("자원 `r`이 의무 `o`를 쥔다")가 있다.
`run_res`가 주는 자원 열 `rsq`에서 쥔 주인을 `holdOf`로 읽는다.
상태 해석이 "한 의무를 쥔 주인은 하나"를 지키면, 2층의 `holdStab`(쥔 의무는 쥔 주인의 스텝으로만
옮겨짐)이 자원 열의 성질("스텝은 그 주인의 자원만 바꾼다")에서 바로 나온다(`holdStab_of_run`).
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm

variable {Res O : Type} (obs : Res → O → Prop)

/-- 시각 `k`에 의무 `o`를 쥔 주인 -/
noncomputable def holdOf (rsq : Nat → Option Nat → Res) (o : O) (k : Nat) : Option (Option Nat) :=
  open Classical in
  if h : ∃ u, obs (rsq k u) o then some (Classical.choose h) else none

variable {obs}

theorem holdOf_some {rsq : Nat → Option Nat → Res} {o : O} {k : Nat} {u : Option Nat}
    (huniq : ∀ u u', obs (rsq k u) o → obs (rsq k u') o → u = u') (h : obs (rsq k u) o) :
    holdOf obs rsq o k = some u := by
  unfold holdOf
  have hex : ∃ u, obs (rsq k u) o := ⟨u, h⟩
  rw [dif_pos hex]
  exact congrArg some (huniq _ _ (Classical.choose_spec hex) h)

theorem holdOf_obs {rsq : Nat → Option Nat → Res} {o : O} {k : Nat} {u : Option Nat}
    (h : holdOf obs rsq o k = some u) : obs (rsq k u) o := by
  unfold holdOf at h
  split at h
  · rename_i hex; cases h; exact Classical.choose_spec hex
  · cases h

/-- **쥔 의무는 쥔 주인의 스텝으로만 옮겨진다** -/
theorem holdStab_of_run {rsq : Nat → Option Nat → Res} {step : Nat → Option Nat}
    (hframe : ∀ k u, u ≠ step k → rsq (k + 1) u = rsq k u)
    (huniq : ∀ k o u u', obs (rsq k u) o → obs (rsq k u') o → u = u') :
    ∀ o T k, holdOf obs rsq o k = some T → step k ≠ T → holdOf obs rsq o (k + 1) = some T := by
  intro o T k h hne
  have h1 := holdOf_obs h
  apply holdOf_some (huniq (k + 1) o)
  rw [hframe k T (Ne.symm hne)]; exact h1

/-- 스텝 `k`의 주인 -/
def stepOwner (acts : Nat → Option (Actor × WAct)) (k : Nat) : Option Nat :=
  match acts k with
  | some (α, x) => owner α x
  | none => none

/-- `run_res`의 틀 성질을 `holdStab_of_run`의 꼴로 -/
theorem frame_of_run {acts : Nat → Option (Actor × WAct)} {rsq : Nat → Option Nat → Res}
    (hsteps : ∀ k, ∃ α x, acts k = some (α, x))
    (hr : ∀ k α x, acts k = some (α, x) → ∀ u, u ≠ owner α x → rsq (k + 1) u = rsq k u) :
    ∀ k u, u ≠ stepOwner acts k → rsq (k + 1) u = rsq k u := by
  intro k u hu
  obtain ⟨α, x, hk⟩ := hsteps k
  exact hr k α x hk u (by simpa [stepOwner, hk] using hu)

end Jeongbon.Logic.Conc
