import Jeongbon.Check.Generic

/-!
# 반례 정리: 장난감 의미론 (8.1)

스레드 하나짜리 장난감 의미론을 끼워, 결말 정의의 구멍이 막혀 있음을 확인한다.

- `stuck`을 부르면 스레드가 영원히 막힌다 (교착).
- `spin`을 부르면 스레드가 끝없이 돈다.
- 호스트는 언제든 인스턴스를 종료할 수 있다.
-/

namespace Jeongbon.Check.Toy

open Jeongbon

inductive St where
  | idle
  | stuck
  | spin

structure Cfg where
  inst : Bool
  t0 : St

abbrev Ev := Event Nat Unit Unit Unit

inductive Act where
  | ev (e : Ev)
  | tick

inductive Step : Cfg → Actor → Act → Cfg → Prop where
  | instantiate (t : St) : Step ⟨false, t⟩ (.host 0) (.ev (.instantiate [])) ⟨true, t⟩
  | callStuck : Step ⟨true, .idle⟩ (.host 0) (.ev (.call 0 0 "stuck" [])) ⟨true, .stuck⟩
  | callSpin : Step ⟨true, .idle⟩ (.host 0) (.ev (.call 0 0 "spin" [])) ⟨true, .spin⟩
  | spin (b : Bool) : Step ⟨b, .spin⟩ (.thread 0) .tick ⟨b, .spin⟩
  | terminate (c : Cfg) : Step c (.host 0) (.ev .terminate) c

/-- 장난감 메모리 모델: 나열 순서가 곧 hb -/
def mem : MemModel (Actor × Act) where
  Witness := Unit
  consistent _ _ := True
  hb _ _ i j := i < j
  sc _ _ _ _ := False

def sem : Sem where
  Module := Unit
  decode _ _ := True
  valid _ := True
  Val := Nat
  Extern := Unit
  Access := Unit
  TrapKind := Unit
  Config := Cfg
  Act := Act
  init _ := ⟨false, .idle⟩
  step _ := Step
  enabled _ c t := t = 0 ∧ c.t0 = .spin
  event
    | .ev e => some e
    | .tick => none
  cost
    | .tick => some 0
    | .ev _ => none
  pages _ := none
  mem := mem

/-- 바깥은 무엇이든 할 수 있고, 진행 약속은 없다 -/
def env : Env sem where
  engine := ⟨0, 0, .weak⟩
  world := ⟨fun _ _ => True, fun _ => True⟩

theorem ordered (r : Run sem) (w : Unit) : r.Ordered w := by
  intro i j h
  induction h with
  | single hab =>
    rcases hab with hab | hab
    · exact hab
    · exact hab.elim
  | tail _ hbc ih =>
    rcases hbc with hbc | hbc
    · exact Nat.lt_trans ih hbc
    · exact hbc.elim

/-! ## 교착은 관측에 남는다 -/

/-- 인스턴스화 → `stuck` 호출 → 스레드가 막혀 끝. -/
def dlRun : Run sem where
  cfg
    | 0 => ⟨false, .idle⟩
    | 1 => ⟨true, .idle⟩
    | _ => ⟨true, .stuck⟩
  act
    | 0 => some (.host 0, Act.ev (.instantiate []))
    | 1 => some (.host 0, Act.ev (.call 0 0 "stuck" []))
    | _ => none

theorem dlRun_valid : dlRun.Valid () env () where
  start := rfl
  closed := by
    intro i h
    rcases i with _ | _ | i
    · simp [dlRun] at h
    · simp [dlRun] at h
    · rfl
  steps := by
    intro i a x h
    rcases i with _ | _ | i
    · simp [dlRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.instantiate _
    · simp [dlRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.callStuck
    · simp [dlRun] at h
  host := by
    intro i hh x h
    rcases i with _ | _ | i
    · simp [dlRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, trivial⟩
    · simp [dlRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, trivial⟩
    · simp [dlRun] at h
  consistent := trivial
  ordered := ordered _ _
  terminated := by
    intro i x h ht
    rcases i with _ | _ | i
    · simp [dlRun] at h
      subst h
      simp [sem] at ht
    · simp [dlRun] at h
      subst h
      simp [sem] at ht
    · simp [dlRun] at h
  finish := by
    intro n _ _
    left
    intro t ht
    rcases n with _ | _ | n <;> simp [sem, dlRun] at ht
  fair := fun hne => absurd ⟨2, rfl⟩ hne
  live := trivial

theorem dlRun_history (k : Nat) :
    dlRun.history (k + 2) = [.instantiate [], .call 0 0 "stuck" []] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, history_succ, ih]
    simp [Run.ext, dlRun]

theorem dlRun_behavior :
    dlRun.behavior = .finite [.instantiate [], .call 0 0 "stuck" []] := by
  unfold Run.behavior
  split
  · next hE =>
    have hc := Classical.choose_spec hE
    generalize Classical.choose hE = N at hc ⊢
    rcases N with _ | _ | k
    · simp [dlRun] at hc
    · simp [dlRun] at hc
    · rw [dlRun_history]
  · next hne => exact absurd ⟨2, rfl⟩ hne

/-- 교착한 실행이 "응답 없는 호출이 남은 `finite`"로 관측에 들어 있다. -/
theorem deadlock_observed :
    ∃ o, observe sem () env o ∧ o.beh = .finite [.instantiate [], .call 0 0 "stuck" []] :=
  ⟨dlRun.obs (), ⟨dlRun, (), dlRun_valid, rfl⟩, dlRun_behavior⟩

/-- "모든 호출에 반환이 온다" (유한 결말만 본 약한 형태) -/
def AllAnswered (o : Observable sem) : Prop :=
  ∀ ob, o ob → ∀ t, ob.beh = .finite t →
    ∀ tid i name args, Event.call tid i name args ∈ t → ∃ rs, Event.ret tid rs ∈ t

/-- 그래서 교착하는 모듈은 진행 주장을 통과하지 못한다. -/
theorem deadlock_fails : ¬ AllAnswered (observe sem () env) := by
  intro h
  obtain ⟨o, ho, hb⟩ := deadlock_observed
  obtain ⟨rs, hrs⟩ := h o ho _ hb 0 0 "stuck" [] (by simp)
  simp at hrs

/-- 최종 정리 수준에서도 마찬가지다. -/
theorem deadlock_not_verified (b : Bytes) (bd : Build) :
    ¬ Verified sem b ⟨[], [.locked AllAnswered], bd⟩ := by
  rintro ⟨-, hall⟩
  obtain ⟨-, -, hall⟩ := hall () trivial
  exact deadlock_fails (hall env (by simp) (.locked AllAnswered) (by simp))

/-! ## 호스트가 끝낸 실행은 관측에 남는다 -/

/-- 인스턴스화 → `spin` 호출 → 한 바퀴 → 호스트가 종료. 스레드는 아직 실행 중이다. -/
def tmRun : Run sem where
  cfg
    | 0 => ⟨false, .idle⟩
    | 1 => ⟨true, .idle⟩
    | _ => ⟨true, .spin⟩
  act
    | 0 => some (.host 0, Act.ev (.instantiate []))
    | 1 => some (.host 0, Act.ev (.call 0 0 "spin" []))
    | 2 => some (.thread 0, Act.tick)
    | 3 => some (.host 0, Act.ev .terminate)
    | _ => none

theorem tmRun_valid : tmRun.Valid () env () where
  start := rfl
  closed := by
    intro i h
    rcases i with _ | _ | _ | _ | i
    · simp [tmRun] at h
    · simp [tmRun] at h
    · simp [tmRun] at h
    · simp [tmRun] at h
    · rfl
  steps := by
    intro i a x h
    rcases i with _ | _ | _ | _ | i
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.instantiate _
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.callSpin
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.spin _
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Step.terminate _
    · simp [tmRun] at h
  host := by
    intro i hh x h
    rcases i with _ | _ | _ | _ | i
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, trivial⟩
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, trivial⟩
    · simp [tmRun] at h
      exact absurd (congrArg Prod.fst h) (by simp)
    · simp [tmRun] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, trivial⟩
    · simp [tmRun] at h
  consistent := trivial
  ordered := ordered _ _
  terminated := by
    intro i x h ht
    rcases i with _ | _ | _ | _ | i
    · simp [tmRun] at h
      subst h
      simp [sem] at ht
    · simp [tmRun] at h
      subst h
      simp [sem] at ht
    · simp [tmRun] at h
      subst h
      simp [sem] at ht
    · rfl
    · simp [tmRun] at h
  finish := by
    intro n hn hlt
    rcases n with _ | _ | _ | _ | _ | n
    · simp [tmRun] at hn
    · simp [tmRun] at hn
    · simp [tmRun] at hn
    · simp [tmRun] at hn
    · right
      exact ⟨_, by omega, rfl, rfl⟩
    · exact absurd rfl (hlt 4 (by omega))
  fair := fun hne => absurd ⟨4, rfl⟩ hne
  live := trivial

theorem tmRun_history (k : Nat) :
    tmRun.history (k + 4) = [.instantiate [], .call 0 0 "spin" [], .terminate] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, history_succ, ih]
    simp [Run.ext, tmRun]

theorem tmRun_behavior :
    tmRun.behavior = .finite [.instantiate [], .call 0 0 "spin" [], .terminate] := by
  unfold Run.behavior
  split
  · next hE =>
    have hc := Classical.choose_spec hE
    generalize Classical.choose hE = N at hc ⊢
    rcases N with _ | _ | _ | _ | k
    · simp [tmRun] at hc
    · simp [tmRun] at hc
    · simp [tmRun] at hc
    · simp [tmRun] at hc
    · rw [tmRun_history]
  · next hne => exact absurd ⟨4, rfl⟩ hne

/-- 스레드가 아직 도는 중에 호스트가 끝낸 실행이 종료 사건과 함께 관측에 들어 있다. -/
theorem terminate_observed :
    ∃ o, observe sem () env o ∧
      o.beh = .finite [.instantiate [], .call 0 0 "spin" [], .terminate] :=
  ⟨tmRun.obs (), ⟨tmRun, (), tmRun_valid, rfl⟩, tmRun_behavior⟩

/-! ## 도는 스레드가 있는데 종료 사건 없이 끝난 실행은 없다 -/

/-- 인스턴스화 → `spin` 호출 → 한 바퀴 → (아무 이유 없이) 끝. -/
def stRun : Run sem where
  cfg
    | 0 => ⟨false, .idle⟩
    | 1 => ⟨true, .idle⟩
    | _ => ⟨true, .spin⟩
  act
    | 0 => some (.host 0, Act.ev (.instantiate []))
    | 1 => some (.host 0, Act.ev (.call 0 0 "spin" []))
    | 2 => some (.thread 0, Act.tick)
    | _ => none

/-- 이런 실행은 올바른 실행이 아니다. 그래서 끝없이 도는 프로그램이 멈춘 것처럼 관측될 수 없다. -/
theorem stopped_not_valid : ¬ stRun.Valid () env () := by
  intro hv
  have hlt : ∀ k, k < 3 → stRun.act k ≠ none := by
    intro k hk
    rcases k with _ | _ | _ | k
    · simp [stRun]
    · simp [stRun]
    · simp [stRun]
    · omega
  rcases hv.finish 3 rfl hlt with h | ⟨x, -, hx, ht⟩
  · exact h 0 ⟨rfl, rfl⟩
  · simp [stRun] at hx
    subst hx
    simp [sem] at ht

end Jeongbon.Check.Toy
