/-!
# 의무·계층 메타 정리 (무신뢰, design.md 8.7)

실행 하나를 시간 `Nat` 위의 관측으로 본다.
- 의무 `o`는 계층 `level o`를 가진다. `pend o i`: 시각 `i`에 `o`가 살아 있다(생겼고 아직 소진되지 않음).
- 척도 `μ o i`는 잘 세워진 관계 위의 값이다(구체적으로는 `(추월 횟수, 남은 단계)`의 사전식 순서).
- `hold o i`: `o`를 쥔 스레드(`none`이면 불변식이나 그릇 안에 주차).
- `step i`: 시각 `i`에 스텝을 밟는 스레드, `en T i`: `T`가 실행 가능.

1층 (`discharge`): 모든 살아 있는 `o`에 대해 "계층이 더 낮은 의무가 모두 언젠가 소진된다면 `o`는 언젠가
소진되거나 척도가 준다"(`Prem`)이면, 모든 의무가 언젠가 소진된다. 계층에 대한 강한 귀납과 척도에 대한
잘 세운 귀납이다. 다른 스레드가 낮은 계층 의무를 끝없이 새로 만들어도 성립한다.

2층 (`prem_of`): 논리가 지키게 하는 규칙과 공정성에서 `Prem`이 나온다.
- 공정성(`FairP`): 다시는 스텝을 밟지 않는 스레드는 언젠가 실행 가능하지 않다. 약한 공정성(`fairP_weak`)과
  강한 공정성(`fairP_strong`) 모두 이것을 낸다.
- 쥔 의무는 쥔 스레드의 스텝으로만 다른 데로 간다(`holdStab`).
- 척도는 늘지 않는다(`mono`). 쥔 스레드의 스텝은 의무를 소진하거나 척도를 줄인다(`run`).
- 대기 규칙: 의무를 쥔 스레드가 막혀 있으면, 계층이 더 낮은 살아 있는 의무가 있어 그것이 소진되면
  `o`가 소진되거나 척도가 준다(`blk`; 대기 대상의 앞 항목이 풀려 추월 횟수가 줄거나 스레드가 깨어남).
- 회수 보증: 주차된 의무는 계층이 더 낮은 회수 의무(한 번의 회수)가 뒷받침하고, 그 회수가 끝나면
  `o`가 소진되거나 척도가 준다(`park`).
-/

namespace Jeongbon.Logic.Prog

section

variable {O M Th : Type} [WellFoundedRelation M]
  (level : O → Nat) (pend : O → Nat → Prop) (μ : O → Nat → M)

/-- 언젠가 소진되거나 척도가 준다 -/
def Ev (o : O) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ (¬ pend o j ∨ (pend o j ∧ WellFoundedRelation.rel (μ o j) (μ o i)))

/-- 언젠가 소진된다 -/
def Gone (o : O) (i : Nat) : Prop := ∃ j, i ≤ j ∧ ¬ pend o j

/-- 1층의 가정: 더 낮은 계층이 모두 소진되면 `o`는 소진되거나 척도가 준다 -/
def Prem : Prop :=
  ∀ o i, pend o i → (∀ o' i', level o' < level o → pend o' i' → Gone pend o' i') → Ev pend μ o i

variable {level pend μ}

/-- **1층: 모든 의무는 언젠가 소진된다** -/
theorem discharge (hP : Prem level pend μ) : ∀ o i, pend o i → Gone pend o i := by
  intro o
  induction hl : level o using Nat.strongRecOn generalizing o with
  | _ L ihL =>
    have low : ∀ o' i', level o' < level o → pend o' i' → Gone pend o' i' :=
      fun o' i' hlt hp => ihL (level o') (hl ▸ hlt) o' rfl i' hp
    intro i hp
    -- 척도에 대한 잘 세운 귀납
    suffices H : ∀ m, ∀ i, μ o i = m → pend o i → Gone pend o i from H _ i rfl hp
    intro m
    induction m using (WellFoundedRelation.wf (α := M)).induction with
    | _ m ihm =>
      intro i hm hp
      obtain ⟨j, hij, hj | ⟨hpj, hrel⟩⟩ := hP o i hp low
      · exact ⟨j, hij, hj⟩
      · obtain ⟨k, hjk, hk⟩ := ihm (μ o j) (hm ▸ hrel) j rfl hpj
        exact ⟨k, by omega, hk⟩

end

/-! ## 2층 -/

section

variable {O M Th : Type} [WellFoundedRelation M]
  {level : O → Nat} {pend : O → Nat → Prop} {μ : O → Nat → M}
  {hold : O → Nat → Option Th} {step : Nat → Th} {en : Th → Nat → Prop}

/-- 스텝을 밟는다면 처음으로 밟는 때가 있다 -/
theorem first_step {T : Th} {i : Nat} : ∀ j, i ≤ j → step j = T →
    ∃ j, i ≤ j ∧ step j = T ∧ ∀ k, i ≤ k → k < j → step k ≠ T := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hij hj
    by_cases hex : ∃ k, i ≤ k ∧ k < j ∧ step k = T
    · obtain ⟨k, h1, h2, h3⟩ := hex
      exact ih k h2 h1 h3
    · exact ⟨j, hij, hj, fun k h1 h2 h3 => hex ⟨k, h1, h2, h3⟩⟩

/-- 척도가 그대로인 동안 쥔 스레드가 그대로다 -/
theorem walk {o : O} {T : Th} {i : Nat}
    (mono : ∀ k, pend o k → pend o (k + 1) →
      μ o (k + 1) = μ o k ∨ WellFoundedRelation.rel (μ o (k + 1)) (μ o k))
    (holdStab : ∀ k, hold o k = some T → step k ≠ T → pend o (k + 1) → hold o (k + 1) = some T)
    (hp : pend o i) (hh : hold o i = some T) :
    ∀ d, (∀ k, i ≤ k → k < i + d → step k ≠ T) →
      Ev pend μ o i ∨ (pend o (i + d) ∧ μ o (i + d) = μ o i ∧ hold o (i + d) = some T) := by
  intro d
  induction d with
  | zero => intro _; exact .inr ⟨hp, rfl, hh⟩
  | succ d ih =>
    intro hns
    rcases ih (fun k h1 h2 => hns k h1 (by omega)) with he | ⟨hpd, hμ, hhd⟩
    · exact .inl he
    · by_cases hpn : pend o (i + d + 1)
      · rcases mono (i + d) hpd hpn with heq | hrel
        · exact .inr ⟨hpn, heq.trans hμ, holdStab (i + d) hhd (hns (i + d) (by omega) (by omega)) hpn⟩
        · exact .inl ⟨i + d + 1, by omega, .inr ⟨hpn, hμ ▸ hrel⟩⟩
      · exact .inl ⟨i + d + 1, by omega, .inl hpn⟩

/-- 공정성의 공통 꼴: 다시는 스텝을 밟지 않는 스레드는 언젠가 실행 가능하지 않다 -/
def FairP (step : Nat → Th) (en : Th → Nat → Prop) : Prop :=
  ∀ T i, (∀ j, i ≤ j → step j ≠ T) → ∃ j, i ≤ j ∧ ¬ en T j

/-- 약한 공정성(계속 실행 가능하면 언젠가 밟음)은 공통 꼴을 낸다 -/
theorem fairP_weak (h : ∀ T i, (∀ j, i ≤ j → en T j) → ∃ j, i ≤ j ∧ step j = T) : FairP step en := by
  intro T i hns
  apply Classical.byContradiction
  intro hno
  obtain ⟨j, hij, hj⟩ := h T i fun j hij => Classical.byContradiction fun hn => hno ⟨j, hij, hn⟩
  exact hns j hij hj

/-- 강한 공정성(무한히 자주 실행 가능하면 언젠가 밟음)도 공통 꼴을 낸다 -/
theorem fairP_strong (h : ∀ T i, (∀ j, i ≤ j → ∃ k, j ≤ k ∧ en T k) → ∃ j, i ≤ j ∧ step j = T) :
    FairP step en := by
  intro T i hns
  apply Classical.byContradiction
  intro hno
  obtain ⟨j, hij, hj⟩ := h T i fun j hij =>
    ⟨j, Nat.le_refl j, Classical.byContradiction fun hn => hno ⟨j, hij, hn⟩⟩
  exact hns j hij hj

/-- **2층: 규칙과 공정성에서 1층의 가정이 나온다** (약한·강한 공정성 모두) -/
theorem prem_of
    (fair : FairP step en)
    (holdStab : ∀ o T k, hold o k = some T → step k ≠ T → pend o (k + 1) → hold o (k + 1) = some T)
    (mono : ∀ o k, pend o k → pend o (k + 1) →
      μ o (k + 1) = μ o k ∨ WellFoundedRelation.rel (μ o (k + 1)) (μ o k))
    (run : ∀ o T k, pend o k → hold o k = some T → step k = T → pend o (k + 1) →
      WellFoundedRelation.rel (μ o (k + 1)) (μ o k))
    (blk : ∀ o T i, pend o i → hold o i = some T → ¬ en T i →
      ∃ o', level o' < level o ∧ pend o' i ∧ (Gone pend o' i → Ev pend μ o i))
    (park : ∀ o i, pend o i → hold o i = none →
      ∃ o', level o' < level o ∧ pend o' i ∧ (Gone pend o' i → Ev pend μ o i)) :
    Prem level pend μ := by
  intro o i hp low
  cases hh : hold o i with
  | none =>
    obtain ⟨o', hlt, hp', hev⟩ := park o i hp hh
    exact hev (low o' i hlt hp')
  | some T =>
    by_cases hstep : ∃ j, i ≤ j ∧ step j = T
    · -- 쥔 스레드가 스텝을 밟는다: 처음 밟을 때까지 쥔 채로 있고, 그 스텝이 척도를 줄인다
      obtain ⟨j, hij, hj⟩ := hstep
      obtain ⟨j0, hij0, hj0, hfirst⟩ := first_step (step := step) j hij hj
      rcases walk (mono o) (holdStab o T) hp hh (j0 - i) (fun k h1 h2 => hfirst k h1 (by omega)) with
        he | ⟨hpd, hμ, hhd⟩
      · exact he
      · rw [show i + (j0 - i) = j0 by omega] at hpd hμ hhd
        by_cases hpn : pend o (j0 + 1)
        · have := run o T j0 hpd hhd hj0 hpn
          rw [hμ] at this
          exact ⟨j0 + 1, by omega, .inr ⟨hpn, this⟩⟩
        · exact ⟨j0 + 1, by omega, .inl hpn⟩
    · -- 다시는 밟지 않는다: 공정성으로 언젠가 막히고, 대기 규칙이 더 낮은 의무를 준다
      have hns : ∀ j, i ≤ j → step j ≠ T := fun j hij hj => hstep ⟨j, hij, hj⟩
      obtain ⟨j, hij, hen⟩ := fair T i hns
      rcases walk (mono o) (holdStab o T) hp hh (j - i) (fun k h1 _ => hns k h1) with he | ⟨hpd, hμ, hhd⟩
      · exact he
      · rw [show i + (j - i) = j by omega] at hpd hμ hhd
        obtain ⟨o', hlt, hp', hev⟩ := blk o T j hpd hhd hen
        obtain ⟨k, hjk, hk⟩ := hev (low o' j hlt hp')
        refine ⟨k, by omega, ?_⟩
        rw [hμ] at hk
        exact hk

/-- **2층 (안전 성질만)**: 공정성 말고는 모두 한 시각이나 한 스텝에 대한 안전 성질이다.
- 쥔 스레드의 스텝은 척도를 줄이거나, 대기 스텝이다(쥔 채로, 정해진 대상을 기다림).
- 대상(`tgt`)은 척도가 줄 때만 바뀐다. 대상은 계층이 더 낮은 의무다.
- 막힌 스레드가 쥔 의무와 주차된 의무는 대상이 있고 그 대상은 살아 있다(`blkT`, `parkT`).
  (깨우는 규칙과 회수 규칙이 지키는 불변식: 대상을 소진하는 스텝은 그것을 기다리는 스레드를 깨우거나
  주차된 의무를 꺼낸다.)
- 소진된 의무는 되살아나지 않는다(`noRev`; 새 의무는 새 이름).
증명: 척도가 줄지 않는다고 하면 대상이 하나로 고정된다. 그 대상은 계층 귀납 가정으로 언젠가 소진되고
다시 살아나지 않으므로, 그 뒤로는 기다릴 수 없다. 그런데 쥔 스레드는 공정성으로 스텝을 밟거나(대기 스텝이
되어야 함) 막히고(대상이 살아 있어야 함), 주차된 의무도 대상이 살아 있어야 한다. 모순.
Reinhard–Jacobs의 ghost signals(신호를 기다리는 회전 루프)와 futex 대기를 함께 다룬다. -/
theorem prem_of_safe
    (fair : FairP step en)
    (holdStab : ∀ o T k, hold o k = some T → step k ≠ T → pend o (k + 1) → hold o (k + 1) = some T)
    (mono : ∀ o k, pend o k → pend o (k + 1) →
      μ o (k + 1) = μ o k ∨ WellFoundedRelation.rel (μ o (k + 1)) (μ o k))
    (noRev : ∀ o j k, j ≤ k → pend o j → ¬ pend o k → ¬ pend o (k + 1))
    (tgt : O → Nat → Option O)
    (tgtStab : ∀ o k, pend o k → pend o (k + 1) → μ o (k + 1) = μ o k → tgt o (k + 1) = tgt o k)
    (run : ∀ o T k, pend o k → hold o k = some T → step k = T → pend o (k + 1) →
      WellFoundedRelation.rel (μ o (k + 1)) (μ o k) ∨
      (hold o (k + 1) = some T ∧ ∃ o', tgt o k = some o' ∧ level o' < level o ∧ pend o' k))
    (blkT : ∀ o T k, pend o k → hold o k = some T → ¬ en T k →
      ∃ o', tgt o k = some o' ∧ level o' < level o ∧ pend o' k)
    (parkT : ∀ o k, pend o k → hold o k = none →
      ∃ o', tgt o k = some o' ∧ level o' < level o ∧ pend o' k) :
    Prem level pend μ := by
  intro o i hp low
  apply Classical.byContradiction
  intro hno
  -- 척도가 줄지 않으니 의무는 살아 있고 척도와 대상이 그대로다
  let Q : Nat → Prop := fun k => pend o k ∧ μ o k = μ o i ∧ tgt o k = tgt o i
  have stepQ : ∀ k, i ≤ k → Q k → Q (k + 1) := by
    intro k hik ⟨hpk, hμk, htk⟩
    have hpn : pend o (k + 1) := Classical.byContradiction fun hn => hno ⟨k + 1, by omega, .inl hn⟩
    have hμn : μ o (k + 1) = μ o k := by
      rcases mono o k hpk hpn with h | h
      · exact h
      · exact absurd ⟨k + 1, by omega, .inr ⟨hpn, hμk ▸ h⟩⟩ hno
    exact ⟨hpn, hμn.trans hμk, (tgtStab o k hpk hpn hμn).trans htk⟩
  have allQ : ∀ d, Q (i + d) := by
    intro d
    induction d with
    | zero => exact ⟨hp, rfl, rfl⟩
    | succ d ih => exact stepQ (i + d) (by omega) ih
  have qAt : ∀ k, i ≤ k → Q k := fun k hk => by
    have := allQ (k - i); rwa [show i + (k - i) = k by omega] at this
  -- 기다림: 고정된 대상이 살아 있다
  let Wt : Nat → Prop := fun k => ∃ o', tgt o i = some o' ∧ level o' < level o ∧ pend o' k
  have runW : ∀ k T, i ≤ k → hold o k = some T → step k = T → hold o (k + 1) = some T ∧ Wt k := by
    intro k T hik hhk hsk
    obtain ⟨hpk, hμk, htk⟩ := qAt k hik
    obtain ⟨hpn, hμn, -⟩ := qAt (k + 1) (by omega)
    rcases run o T k hpk hhk hsk hpn with h | ⟨hhn, o', ht', hlt, hp'⟩
    · exact absurd ⟨k + 1, by omega, .inr ⟨hpn, by rw [← hμk, ← hμn] at *; exact h⟩⟩ hno
    · exact ⟨hhn, o', htk ▸ ht', hlt, hp'⟩
  have keepH : ∀ k T, i ≤ k → hold o k = some T → hold o (k + 1) = some T := by
    intro k T hik hhk
    by_cases hsk : step k = T
    · exact (runW k T hik hhk hsk).1
    · exact holdStab o T k hhk hsk (qAt (k + 1) (by omega)).1
  -- 언젠가부터는 기다릴 수 없다
  obtain ⟨j0, hij0, hnoW⟩ : ∃ j0, i ≤ j0 ∧ ∀ k, j0 ≤ k → ¬ Wt k := by
    by_cases hw : ∃ k, i ≤ k ∧ Wt k
    · obtain ⟨k, hik, o', ht', hlt, hp'⟩ := hw
      obtain ⟨j2, hj2, hg⟩ := low o' k hlt hp'
      have gone : ∀ d, ¬ pend o' (j2 + d) := by
        intro d
        induction d with
        | zero => exact hg
        | succ d ih => exact noRev o' k (j2 + d) (by omega) hp' ih
      refine ⟨j2, by omega, fun k2 hk2 hw2 => ?_⟩
      obtain ⟨o2, ht2, -, hp2⟩ := hw2
      rw [ht'] at ht2; cases ht2
      exact gone (k2 - j2) (by rwa [show j2 + (k2 - j2) = k2 by omega])
    · exact ⟨i, Nat.le_refl i, fun k hk hw' => hw ⟨k, hk, hw'⟩⟩
  have toW : ∀ k, i ≤ k → (∃ o', tgt o k = some o' ∧ level o' < level o ∧ pend o' k) → Wt k := by
    intro k hik ⟨o', ht', hlt, hp'⟩
    exact ⟨o', (qAt k hik).2.2 ▸ ht', hlt, hp'⟩
  cases hh : hold o j0 with
  | none => exact hnoW j0 (Nat.le_refl _) (toW j0 hij0 (parkT o j0 (qAt j0 hij0).1 hh))
  | some T =>
    have holdT : ∀ d, hold o (j0 + d) = some T := by
      intro d
      induction d with
      | zero => exact hh
      | succ d ih => exact keepH (j0 + d) T (by omega) ih
    have hAt : ∀ k, j0 ≤ k → hold o k = some T := fun k hk => by
      have := holdT (k - j0); rwa [show j0 + (k - j0) = k by omega] at this
    by_cases hs : ∃ j, j0 ≤ j ∧ step j = T
    · obtain ⟨j, hj, hsj⟩ := hs
      exact hnoW j hj (runW j T (by omega) (hAt j hj) hsj).2
    · obtain ⟨j4, hj4, hen⟩ := fair T j0 fun j hj hsj => hs ⟨j, hj, hsj⟩
      exact hnoW j4 hj4 (toW j4 (by omega) (blkT o T j4 (qAt j4 (by omega)).1 (hAt j4 hj4) hen))

end

end Jeongbon.Logic.Prog
