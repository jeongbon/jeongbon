/-!
# 부품 링크: 계층 번호 대입 (무신뢰, design.md 8.9)

따로 검증한 부품의 증명서는 계층 번호를 재배치 값(변수)으로 받고, 변수 사이의 순서 제약
`(i, j)`("`level i < level j`")을 낸다. 링크 때 제약을 모아 구체적인 `Nat`을 대입한다.

- 계산: 가장 긴 경로 길이로 매긴다(`relax`를 변수 수만큼 되풀이). 무신뢰다.
- 검사: 대입이 모든 제약을 지키는지 본다(`ok`). 지키지 않으면 링크가 실패한다.
- `assign_sound`: 성공하면 모든 제약을 지킨다. 증명서는 이 대입으로 인스턴스화된다.
- `assign_complete`: 제약을 지키는 대입 `g`가 있고 그 값이 `B` 이하이면, `B + 1`번 되풀이로 성공한다.
  그래서 실패는 순환(실제로 교착할 수 있는 조합) 또는 너무 작은 되풀이 횟수뿐이다. 변수 `V`개의
  비순환 제약은 값이 `V` 미만인 대입(가장 긴 경로)을 가지므로 `V`번이면 충분하다.
-/

namespace Jeongbon.Catalog

/-- 한 번 늘림: 제약 `(i, j)`마다 `f j`를 `f i + 1` 이상으로 -/
def relax (cs : List (Nat × Nat)) (f : Nat → Nat) (j : Nat) : Nat :=
  cs.foldl (fun acc p => if p.2 = j then max acc (f p.1 + 1) else acc) (f j)

def iter (cs : List (Nat × Nat)) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => relax cs (iter cs k)

def ok (cs : List (Nat × Nat)) (f : Nat → Nat) : Bool := cs.all fun p => f p.1 < f p.2

def assign (cs : List (Nat × Nat)) (rounds : Nat) : Option (Nat → Nat) :=
  if ok cs (iter cs rounds) then some (iter cs rounds) else none

theorem assign_sound {cs : List (Nat × Nat)} {rounds : Nat} {f : Nat → Nat}
    (h : assign cs rounds = some f) : ∀ p ∈ cs, f p.1 < f p.2 := by
  unfold assign at h
  split at h
  · cases h
    rename_i hok
    intro p hp
    have := List.all_eq_true.mp hok p hp
    simpa using this
  · cases h

/-- 접기의 결과는 시작값 이상이다 -/
theorem fold_ge (cs : List (Nat × Nat)) (f : Nat → Nat) (j a : Nat) :
    a ≤ cs.foldl (fun acc p => if p.2 = j then max acc (f p.1 + 1) else acc) a := by
  induction cs generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    split <;> omega

/-- 접기는 제약마다 `f i + 1` 이상이다 -/
theorem fold_cons_ge (cs : List (Nat × Nat)) (f : Nat → Nat) (j a : Nat) :
    ∀ p ∈ cs, p.2 = j → f p.1 + 1 ≤ cs.foldl (fun acc p => if p.2 = j then max acc (f p.1 + 1) else acc) a := by
  induction cs generalizing a with
  | nil => simp
  | cons q l ih =>
    intro p hp hj
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · refine Nat.le_trans ?_ (fold_ge l f j _)
      simp only [hj, ↓reduceIte]; omega
    · exact ih _ p hp hj

/-- 접기는 모든 위쪽 경계 아래에 머문다 -/
theorem fold_le (cs : List (Nat × Nat)) (f g : Nat → Nat) (j a : Nat) (ha : a ≤ g j)
    (hc : ∀ p ∈ cs, p.2 = j → f p.1 + 1 ≤ g j) :
    cs.foldl (fun acc p => if p.2 = j then max acc (f p.1 + 1) else acc) a ≤ g j := by
  induction cs generalizing a with
  | nil => simpa using ha
  | cons q l ih =>
    simp only [List.foldl_cons]
    apply ih _ ?_ (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    split
    · have := hc q (by simp) (by assumption); omega
    · exact ha

theorem iter_le {cs : List (Nat × Nat)} {g : Nat → Nat} (hg : ∀ p ∈ cs, g p.1 < g p.2) :
    ∀ k j, iter cs k j ≤ g j := by
  intro k
  induction k with
  | zero => intro j; simp [iter]
  | succ k ih =>
    intro j
    exact fold_le cs _ g j _ (ih j) fun p hp hj => by have := hg p hp; have := ih p.1; rw [hj] at *; omega

theorem iter_mono (cs : List (Nat × Nat)) : ∀ k j, iter cs k j ≤ iter cs (k + 1) j := by
  intro k
  induction k with
  | zero => intro j; simp [iter]
  | succ k ih =>
    intro j
    show relax cs (iter cs k) j ≤ relax cs (iter cs (k + 1)) j
    apply fold_le cs _ _ j _ (Nat.le_trans (ih j) (fold_ge cs _ j _))
    intro p hp hj
    have := fold_cons_ge cs (iter cs (k + 1)) j (iter cs (k + 1) j) p hp hj
    have := ih p.1
    show iter cs k p.1 + 1 ≤ relax cs (iter cs (k + 1)) j
    unfold relax; omega

/-- 접기의 결과는 시작값이거나 어떤 제약의 `f i + 1`이다 -/
theorem fold_attain (cs : List (Nat × Nat)) (f : Nat → Nat) (j a : Nat) :
    cs.foldl (fun acc p => if p.2 = j then max acc (f p.1 + 1) else acc) a = a ∨
      ∃ p ∈ cs, p.2 = j ∧ cs.foldl (fun acc p => if p.2 = j then max acc (f p.1 + 1) else acc) a = f p.1 + 1 := by
  induction cs generalizing a with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldl_cons]
    by_cases hq : q.2 = j
    · simp only [hq, ↓reduceIte]
      rcases ih (max a (f q.1 + 1)) with h | ⟨p, hp, hpj, h⟩
      · rw [h]
        by_cases hm : f q.1 + 1 ≤ a
        · left; omega
        · right; exact ⟨q, by simp, hq, by omega⟩
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hpj, h⟩
    · simp only [hq, ↓reduceIte]
      rcases ih a with h | ⟨p, hp, hpj, h⟩
      · left; exact h
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hpj, h⟩

/-- 늘어난 값은 되풀이 횟수 이상이다 (가장 긴 경로가 그만큼 길다) -/
theorem iter_grow {cs : List (Nat × Nat)} : ∀ k j, iter cs k j < iter cs (k + 1) j → k + 1 ≤ iter cs (k + 1) j := by
  intro k
  induction k with
  | zero => intro j h; simp [iter] at h ⊢; omega
  | succ k ih =>
    intro j h
    have hr : iter cs (k + 1 + 1) j = relax cs (iter cs (k + 1)) j := rfl
    rw [hr] at h ⊢
    unfold relax at h ⊢
    rcases fold_attain cs (iter cs (k + 1)) j (iter cs (k + 1) j) with h1 | ⟨p, hp, hpj, h1⟩
    · rw [h1] at h; omega
    · rw [h1] at h ⊢
      have h2 : iter cs k p.1 + 1 ≤ iter cs (k + 1) j := by
        have := fold_cons_ge cs (iter cs k) j (iter cs k j) p hp hpj
        show _ ≤ relax cs (iter cs k) j
        unfold relax; exact this
      have h3 := ih p.1 (by omega)
      omega

/-- **완전성**: 제약을 지키는 대입 `g`의 값이 `B` 이하이면 `B + 1`번 되풀이로 링크가 성공한다 -/
theorem assign_complete {cs : List (Nat × Nat)} {g : Nat → Nat} {B : Nat} (hg : ∀ p ∈ cs, g p.1 < g p.2)
    (hB : ∀ j, g j ≤ B) : (assign cs (B + 1)).isSome := by
  unfold assign
  suffices ok cs (iter cs (B + 1)) = true by simp [this]
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  apply Classical.byContradiction
  intro hbad
  have h1 : iter cs (B + 1) p.1 + 1 ≤ iter cs (B + 1 + 1) p.2 := by
    have := fold_cons_ge cs (iter cs (B + 1)) p.2 (iter cs (B + 1) p.2) p hp rfl
    show _ ≤ relax cs (iter cs (B + 1)) p.2
    unfold relax; exact this
  have h2 := iter_grow (cs := cs) (B + 1) p.2 (by omega)
  have h3 := iter_le hg (B + 1 + 1) p.2
  have h4 := hB p.2
  omega

end Jeongbon.Catalog
