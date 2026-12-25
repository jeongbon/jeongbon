/-!
# 아무도 영원히 기다리지 않는다 (무신뢰, design.md 8.7)

스레드 논리와 무관한 조합론. 스레드마다 유도 나무가 스텝마다 작아지고, 기다리며 되돌아갈 때는 그 이름을 쥔 상대가
있다. 이미 쥔 이름은 기다리는 이름보다 모두 작다. 그러면 유한한 스레드들이 공정하게 도는 끝없는 실행은 없다:
언젠가 모두가 한 이름씩만 기다리게 되고, 가장 큰 이름을 쥔 스레드도 더 큰 이름을 기다려야 하기 때문이다.
-/

namespace Jeongbon.Logic.Conc

/-- 유도 나무 -/
inductive Tr (X : Type) : Type where
  | leaf
  | node (f : X → Tr X)

/-- 바로 아래 나무 -/
def Tr.Sub {X : Type} (a b : Tr X) : Prop := ∃ f x, b = .node f ∧ a = f x

theorem tr_sub_wf {X : Type} : WellFounded (Tr.Sub (X := X)) := by
  constructor; intro t
  induction t with
  | leaf => constructor; rintro y ⟨f, x, h, -⟩; cases h
  | node f ih => constructor; rintro y ⟨g, x, h, rfl⟩; cases h; exact ih x

abbrev Tr.Lt {X : Type} : Tr X → Tr X → Prop := Relation.TransGen Tr.Sub

theorem tr_lt_wf {X : Type} : WellFounded (Tr.Lt (X := X)) := tr_sub_wf.transGen

theorem tr_lt_irrefl {X : Type} (t : Tr X) : ¬ Tr.Lt t t := by
  induction t using tr_lt_wf.induction with
  | _ t ih => exact fun h => ih t h h

/-- 스레드 하나의 척도: 기다리는 이름(없으면 `none`), 쥔 이름들, 갈래의 나무, 지금 나무 -/
structure Mea (X : Type) where
  c : Option Nat
  hold : List Nat
  T : Tr X
  t : Tr X

def Mea.top {X : Type} (m : Mea X) : Tr X := match m.c with
  | none => m.t
  | some _ => m.T

/-- 스레드의 조용한 스텝 하나가 척도를 바꾸는 방식. `H ι`: 이름 `ι`를 누군가 쥐고 있다. -/
def Mea.Step {X : Type} (H : Nat → Prop) (m m' : Mea X) : Prop :=
  Tr.Lt m'.top m.top ∨
  (m'.top = m.top ∧ m'.hold = m.hold ∧ ∃ ι, m'.c = some ι ∧ (m.c = none ∨ (m.c = some ι ∧ (Tr.Lt m'.t m.t ∨ H ι))))

/-- 줄기만 하는 열은 언젠가 멈춘다 -/
theorem eventually_const {α : Type} {r : α → α → Prop} (hw : WellFounded r) (f : Nat → α)
    (h : ∀ i, r (f (i + 1)) (f i) ∨ f (i + 1) = f i) : ∃ M, ∀ i, M ≤ i → f i = f M := by
  suffices ∀ a, ∀ N, f N = a → ∃ M, N ≤ M ∧ ∀ i, M ≤ i → f i = f M by
    obtain ⟨M, -, h⟩ := this _ 0 rfl; exact ⟨M, h⟩
  intro a
  induction a using hw.induction with
  | _ a ih =>
    intro N hN
    by_cases hc : ∀ i, N ≤ i → f i = f N
    · exact ⟨N, Nat.le_refl _, hc⟩
    · have hx : ∃ j, N ≤ j ∧ f j = f N ∧ r (f (j + 1)) (f j) := by
        refine Classical.byContradiction fun hno => hc fun i hi => ?_
        induction hi with
        | refl => rfl
        | @step k hk ihk =>
          rcases h k with h1 | h1
          · exact absurd ⟨k, hk, ihk, h1⟩ hno
          · rw [h1, ihk]
      obtain ⟨j, hj, h1, h2⟩ := hx
      obtain ⟨M, h3, h4⟩ := ih (f (j + 1)) (by rw [← hN, ← h1]; exact h2) (j + 1) rfl
      exact ⟨M, by omega, h4⟩

theorem max_bound (f : Nat → Nat) : ∀ A : List Nat, A ≠ [] → ∃ t ∈ A, ∀ v ∈ A, f v ≤ f t
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨t, ht, hm⟩ := max_bound f (b :: l) (by simp)
    by_cases h : f t ≤ f a
    · refine ⟨a, by simp, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm v hv) h
    · refine ⟨t, List.mem_cons_of_mem _ ht, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · omega
      · exact hm v hv

theorem common_bound (P : Nat → Nat → Prop) (hm : ∀ t M M', M ≤ M' → P t M → P t M') : ∀ A : List Nat, (∀ t ∈ A, ∃ M, P t M) → ∃ M, ∀ t ∈ A, P t M
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨M1, h1⟩ := h a (by simp)
    obtain ⟨M2, h2⟩ := common_bound P hm l fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨max M1 M2, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hm _ _ _ (Nat.le_max_left _ _) h1
    · exact hm _ _ _ (Nat.le_max_right _ _) (h2 t ht)

/-- **공정하게 도는 스레드들은 영원히 조용할 수 없다.** 어떤 스레드는 어느 때부터 영원히 잠들어 있을 수 있다(`Sus`). 그런 스레드가 기다리는
이름은 언젠가 누군가 쥐고 있거나, 깨어 있는 스레드가 그 이름의 깨움 빚을 지고 있다(그 스레드가 기다린다면 같은 이름이다). -/
theorem no_spin_forever {X : Type} (A : List Nat) (hA : A ≠ []) (m : Nat → Nat → Mea X) (o : Nat → Nat) (Sus : Nat → Nat → Prop)
    (hstep : ∀ i, (m i (o i)).Step (fun ι => ∃ v ∈ A, ι ∈ (m i v).hold) (m (i + 1) (o i)))
    (hoth : ∀ i t, t ≠ o i → m (i + 1) t = m i t)
    (hfair : ∀ t ∈ A, (∀ M, ∃ i, M ≤ i ∧ o i = t) ∨ ∃ M, ∀ i, M ≤ i → Sus i t ∧ o i ≠ t)
    (hsus : ∀ t ∈ A, ∀ M, (∀ i, M ≤ i → Sus i t ∧ o i ≠ t) → ∃ ι, (∀ i, M ≤ i → (m i t).c = some ι) ∧ ∃ i, M ≤ i ∧
      ((∃ v ∈ A, ι ∈ (m i v).hold) ∨ ∃ v ∈ A, ¬ Sus i v ∧ ∀ κ, (m i v).c = some κ → κ = ι))
    (hlt : ∀ i t ι, (m i t).c = some ι → ∀ j ∈ (m i t).hold, j < ι) : False := by
  -- 위쪽 나무는 언젠가 멈춘다
  have h1 : ∀ t, ∃ M, ∀ i, M ≤ i → (m i t).top = (m M t).top := fun t => by
    refine eventually_const tr_lt_wf (fun i => (m i t).top) fun i => ?_
    by_cases ht : t = o i
    · subst ht
      rcases hstep i with h | h
      · exact .inl h
      · exact .inr h.1
    · right; show (m (i + 1) t).top = _; rw [hoth i t ht]
  -- 그 뒤로 기다리는 이름과 쥔 이름들도 멈춘다
  have keep : ∀ t M, (∀ i, M ≤ i → (m i t).top = (m M t).top) → ∀ i, M ≤ i → ∀ ι, (m i t).c = some ι → ∀ j, i ≤ j →
      (m j t).c = some ι ∧ (m j t).hold = (m i t).hold := by
    intro t M hM i hi ι hc j hj
    induction hj with
    | refl => exact ⟨hc, rfl⟩
    | @step k hk ih =>
      by_cases ht : t = o k
      · rcases hstep k with h | ⟨-, h2, ι', h3, h4⟩
        · rw [← ht, hM (k + 1) (by have : i ≤ k := hk; omega), hM k (Nat.le_trans hi hk)] at h
          exact absurd h (tr_lt_irrefl _)
        · rw [← ht] at h2 h3 h4
          rcases h4 with h4 | ⟨h4, -⟩
          · rw [ih.1] at h4; cases h4
          · rw [ih.1] at h4; cases h4; exact ⟨h3, h2.trans ih.2⟩
      · rw [hoth k t ht]; exact ih
  let Fix : Nat → Nat → Prop := fun t M => (∀ i, M ≤ i → (m i t).top = (m M t).top) ∧ ∃ ι, (∀ i, M ≤ i → (m i t).c = some ι ∧ (m i t).hold = (m M t).hold) ∧
    ((∀ N, ∃ i, N ≤ i ∧ o i = t) ∨ ∀ i, M ≤ i → Sus i t ∧ o i ≠ t)
  have h2 : ∀ t ∈ A, ∃ M, Fix t M := by
    intro t ht
    rcases hfair t ht with hf | ⟨M, hM⟩
    case inr =>
      obtain ⟨ι, hc, -⟩ := hsus t ht M hM
      have same : ∀ i, M ≤ i → m i t = m M t := by
        intro i hi
        induction hi with
        | refl => rfl
        | @step k hk ih => rw [hoth k t fun e => (hM k hk).2 e.symm]; exact ih
      exact ⟨M, fun i hi => by rw [same i hi], ι, fun i hi => ⟨hc i hi, by rw [same i hi]⟩, .inr hM⟩
    obtain ⟨M, hM⟩ := h1 t
    obtain ⟨i, hi, ho⟩ := hf M
    have hc : ∃ ι, (m (i + 1) t).c = some ι := by
      rcases hstep i with h | ⟨-, -, ι, h, -⟩
      · rw [ho, hM (i + 1) (by omega), hM i hi] at h; exact absurd h (tr_lt_irrefl _)
      · rw [ho] at h; exact ⟨ι, h⟩
    obtain ⟨ι, hc⟩ := hc
    refine ⟨i + 1, fun j hj => by rw [hM j (by omega), hM (i + 1) (by omega)], ι, fun j hj => keep t M hM (i + 1) (by omega) ι hc j hj, .inl hf⟩
  obtain ⟨M, hM⟩ := common_bound Fix (by
    rintro t M M' hle ⟨h, ι, h', hk⟩
    exact ⟨fun i hi => by rw [h i (by omega), h M' hle], ι, fun i hi => ⟨(h' i (by omega)).1, by rw [(h' i (by omega)).2, (h' M' hle).2]⟩, hk.imp id fun h i hi => h i (by omega)⟩) A h2
  let w : Nat → Nat := fun t => ((m M t).c).getD 0
  have hw : ∀ t ∈ A, ∀ i, M ≤ i → (m i t).c = some (w t) ∧ (m i t).hold = (m M t).hold := by
    intro t ht i hi
    obtain ⟨-, ι, h, -⟩ := hM t ht
    have : w t = ι := by show ((m M t).c).getD 0 = ι; rw [(h M (Nat.le_refl _)).1]; rfl
    rw [this]; exact h i hi
  -- 기다리는 이름마다 쥔 이가 있다
  have h30 : ∀ t ∈ A, (∀ N, ∃ i, N ≤ i ∧ o i = t) → ∃ v ∈ A, w t < w v := by
    intro t ht hf
    refine Classical.byContradiction fun hno => ?_
    have hd : ∀ i, M ≤ i → Tr.Lt (m (i + 1) t).t (m i t).t ∨ (m (i + 1) t).t = (m i t).t ∧ t ≠ o i := by
      intro i hi
      by_cases h : t = o i
      · left
        rcases hstep i with h' | ⟨-, -, ι, h4, h5⟩
        · rw [← h, (hM t ht).1 (i + 1) (by omega), (hM t ht).1 i hi] at h'
          exact absurd h' (tr_lt_irrefl _)
        · rw [← h] at h4 h5
          rcases h5 with h5 | ⟨h5, h6 | ⟨v, hv, h6⟩⟩
          · rw [(hw t ht i hi).1] at h5; cases h5
          · exact h6
          · rw [(hw t ht i hi).1] at h5; cases h5
            refine absurd ⟨v, hv, ?_⟩ hno
            exact hlt i v (w v) (hw v hv i hi).1 _ h6
      · right; exact ⟨by rw [hoth i t h], h⟩
    obtain ⟨N, hN⟩ := eventually_const tr_lt_wf (fun i => (m (M + i) t).t) fun i =>
      (hd (M + i) (by omega)).imp id And.left
    obtain ⟨i, hi, ho⟩ := hf (M + N)
    rcases hd i (by omega) with h | h
    · have e1 := hN (i - M) (by omega)
      have e2 := hN (i - M + 1) (by omega)
      simp only [show M + (i - M) = i by omega, show M + (i - M + 1) = i + 1 by omega] at e1 e2
      rw [e1, e2] at h; exact absurd h (tr_lt_irrefl _)
    · exact h.2 ho.symm
  have h3 : ∀ t ∈ A, ∃ v ∈ A, w t < w v := by
    intro t ht
    obtain ⟨-, -, -, hf | hs⟩ := hM t ht
    · exact h30 t ht hf
    · obtain ⟨ι, hc, i, hi, h⟩ := hsus t ht M hs
      have e : w t = ι := by have := hc i hi; rw [(hw t ht i hi).1] at this; exact Option.some.inj this
      rcases h with ⟨v, hv, h⟩ | ⟨v, hv, h4, h5⟩
      · exact ⟨v, hv, by rw [e]; exact hlt i v (w v) (hw v hv i hi).1 _ h⟩
      · obtain ⟨-, -, -, hf | hs'⟩ := hM v hv
        · have e' := h5 _ (hw v hv i hi).1
          obtain ⟨u, hu, h6⟩ := h30 v hv hf
          exact ⟨u, hu, by rw [e, ← e']; exact h6⟩
        · exact absurd (hs' i hi).1 h4
  obtain ⟨t, ht, hmax⟩ := max_bound w A hA
  obtain ⟨v, hv, h⟩ := h3 t ht
  have := hmax v hv; omega

end Jeongbon.Logic.Conc
