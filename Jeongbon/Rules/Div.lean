import Jeongbon.Rules.OneNum

/-!
# 부호 해석과 나눗셈·나머지의 뜻 (무신뢰, design.md 8.8)

의미론은 나눗셈을 유리수로 나눈 뒤 0 쪽으로 자르는 것으로 정의한다. 이것을 정수의 `tdiv`·`tmod`와 자연수의
`/`·`%`로 바꾼다. 비트 폭 `N`에 대해 한 번만 증명한다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

theorem i2n (n : Nat) : intToNat (n : Int) = some n := by simp [intToNat]
theorem nm1 {N : Nat} (hN : 0 < N) : (((N : Nat) : Int) - (((1 : Nat) : Nat) : Int)) = ((N - 1 : Nat) : Int) := by omega
theorem uok' {N i : Nat} (h : i < 2 ^ N) : (@uN.«%».ok? N i) = some (uN.«%» i) := by
  have h2 : (((2 : Nat) ^ N : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
  unfold uN.«%».ok?
  simp only [h2, intToNat, Int.natCast_nonneg, ite_true, Int.toNat_natCast, bind, Option.bind]
  simp; omega
theorem obind {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem signed_eq {N a : Nat} (hN : 0 < N) (ha : a < 2 ^ N) : «$signed_» N a = some (sgnN N a) := by
  have h2 : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  by_cases h : a < 2 ^ (N - 1)
  · simp only [«$signed_», nm1 hN, i2n, obind, h, sgnN, decide_true, ite_true]
  · have h3 : 2 ^ (N - 1) ≤ a := by omega
    simp only [«$signed_», nm1 hN, i2n, obind, h, h3, ha, sgnN, decide_true, decide_false, Bool.and_self, ite_true, ite_false]
    simp

theorem inv_signed_eq {N : Nat} {j : Int} (hN : 0 < N) (h1 : -((2 ^ (N - 1) : Nat) : Int) ≤ j)
    (h2 : j < ((2 ^ (N - 1) : Nat) : Int)) : «$inv_signed_» N j = some (unsgnN N j) := by
  have h3 : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (N - 1)
  unfold unsgnN
  by_cases h : 0 ≤ j
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have h4 : n < 2 ^ (N - 1) := by omega
    have e : ((n : Int) % ((2 ^ N : Nat) : Int)).toNat = n := by
      rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have h0 : (((0 : Nat) : Nat) : Int) ≤ (n : Int) := by omega
    simp only [«$inv_signed_», nm1 hN, i2n, obind, h0, h2, decide_true, Bool.and_self, ite_true]
  · have e : (j % ((2 ^ N : Nat) : Int)).toNat = (j + ((2 ^ N : Nat) : Int)).toNat := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e]
    have h0 : ¬ (((0 : Nat) : Nat) : Int) ≤ j := by omega
    have h5 : j < (((0 : Nat) : Nat) : Int) := by omega
    have h6 : (0:Int) ≤ j + ((2 ^ N : Nat) : Int) := by omega
    have h7 : intToNat (j + ((2 ^ N : Nat) : Int)) = some (j + ((2 ^ N : Nat) : Int)).toNat := by
      unfold intToNat; rw [ite_eq_left h6]
    have h8 : decide (-((2 ^ (N - 1) : Nat) : Int) ≤ j) = true := decide_eq_true h1
    simp only [«$inv_signed_», nm1 hN, i2n, obind, h0, h5, h7, h8, decide_true, decide_false, Bool.and_self,
      Bool.false_and, ite_true]
    simp

theorem floor_natdiv (a b : Nat) (hb : 0 < b) : ((a : Rat) / (b : Rat)).floor = ((a / b : Nat) : Int) := by
  have hb' : (0 : Rat) < (b : Rat) := by exact_mod_cast hb
  apply Int.le_antisymm
  · have h : ((a : Rat) / (b : Rat)).floor < ((a / b : Nat) : Int) + 1 := by
      rw [Rat.floor_lt_iff, Rat.div_lt_iff hb']
      have := Nat.lt_div_mul_add (a := a) hb
      have h2 : a < (a / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact this
      exact_mod_cast h2
    omega
  · rw [Rat.le_floor_iff, ← Rat.not_lt, Rat.div_lt_iff hb', Rat.not_lt]
    have := Nat.div_mul_le_self a b
    exact_mod_cast this

theorem ratTrunc_nat (a b : Nat) (hb : 0 < b) : ratTrunc ((a : Rat) / (b : Rat)) = ((a / b : Nat) : Int) := by
  have h : ¬ ((a : Rat) / (b : Rat)) < 0 := by
    rw [Rat.div_lt_iff (by exact_mod_cast hb), Rat.zero_mul, Rat.not_lt]; exact_mod_cast Nat.zero_le a
  unfold ratTrunc; rw [ite_eq_right h, floor_natdiv a b hb]

theorem ratTrunc_neg (q : Rat) : ratTrunc (-q) = - ratTrunc q := by
  unfold ratTrunc
  rcases (show q < 0 ∨ q = 0 ∨ 0 < q by grind) with h | h | h
  · have : ¬ -q < 0 := by grind
    simp [h, this]
  · subst h; decide
  · have h1 : -q < 0 := by grind
    have h2 : ¬ q < 0 := by grind
    simp [h1, h2]

theorem ratTrunc_int (a b : Int) (hb : b ≠ 0) : ratTrunc ((a : Rat) / (b : Rat)) = a.tdiv b := by
  have key : ∀ m n : Nat, 0 < n → ratTrunc ((((m : Nat) : Int) : Rat) / (((n : Nat) : Int) : Rat)) = ((m / n : Nat) : Int) :=
    fun m n h => by rw [Rat.intCast_natCast, Rat.intCast_natCast]; exact ratTrunc_nat m n h
  rcases Int.natAbs_eq a with ea | ea <;> rcases Int.natAbs_eq b with eb | eb <;>
    (generalize a.natAbs = m at ea; generalize hn : b.natAbs = n at eb; subst ea; subst eb
     have hn0 : 0 < n := by omega)
  · rw [key m n hn0]; simp
  · have e : ((((m : Nat) : Int) : Rat) / ((-((n : Nat) : Int) : Int) : Rat)) = -((((m : Nat) : Int) : Rat) / (((n : Nat) : Int) : Rat)) := by
      rw [Rat.intCast_neg]; grind
    rw [e, ratTrunc_neg, key m n hn0]; simp
  · have e : (((-((m : Nat) : Int) : Int) : Rat) / (((n : Nat) : Int) : Rat)) = -((((m : Nat) : Int) : Rat) / (((n : Nat) : Int) : Rat)) := by
      rw [Rat.intCast_neg]; grind
    rw [e, ratTrunc_neg, key m n hn0]; simp
  · have e : (((-((m : Nat) : Int) : Int) : Rat) / ((-((n : Nat) : Int) : Int) : Rat)) = ((((m : Nat) : Int) : Rat) / (((n : Nat) : Int) : Rat)) := by
      rw [Rat.intCast_neg, Rat.intCast_neg]; grind
    rw [e, key m n hn0]; simp

/-! ## 나눗셈과 나머지 -/

/-- 부호 없는 나눗셈: 0으로 나누면 결과가 없다(trap) -/
theorem idiv_u {N a b : Nat} (ha : a < 2 ^ N) :
    «$idiv_» N .U (uN.«%» a) (uN.«%» b) = some (if b = 0 then none else some (uN.«%» (a / b))) := by
  cases b with
  | zero => rfl
  | succ b =>
    have h1 : ((((b + 1 : Nat) : Nat) : Rat)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    have h2 : a / (b + 1) < 2 ^ N := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
    simp only [«$idiv_», ratDiv, h1, ne_eq, not_false_eq_true, ite_true, obind, «$truncz», ratTrunc_nat a (b+1) (by omega), i2n, uok' h2]
    simp

theorem irem_u {N a b : Nat} (ha : a < 2 ^ N) :
    «$irem_» N .U (uN.«%» a) (uN.«%» b) = some (if b = 0 then none else some (uN.«%» (a % b))) := by
  cases b with
  | zero => rfl
  | succ b =>
    have h1 : ((((b + 1 : Nat) : Nat) : Rat)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    have h2 : a % (b + 1) < 2 ^ N := Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
    have h3 : (((a : Nat) : Int) - (((b + 1 : Nat) : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) = ((a % (b + 1) : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_ediv, Int.emod_def]
    simp only [«$irem_», ratDiv, h1, ne_eq, not_false_eq_true, ite_true, obind, «$truncz», ratTrunc_nat a (b+1) (by omega), h3, i2n, uok' h2]
    simp

theorem two_pow_pred {N : Nat} (hN : 0 < N) : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega
theorem sgnN_lo {N a : Nat} (hN : 0 < N) (ha : a < 2 ^ N) : -((2 ^ (N - 1) : Nat) : Int) ≤ sgnN N a := by
  have := two_pow_pred hN; unfold sgnN; split <;> omega
theorem sgnN_hi {N a : Nat} (hN : 0 < N) (ha : a < 2 ^ N) : sgnN N a < ((2 ^ (N - 1) : Nat) : Int) := by
  have := two_pow_pred hN; unfold sgnN; split <;> omega
theorem unsgnN_lt (N : Nat) (j : Int) : unsgnN N j < 2 ^ N := by
  unfold unsgnN
  have := Int.emod_lt_of_pos j (show (0:Int) < ((2 ^ N : Nat) : Int) by exact_mod_cast Nat.two_pow_pos N)
  have := Int.emod_nonneg j (show ((2 ^ N : Nat) : Int) ≠ 0 by exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos N)))
  omega
theorem sgnN_zero {N a : Nat} (hN : 0 < N) (ha : a < 2 ^ N) : sgnN N a = 0 ↔ a = 0 := by
  have := two_pow_pred hN; unfold sgnN; split <;> omega

/-- 부호 있는 나눗셈의 넘침: 가장 작은 수를 -1로 나눌 때뿐이다 -/
theorem tdiv_range {a b : Int} {M : Nat} (h1 : -(M : Int) ≤ a) (h2 : a < M) (hb : b ≠ 0) (hn : a.tdiv b ≠ M) :
    -(M : Int) ≤ a.tdiv b ∧ a.tdiv b < M := by
  have h : (a.tdiv b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  omega

theorem idiv_s {N a b : Nat} (hN : 0 < N) (ha : a < 2 ^ N) (hb : b < 2 ^ N) :
    «$idiv_» N .S (uN.«%» a) (uN.«%» b) =
      some (if b = 0 ∨ (sgnN N a).tdiv (sgnN N b) = ((2 ^ (N - 1) : Nat) : Int) then none
        else some (uN.«%» (unsgnN N ((sgnN N a).tdiv (sgnN N b))))) := by
  cases b with
  | zero => simp [«$idiv_»]
  | succ b =>
    have h0 : sgnN N (b + 1) ≠ 0 := by rw [ne_eq, sgnN_zero hN hb]; omega
    have h1 : ((sgnN N (b + 1) : Int) : Rat) ≠ 0 := by exact_mod_cast h0
    have h5 := ratTrunc_int (sgnN N a) _ h0
    have hd : (((sgnN N a : Int) : Rat) / ((sgnN N (b + 1) : Int) : Rat) = (((2 ^ (N - 1) : Nat) : Nat) : Rat)) ↔
        (sgnN N a).tdiv (sgnN N (b + 1)) = ((2 ^ (N - 1) : Nat) : Int) := by
      constructor
      · intro h; rw [h] at h5; rw [← h5]
        have := ratTrunc_nat (2 ^ (N - 1)) 1 (by omega)
        rw [Nat.div_one] at this; rw [← this]; congr 1; grind
      · intro h
        have h6 : (sgnN N a).natAbs = (sgnN N (b + 1)).natAbs * 2 ^ (N - 1) := by
          have h7 : (sgnN N a).natAbs / (sgnN N (b + 1)).natAbs = 2 ^ (N - 1) := by
            have := Int.natAbs_tdiv (sgnN N a) (sgnN N (b + 1)); rw [h] at this; exact this.symm.trans (Int.natAbs_natCast _)
          have h8 := sgnN_lo hN ha
          have h9 := sgnN_hi hN ha
          have h10 : (sgnN N a).natAbs ≤ 2 ^ (N - 1) := by omega
          have h11 := Nat.div_mul_le_self (sgnN N a).natAbs (sgnN N (b + 1)).natAbs
          rw [h7] at h11
          have h12 : 1 ≤ (sgnN N (b + 1)).natAbs := by omega
          have h13 : 2 ^ (N - 1) * 1 ≤ 2 ^ (N - 1) * (sgnN N (b + 1)).natAbs := Nat.mul_le_mul_left _ h12
          rw [Nat.mul_comm] ; omega
        have h7 : (sgnN N b.succ) ∣ sgnN N a := Int.natAbs_dvd_natAbs.mp ⟨_, h6⟩
        have h8 : sgnN N a = sgnN N (b + 1) * ((2 ^ (N - 1) : Nat) : Int) := by
          rw [← h]; exact (Int.mul_tdiv_cancel' h7).symm
        have h9 : ((sgnN N a : Int) : Rat) = ((sgnN N (b + 1) : Int) : Rat) * (((2 ^ (N - 1) : Nat) : Nat) : Rat) := by
          exact_mod_cast h8
        rw [h9]; grind
    simp only [«$idiv_», signed_eq hN ha, signed_eq hN hb, ratDiv, h1, ne_eq, not_false_eq_true, ite_true, obind, nm1 hN, i2n,
      «$truncz», h5, hd]
    by_cases ho : (sgnN N a).tdiv (sgnN N (b + 1)) = ((2 ^ (N - 1) : Nat) : Int)
    · simp [ho]
    · obtain ⟨r1, r2⟩ := tdiv_range (sgnN_lo hN ha) (sgnN_hi hN ha) h0 ho
      simp only [ho, decide_false, inv_signed_eq hN r1 r2, obind, uok' (unsgnN_lt N _)]
      simp

theorem guessC_uniq {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} {g : G} {r : R}
    (h1 : ok g) (h2 : k g = some (some r)) (h3 : ∀ g' r', k g' = some (some r') → r' = r) : guessC ok k = some (some r) := by
  have h : ∃ r g, ok g ∧ k g = some (some r) := ⟨r, g, h1, h2⟩
  unfold guessC; rw [dite_eq_left h]
  obtain ⟨g', -, h4⟩ := Classical.choose_spec h
  rw [h3 _ _ h4]

theorem irem_s {N a b : Nat} (hN : 0 < N) (ha : a < 2 ^ N) (hb : b < 2 ^ N) :
    «$irem_» N .S (uN.«%» a) (uN.«%» b) =
      some (if b = 0 then none else some (uN.«%» (unsgnN N ((sgnN N a).tmod (sgnN N b))))) := by
  cases b with
  | zero => simp [«$irem_»]
  | succ b =>
    have h0 : sgnN N (b + 1) ≠ 0 := by rw [ne_eq, sgnN_zero hN hb]; omega
    have h1 : ((sgnN N (b + 1) : Int) : Rat) ≠ 0 := by exact_mod_cast h0
    have h5 := ratTrunc_int (sgnN N a) _ h0
    have h6 : sgnN N a - sgnN N (b + 1) * (sgnN N a).tdiv (sgnN N (b + 1)) = (sgnN N a).tmod (sgnN N (b + 1)) := by
      rw [Int.tmod_def]
    have h8 := sgnN_lo hN ha
    have h9 := sgnN_hi hN ha
    have h7 : ((sgnN N a).tmod (sgnN N (b + 1))).natAbs ≤ (sgnN N a).natAbs := by
      rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
    have h10 : (sgnN N a).tmod (sgnN N (b + 1)) < ((2 ^ (N - 1) : Nat) : Int) := by
      by_cases h : sgnN N a = -((2 ^ (N - 1) : Nat) : Int)
      · have h12 : (sgnN N a).tmod (sgnN N (b + 1)) ≤ 0 := by
          have h13 := Int.tmod_nonneg (a := -sgnN N a) (sgnN N (b + 1)) (by omega)
          rw [Int.neg_tmod] at h13; omega
        have := Nat.two_pow_pos (N - 1); omega
      · omega
    have h11 : -((2 ^ (N - 1) : Nat) : Int) ≤ (sgnN N a).tmod (sgnN N (b + 1)) := by omega
    simp only [«$irem_», signed_eq hN ha, signed_eq hN hb, obind]
    rw [guessC_uniq (g := (sgnN N a, sgnN N (b + 1))) (r := some (uN.«%» (unsgnN N ((sgnN N a).tmod (sgnN N (b + 1))))) ) trivial]
    · simp
    · simp only [decide_true, Bool.and_self, ite_true, ratDiv, h1, ne_eq, not_false_eq_true, obind, «$truncz», h5, h6,
        inv_signed_eq hN h11 h10, uok' (unsgnN_lt N _)]
    · rintro ⟨x, y⟩ r' h
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp only [ratDiv, h1, ne_eq, not_false_eq_true, ite_true, obind, «$truncz», h5, h6,
          inv_signed_eq hN h11 h10, uok' (unsgnN_lt N _)] at h
        injection h with h; injection h with h; exact h.symm
      · cases h
end Jeongbon.Rules
