import Jeongbon.Rules.Bytes

/-!
# 반올림을 계산한다 (무신뢰, design.md 8.4)

신뢰 대상 `ieeeR`는 "가장 가까운 값, 비기면 짝수"를 고전 선택으로 고른다. 여기서는 같은 값을 계산하는 `cieee`를 만들고
둘이 같다는 것을 증명한다. 유한한 값들을 비트 순서 `b`로 세면(`sv b · 2^(emin - M)`) 크기 순서와 같으므로, 이분 탐색으로
`r`의 바로 아래 값을 찾는다. `r`은 비교로만 쓰므로 유리수와 제곱근에 같은 알고리즘을 쓴다.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Jeongbon.Num
open Jeongbon.Wasm Jeongbon.Rules

/-- 형식: 비트 수, 가수 비트 수, 지수 비트 수 -/
inductive Fmt : Nat → Nat → Nat → Prop
  | f32 : Fmt 32 23 8
  | f64 : Fmt 64 52 11

section
variable {N M E : Nat}

theorem Fmt.sig (h : Fmt N M E) : sigM N = M := by cases h <;> rfl
theorem Fmt.exp (h : Fmt N M E) : expE N = E := by cases h <;> rfl
theorem Fmt.M1 (h : Fmt N M E) : 1 ≤ M := by cases h <;> decide
theorem Fmt.E2 (h : Fmt N M E) : 2 ≤ E := by cases h <;> decide

/-- 적격성 조건을 꺼낸다 -/
theorem wf_inv {x : fNmag N} (h : fNmag.wf N x) : match x with
    | .NORM m e => fNmag.wf N (.NORM m e) ∧ (fNmag.NORM.ok? N m e).isSome
    | .SUBNORM m => (fNmag.SUBNORM.ok? N m).isSome
    | .NAN m => (fNmag.NAN.ok? N m).isSome
    | .INF => True := by
  cases h with
  | NORM h => exact ⟨.NORM h, by unfold fNmag.NORM.ok?; rw [if_pos h]; rfl⟩
  | SUBNORM h => dsimp only; unfold fNmag.SUBNORM.ok?; rw [if_pos h]; rfl
  | INF => trivial
  | NAN h => dsimp only; unfold fNmag.NAN.ok?; rw [if_pos h]; rfl

theorem Fmt.norm (h : Fmt N M E) {m : Nat} {e : Int} :
    fNmag.wf N (.NORM m e) ↔ m < 2 ^ M ∧ 2 - ((2 ^ (E - 1) : Nat) : Int) ≤ e ∧ e ≤ ((2 ^ (E - 1) : Nat) : Int) - 1 := by
  constructor
  · intro hw
    have := (wf_inv hw).2
    unfold fNmag.NORM.ok? at this
    split at this <;> first | (cases this; done) | skip
    rename_i h1
    cases h <;> simp [«$M», «$E», «$signif», «$expon», intToNat] at h1 ⊢ <;> omega
  · intro hw
    refine .NORM ?_
    cases h <;> simp [«$M», «$E», «$signif», «$expon», intToNat] at hw ⊢ <;> omega

theorem Fmt.subnorm (h : Fmt N M E) {m : Nat} : fNmag.wf N (.SUBNORM m) ↔ m < 2 ^ M := by
  constructor
  · intro hw
    have := wf_inv hw
    dsimp only at this
    unfold fNmag.SUBNORM.ok? at this
    split at this <;> first | (cases this; done) | skip
    rename_i h1
    obtain ⟨e, h1⟩ := h1
    cases h <;> simp [«$M», «$E», «$signif», «$expon», intToNat] at h1 ⊢ <;> exact h1.1
  · intro hw
    refine .SUBNORM ⟨2 - ((2 ^ (E - 1) : Nat) : Int), ?_⟩
    cases h <;> simp [«$M», «$E», «$signif», «$expon», intToNat] at hw ⊢ <;> omega

theorem Fmt.nan (h : Fmt N M E) {m : Nat} : fNmag.wf N (.NAN m) ↔ 1 ≤ m ∧ m < 2 ^ M := by
  constructor
  · intro hw
    have := wf_inv hw
    dsimp only at this
    unfold fNmag.NAN.ok? at this
    split at this <;> first | (cases this; done) | skip
    rename_i h1
    cases h <;> simp [«$M», «$signif»] at h1 ⊢ <;> omega
  · intro hw
    refine .NAN ?_
    cases h <;> simp [«$M», «$signif»] at hw ⊢ <;> omega

theorem fN_wf {z : fN N} : fN.wf N z ↔ fNmag.wf N (fmag z) := by
  cases z <;> constructor <;> intro h
  · cases h; assumption
  · exact .POS h
  · cases h; assumption
  · exact .NEG h

theorem rle_cases {a b : Rat} (h : a ≤ b) : a < b ∨ a = b := by grind
theorem eq_sub_int {a b c : Int} (h : a = b + c) : b = a - c := by omega

/-! ## 비트 순서로 센 크기 -/

/-- 크기를 가장 작은 단위로 센 것 -/
def sv (M b : Nat) : Nat := if b / 2 ^ M = 0 then b % 2 ^ M else (2 ^ M + b % 2 ^ M) * 2 ^ (b / 2 ^ M - 1)

theorem sv_lt (M b : Nat) : sv M b < sv M (b + 1) := by
  have hp : 0 < 2 ^ M := Nat.two_pow_pos M
  have h1 := Nat.div_add_mod b (2 ^ M)
  have h2 := Nat.mod_lt b hp
  generalize hq : b / 2 ^ M = q at h1
  generalize hr : b % 2 ^ M = r at h1 h2
  by_cases hc : r + 1 < 2 ^ M
  · have e1 : (b + 1) / 2 ^ M = q := by
      rw [show b + 1 = r + 1 + 2 ^ M * q by omega, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hc]; omega
    have e2 : (b + 1) % 2 ^ M = r + 1 := by
      rw [show b + 1 = r + 1 + 2 ^ M * q by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    unfold sv; rw [hq, hr, e1, e2]
    split
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have e0 : b + 1 = 2 ^ M * (q + 1) := by rw [Nat.mul_add]; omega
    have e1 : (b + 1) / 2 ^ M = q + 1 := by rw [e0, Nat.mul_div_cancel_left _ hp]
    have e2 : (b + 1) % 2 ^ M = 0 := by rw [e0, Nat.mul_mod_right]
    unfold sv; rw [hq, hr, e1, e2]
    rw [if_neg (Nat.succ_ne_zero q)]
    split
    · next h => subst h; simp; omega
    · next h =>
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.add_zero, Nat.pow_succ]
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      calc (2 ^ M + r) * 2 ^ k < (2 ^ M * 2) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) this
        _ = 2 ^ M * (2 ^ k * 2) := by rw [Nat.mul_assoc, Nat.mul_comm 2]

theorem sv_mono (M : Nat) {a b : Nat} (h : a < b) : sv M a < sv M b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hc : a = b
    · subst hc; exact sv_lt M a
    · exact Nat.lt_trans (ih (by omega)) (sv_lt M b)

/-- 비트 `b`(부호 뺀 것)의 크기 -/
def ofB (M E b : Nat) : fNmag N :=
  if b / 2 ^ M = 0 then .SUBNORM (b % 2 ^ M) else .NORM (b % 2 ^ M) (((b / 2 ^ M : Nat) : Int) - ((2 ^ (E - 1) - 1 : Nat) : Int))

/-- 무한대의 자리 -/
def binf (M E : Nat) : Nat := (2 ^ E - 1) * 2 ^ M

/-- 가장 작은 단위 -/
def unit (M E : Nat) : Rat := pow2 (2 - ((2 ^ (E - 1) : Nat) : Int) - (M : Int))

theorem pow2_eq (e : Int) : pow2 e = (2 : Rat) ^ e := by
  unfold pow2
  split
  · next h =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [Rat.zpow_natCast]
  · next h =>
    obtain ⟨n, rfl⟩ : ∃ n : Nat, e = -(n : Int) := ⟨(-e).toNat, by omega⟩
    simp [Rat.zpow_neg, Rat.zpow_natCast, Rat.div_def]

theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b := by
  simp only [pow2_eq]; exact Rat.zpow_add (by decide) a b

theorem pow2_nat (n : Nat) : pow2 (n : Int) = ((2 ^ n : Nat) : Rat) := by simp [pow2]

theorem pow2_pos (e : Int) : 0 < pow2 e := by
  rw [pow2_eq]; exact Rat.zpow_pos (by decide)

theorem unit_pos : 0 < unit M E := pow2_pos _

/-- 비트 `b`의 값 -/
def fval (M E b : Nat) : Rat := (sv M b : Rat) * unit M E

theorem fval_lt {a b : Nat} (h : a < b) : fval M E a < fval M E b :=
  Rat.mul_lt_mul_of_pos_right (by exact_mod_cast sv_mono M h) unit_pos

theorem fval_zero : fval M E 0 = 0 := by simp [fval, sv]

theorem fval_inj {a b : Nat} (h : fval M E a = fval M E b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · have := fval_lt (M := M) (E := E) h1; rw [h] at this; exact absurd this (Rat.lt_irrefl)
  · exact h1
  · have := fval_lt (M := M) (E := E) h1; rw [h] at this; exact absurd this (Rat.lt_irrefl)

theorem magQ_ofB (h : Fmt N M E) (b : Nat) : magQ (ofB (N := N) M E b) = fval M E b := by
  unfold ofB fval sv unit
  have hE := h.E2
  split <;> rename_i hb
  · simp only [magQ, h.sig, h.exp]
    rw [Rat.mul_assoc, ← pow2_add]; congr 2; omega
  · simp only [magQ, h.sig, h.exp]
    have hp : 1 ≤ 2 ^ (E - 1) := Nat.two_pow_pos _
    generalize b % 2 ^ M = r
    obtain ⟨k, hk⟩ : ∃ k, b / 2 ^ M = k + 1 := Nat.exists_eq_succ_of_ne_zero hb
    rw [hk, Nat.add_sub_cancel]
    have e1 : (1 : Rat) + (r : Rat) * pow2 (-(M : Int)) = ((2 ^ M + r : Nat) : Rat) * pow2 (-(M : Int)) := by
      have : pow2 (M : Int) * pow2 (-(M : Int)) = 1 := by rw [← pow2_add, Int.add_right_neg]; simp [pow2]
      rw [pow2_nat] at this
      rw [Rat.natCast_add, Rat.add_mul, this]
    rw [e1, Rat.natCast_mul, Rat.mul_assoc, Rat.mul_assoc, ← pow2_nat k, ← pow2_add, ← pow2_add]
    congr 2; omega

/-! ## 유한 값 = 무한대보다 작은 비트 -/

theorem binf_div {b : Nat} (hb : b < binf M E) : b / 2 ^ M < 2 ^ E - 1 :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos M)).mpr hb

theorem two_E (hE : 2 ≤ E) : 2 ^ E = 2 * 2 ^ (E - 1) ∧ 2 ≤ 2 ^ (E - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, E = k + 2 := ⟨E - 2, by omega⟩
  have : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ]; omega

theorem ofB_wf (h : Fmt N M E) {b : Nat} (hb : b < binf M E) : fNmag.wf N (ofB M E b) := by
  have h1 := binf_div hb
  have h2 := Nat.mod_lt b (Nat.two_pow_pos M)
  have := two_E h.E2
  unfold ofB
  split
  · exact h.subnorm.mpr h2
  · refine h.norm.mpr ⟨h2, ?_, ?_⟩ <;> (generalize (2 : Nat) ^ E = X at *; generalize (2 : Nat) ^ (E - 1) = P at *; generalize b / 2 ^ M = q at *; omega)

theorem ofB_fin {b : Nat} (s : Bool) : isFin (fmk s (ofB (N := N) M E b)) = true := by
  unfold ofB; split <;> cases s <;> rfl

theorem ofB_mant (b : Nat) : mantissa (ofB (N := N) M E b) = b % 2 ^ M := by
  unfold ofB; split <;> rfl

/-- 적격한 유한 크기는 비트에서 온다 -/
theorem exists_b (h : Fmt N M E) {a : fNmag N} (hw : fNmag.wf N a) (hf : isFin (fN.POS a) = true) :
    ∃ b, b < binf M E ∧ a = ofB M E b := by
  have hp : 0 < 2 ^ M := Nat.two_pow_pos M
  have hE := two_E h.E2
  cases a with
  | INF => cases hf
  | NAN m => cases hf
  | SUBNORM m =>
    have hm := h.subnorm.mp hw
    refine ⟨m, ?_, ?_⟩
    · unfold binf
      calc m < 1 * 2 ^ M := by rw [Nat.one_mul]; exact hm
        _ ≤ _ := Nat.mul_le_mul_right _ (by generalize (2 : Nat) ^ E = X at *; generalize (2 : Nat) ^ (E - 1) = P at *; omega)
    · unfold ofB; rw [Nat.div_eq_of_lt hm, if_pos rfl, Nat.mod_eq_of_lt hm]
  | NORM m e =>
    obtain ⟨hm, h1, h2⟩ := h.norm.mp hw
    obtain ⟨q, hq⟩ : ∃ q : Nat, (q : Int) = e + ((2 ^ (E - 1) - 1 : Nat) : Int) := ⟨(e + ((2 ^ (E - 1) - 1 : Nat) : Int)).toNat, by generalize (2 : Nat) ^ (E - 1) = P at *; omega⟩
    have e1 : (m + 2 ^ M * q) / 2 ^ M = q := by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hm, Nat.zero_add]
    have e2 : (m + 2 ^ M * q) % 2 ^ M = m := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    refine ⟨m + 2 ^ M * q, ?_, ?_⟩
    · unfold binf
      rw [← Nat.div_lt_iff_lt_mul hp, e1]; generalize (2 : Nat) ^ E = X at *; generalize (2 : Nat) ^ (E - 1) = P at *; omega
    · unfold ofB; rw [e1, e2, if_neg (by generalize (2 : Nat) ^ (E - 1) = P at *; omega)]; exact congrArg _ (eq_sub_int hq)

theorem vOf_fmk (h : Fmt N M E) (s : Bool) (b : Nat) :
    vOf (fmk s (ofB (N := N) M E b)) = if s then -(fval M E b) else fval M E b := by
  cases s <;> simp [vOf, fmk, fneg?, qOf, fmag, magQ_ofB h]

/-- 유한 값마다 부호와 비트가 있다 -/
theorem fin_iff (h : Fmt N M E) {z : fN N} : (fN.wf N z ∧ isFin z = true) ↔ ∃ s b, b < binf M E ∧ z = fmk s (ofB M E b) := by
  constructor
  · rintro ⟨hw, hf⟩
    obtain ⟨b, hb, e⟩ := exists_b h (fN_wf.mp hw) (by simpa [isFin, isNan, isInf, fmag] using hf)
    refine ⟨fneg? z, b, hb, ?_⟩
    rw [← e]; cases z <;> rfl
  · rintro ⟨s, b, hb, rfl⟩
    refine ⟨fN_wf.mpr ?_, ofB_fin s⟩
    have := ofB_wf h hb
    cases s <;> exact this

theorem fval_nonneg (b : Nat) : 0 ≤ fval M E b := by
  rcases Nat.eq_zero_or_pos b with rfl | h
  · rw [fval_zero]; exact Rat.le_refl
  · have := fval_lt (M := M) (E := E) h; rw [fval_zero] at this; exact Rat.le_of_lt this

theorem fval_pos {b : Nat} (h : 0 < b) : 0 < fval M E b := by
  have := fval_lt (M := M) (E := E) h; rwa [fval_zero] at this

theorem fval_binf (h : Fmt N M E) : fval M E (binf M E) = limitQ N := by
  have hp : 0 < 2 ^ M := Nat.two_pow_pos M
  have := two_E h.E2
  have e1 : binf M E / 2 ^ M = 2 ^ E - 1 := Nat.mul_div_cancel _ hp
  have e2 : binf M E % 2 ^ M = 0 := Nat.mul_mod_left _ _
  unfold fval sv unit limitQ
  rw [e1, e2, if_neg (by omega), h.exp, Nat.add_zero, ← Nat.pow_add, ← pow2_nat, ← pow2_nat, ← pow2_add]
  congr 1; omega

theorem limit_pos : 0 < limitQ N := by
  unfold limitQ; exact_mod_cast Nat.two_pow_pos _

theorem exactQ_iff (h : Fmt N M E) {q : Rat} : exactQ N q ↔ ∃ b, b < binf M E ∧ (q = fval M E b ∨ q = -(fval M E b)) := by
  constructor
  · rintro ⟨z, hw, hf, rfl⟩
    obtain ⟨s, b, hb, rfl⟩ := (fin_iff h).mp ⟨hw, hf⟩
    refine ⟨b, hb, ?_⟩
    rw [vOf_fmk h]; cases s <;> simp
  · rintro ⟨b, hb, e⟩
    rcases e with rfl | rfl
    · obtain ⟨h1, h2⟩ := (fin_iff h).mpr ⟨false, b, hb, rfl⟩
      exact ⟨_, h1, h2, by rw [vOf_fmk h]; rfl⟩
    · obtain ⟨h1, h2⟩ := (fin_iff h).mpr ⟨true, b, hb, rfl⟩
      exact ⟨_, h1, h2, by rw [vOf_fmk h]; rfl⟩

/-- 후보 = ± 비트 값 (무한대 자리까지) -/
theorem candQ_iff (h : Fmt N M E) {q : Rat} : candQ N q ↔ ∃ b, b ≤ binf M E ∧ (q = fval M E b ∨ q = -(fval M E b)) := by
  unfold candQ
  rw [exactQ_iff h, ← fval_binf h]
  constructor
  · rintro (⟨b, hb, e⟩ | e | e)
    · exact ⟨b, by omega, e⟩
    · exact ⟨_, Nat.le_refl _, .inl e⟩
    · exact ⟨_, Nat.le_refl _, .inr e⟩
  · rintro ⟨b, hb, e⟩
    by_cases hc : b = binf M E
    · subst hc; exact .inr e
    · exact .inl ⟨b, by omega, e⟩

/-- 0이 아닌 값의 표현은 하나다 -/
theorem exactF_fval (h : Fmt N M E) {b : Nat} (s : Bool) (h0 : 0 < b) (hb : b < binf M E) :
    exactF N (if s then -(fval M E b) else fval M E b) = fmk s (ofB M E b) := by
  have hex : ∃ z : fN N, fN.wf N z ∧ isFin z = true ∧ vOf z = (if s then -(fval M E b) else fval M E b) := by
    obtain ⟨h1, h2⟩ := (fin_iff h).mpr ⟨s, b, hb, rfl⟩
    exact ⟨_, h1, h2, vOf_fmk h s b⟩
  unfold exactF
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
  revert h1 h2 h3
  generalize Classical.choose hex = z
  intro h1 h2 h3
  obtain ⟨s', b', hb', rfl⟩ := (fin_iff h).mp ⟨h1, h2⟩
  rw [vOf_fmk h] at h3
  have p1 := fval_pos (M := M) (E := E) h0
  have p2 := fval_nonneg (M := M) (E := E) b'
  have : s' = s ∧ fval M E b' = fval M E b := by
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, if_false, if_true] at h3 <;> first
      | exact ⟨rfl, by grind⟩
      | (exfalso; grind)
  obtain ⟨rfl, h4⟩ := this
  rw [fval_inj h4]

/-! ## 이분 탐색 -/

/-- `p lo`이고 `¬ p hi`일 때 둘 사이에서 넘어가는 자리 -/
def bsearch (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n + 1, lo, hi => if hi ≤ lo + 1 then lo else if p ((lo + hi) / 2) then bsearch p n ((lo + hi) / 2) hi else bsearch p n lo ((lo + hi) / 2)

theorem bsearch_spec (p : Nat → Bool) : ∀ (n lo hi : Nat), lo < hi → hi - lo ≤ 2 ^ n → p lo = true → p hi = false →
    p (bsearch p n lo hi) = true ∧ p (bsearch p n lo hi + 1) = false ∧ lo ≤ bsearch p n lo hi ∧ bsearch p n lo hi < hi
  | 0, lo, hi, h, h1, h2, h3 => by
    have : hi = lo + 1 := by simp at h1; omega
    subst this; exact ⟨h2, h3, Nat.le_refl _, h⟩
  | n + 1, lo, hi, h, h1, h2, h3 => by
    unfold bsearch
    rw [Nat.pow_succ] at h1
    split
    · have : hi = lo + 1 := by omega
      subst this; exact ⟨h2, h3, Nat.le_refl _, h⟩
    · split
      · next h4 =>
        obtain ⟨a, b, c, d⟩ := bsearch_spec p n ((lo + hi) / 2) hi (by omega) (by omega) h4 h3
        exact ⟨a, b, by omega, d⟩
      · next h4 =>
        obtain ⟨a, b, c, d⟩ := bsearch_spec p n lo ((lo + hi) / 2) (by omega) (by omega) h2 (by simpa using h4)
        exact ⟨a, b, c, by omega⟩

/-! ## 반올림 -/

/-- 비교가 한 점을 가리킨다 -/
structure Cut (r : Real') : Prop where
  up : ∀ p q, p < q → r p ≠ .gt → r q = .lt
  down : ∀ p q, p < q → r q ≠ .lt → r p = .gt

theorem Cut.ofRat (x : Rat) : Cut (ofRat x) := by
  constructor <;> intro p q h h1 <;> unfold Wasm.ofRat rcmp at * <;> grind

/-- 반대 부호 -/
def rneg (r : Real') : Real' := fun q => (r (-q)).swap

/-- 0보다 큰 `r`을 반올림한 비트 -/
def roundB (M E : Nat) (r : Real') : Nat :=
  if r (fval M E (binf M E)) ≠ .lt then binf M E
  else
    let b := bsearch (fun b => decide (r (fval M E b) ≠ .lt)) (M + E) 0 (binf M E)
    if r (fval M E b) = .eq then b
    else match r ((fval M E b + fval M E (b + 1)) / 2) with
      | .lt => b
      | .gt => b + 1
      | .eq => if b % 2 = 0 then b else b + 1

/-- 비트의 크기 (무한대까지) -/
def ofBI (M E b : Nat) : fNmag N := if b < binf M E then ofB M E b else .INF

/-- `ieeeR`를 계산한다 -/
def cieee (N M E : Nat) (r : Real') : fN N :=
  match r 0 with
  | .eq => fZero N false
  | .gt => .POS (ofBI M E (roundB M E r))
  | .lt => .NEG (ofBI M E (roundB M E (rneg r)))

/-- `roundB`가 고르는 자리의 뜻 -/
structure Rounds (M E : Nat) (r : Real') (b : Nat) : Prop where
  lt : b < binf M E
  lo : r (fval M E b) = .gt
  hi : r (fval M E (b + 1)) = .lt

theorem binf_le (hM : 1 ≤ M) (hE : 2 ≤ E) : binf M E ≤ 2 ^ (M + E) ∧ 0 < binf M E ∧ binf M E % 2 = 0 := by
  have h := two_E hE
  have hp : 0 < 2 ^ M := Nat.two_pow_pos M
  unfold binf
  refine ⟨?_, Nat.mul_pos (by omega) hp, ?_⟩
  · rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]

/-- 세 경우: 넘침, 정확한 값, 두 이웃 사이 -/
theorem roundB_cases (h : Fmt N M E) {r : Real'} (h0 : r 0 = .gt) :
    (r (limitQ N) ≠ .lt ∧ roundB M E r = binf M E) ∨
    (r (limitQ N) = .lt ∧ ∃ b, 0 < b ∧ b < binf M E ∧ r (fval M E b) = .eq ∧ roundB M E r = b) ∨
    (r (limitQ N) = .lt ∧ ∃ b, Rounds M E r b ∧ roundB M E r = match r ((fval M E b + fval M E (b + 1)) / 2) with
      | .lt => b
      | .gt => b + 1
      | .eq => if b % 2 = 0 then b else b + 1) := by
  obtain ⟨g1, g2, g3⟩ := binf_le h.M1 h.E2
  unfold roundB
  rw [fval_binf h]
  by_cases hc : r (limitQ N) = .lt
  · right
    rw [if_neg (by simp [hc])]
    obtain ⟨a, b, c, d⟩ := bsearch_spec (fun b => decide (r (fval M E b) ≠ .lt)) (M + E) 0 (binf M E) g2 (by omega)
      (by simp [fval_zero, h0]) (by simp [fval_binf h, hc])
    generalize bsearch _ (M + E) 0 (binf M E) = x at a b c d
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not] at a b
    dsimp only
    by_cases he : r (fval M E x) = .eq
    · refine .inl ⟨hc, x, ?_, d, he, by rw [if_pos he]⟩
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · rw [fval_zero, h0] at he; cases he
      · exact hx
    · refine .inr ⟨hc, x, ⟨d, ?_, b⟩, by rw [if_neg he]⟩
      cases hr : r (fval M E x) <;> simp_all
  · left; exact ⟨hc, by rw [if_pos hc]⟩

theorem ofBI_binf : ofBI (N := N) M E (binf M E) = .INF := by unfold ofBI; rw [if_neg (Nat.lt_irrefl _)]
theorem ofBI_lt {b : Nat} (hb : b < binf M E) : ofBI (N := N) M E b = ofB M E b := by unfold ofBI; rw [if_pos hb]

/-- 정확히 나타나는 값 -/
theorem ieee_exact (h : Fmt N M E) {r : Real'} (hr : Cut r) (s : Bool) {b : Nat} (h0 : 0 < b) (hb : b < binf M E)
    (he : r (if s then -(fval M E b) else fval M E b) = .eq) : ieeeR N r = fmk s (ofB M E b) := by
  have p1 := fval_pos (M := M) (E := E) h0
  have hq : ∀ q, r q = .eq → q = (if s then -(fval M E b) else fval M E b) := by
    intro q hq
    rcases Std.lt_trichotomy q (if s then -(fval M E b) else fval M E b) with h1 | h1 | h1
    · have := hr.up _ _ h1 (by simp [hq]); rw [he] at this; cases this
    · exact h1
    · have := hr.up _ _ h1 (by simp [he]); rw [hq] at this; cases this
  have hz : r 0 ≠ .eq := by
    intro h2; have := hq _ h2; cases s <;> simp at this <;> grind
  have hex : ∃ q, exactQ N q ∧ r q = .eq := ⟨_, (exactQ_iff h).mpr ⟨b, hb, by cases s <;> simp⟩, he⟩
  unfold ieeeR
  rw [if_neg hz, dif_pos hex, hq _ (Classical.choose_spec hex).2]
  exact exactF_fval h s h0 hb

theorem not_exact (h : Fmt N M E) {r : Real'} (hr : Cut r) (s : Bool) {b : Nat}
    (h1 : r (if s then -(fval M E (b + 1)) else fval M E b) = .gt) (h2 : r (if s then -(fval M E b) else fval M E (b + 1)) = .lt)
    {q : Rat} (hq : candQ N q) : (q ≤ (if s then -(fval M E (b + 1)) else fval M E b)) ∨ (if s then -(fval M E b) else fval M E (b + 1)) ≤ q := by
  obtain ⟨c, -, e⟩ := (candQ_iff h).mp hq
  have n1 := fval_nonneg (M := M) (E := E) b
  have n2 := fval_nonneg (M := M) (E := E) c
  have n3 := fval_pos (M := M) (E := E) (Nat.succ_pos b)
  have mono : c ≤ b ∧ fval M E c ≤ fval M E b ∨ b + 1 ≤ c ∧ fval M E (b + 1) ≤ fval M E c := by
    rcases Nat.lt_or_ge b c with h3 | h3
    · right; refine ⟨h3, ?_⟩
      rcases Nat.lt_or_eq_of_le h3 with h4 | h4
      · exact Rat.le_of_lt (fval_lt h4)
      · rw [← h4]; exact Rat.le_refl
    · left; refine ⟨h3, ?_⟩
      rcases Nat.lt_or_eq_of_le h3 with h4 | h4
      · exact Rat.le_of_lt (fval_lt h4)
      · rw [← h4]; exact Rat.le_refl
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rcases e with rfl | rfl <;> rcases mono with ⟨-, mono⟩ | ⟨-, mono⟩ <;> grind

/-- 짝수 판정 -/
theorem evenQ_fval (h : Fmt N M E) (s : Bool) {b : Nat} (hb : b ≤ binf M E) :
    evenQ N (if s then -(fval M E b) else fval M E b) ↔ b % 2 = 0 := by
  obtain ⟨g1, g2, g3⟩ := binf_le h.M1 h.E2
  have hdvd : ∀ c, c % 2 ^ M % 2 = c % 2 := fun c => by
    obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by have := h.M1; omega⟩
    rw [hk, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
  have n0 := fval_nonneg (M := M) (E := E) b
  have nl := limit_pos (N := N)
  unfold evenQ
  constructor
  · rintro (e | e | ⟨z, hw, hf, hv, hm⟩)
    · have : fval M E b = fval M E (binf M E) := by rw [fval_binf h]; cases s <;> simp at e <;> grind
      rw [fval_inj this]; exact g3
    · have : fval M E b = fval M E (binf M E) := by rw [fval_binf h]; cases s <;> simp at e <;> grind
      rw [fval_inj this]; exact g3
    · obtain ⟨s', c, hc, rfl⟩ := (fin_iff h).mp ⟨hw, hf⟩
      rw [vOf_fmk h] at hv
      have n2 := fval_nonneg (M := M) (E := E) c
      have : fval M E c = fval M E b := by cases s <;> cases s' <;> simp at hv <;> grind
      rw [← fval_inj this, ← hdvd c, ← ofB_mant (N := N) (E := E) c]
      cases s' <;> exact hm
  · intro he
    by_cases hc : b = binf M E
    · subst hc; rw [fval_binf h]; cases s <;> simp
    · obtain ⟨h1, h2⟩ := (fin_iff h).mpr ⟨s, b, by omega, rfl⟩
      refine .inr (.inr ⟨_, h1, h2, vOf_fmk h s b, ?_⟩)
      rw [← he, ← hdvd b, ← ofB_mant (N := N) (E := E) b]
      cases s <;> rfl

/-- 고른 이웃을 값으로 -/
theorem rectify_fval (h : Fmt N M E) {r : Real'} (s : Bool) (hs : r 0 = if s then .lt else .gt) {b : Nat} (hb : b ≤ binf M E) :
    rectify N r (if s then -(fval M E b) else fval M E b) = fmk s (ofBI M E b) := by
  have nl := limit_pos (N := N)
  have n0 := fval_nonneg (M := M) (E := E) b
  obtain ⟨g1, g2, g3⟩ := binf_le h.M1 h.E2
  unfold rectify
  by_cases hc : b = binf M E
  · subst hc
    rw [fval_binf h, ofBI_binf]
    cases s
    · simp [fInf]
    · rw [if_neg (by simp only [if_true]; grind), if_pos (by simp)]; rfl
  · have hb' : b < binf M E := by omega
    have hlt := fval_lt (M := M) (E := E) hb'
    rw [fval_binf h] at hlt
    rw [ofBI_lt hb', if_neg (by cases s <;> simp <;> grind), if_neg (by cases s <;> simp <;> grind)]
    rcases Nat.eq_zero_or_pos b with rfl | h0
    · rw [if_pos (by cases s <;> simp [fval_zero])]
      have : ofB (N := N) M E 0 = .SUBNORM 0 := by simp [ofB]
      rw [this, hs]; cases s <;> rfl
    · have p1 := fval_pos (M := M) (E := E) h0
      rw [if_neg (by cases s <;> simp <;> grind)]
      exact exactF_fval h s h0 hb'

/-- 두 이웃 사이 -/
theorem ieee_mid (h : Fmt N M E) {r : Real'} (hr : Cut r) (s : Bool) {b : Nat} (hb : b < binf M E)
    (hs : r 0 = if s then .lt else .gt)
    (hl : r (limitQ N) = .lt) (hl' : r (-limitQ N) = .gt)
    (h1 : r (if s then -(fval M E (b + 1)) else fval M E b) = .gt) (h2 : r (if s then -(fval M E b) else fval M E (b + 1)) = .lt) :
    ieeeR N r = fmk s (ofBI M E (match r (if s then -((fval M E b + fval M E (b + 1)) / 2) else (fval M E b + fval M E (b + 1)) / 2) with
      | .lt => if s then b + 1 else b
      | .gt => if s then b else b + 1
      | .eq => if b % 2 = 0 then b else b + 1)) := by
  have hlt := fval_lt (M := M) (E := E) (Nat.lt_succ_self b)
  have n0 := fval_nonneg (M := M) (E := E) b
  have hne : ∀ q, candQ N q → r q ≠ .eq := by
    intro q hq he
    rcases not_exact h hr s h1 h2 hq with h3 | h3
    · rcases rle_cases h3 with h4 | h4
      · have := hr.down _ _ h4 (by simp [h1]); rw [he] at this; cases this
      · rw [h4, h1] at he; cases he
    · rcases rle_cases h3 with h4 | h4
      · have := hr.up _ _ h4 (by simp [h2]); rw [he] at this; cases this
      · rw [← h4, h2] at he; cases he
  have hcand : ∀ c, c ≤ binf M E → candQ N (if s then -(fval M E c) else fval M E c) := fun c hc =>
    (candQ_iff h).mpr ⟨c, hc, by cases s <;> simp⟩
  -- 두 이웃
  obtain ⟨z1, hz1⟩ : ∃ z, z = (if s then -(fval M E (b + 1)) else fval M E b) := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = (if s then -(fval M E b) else fval M E (b + 1)) := ⟨_, rfl⟩
  have c1 : candQ N z1 := by rw [hz1]; cases s <;> first | exact hcand b (by omega) | exact hcand (b + 1) (by omega)
  have c2 : candQ N z2 := by rw [hz2]; cases s <;> first | exact hcand (b + 1) (by omega) | exact hcand b (by omega)
  have h12 : z1 < z2 := by rw [hz1, hz2]; cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> grind
  have hbtw : ∀ q, candQ N q → q ≤ z1 ∨ q ≥ z2 := fun q hq => by rw [hz1, hz2]; exact not_exact h hr s h1 h2 hq
  rw [← hz1] at h1; rw [← hz2] at h2
  have hex : ∃ p : Rat × Rat, candQ N p.1 ∧ candQ N p.2 ∧ p.1 < p.2 ∧
      (∀ q, candQ N q → q ≤ p.1 ∨ q ≥ p.2) ∧ r p.1 = .gt ∧ r p.2 = .lt := ⟨(z1, z2), c1, c2, h12, hbtw, h1, h2⟩
  have huniq : Classical.choose hex = (z1, z2) := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Classical.choose_spec hex
    revert a1 a2 a3 a4 a5 a6
    generalize Classical.choose hex = p
    obtain ⟨x, y⟩ := p
    intro a1 a2 a3 a4 a5 a6
    dsimp only at a1 a2 a3 a4 a5 a6
    have nlt : ∀ u v, r u = .gt → r v = .lt → u < v := by
      intro u v hu hv
      rcases Std.lt_trichotomy u v with h5 | h5 | h5
      · exact h5
      · subst h5; rw [hu] at hv; cases hv
      · have := hr.up _ _ h5 (by simp [hv]); rw [hu] at this; cases this
    have e1 := nlt _ _ a5 h2
    have e2 := nlt _ _ h1 a6
    have e3 := hbtw x a1
    have e4 := hbtw y a2
    have e5 := a4 z1 c1
    have e6 := a4 z2 c2
    have : x = z1 := by grind
    have : y = z2 := by grind
    simp_all
  unfold ieeeR
  rw [if_neg (by rw [hs]; cases s <;> simp), dif_neg (by rintro ⟨q, hq, he⟩; exact hne q (.inl hq) he), if_neg (by simp [hl]),
    if_neg (by simp [hl']), dif_pos hex, huniq]
  dsimp only
  have hmid : (z1 + z2) / 2 = (if s then -((fval M E b + fval M E (b + 1)) / 2) else (fval M E b + fval M E (b + 1)) / 2) := by
    rw [hz1, hz2]; cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> grind
  have ev : evenQ N z1 ↔ (if s then b + 1 else b) % 2 = 0 := by
    rw [hz1]; cases s <;> first | exact evenQ_fval h false (by omega) | exact evenQ_fval h true (by omega)
  have r1 : rectify N r z1 = fmk s (ofBI M E (if s then b + 1 else b)) := by
    rw [hz1]; cases s <;> first | exact rectify_fval h false hs (by omega) | exact rectify_fval h true hs (by omega)
  have r2 : rectify N r z2 = fmk s (ofBI M E (if s then b else b + 1)) := by
    rw [hz2]; cases s <;> first | exact rectify_fval h false hs (by omega) | exact rectify_fval h true hs (by omega)
  rw [hmid, r1, r2]
  cases hm : r (if s then -((fval M E b + fval M E (b + 1)) / 2) else (fval M E b + fval M E (b + 1)) / 2) with
  | lt => simp
  | gt => simp
  | eq =>
    simp only [ev, reduceCtorEq, if_false]
    cases s <;> simp only [Bool.false_eq_true, if_false, if_true]
    · split <;> rfl
    · by_cases hc : b % 2 = 0
      · rw [if_neg (by omega), if_pos hc]
      · rw [if_pos (by omega), if_neg hc]

theorem Cut.rneg {r : Real'} (h : Cut r) : Cut (rneg r) := by
  constructor <;> intro p q hpq h1 <;> unfold Num.rneg at *
  · rw [h.down (-q) (-p) (by grind) (by intro h2; rw [h2] at h1; exact h1 rfl)]; rfl
  · rw [h.up (-q) (-p) (by grind) (by intro h2; rw [h2] at h1; exact h1 rfl)]; rfl

/-- **반올림은 계산된다** -/
theorem ieeeR_eq (h : Fmt N M E) {r : Real'} (hr : Cut r) : ieeeR N r = cieee N M E r := by
  have nl := limit_pos (N := N)
  unfold cieee
  cases h0 : r 0 with
  | eq => unfold ieeeR; rw [if_pos h0]
  | gt =>
    have hl' : r (-limitQ N) = .gt := hr.down _ 0 (by grind) (by simp [h0])
    dsimp only
    rcases roundB_cases h h0 with ⟨h1, e⟩ | ⟨h1, b, hb0, hb, he, e⟩ | ⟨h1, b, hb, e⟩
    · rw [e, ofBI_binf]
      by_cases h3 : ∃ q, exactQ N q ∧ r q = .eq
      · obtain ⟨q, hq, he⟩ := h3
        obtain ⟨c, hc, e2⟩ := (exactQ_iff h).mp hq
        have n2 := fval_nonneg (M := M) (E := E) c
        have h4 := fval_lt (M := M) (E := E) hc
        rw [fval_binf h] at h4
        have := hr.up q (limitQ N) (by rcases e2 with rfl | rfl <;> grind) (by simp [he])
        exact absurd this h1
      · unfold ieeeR; rw [if_neg (by simp [h0]), dif_neg h3, if_pos h1]; rfl
    · rw [e, ofBI_lt hb]; exact ieee_exact h hr false hb0 hb he
    · rw [e]; exact ieee_mid h hr false hb.lt h0 h1 hl' hb.lo hb.hi
  | lt =>
    have hr' := hr.rneg
    have h0' : rneg r 0 = .gt := by unfold rneg; rw [Rat.neg_zero, h0]; rfl
    have hl : r (limitQ N) = .lt := hr.up 0 _ (by grind) (by simp [h0])
    have sw : ∀ q o, rneg r q = o → r (-q) = o.swap := fun q o h => by subst h; unfold rneg; cases r (-q) <;> rfl
    dsimp only
    rcases roundB_cases h h0' with ⟨h1, e⟩ | ⟨h1, b, hb0, hb, he, e⟩ | ⟨h1, b, hb, e⟩
    · rw [e, ofBI_binf]
      have h1' : r (-limitQ N) ≠ .gt := fun h2 => h1 (by unfold rneg; rw [h2]; rfl)
      by_cases h3 : ∃ q, exactQ N q ∧ r q = .eq
      · obtain ⟨q, hq, he⟩ := h3
        obtain ⟨c, hc, e2⟩ := (exactQ_iff h).mp hq
        have n2 := fval_nonneg (M := M) (E := E) c
        have h4 := fval_lt (M := M) (E := E) hc
        rw [fval_binf h] at h4
        have := hr.down (-limitQ N) q (by rcases e2 with rfl | rfl <;> grind) (by simp [he])
        exact absurd this h1'
      · unfold ieeeR; rw [if_neg (by simp [h0]), dif_neg h3, if_neg (by simp [hl]), if_pos h1']; rfl
    · rw [e, ofBI_lt hb]; exact ieee_exact h hr true hb0 hb (sw _ _ he)
    · rw [e]
      have := ieee_mid h hr true hb.lt h0 hl (sw _ _ h1) (sw _ _ hb.hi) (sw _ _ hb.lo)
      rw [this]
      simp only [if_true]
      cases hm : rneg r ((fval M E b + fval M E (b + 1)) / 2) <;> rw [sw _ _ hm] <;> rfl

/-- 유리수를 반올림 -/
def cieeeQ (N M E : Nat) (q : Rat) : fN N := cieee N M E (ofRat q)

theorem ieeeQ_eq (h : Fmt N M E) (q : Rat) : ieeeQ N q = cieeeQ N M E q := ieeeR_eq h (.ofRat q)

theorem Cut.sqrt {x : Rat} : Cut (sqrtR x) := by
  have sq : ∀ p q : Rat, 0 ≤ p → p < q → p * p < q * q := fun p q h1 h2 => by
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h2) h1
    have b := Rat.mul_lt_mul_of_pos_right h2 (by grind : 0 < q)
    grind
  constructor <;> intro p q h h1 <;> unfold sqrtR rcmp at * <;> have := sq p q <;> grind

theorem ieee_sqrt (h : Fmt N M E) (x : Rat) : ieeeR N (sqrtR x) = cieee N M E (sqrtR x) := ieeeR_eq h .sqrt

end
end Jeongbon.Num
