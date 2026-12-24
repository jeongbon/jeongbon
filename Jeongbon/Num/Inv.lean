import Jeongbon.Num.Round

/-!
# 비트 ↔ 부동소수점 (무신뢰, design.md 8.4)

`fdec N M E w`: 비트 패턴 `w`의 값. 표현 함수 `fbitsOf`와 서로 역이다. 그래서 고전 선택으로 정의된 `$reinterpret__`,
`$inv_fbits_` 등이 이 함수로 계산된다. 반올림 `ieeeR`도 모든 `N`에 대해 계산하는 꼴(`cieeeA`)로 마무리한다.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Jeongbon.Num
open Jeongbon.Wasm Jeongbon.Rules

section
variable {N M E : Nat}

theorem Fmt.size (h : Fmt N M E) : N = 1 + (E + M) := by cases h <;> rfl

/-- 부호 뺀 비트의 크기 (NaN까지) -/
def mdec (M E b : Nat) : fNmag N :=
  if b < binf M E then ofB M E b else if b = binf M E then .INF else .NAN (b - binf M E)

/-- 비트 패턴의 값 -/
def fdec (N M E w : Nat) : fN N := fmk (w / 2 ^ (E + M) % 2 == 1) (mdec M E (w % 2 ^ (E + M)))

theorem top_eq (hE : 2 ≤ E) : 2 ^ (E + M) = binf M E + 2 ^ M := by
  have := two_E hE
  unfold binf
  rw [Nat.pow_add, Nat.sub_mul, Nat.one_mul]
  have : 1 * 2 ^ M ≤ 2 ^ E * 2 ^ M := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mdec_wf (h : Fmt N M E) {b : Nat} (hb : b < 2 ^ (E + M)) : fNmag.wf N (mdec M E b) := by
  rw [top_eq h.E2] at hb
  unfold mdec
  split
  · exact ofB_wf h (by assumption)
  · split
    · exact .INF
    · exact h.nan.mpr (by omega)

theorem fdec_wf (h : Fmt N M E) (w : Nat) : fN.wf N (fdec N M E w) := by
  have := mdec_wf h (Nat.mod_lt w (Nat.two_pow_pos (E + M)))
  unfold fdec
  cases (w / 2 ^ (E + M) % 2 == 1)
  · exact .POS this
  · exact .NEG this

theorem bitsOf_mod (n k w : Nat) (h : n ≤ k) : bitsOf n (w % 2 ^ k) = bitsOf n w := by
  unfold bitsOf
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := by simpa using hi
  congr 1
  have : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- 크기의 비트: 지수와 가수 -/
def mbits (M E : Nat) (a : fNmag N) : List bit :=
  match a with
  | .NORM m e => bitsOf E (e + ((2 ^ (E - 1) - 1 : Nat) : Int)).toNat ++ bitsOf M m
  | .SUBNORM m => bitsOf E 0 ++ bitsOf M m
  | .INF => bitsOf E (2 ^ E - 1) ++ bitsOf M 0
  | .NAN n => bitsOf E (2 ^ E - 1) ++ bitsOf M n

theorem fbits_eq (h : Fmt N M E) (z : fN N) : fbitsOf N z = bit.«%» (if fneg? z then 1 else 0) :: mbits M E (fmag z) := by
  unfold fbitsOf mbits fbias
  simp only [h.sig, h.exp]
  cases fmag z <;> rfl

theorem mbits_mdec (h : Fmt N M E) {b : Nat} (hb : b < 2 ^ (E + M)) : mbits M E (mdec (N := N) M E b) = bitsOf (E + M) b := by
  have hp := Nat.two_pow_pos M
  have ht := top_eq (M := M) h.E2
  have h2E := two_E h.E2
  rw [bitsOf_add]
  have hm : bitsOf M b = bitsOf M (b % 2 ^ M) := (bitsOf_mod M M b (Nat.le_refl _)).symm
  unfold mdec
  split
  · unfold ofB
    split
    · next h0 => unfold mbits; dsimp only; rw [h0, hm]
    · unfold mbits; dsimp only; rw [hm, Int.sub_add_cancel, Int.toNat_natCast]
  · next hge =>
    have e1 : b / 2 ^ M = 2 ^ E - 1 := by
      have : b = (b - binf M E) + 2 ^ M * (2 ^ E - 1) := by rw [Nat.mul_comm]; show b = b - binf M E + binf M E; omega
      rw [this, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have e2 : b % 2 ^ M = b - binf M E := by
      have : b = (b - binf M E) + 2 ^ M * (2 ^ E - 1) := by rw [Nat.mul_comm]; show b = b - binf M E + binf M E; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e1, hm, e2]
    split
    · next h1 => unfold mbits; dsimp only; rw [h1, Nat.sub_self]
    · rfl

/-- 되돌린 값의 비트는 그 비트 -/
theorem fbits_fdec (h : Fmt N M E) (w : Nat) : fbitsOf N (fdec N M E w) = bitsOf N w := by
  have hlt := Nat.mod_lt w (Nat.two_pow_pos (E + M))
  have e : bitsOf N w = bitsOf (1 + (E + M)) w := by rw [← h.size]
  rw [e, bitsOf_add, fbits_eq h]
  have hmag : fmag (fdec N M E w) = mdec M E (w % 2 ^ (E + M)) := by
    unfold fdec; cases (w / 2 ^ (E + M) % 2 == 1) <;> rfl
  rw [hmag, mbits_mdec h hlt, bitsOf_mod _ _ _ (Nat.le_refl _)]
  have : bitsOf 1 (w / 2 ^ (E + M)) = [bit.«%» (w / 2 ^ (E + M) % 2)] := by simp [bitsOf, List.range_succ]
  rw [this]
  unfold fdec
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ (E + M)) with h1 | h1 <;> rw [h1] <;> rfl

/-- 적격한 값은 모두 비트에서 온다 -/
theorem exists_w (h : Fmt N M E) {z : fN N} (hw : fN.wf N z) : ∃ w, w < 2 ^ N ∧ z = fdec N M E w := by
  have ht := top_eq (M := M) h.E2
  have hp := Nat.two_pow_pos M
  have key : ∃ b, b < 2 ^ (E + M) ∧ fmag z = mdec M E b := by
    have hm := fN_wf.mp hw
    by_cases hf : isFin (fN.POS (fmag z)) = true
    · obtain ⟨b, hb, e⟩ := exists_b h hm hf
      exact ⟨b, by omega, by unfold mdec; rw [if_pos hb]; exact e⟩
    · cases ha : fmag z with
      | NORM m e => rw [ha] at hf; exact absurd rfl hf
      | SUBNORM m => rw [ha] at hf; exact absurd rfl hf
      | INF => exact ⟨binf M E, by omega, by unfold mdec; rw [if_neg (Nat.lt_irrefl _), if_pos rfl]⟩
      | NAN m =>
        rw [ha] at hm
        have := h.nan.mp hm
        exact ⟨binf M E + m, by omega, by unfold mdec; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]⟩
  obtain ⟨b, hb, e⟩ := key
  have hN : 2 ^ N = 2 * 2 ^ (E + M) := by rw [h.size, Nat.pow_add]
  cases hs : fneg? z
  · refine ⟨b, by omega, ?_⟩
    unfold fdec
    rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, ← e]
    cases z <;> first | rfl | cases hs
  · refine ⟨b + 2 ^ (E + M), by omega, ?_⟩
    unfold fdec
    rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.add_mod_right, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, ← e]
    cases z <;> first | rfl | cases hs

theorem bitsOf_inj {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : bitsOf n a = bitsOf n b) : a = b := by
  have := congrArg ofBits h
  rwa [ofBits_bitsOf, ofBits_bitsOf, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- 표현이 같은 적격한 값은 같다 -/
theorem fbits_inj (h : Fmt N M E) {z z' : fN N} (h1 : fN.wf N z) (h2 : fN.wf N z') (e : fbitsOf N z = fbitsOf N z') : z = z' := by
  obtain ⟨w, hw, rfl⟩ := exists_w h h1
  obtain ⟨w', hw', rfl⟩ := exists_w h h2
  rw [fbits_fdec h, fbits_fdec h] at e
  rw [bitsOf_inj hw hw' e]

/-! ## 다시 읽기 -/

/-- 값의 비트 패턴 -/
def nenc (t : numtype) (c : num_ t) : Nat := ofBits (nbitsOf t c)

/-- 비트 패턴의 값 -/
def ndec : (t : numtype) → Nat → num_ t
  | .I32, w => mkuN 32 w
  | .I64, w => mkuN 64 w
  | .F32, w => fdec 32 23 8 w
  | .F64, w => fdec 64 52 11 w

def nsz : numtype → Nat
  | .I32 => 32
  | .I64 => 64
  | .F32 => 32
  | .F64 => 64

theorem mk_wf32 (w : Nat) : uN.wf 32 (mkuN 32 w) :=
  uN.wf.«%» (by have := Nat.mod_lt w (Nat.two_pow_pos 32); simp [intToNat, Option.bind]; omega)
theorem mk_wf64 (w : Nat) : uN.wf 64 (mkuN 64 w) :=
  uN.wf.«%» (by have := Nat.mod_lt w (Nat.two_pow_pos 64); simp [intToNat, Option.bind]; omega)

theorem uN_lt32 {i : uN 32} (h : uN.wf 32 i) : uval i < 2 ^ 32 := by
  cases h with | _ h => simp [intToNat, Option.bind] at h; simp only [uval]; omega
theorem uN_lt64 {i : uN 64} (h : uN.wf 64 i) : uval i < 2 ^ 64 := by
  cases h with | _ h => simp [intToNat, Option.bind] at h; simp only [uval]; omega

theorem nbits_ndec (t : numtype) (w : Nat) : nbitsOf t (ndec t w) = bitsOf (nsz t) w := by
  cases t
  · exact bitsOf_mod 32 32 w (Nat.le_refl _)
  · exact bitsOf_mod 64 64 w (Nat.le_refl _)
  · exact fbits_fdec .f32 w
  · exact fbits_fdec .f64 w

theorem ndec_wf (t : numtype) (w : Nat) : num_.wf t (ndec t w) := by
  cases t
  · exact mk_wf32 w
  · exact mk_wf64 w
  · exact fdec_wf .f32 w
  · exact fdec_wf .f64 w

theorem mk_uval {n : Nat} {i : uN n} (h : uval i < 2 ^ n) : i = mkuN n (uval i) := by
  cases i; simp only [uval] at h; simp only [mkuN, uval, Nat.mod_eq_of_lt h]

theorem ndec_surj (t : numtype) {c : num_ t} (h : num_.wf t c) : ∃ w, w < 2 ^ nsz t ∧ c = ndec t w := by
  cases t
  · exact ⟨_, uN_lt32 h, mk_uval (uN_lt32 h)⟩
  · exact ⟨_, uN_lt64 h, mk_uval (uN_lt64 h)⟩
  · exact exists_w .f32 h
  · exact exists_w .f64 h

theorem nbits_inj (t : numtype) {c c' : num_ t} (h : num_.wf t c) (h' : num_.wf t c') (e : nbitsOf t c = nbitsOf t c') : c = c' := by
  obtain ⟨w, hw, rfl⟩ := ndec_surj t h
  obtain ⟨w', hw', rfl⟩ := ndec_surj t h'
  rw [nbits_ndec, nbits_ndec] at e
  rw [bitsOf_inj hw hw' e]

/-! ## `$reinterpret__` -/

/-- 어떤 값(적격하지 않아도)의 비트든 어떤 수의 비트다 -/
theorem nbits_all (t : numtype) (c : num_ t) : nbitsOf t c = bitsOf (nsz t) (nenc t c) := by
  have fl : ∀ {N M E : Nat}, Fmt N M E → ∀ z : fN N, fbitsOf N z = bitsOf N (ofBits (fbitsOf N z)) := by
    intro N M E h z
    have hb : ∀ n k, bitsOf n (ofBits (bitsOf n k)) = bitsOf n k := fun n k => by rw [ofBits_bitsOf, bitsOf_mod _ _ _ (Nat.le_refl _)]
    rw [fbits_eq h]
    have : ∃ k, mbits M E (fmag z) = bitsOf (E + M) k := by
      have hj : ∀ a b, bitsOf E a ++ bitsOf M b = bitsOf (E + M) ((b % 2 ^ M) + 2 ^ M * a) := fun a b => by
        rw [bitsOf_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos M)), Nat.zero_add]
        congr 1
        rw [← bitsOf_mod M M (_ + _) (Nat.le_refl _), Nat.add_mul_mod_self_left, Nat.mod_mod, bitsOf_mod _ _ _ (Nat.le_refl _)]
      unfold mbits; cases fmag z <;> exact ⟨_, hj _ _⟩
    obtain ⟨k, hk⟩ := this
    have hs : ∃ j, bit.«%» (if fneg? z then 1 else 0) :: bitsOf (E + M) k = bitsOf N j := by
      refine ⟨k % 2 ^ (E + M) + 2 ^ (E + M) * (if fneg? z then 1 else 0), ?_⟩
      have e : ∀ x, bitsOf N x = bitsOf (1 + (E + M)) x := by rw [← h.size]; exact fun _ => rfl
      rw [e, bitsOf_add 1 (E + M), Nat.add_mul_div_left _ _ (Nat.two_pow_pos (E + M)), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos (E + M))), Nat.zero_add,
        ← bitsOf_mod (E + M) (E + M) (_ + _) (Nat.le_refl _), Nat.add_mul_mod_self_left, Nat.mod_mod, bitsOf_mod _ _ _ (Nat.le_refl _)]
      cases fneg? z <;> simp [bitsOf, List.range_succ]
    obtain ⟨j, hj⟩ := hs
    rw [hk, hj, hb]
  cases t
  · exact (by show bitsOf 32 _ = bitsOf 32 (ofBits (bitsOf 32 _)); rw [ofBits_bitsOf, bitsOf_mod _ _ _ (Nat.le_refl _)])
  · exact (by show bitsOf 64 _ = bitsOf 64 (ofBits (bitsOf 64 _)); rw [ofBits_bitsOf, bitsOf_mod _ _ _ (Nat.le_refl _)])
  · exact fl .f32 c
  · exact fl .f64 c

/-- `$reinterpret__`를 계산한다 -/
def creint (t1 t2 : numtype) (c : num_ t1) : num_ t2 := if nsz t1 = nsz t2 then ndec t2 (nenc t1 c) else numDefault t2

theorem reint_eq (t1 t2 : numtype) (c : num_ t1) : «$reinterpret__» t1 t2 c = creint t1 t2 c := by
  unfold «$reinterpret__» creint
  by_cases h : nsz t1 = nsz t2
  · have hx : nbitsOf t2 (ndec t2 (nenc t1 c)) = nbitsOf t1 c := by rw [nbits_ndec, nbits_all t1 c, h]
    have hex : ∃ c' : num_ t2, num_.wf t2 c' ∧ nbitsOf t2 c' = nbitsOf t1 c := ⟨_, ndec_wf t2 _, hx⟩
    rw [dif_pos hex, if_pos h]
    have := Classical.choose_spec hex
    exact nbits_inj t2 this.1 (ndec_wf t2 _) (this.2.trans hx.symm)
  · rw [if_neg h, dif_neg]
    rintro ⟨c', -, e⟩
    have := congrArg List.length e
    rw [nbits_all t1 c, nbits_all t2 c', bitsOf_length, bitsOf_length] at this
    exact h this.symm

/-! ## 모든 크기의 반올림 -/

/-- 32·64비트가 아니면 적격한 값이 없어 부호만 남는다 -/
def cieeeA (N : Nat) (r : Real') : fN N :=
  if N = 32 then cieee N 23 8 r
  else if N = 64 then cieee N 52 11 r
  else match r 0 with
    | .eq => fZero N false
    | .gt => fInf N false
    | .lt => fInf N true

theorem ieeeR_all (N : Nat) {r : Real'} (hr : Cut r) : ieeeR N r = cieeeA N r := by
  unfold cieeeA
  split
  · next h => subst h; exact ieeeR_eq .f32 hr
  split
  · next h => subst h; exact ieeeR_eq .f64 hr
  rename_i h32 h64
  have hs : «$signif» N = none := by
    unfold «$signif»; dsimp only; split
    · next h => exact absurd rfl h32
    · split
      · exact absurd rfl h64
      · rfl
  have he : «$expon» N = none := by
    unfold «$expon»; dsimp only; split
    · next h => exact absurd rfl h32
    · split
      · exact absurd rfl h64
      · rfl
  have hl : limitQ N = 2 := by unfold limitQ expE «$E»; dsimp only; rw [he]; rfl
  have hM : «$M» N = none := by unfold «$M»; dsimp only; rw [hs]; rfl
  have hno : ∀ z : fN N, fN.wf N z → isFin z = true → False := by
    intro z hw hf
    have hw := fN_wf.mp hw
    cases ha : fmag z with
    | NORM m e => rw [ha] at hw; have := (wf_inv hw).2; unfold fNmag.NORM.ok? at this; rw [hM] at this; simp at this
    | SUBNORM m => rw [ha] at hw; replace hw := wf_inv hw; dsimp only at hw; unfold fNmag.SUBNORM.ok? at hw; rw [hM] at hw; simp at hw
    | INF => simp [isFin, isInf, ha] at hf
    | NAN m => simp [isFin, isNan, ha] at hf
  have hx : ∀ q, ¬ exactQ N q := fun q ⟨z, h1, h2, _⟩ => hno z h1 h2
  have hc : ∀ q, candQ N q ↔ q = 2 ∨ q = -2 := fun q => by unfold candQ; rw [hl]; simp [hx q]
  have hev : evenQ N (-2) := by unfold evenQ; rw [hl]; exact .inr (.inl rfl)
  unfold ieeeR
  rw [hl]
  cases h0 : r 0 with
  | eq => rw [if_pos rfl]
  | gt =>
    rw [if_neg (by simp), dif_neg (fun ⟨q, h, _⟩ => hx q h)]
    dsimp only
    split
    · rfl
    · next h2 =>
      have h2 : r 2 = .lt := by simpa using h2
      have h3 : r (-2) = .gt := hr.down _ 0 (by grind) (by simp [h0])
      rw [if_neg (by simp [h3])]
      split
      · next hex =>
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Classical.choose_spec hex
        revert a1 a2 a3 a4 a5 a6
        generalize Classical.choose hex = p
        obtain ⟨x, y⟩ := p
        intro a1 a2 a3 a4 a5 a6
        rw [hc] at a1 a2
        dsimp only at a1 a2 a3 ⊢
        have e1 : x = -2 := by grind
        have e2 : y = 2 := by grind
        subst e1 e2
        rw [show ((-2 : Rat) + 2) / 2 = 0 by grind, h0]
        simp [rectify, hl]
      · next hn => exact absurd ⟨(-2, 2), (hc _).mpr (.inr rfl), (hc _).mpr (.inl rfl), by grind, fun q hq => by rcases (hc q).mp hq with rfl | rfl <;> grind, h3, h2⟩ hn
  | lt =>
    rw [if_neg (by simp), dif_neg (fun ⟨q, h, _⟩ => hx q h)]
    dsimp only
    have h2 : r 2 = .lt := hr.up 0 _ (by grind) (by simp [h0])
    rw [if_neg (by simp [h2])]
    split
    · rfl
    · next h3 =>
      have h3 : r (-2) = .gt := by simpa using h3
      split
      · next hex =>
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Classical.choose_spec hex
        revert a1 a2 a3 a4 a5 a6
        generalize Classical.choose hex = p
        obtain ⟨x, y⟩ := p
        intro a1 a2 a3 a4 a5 a6
        rw [hc] at a1 a2
        dsimp only at a1 a2 a3 ⊢
        have e1 : x = -2 := by grind
        have e2 : y = 2 := by grind
        subst e1 e2
        rw [show ((-2 : Rat) + 2) / 2 = 0 by grind, h0]
        have : ¬ (-2 : Rat) = 2 := by grind
        simp [rectify, hl, this]
      · next hn => exact absurd ⟨(-2, 2), (hc _).mpr (.inr rfl), (hc _).mpr (.inl rfl), by grind, fun q hq => by rcases (hc q).mp hq with rfl | rfl <;> grind, h3, h2⟩ hn

/-! ## 잎: 나머지 수치 함수는 이것들만 바꾸면 계산된다 -/

def cieeeQA (N : Nat) (q : Rat) : fN N := cieeeA N (ofRat q)

theorem ieeeQ_all : ieeeQ = cieeeQA := by funext N q; exact ieeeR_all N (.ofRat q)

theorem reint_all : «$reinterpret__» = creint := by funext t1 t2 c; exact reint_eq t1 t2 c

end
end Jeongbon.Num
