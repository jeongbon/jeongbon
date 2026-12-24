import Jeongbon.Rules.I32
import Jeongbon.Rules.Bytes

/-!
# i32 비트 연산과 뺄셈 (무신뢰, design.md 8.8)

의미론은 `and`·`shl`을 비트 목록(`bitsOf`, 높은 비트부터)으로 정의한다. 이것을 자연수의 비트 연산
(`&&&`)과 곱으로 바꾼다. 흔한 마스크(`2^k - 1`, `2^32 - 2^k`)는 나머지와 내림으로 바꾼다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm

theorem ofBits_cons (d : bit) (ds : List bit) : ofBits (d :: ds) = bitv d * 2 ^ ds.length + ofBits ds := by
  show List.foldl _ (2 * 0 + bitv d) _ = _
  rw [ofBits_foldl]; simp

theorem ofBits_and (N a b : Nat) :
    ofBits (List.zipWith (fun x y => bit.«%» (bitv x * bitv y)) (bitsOf N a) (bitsOf N b)) = (a &&& b) % 2 ^ N := by
  induction N with
  | zero => simp [bitsOf, ofBits, Nat.mod_one]
  | succ N ih =>
    rw [bitsOf_succ, bitsOf_succ, List.zipWith_cons_cons, ofBits_cons, ih, mod_two_pow_succ (a &&& b) N,
      List.length_zipWith, bitsOf_length, bitsOf_length, Nat.min_self, Nat.and_div_two_pow]
    simp only [bitv]
    congr 1
    have h1 := Nat.mod_two_eq_zero_or_one (a / 2 ^ N)
    have h2 := Nat.mod_two_eq_zero_or_one (b / 2 ^ N)
    have h3 := Nat.mod_two_eq_zero_or_one (a / 2 ^ N &&& b / 2 ^ N)
    have h4 := Nat.and_mod_two_eq_one (a := a / 2 ^ N) (b := b / 2 ^ N)
    congr 1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first | (exfalso; have := h4.mp h3; omega) | (exfalso; have := h4.mpr ⟨h1, h2⟩; omega) | (rw [h1, h2, h3])

theorem ofBits_append (L M : List bit) : ofBits (L ++ M) = ofBits L * 2 ^ M.length + ofBits M := by
  unfold ofBits; rw [List.foldl_append]; exact ofBits_foldl _ M

theorem ofBits_zeros (k : Nat) : ofBits (List.replicate k (bit.«%» 0)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ofBits_cons, ih]; simp [bitv]

theorem ofBits_shl (N a k : Nat) (hk : k ≤ N) :
    ofBits ((bitsOf N a).drop k ++ List.replicate k (bit.«%» 0)) = (a * 2 ^ k) % 2 ^ N := by
  have e : N = k + (N - k) := by omega
  rw [e, bitsOf_add, List.drop_left' (bitsOf_length _ _), ofBits_append, ofBits_zeros, ofBits_bitsOf,
    List.length_replicate, Nat.add_zero, Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ (N - k)),
    Nat.mul_mod_mul_right]

/-- 위쪽 마스크: `2^32 - 2^k`와의 `and`는 `2^k`의 배수로 내림 -/
theorem land_align {a : Nat} (k : Nat) (ha : a < 2 ^ 32) (hk : k ≤ 32) :
    a &&& (2 ^ 32 - 2 ^ k) = a / 2 ^ k * 2 ^ k := by
  have e : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [e]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hki : k ≤ i
  · rw [Nat.sub_add_cancel hki]
    by_cases hi : i < 32
    · simp [hki, show i - k < 32 - k by omega]
    · have : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hki]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {a b : Nat}

theorem i32_and : «$binop_» .I32 binop_.inst0.AND (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a &&& b) % 2^32)] := by
  simp only [«$binop_», «$iand_», mkuN, uval]
  show some [uN.«%» (ofBits (List.zipWith _ (bitsOf 32 a) (bitsOf 32 b)) % 2 ^ 32)] = _
  rw [ofBits_and, Nat.mod_mod]

theorem i32_shl : «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» b) =
    some [uN.«%» ((a * 2 ^ (b % 32)) % 2^32)] := by
  simp only [«$binop_», «$ishl_», mkuN, uval]
  show some [uN.«%» (ofBits ((bitsOf 32 a).drop (b % 32) ++ List.replicate (b % 32) (bit.«%» 0)) % 2 ^ 32)] = _
  rw [ofBits_shl 32 a (b % 32) (by omega), Nat.mod_mod]

theorem i32_sub (hb : b < 2^32) :
    «$binop_» .I32 binop_.inst0.SUB (uN.«%» a) (uN.«%» b) = some [uN.«%» ((2^32 + a - b) % 2^32)] := by
  simp only [«$binop_», «$isub_», «$sizenn», Inn.to_numtype, «$size», intMod, bind, Option.bind]
  have e1 : (((2 ^ 32 + a : Nat) : Int) - ((b : Nat) : Int)) = ((2 ^ 32 + a - b : Nat) : Int) :=
    (Int.ofNat_sub (by omega)).symm
  have e4 : (((2 ^ 32 + a - b : Nat) : Int).tmod ((2 ^ 32 : Nat) : Int)) = (((2 ^ 32 + a - b) % 2 ^ 32 : Nat) : Int) :=
    (Int.ofNat_tmod _ _).symm
  rw [e1, e4]
  have hl' : (2 ^ 32 + a - b) % 2 ^ 32 ≤ 4294967295 := by omega
  generalize (2 ^ 32 + a - b) % 2 ^ 32 = r at hl' ⊢
  simp [uN.«%».ok?, hl', Int.toNat_natCast, intToNat]
  rfl


/-- 넘치지 않으면 그냥 덧셈 -/
theorem i32_add_lt (h : a + b < 2^32) :
    «$binop_» .I32 binop_.inst0.ADD (uN.«%» a) (uN.«%» b) = some [uN.«%» (a + b)] := by
  rw [i32_add (by omega) (by omega), Nat.mod_eq_of_lt h]

/-- 빼는 수가 작으면 그냥 뺄셈 -/
theorem i32_sub_le (hb : b ≤ a) (ha : a < 2^32) :
    «$binop_» .I32 binop_.inst0.SUB (uN.«%» a) (uN.«%» b) = some [uN.«%» (a - b)] := by
  rw [i32_sub (by omega)]
  congr 3
  have : 2 ^ 32 + a - b = (a - b) + 2 ^ 32 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem i32_eqz : «$testop_» .I32 testop_.inst0.EQZ (uN.«%» a) = some (uN.«%» (b01 (a = 0))) := by
  simp [«$testop_», «$ieqz_», bool_b01, uN.«%».ok?, Option.bind, bind, b01_le, intToNat]
end

end Jeongbon.Rules
