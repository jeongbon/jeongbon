import Jeongbon.Trusted.Wasm.Spec

/-!
# 바이트 부호화 (무신뢰, design.md 8.8 단계 3)

의미론의 `$ibytes_ N i = littleEndian (bitsOf N i)`를 다루기 쉬운 꼴로 바꾼다.
- `leb k w`: `w`의 아래 `k`바이트, 낮은 바이트부터.
- `ldv bs`: 바이트 목록을 낮은 바이트부터 읽은 수.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm

def bval : byte → Nat
  | byte.«%» i => i

/-- 낮은 바이트부터 `k`바이트 -/
def leb : Nat → Nat → List byte
  | 0, _ => []
  | k + 1, w => byte.«%» (w % 256) :: leb k (w / 256)

/-- 낮은 바이트부터 읽은 수 -/
def ldv : List byte → Nat
  | [] => 0
  | b :: bs => bval b + 256 * ldv bs

theorem leb_length (k w : Nat) : (leb k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [leb, ih]

theorem ldv_leb (k w : Nat) : ldv (leb k w) = w % 256 ^ k := by
  induction k generalizing w with
  | zero => simp [leb, ldv, Nat.mod_one]
  | succ k ih =>
    simp only [leb, ldv, bval, ih, Nat.pow_succ']
    rw [Nat.mod_mul]

/-- 바이트가 모두 8비트이면 `leb`의 역 -/
theorem leb_ldv (bs : List byte) (h : ∀ b ∈ bs, bval b < 256) : leb bs.length (ldv bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | «%» i =>
      have hi : i < 256 := h _ (by simp)
      have ih' := ih (fun b hb => h b (by simp [hb]))
      simp only [List.length_cons, leb, ldv, bval]
      have e1 : (i + 256 * ldv bs) % 256 = i := by omega
      have e2 : (i + 256 * ldv bs) / 256 = ldv bs := by omega
      rw [e1, e2, ih']

theorem ldv_lt (bs : List byte) (h : ∀ b ∈ bs, bval b < 256) : ldv bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [ldv]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ih' := ih (fun b hb => h b (by simp [hb]))
    simp only [ldv, List.length_cons, Nat.pow_succ]
    have : 256 * ldv bs + 256 ≤ 256 * 256 ^ bs.length := by
      have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt ih'); simpa [Nat.mul_succ] using this
    rw [Nat.mul_comm (256 ^ bs.length) 256]; omega

/-! ## 의미론의 `bitsOf`·`littleEndian`과의 관계 -/

theorem ofBits_foldl (a : Nat) (ds : List bit) :
    ds.foldl (fun a d => 2 * a + bitv d) a = a * 2 ^ ds.length + ofBits ds := by
  unfold ofBits
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (2 * 0 + bitv d), Nat.pow_succ]
    generalize 2 ^ ds.length = p
    have h1 : (2 * a + bitv d) * p = a * (p * 2) + bitv d * p := by
      rw [Nat.add_mul, Nat.mul_comm 2 a, Nat.mul_assoc, Nat.mul_comm 2 p]
    rw [h1, Nat.mul_zero, Nat.zero_add]; omega

theorem bitsOf_succ (n w : Nat) : bitsOf (n + 1) w = bit.«%» (w / 2 ^ n % 2) :: bitsOf n w := by
  simp [bitsOf, List.range_succ]

theorem bitsOf_length (n w : Nat) : (bitsOf n w).length = n := by simp [bitsOf]

theorem mod_two_pow_succ (w n : Nat) : w % 2 ^ (n + 1) = w / 2 ^ n % 2 * 2 ^ n + w % 2 ^ n := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

theorem ofBits_bitsOf (n w : Nat) : ofBits (bitsOf n w) = w % 2 ^ n := by
  induction n with
  | zero => simp [bitsOf, ofBits, Nat.mod_one]
  | succ n ih =>
    rw [bitsOf_succ]
    show List.foldl _ (2 * 0 + bitv (bit.«%» (w / 2 ^ n % 2))) _ = _
    rw [ofBits_foldl, ih, bitsOf_length, mod_two_pow_succ]
    simp [bitv]

/-- 위쪽 비트와 아래쪽 비트로 나누기 -/
theorem bitsOf_add (m n w : Nat) : bitsOf (m + n) w = bitsOf m (w / 2 ^ n) ++ bitsOf n w := by
  induction m with
  | zero => simp [bitsOf]
  | succ m ih =>
    rw [Nat.add_right_comm, bitsOf_succ, ih, bitsOf_succ, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      Nat.add_comm n m]
    rfl

theorem leb_succ' (k w : Nat) : leb (k + 1) w = leb k w ++ [byte.«%» (w / 256 ^ k % 256)] := by
  induction k generalizing w with
  | zero => simp [leb]
  | succ k ih =>
    rw [leb, ih, leb, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

theorem le_append8 (l B : List bit) (h : l.length = 8) :
    littleEndian (l ++ B) = littleEndian B ++ [byte.«%» (ofBits l)] := by
  match l, h with
  | [d0, d1, d2, d3, d4, d5, d6, d7], _ => simp [littleEndian]

theorem le_bitsOf (k w : Nat) : littleEndian (bitsOf (8 * k) w) = leb k w := by
  induction k generalizing w with
  | zero => simp [bitsOf, littleEndian, leb]
  | succ k ih =>
    have e : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [e, bitsOf_add, le_append8 _ _ (bitsOf_length _ _), ih, ofBits_bitsOf, leb_succ',
      Nat.pow_mul]

/-- 의미론의 정수 바이트열 -/
theorem ibytes_leb (k : Nat) (i : uN (8 * k)) : «$ibytes_» (8 * k) i = leb k (uval i) := by
  unfold «$ibytes_»; exact le_bitsOf k _
end Jeongbon.Rules
