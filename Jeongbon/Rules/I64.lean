import Jeongbon.Rules.OneStore

/-! # i64 연산, 형 변환, i32의 나머지 연산의 뜻 (무신뢰, design.md 8.8) -/

namespace Jeongbon.Rules
open Jeongbon.Wasm

theorem ofBits_or (N a b : Nat) :
    ofBits (List.zipWith (fun x y => bit.«%» (max (bitv x) (bitv y))) (bitsOf N a) (bitsOf N b)) = (a ||| b) % 2 ^ N := by
  induction N with
  | zero => simp [bitsOf, ofBits, Nat.mod_one]
  | succ N ih =>
    rw [bitsOf_succ, bitsOf_succ, List.zipWith_cons_cons, ofBits_cons, ih, mod_two_pow_succ (a ||| b) N,
      List.length_zipWith, bitsOf_length, bitsOf_length, Nat.min_self, Nat.or_div_two_pow]
    simp only [bitv]
    congr 1
    have h1 := Nat.mod_two_eq_zero_or_one (a / 2 ^ N)
    have h2 := Nat.mod_two_eq_zero_or_one (b / 2 ^ N)
    have h3 := Nat.mod_two_eq_zero_or_one (a / 2 ^ N ||| b / 2 ^ N)
    have h4 := Nat.or_mod_two_eq_one (a := a / 2 ^ N) (b := b / 2 ^ N)
    congr 1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first | (exfalso; have := h4.mp h3; omega) | (exfalso; have := h4.mpr (by omega); omega) | (rw [h1, h2, h3]; done) | (rw [h1, h2, h3]; rfl)

theorem ofBits_shr (N a k : Nat) (hk : k ≤ N) (ha : a < 2 ^ N) :
    ofBits (List.replicate k (bit.«%» 0) ++ (bitsOf N a).take (N - k)) = a / 2 ^ k := by
  have e : N = (N - k) + k := by omega
  have h1 : (bitsOf N a).take (N - k) = bitsOf (N - k) (a / 2 ^ k) := by
    conv => lhs; rw [e]
    rw [bitsOf_add, Nat.sub_add_cancel hk, List.take_left' (bitsOf_length _ _)]
  rw [h1, ofBits_append, ofBits_zeros, ofBits_bitsOf, Nat.zero_mul, Nat.zero_add]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hk]; exact ha

theorem clz_len (N a : Nat) (ha : a < 2 ^ N) :
    ((bitsOf N a).takeWhile (fun d => bitv d == 0)).length = if a = 0 then N else N - 1 - a.log2 := by
  induction N with
  | zero => have : a = 0 := by simpa using ha
            subst this; rfl
  | succ N ih =>
    rw [bitsOf_succ, List.takeWhile_cons]
    by_cases h : a < 2 ^ N
    · have h0 : a / 2 ^ N = 0 := Nat.div_eq_of_lt h
      rw [show (bitv (bit.«%» (a / 2 ^ N % 2)) == 0) = true by simp [h0, bitv], if_pos rfl, List.length_cons, ih h]
      split
      · rfl
      · have h3 : a.log2 < N := (Nat.log2_lt (by omega)).mpr h
        omega
    · have hp := Nat.two_pow_pos N
      have h1 : a / 2 ^ N = 1 := by
        have h2 : a / 2 ^ N < 2 := by rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_succ']; exact ha
        have h3 : 1 ≤ a / 2 ^ N := by rw [Nat.le_div_iff_mul_le hp]; omega
        omega
      have ha0 : a ≠ 0 := by omega
      have h4 : a.log2 = N := (Nat.log2_eq_iff ha0).mpr ⟨by omega, ha⟩
      simp [h1, bitv, ha0, h4]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {a b : Nat}

theorem uok {N i : Nat} (h : i < 2 ^ N) : (@uN.«%».ok? N i) = some (uN.«%» i) := by
  have h2 : (((2 : Nat) ^ N : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
  unfold uN.«%».ok?
  simp only [h2, intToNat, Int.natCast_nonneg, if_true, Int.toNat_natCast, bind, Option.bind]
  simp; omega

/-! ## i64 -/

theorem i64_add : «$binop_» .I64 binop_.inst0.ADD (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a + b) % 2^64)] := by
  have h : (a + b) % 18446744073709551616 ≤ 18446744073709551615 := by omega
  simp [h, Option.bind, «$binop_», «$iadd_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
  rfl

theorem i64_mul : «$binop_» .I64 binop_.inst0.MUL (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a * b) % 2^64)] := by
  have h : (a * b) % 18446744073709551616 ≤ 18446744073709551615 := by omega
  simp [h, Option.bind, «$binop_», «$imul_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
  rfl

theorem i64_and : «$binop_» .I64 binop_.inst0.AND (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a &&& b) % 2^64)] := by
  simp only [«$binop_», «$iand_», mkuN, uval]
  show some [uN.«%» (ofBits (List.zipWith _ (bitsOf 64 a) (bitsOf 64 b)) % 2 ^ 64)] = _
  rw [ofBits_and, Nat.mod_mod]

theorem i64_or : «$binop_» .I64 binop_.inst0.OR (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a ||| b) % 2^64)] := by
  simp only [«$binop_», «$ior_», mkuN, uval]
  show some [uN.«%» (ofBits (List.zipWith _ (bitsOf 64 a) (bitsOf 64 b)) % 2 ^ 64)] = _
  rw [ofBits_or, Nat.mod_mod]

theorem i32_or : «$binop_» .I32 binop_.inst0.OR (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a ||| b) % 2^32)] := by
  simp only [«$binop_», «$ior_», mkuN, uval]
  show some [uN.«%» (ofBits (List.zipWith _ (bitsOf 32 a) (bitsOf 32 b)) % 2 ^ 32)] = _
  rw [ofBits_or, Nat.mod_mod]

theorem i64_shl : «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» b) =
    some [uN.«%» ((a * 2 ^ (b % 64)) % 2^64)] := by
  simp only [«$binop_», «$ishl_», mkuN, uval]
  show some [uN.«%» (ofBits ((bitsOf 64 a).drop (b % 64) ++ List.replicate (b % 64) (bit.«%» 0)) % 2 ^ 64)] = _
  rw [ofBits_shl 64 a (b % 64) (by omega), Nat.mod_mod]

theorem i64_shr_u (ha : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» b) = some [uN.«%» (a / 2 ^ (b % 64))] := by
  simp only [«$binop_», «$ishr_», mkuN, uval]
  show some [uN.«%» (ofBits (List.replicate (b % 64) (bit.«%» 0) ++ (bitsOf 64 a).take (64 - b % 64)) % 2 ^ 64)] = _
  rw [ofBits_shr 64 a (b % 64) (by omega) ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem i32_shr_u (ha : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» b) = some [uN.«%» (a / 2 ^ (b % 32))] := by
  simp only [«$binop_», «$ishr_», mkuN, uval]
  show some [uN.«%» (ofBits (List.replicate (b % 32) (bit.«%» 0) ++ (bitsOf 32 a).take (32 - b % 32)) % 2 ^ 32)] = _
  rw [ofBits_shr 32 a (b % 32) (by omega) ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- 앞쪽 0비트의 수. 자동 증명이 `log2`를 펼쳐 계산하지 않게 이름으로 둔다. -/
@[irreducible] def clz32 (a : Nat) : Nat := if a = 0 then 32 else 31 - a.log2
theorem clz32_le (a : Nat) : clz32 a ≤ 32 := by unfold clz32; split <;> omega
theorem clz32_lt (a : Nat) : clz32 a < 2 ^ 32 := Nat.lt_of_le_of_lt (clz32_le a) (by decide)

theorem i32_clz (ha : a < 2 ^ 32) :
    «$unop_» .I32 unop_.inst0.CLZ (uN.«%» a) = some [uN.«%» (clz32 a)] := by
  unfold clz32
  simp only [«$unop_», «$iclz_», mkuN, uval]
  show some [uN.«%» (((bitsOf 32 a).takeWhile (fun d => bitv d == 0)).length % 2 ^ 32)] = _
  rw [clz_len 32 a ha, Nat.mod_eq_of_lt (by split <;> omega)]

theorem cvt_extend_u (ha : a < 2 ^ 32) :
    «$cvtop__» .I32 .I64 (cvtop__.inst0.EXTEND .U) (uN.«%» a) = some [uN.«%» a] := by
  show some [uN.«%» (a % 2 ^ 64)] = _
  rw [Nat.mod_eq_of_lt (by omega)]; rfl

theorem cvt_wrap : «$cvtop__» .I64 .I32 cvtop__.inst0.WRAP (uN.«%» a) = some [uN.«%» (a % 2^32)] := by
  show some [uN.«%» (a % 2 ^ 32 % 2 ^ 32)] = _
  rw [Nat.mod_mod]; rfl

/-! ## i64 비교 -/

/-- 64비트 부호 있는 해석 -/
def sgn64 (a : Nat) : Int := if a < 2^63 then a else (a : Int) - 2^64
theorem sgn64_small {a : Nat} (h : a < 9223372036854775808) : sgn64 a = a := by simp [sgn64, h]
theorem sgn64_big {a : Nat} (h : ¬ a < 9223372036854775808) : sgn64 a = a - 18446744073709551616 := by simp [sgn64, h]
theorem ge_of_not64 {a : Nat} (h : ¬ a < 9223372036854775808) : 9223372036854775808 ≤ a := by omega

set_option hygiene false in
macro "i64_sem " f:ident : tactic => `(tactic| (
  have ha' : a < 18446744073709551616 := ha
  have hb' : b < 18446744073709551616 := hb
  by_cases h1 : a < 9223372036854775808 <;> by_cases h2 : b < 9223372036854775808 <;>
  simp [«$relop_», $f:ident,
    «$signed_», bool_b01, bool_not_b01, b01_le, uN.«%».ok?, Option.bind, bind, h1, h2, ha', hb', ge_of_not64, intToNat, natMod,
    «$sizenn», Inn.to_numtype, «$size», sgn64_small, sgn64_big] <;>
  first | done | (apply b01_congr; omega) | (apply b01_congr; simp) | omega))

theorem i64_eqz : «$testop_» .I64 testop_.inst0.EQZ (uN.«%» a) = some (uN.«%» (b01 (a = 0))) := by
  simp [«$testop_», «$ieqz_», bool_b01, uN.«%».ok?, Option.bind, bind, b01_le, intToNat]

section
variable (ha : a < 2^64) (hb : b < 2^64)
include ha hb
theorem i64_eq : «$relop_» .I64 relop_.inst0.EQ (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a = b))) := by i64_sem «$ieq_»
theorem i64_ne : «$relop_» .I64 relop_.inst0.NE (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a ≠ b))) := by i64_sem «$ine_»
theorem i64_lt_u : «$relop_» .I64 (relop_.inst0.LT .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a < b))) := by
  i64_sem «$ilt_»
theorem i64_gt_u : «$relop_» .I64 (relop_.inst0.GT .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a > b))) := by
  i64_sem «$igt_»
theorem i64_le_u : «$relop_» .I64 (relop_.inst0.LE .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a ≤ b))) := by
  i64_sem «$ile_»
theorem i64_ge_u : «$relop_» .I64 (relop_.inst0.GE .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a ≥ b))) := by
  i64_sem «$ige_»
theorem i64_lt_s : «$relop_» .I64 (relop_.inst0.LT .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn64 a < sgn64 b))) := by i64_sem «$ilt_»
theorem i64_gt_s : «$relop_» .I64 (relop_.inst0.GT .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn64 a > sgn64 b))) := by i64_sem «$igt_»
end
end
end Jeongbon.Rules
