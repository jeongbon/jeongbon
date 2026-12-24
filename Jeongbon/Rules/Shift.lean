import Jeongbon.Rules.MemN

/-! # 상수만큼 미는 연산 (무신뢰, 되풀이되는 꼴: 이동량마다 한 줄) -/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem shr_k {a : Nat} (k c : Nat) (hc : c = 2 ^ k) (hk : k < 32) (ha : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» k) = some [uN.«%» (a / c)] := by
  subst hc; rw [i32_shr_u ha, Nat.mod_eq_of_lt hk]
theorem shl64_k {a : Nat} (k c : Nat) (hc : c = 2 ^ k) (hk : k < 64) :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» k) = some [uN.«%» (a * c % 2 ^ 64)] := by
  subst hc; rw [i64_shl, Nat.mod_eq_of_lt hk]
theorem shr64_k {a : Nat} (k c : Nat) (hc : c = 2 ^ k) (hk : k < 64) (ha : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» k) = some [uN.«%» (a / c)] := by
  subst hc; rw [i64_shr_u ha, Nat.mod_eq_of_lt hk]
/-! 넘치지 않는 곱셈과 줄이기 -/
/-- 뺀 만큼 되돌린다 (스택 포인터) -/
@[wpe_peep high] theorem add_back {a k : Nat} (h : k ≤ a) (ha : a < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.ADD (uN.«%» (a - k)) (uN.«%» k) = some [uN.«%» a] := by
  rw [i32_add_lt (by omega), Nat.sub_add_cancel h]
theorem i32_add_lit {a j k c : Nat} (hc : j + k = c) (h : a + c < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.ADD (uN.«%» (a + j)) (uN.«%» k) = some [uN.«%» (a + c)] := by
  subst hc; rw [i32_add_lt (by omega), Nat.add_assoc]
/-- 뺄셈도 `바닥 + 상수` 꼴로 (스택 주소) -/
theorem i32_sub_lit {a j k c : Nat} (hc : j - k = c) (hk : k ≤ j) (h : a + j < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SUB (uN.«%» (a + j)) (uN.«%» k) = some [uN.«%» (a + c)] := by
  subst hc; rw [i32_sub_le (by omega) h, Nat.add_sub_assoc hk]
@[wpe_peep high] theorem mul32_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.MUL (uN.«%» a) (uN.«%» b) = some [uN.«%» (a * b)] := by
  rw [i32_mul ha hb, Nat.mod_eq_of_lt h]
@[wpe_peep high] theorem mul64_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    «$binop_» .I64 binop_.inst0.MUL (uN.«%» a) (uN.«%» b) = some [uN.«%» (a * b)] := by
  rw [i64_mul, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by decide))]
@[wpe_peep high] theorem wrap_lt {a : Nat} (h : a < 2 ^ 32) :
    «$cvtop__» .I64 .I32 cvtop__.inst0.WRAP (uN.«%» a) = some [uN.«%» a] := by
  rw [cvt_wrap, Nat.mod_eq_of_lt h]

@[wpe_peep high] theorem shl1_lt {a : Nat} (h : a * 2 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 1) = some [uN.«%» (a * 2)] := shl_k_lt 1 2 rfl (by decide) h
@[wpe_peep] theorem shl1 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 1) = some [uN.«%» (a * 2 % 2 ^ 32)] := shl_k 1 2 rfl (by decide)
@[wpe_peep] theorem shr1 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 1) = some [uN.«%» (a / 2)] := shr_k 1 2 rfl (by decide) h
@[wpe_peep high] theorem shl2_lt {a : Nat} (h : a * 4 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 2) = some [uN.«%» (a * 4)] := shl_k_lt 2 4 rfl (by decide) h
@[wpe_peep] theorem shl2 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 2) = some [uN.«%» (a * 4 % 2 ^ 32)] := shl_k 2 4 rfl (by decide)
@[wpe_peep] theorem shr2 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 2) = some [uN.«%» (a / 4)] := shr_k 2 4 rfl (by decide) h
@[wpe_peep high] theorem shl3_lt {a : Nat} (h : a * 8 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 3) = some [uN.«%» (a * 8)] := shl_k_lt 3 8 rfl (by decide) h
@[wpe_peep] theorem shl3 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 3) = some [uN.«%» (a * 8 % 2 ^ 32)] := shl_k 3 8 rfl (by decide)
@[wpe_peep] theorem shr3 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 3) = some [uN.«%» (a / 8)] := shr_k 3 8 rfl (by decide) h
@[wpe_peep high] theorem shl4_lt {a : Nat} (h : a * 16 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 4) = some [uN.«%» (a * 16)] := shl_k_lt 4 16 rfl (by decide) h
@[wpe_peep] theorem shl4 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 4) = some [uN.«%» (a * 16 % 2 ^ 32)] := shl_k 4 16 rfl (by decide)
@[wpe_peep] theorem shr4 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 4) = some [uN.«%» (a / 16)] := shr_k 4 16 rfl (by decide) h
@[wpe_peep high] theorem shl5_lt {a : Nat} (h : a * 32 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 5) = some [uN.«%» (a * 32)] := shl_k_lt 5 32 rfl (by decide) h
@[wpe_peep] theorem shl5 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 5) = some [uN.«%» (a * 32 % 2 ^ 32)] := shl_k 5 32 rfl (by decide)
@[wpe_peep] theorem shr5 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 5) = some [uN.«%» (a / 32)] := shr_k 5 32 rfl (by decide) h
@[wpe_peep high] theorem shl6_lt {a : Nat} (h : a * 64 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 6) = some [uN.«%» (a * 64)] := shl_k_lt 6 64 rfl (by decide) h
@[wpe_peep] theorem shl6 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 6) = some [uN.«%» (a * 64 % 2 ^ 32)] := shl_k 6 64 rfl (by decide)
@[wpe_peep] theorem shr6 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 6) = some [uN.«%» (a / 64)] := shr_k 6 64 rfl (by decide) h
@[wpe_peep high] theorem shl7_lt {a : Nat} (h : a * 128 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 7) = some [uN.«%» (a * 128)] := shl_k_lt 7 128 rfl (by decide) h
@[wpe_peep] theorem shl7 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 7) = some [uN.«%» (a * 128 % 2 ^ 32)] := shl_k 7 128 rfl (by decide)
@[wpe_peep] theorem shr7 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 7) = some [uN.«%» (a / 128)] := shr_k 7 128 rfl (by decide) h
@[wpe_peep high] theorem shl8_lt {a : Nat} (h : a * 256 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 8) = some [uN.«%» (a * 256)] := shl_k_lt 8 256 rfl (by decide) h
@[wpe_peep] theorem shl8 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 8) = some [uN.«%» (a * 256 % 2 ^ 32)] := shl_k 8 256 rfl (by decide)
@[wpe_peep] theorem shr8 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 8) = some [uN.«%» (a / 256)] := shr_k 8 256 rfl (by decide) h
@[wpe_peep high] theorem shl9_lt {a : Nat} (h : a * 512 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 9) = some [uN.«%» (a * 512)] := shl_k_lt 9 512 rfl (by decide) h
@[wpe_peep] theorem shl9 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 9) = some [uN.«%» (a * 512 % 2 ^ 32)] := shl_k 9 512 rfl (by decide)
@[wpe_peep] theorem shr9 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 9) = some [uN.«%» (a / 512)] := shr_k 9 512 rfl (by decide) h
@[wpe_peep high] theorem shl10_lt {a : Nat} (h : a * 1024 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 10) = some [uN.«%» (a * 1024)] := shl_k_lt 10 1024 rfl (by decide) h
@[wpe_peep] theorem shl10 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 10) = some [uN.«%» (a * 1024 % 2 ^ 32)] := shl_k 10 1024 rfl (by decide)
@[wpe_peep] theorem shr10 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 10) = some [uN.«%» (a / 1024)] := shr_k 10 1024 rfl (by decide) h
@[wpe_peep high] theorem shl11_lt {a : Nat} (h : a * 2048 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 11) = some [uN.«%» (a * 2048)] := shl_k_lt 11 2048 rfl (by decide) h
@[wpe_peep] theorem shl11 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 11) = some [uN.«%» (a * 2048 % 2 ^ 32)] := shl_k 11 2048 rfl (by decide)
@[wpe_peep] theorem shr11 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 11) = some [uN.«%» (a / 2048)] := shr_k 11 2048 rfl (by decide) h
@[wpe_peep high] theorem shl12_lt {a : Nat} (h : a * 4096 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 12) = some [uN.«%» (a * 4096)] := shl_k_lt 12 4096 rfl (by decide) h
@[wpe_peep] theorem shl12 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 12) = some [uN.«%» (a * 4096 % 2 ^ 32)] := shl_k 12 4096 rfl (by decide)
@[wpe_peep] theorem shr12 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 12) = some [uN.«%» (a / 4096)] := shr_k 12 4096 rfl (by decide) h
@[wpe_peep high] theorem shl13_lt {a : Nat} (h : a * 8192 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 13) = some [uN.«%» (a * 8192)] := shl_k_lt 13 8192 rfl (by decide) h
@[wpe_peep] theorem shl13 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 13) = some [uN.«%» (a * 8192 % 2 ^ 32)] := shl_k 13 8192 rfl (by decide)
@[wpe_peep] theorem shr13 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 13) = some [uN.«%» (a / 8192)] := shr_k 13 8192 rfl (by decide) h
@[wpe_peep high] theorem shl14_lt {a : Nat} (h : a * 16384 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 14) = some [uN.«%» (a * 16384)] := shl_k_lt 14 16384 rfl (by decide) h
@[wpe_peep] theorem shl14 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 14) = some [uN.«%» (a * 16384 % 2 ^ 32)] := shl_k 14 16384 rfl (by decide)
@[wpe_peep] theorem shr14 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 14) = some [uN.«%» (a / 16384)] := shr_k 14 16384 rfl (by decide) h
@[wpe_peep high] theorem shl15_lt {a : Nat} (h : a * 32768 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 15) = some [uN.«%» (a * 32768)] := shl_k_lt 15 32768 rfl (by decide) h
@[wpe_peep] theorem shl15 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 15) = some [uN.«%» (a * 32768 % 2 ^ 32)] := shl_k 15 32768 rfl (by decide)
@[wpe_peep] theorem shr15 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 15) = some [uN.«%» (a / 32768)] := shr_k 15 32768 rfl (by decide) h
@[wpe_peep high] theorem shl16_lt {a : Nat} (h : a * 65536 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 16) = some [uN.«%» (a * 65536)] := shl_k_lt 16 65536 rfl (by decide) h
@[wpe_peep] theorem shl16 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 16) = some [uN.«%» (a * 65536 % 2 ^ 32)] := shl_k 16 65536 rfl (by decide)
@[wpe_peep] theorem shr16 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 16) = some [uN.«%» (a / 65536)] := shr_k 16 65536 rfl (by decide) h
@[wpe_peep high] theorem shl17_lt {a : Nat} (h : a * 131072 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 17) = some [uN.«%» (a * 131072)] := shl_k_lt 17 131072 rfl (by decide) h
@[wpe_peep] theorem shl17 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 17) = some [uN.«%» (a * 131072 % 2 ^ 32)] := shl_k 17 131072 rfl (by decide)
@[wpe_peep] theorem shr17 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 17) = some [uN.«%» (a / 131072)] := shr_k 17 131072 rfl (by decide) h
@[wpe_peep high] theorem shl18_lt {a : Nat} (h : a * 262144 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 18) = some [uN.«%» (a * 262144)] := shl_k_lt 18 262144 rfl (by decide) h
@[wpe_peep] theorem shl18 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 18) = some [uN.«%» (a * 262144 % 2 ^ 32)] := shl_k 18 262144 rfl (by decide)
@[wpe_peep] theorem shr18 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 18) = some [uN.«%» (a / 262144)] := shr_k 18 262144 rfl (by decide) h
@[wpe_peep high] theorem shl19_lt {a : Nat} (h : a * 524288 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 19) = some [uN.«%» (a * 524288)] := shl_k_lt 19 524288 rfl (by decide) h
@[wpe_peep] theorem shl19 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 19) = some [uN.«%» (a * 524288 % 2 ^ 32)] := shl_k 19 524288 rfl (by decide)
@[wpe_peep] theorem shr19 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 19) = some [uN.«%» (a / 524288)] := shr_k 19 524288 rfl (by decide) h
@[wpe_peep high] theorem shl20_lt {a : Nat} (h : a * 1048576 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 20) = some [uN.«%» (a * 1048576)] := shl_k_lt 20 1048576 rfl (by decide) h
@[wpe_peep] theorem shl20 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 20) = some [uN.«%» (a * 1048576 % 2 ^ 32)] := shl_k 20 1048576 rfl (by decide)
@[wpe_peep] theorem shr20 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 20) = some [uN.«%» (a / 1048576)] := shr_k 20 1048576 rfl (by decide) h
@[wpe_peep high] theorem shl21_lt {a : Nat} (h : a * 2097152 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 21) = some [uN.«%» (a * 2097152)] := shl_k_lt 21 2097152 rfl (by decide) h
@[wpe_peep] theorem shl21 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 21) = some [uN.«%» (a * 2097152 % 2 ^ 32)] := shl_k 21 2097152 rfl (by decide)
@[wpe_peep] theorem shr21 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 21) = some [uN.«%» (a / 2097152)] := shr_k 21 2097152 rfl (by decide) h
@[wpe_peep high] theorem shl22_lt {a : Nat} (h : a * 4194304 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 22) = some [uN.«%» (a * 4194304)] := shl_k_lt 22 4194304 rfl (by decide) h
@[wpe_peep] theorem shl22 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 22) = some [uN.«%» (a * 4194304 % 2 ^ 32)] := shl_k 22 4194304 rfl (by decide)
@[wpe_peep] theorem shr22 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 22) = some [uN.«%» (a / 4194304)] := shr_k 22 4194304 rfl (by decide) h
@[wpe_peep high] theorem shl23_lt {a : Nat} (h : a * 8388608 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 23) = some [uN.«%» (a * 8388608)] := shl_k_lt 23 8388608 rfl (by decide) h
@[wpe_peep] theorem shl23 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 23) = some [uN.«%» (a * 8388608 % 2 ^ 32)] := shl_k 23 8388608 rfl (by decide)
@[wpe_peep] theorem shr23 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 23) = some [uN.«%» (a / 8388608)] := shr_k 23 8388608 rfl (by decide) h
@[wpe_peep high] theorem shl24_lt {a : Nat} (h : a * 16777216 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 24) = some [uN.«%» (a * 16777216)] := shl_k_lt 24 16777216 rfl (by decide) h
@[wpe_peep] theorem shl24 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 24) = some [uN.«%» (a * 16777216 % 2 ^ 32)] := shl_k 24 16777216 rfl (by decide)
@[wpe_peep] theorem shr24 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 24) = some [uN.«%» (a / 16777216)] := shr_k 24 16777216 rfl (by decide) h
@[wpe_peep high] theorem shl25_lt {a : Nat} (h : a * 33554432 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 25) = some [uN.«%» (a * 33554432)] := shl_k_lt 25 33554432 rfl (by decide) h
@[wpe_peep] theorem shl25 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 25) = some [uN.«%» (a * 33554432 % 2 ^ 32)] := shl_k 25 33554432 rfl (by decide)
@[wpe_peep] theorem shr25 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 25) = some [uN.«%» (a / 33554432)] := shr_k 25 33554432 rfl (by decide) h
@[wpe_peep high] theorem shl26_lt {a : Nat} (h : a * 67108864 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 26) = some [uN.«%» (a * 67108864)] := shl_k_lt 26 67108864 rfl (by decide) h
@[wpe_peep] theorem shl26 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 26) = some [uN.«%» (a * 67108864 % 2 ^ 32)] := shl_k 26 67108864 rfl (by decide)
@[wpe_peep] theorem shr26 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 26) = some [uN.«%» (a / 67108864)] := shr_k 26 67108864 rfl (by decide) h
@[wpe_peep high] theorem shl27_lt {a : Nat} (h : a * 134217728 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 27) = some [uN.«%» (a * 134217728)] := shl_k_lt 27 134217728 rfl (by decide) h
@[wpe_peep] theorem shl27 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 27) = some [uN.«%» (a * 134217728 % 2 ^ 32)] := shl_k 27 134217728 rfl (by decide)
@[wpe_peep] theorem shr27 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 27) = some [uN.«%» (a / 134217728)] := shr_k 27 134217728 rfl (by decide) h
@[wpe_peep high] theorem shl28_lt {a : Nat} (h : a * 268435456 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 28) = some [uN.«%» (a * 268435456)] := shl_k_lt 28 268435456 rfl (by decide) h
@[wpe_peep] theorem shl28 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 28) = some [uN.«%» (a * 268435456 % 2 ^ 32)] := shl_k 28 268435456 rfl (by decide)
@[wpe_peep] theorem shr28 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 28) = some [uN.«%» (a / 268435456)] := shr_k 28 268435456 rfl (by decide) h
@[wpe_peep high] theorem shl29_lt {a : Nat} (h : a * 536870912 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 29) = some [uN.«%» (a * 536870912)] := shl_k_lt 29 536870912 rfl (by decide) h
@[wpe_peep] theorem shl29 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 29) = some [uN.«%» (a * 536870912 % 2 ^ 32)] := shl_k 29 536870912 rfl (by decide)
@[wpe_peep] theorem shr29 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 29) = some [uN.«%» (a / 536870912)] := shr_k 29 536870912 rfl (by decide) h
@[wpe_peep high] theorem shl30_lt {a : Nat} (h : a * 1073741824 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 30) = some [uN.«%» (a * 1073741824)] := shl_k_lt 30 1073741824 rfl (by decide) h
@[wpe_peep] theorem shl30 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 30) = some [uN.«%» (a * 1073741824 % 2 ^ 32)] := shl_k 30 1073741824 rfl (by decide)
@[wpe_peep] theorem shr30 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 30) = some [uN.«%» (a / 1073741824)] := shr_k 30 1073741824 rfl (by decide) h
@[wpe_peep high] theorem shl31_lt {a : Nat} (h : a * 2147483648 < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 31) = some [uN.«%» (a * 2147483648)] := shl_k_lt 31 2147483648 rfl (by decide) h
@[wpe_peep] theorem shl31 {a : Nat} :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» 31) = some [uN.«%» (a * 2147483648 % 2 ^ 32)] := shl_k 31 2147483648 rfl (by decide)
@[wpe_peep] theorem shr31 {a : Nat} (h : a < 2 ^ 32) :
    «$binop_» .I32 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 31) = some [uN.«%» (a / 2147483648)] := shr_k 31 2147483648 rfl (by decide) h
@[wpe_peep] theorem shl64_1 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 1) = some [uN.«%» (a * 2 % 2 ^ 64)] := shl64_k 1 2 rfl (by decide)
@[wpe_peep] theorem shr64_1 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 1) = some [uN.«%» (a / 2)] := shr64_k 1 2 rfl (by decide) h
@[wpe_peep] theorem shl64_2 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 2) = some [uN.«%» (a * 4 % 2 ^ 64)] := shl64_k 2 4 rfl (by decide)
@[wpe_peep] theorem shr64_2 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 2) = some [uN.«%» (a / 4)] := shr64_k 2 4 rfl (by decide) h
@[wpe_peep] theorem shl64_3 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 3) = some [uN.«%» (a * 8 % 2 ^ 64)] := shl64_k 3 8 rfl (by decide)
@[wpe_peep] theorem shr64_3 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 3) = some [uN.«%» (a / 8)] := shr64_k 3 8 rfl (by decide) h
@[wpe_peep] theorem shl64_4 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 4) = some [uN.«%» (a * 16 % 2 ^ 64)] := shl64_k 4 16 rfl (by decide)
@[wpe_peep] theorem shr64_4 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 4) = some [uN.«%» (a / 16)] := shr64_k 4 16 rfl (by decide) h
@[wpe_peep] theorem shl64_5 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 5) = some [uN.«%» (a * 32 % 2 ^ 64)] := shl64_k 5 32 rfl (by decide)
@[wpe_peep] theorem shr64_5 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 5) = some [uN.«%» (a / 32)] := shr64_k 5 32 rfl (by decide) h
@[wpe_peep] theorem shl64_6 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 6) = some [uN.«%» (a * 64 % 2 ^ 64)] := shl64_k 6 64 rfl (by decide)
@[wpe_peep] theorem shr64_6 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 6) = some [uN.«%» (a / 64)] := shr64_k 6 64 rfl (by decide) h
@[wpe_peep] theorem shl64_7 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 7) = some [uN.«%» (a * 128 % 2 ^ 64)] := shl64_k 7 128 rfl (by decide)
@[wpe_peep] theorem shr64_7 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 7) = some [uN.«%» (a / 128)] := shr64_k 7 128 rfl (by decide) h
@[wpe_peep] theorem shl64_8 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 8) = some [uN.«%» (a * 256 % 2 ^ 64)] := shl64_k 8 256 rfl (by decide)
@[wpe_peep] theorem shr64_8 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 8) = some [uN.«%» (a / 256)] := shr64_k 8 256 rfl (by decide) h
@[wpe_peep] theorem shl64_9 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 9) = some [uN.«%» (a * 512 % 2 ^ 64)] := shl64_k 9 512 rfl (by decide)
@[wpe_peep] theorem shr64_9 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 9) = some [uN.«%» (a / 512)] := shr64_k 9 512 rfl (by decide) h
@[wpe_peep] theorem shl64_10 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 10) = some [uN.«%» (a * 1024 % 2 ^ 64)] := shl64_k 10 1024 rfl (by decide)
@[wpe_peep] theorem shr64_10 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 10) = some [uN.«%» (a / 1024)] := shr64_k 10 1024 rfl (by decide) h
@[wpe_peep] theorem shl64_11 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 11) = some [uN.«%» (a * 2048 % 2 ^ 64)] := shl64_k 11 2048 rfl (by decide)
@[wpe_peep] theorem shr64_11 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 11) = some [uN.«%» (a / 2048)] := shr64_k 11 2048 rfl (by decide) h
@[wpe_peep] theorem shl64_12 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 12) = some [uN.«%» (a * 4096 % 2 ^ 64)] := shl64_k 12 4096 rfl (by decide)
@[wpe_peep] theorem shr64_12 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 12) = some [uN.«%» (a / 4096)] := shr64_k 12 4096 rfl (by decide) h
@[wpe_peep] theorem shl64_13 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 13) = some [uN.«%» (a * 8192 % 2 ^ 64)] := shl64_k 13 8192 rfl (by decide)
@[wpe_peep] theorem shr64_13 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 13) = some [uN.«%» (a / 8192)] := shr64_k 13 8192 rfl (by decide) h
@[wpe_peep] theorem shl64_14 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 14) = some [uN.«%» (a * 16384 % 2 ^ 64)] := shl64_k 14 16384 rfl (by decide)
@[wpe_peep] theorem shr64_14 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 14) = some [uN.«%» (a / 16384)] := shr64_k 14 16384 rfl (by decide) h
@[wpe_peep] theorem shl64_15 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 15) = some [uN.«%» (a * 32768 % 2 ^ 64)] := shl64_k 15 32768 rfl (by decide)
@[wpe_peep] theorem shr64_15 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 15) = some [uN.«%» (a / 32768)] := shr64_k 15 32768 rfl (by decide) h
@[wpe_peep] theorem shl64_16 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 16) = some [uN.«%» (a * 65536 % 2 ^ 64)] := shl64_k 16 65536 rfl (by decide)
@[wpe_peep] theorem shr64_16 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 16) = some [uN.«%» (a / 65536)] := shr64_k 16 65536 rfl (by decide) h
@[wpe_peep] theorem shl64_17 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 17) = some [uN.«%» (a * 131072 % 2 ^ 64)] := shl64_k 17 131072 rfl (by decide)
@[wpe_peep] theorem shr64_17 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 17) = some [uN.«%» (a / 131072)] := shr64_k 17 131072 rfl (by decide) h
@[wpe_peep] theorem shl64_18 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 18) = some [uN.«%» (a * 262144 % 2 ^ 64)] := shl64_k 18 262144 rfl (by decide)
@[wpe_peep] theorem shr64_18 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 18) = some [uN.«%» (a / 262144)] := shr64_k 18 262144 rfl (by decide) h
@[wpe_peep] theorem shl64_19 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 19) = some [uN.«%» (a * 524288 % 2 ^ 64)] := shl64_k 19 524288 rfl (by decide)
@[wpe_peep] theorem shr64_19 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 19) = some [uN.«%» (a / 524288)] := shr64_k 19 524288 rfl (by decide) h
@[wpe_peep] theorem shl64_20 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 20) = some [uN.«%» (a * 1048576 % 2 ^ 64)] := shl64_k 20 1048576 rfl (by decide)
@[wpe_peep] theorem shr64_20 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 20) = some [uN.«%» (a / 1048576)] := shr64_k 20 1048576 rfl (by decide) h
@[wpe_peep] theorem shl64_21 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 21) = some [uN.«%» (a * 2097152 % 2 ^ 64)] := shl64_k 21 2097152 rfl (by decide)
@[wpe_peep] theorem shr64_21 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 21) = some [uN.«%» (a / 2097152)] := shr64_k 21 2097152 rfl (by decide) h
@[wpe_peep] theorem shl64_22 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 22) = some [uN.«%» (a * 4194304 % 2 ^ 64)] := shl64_k 22 4194304 rfl (by decide)
@[wpe_peep] theorem shr64_22 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 22) = some [uN.«%» (a / 4194304)] := shr64_k 22 4194304 rfl (by decide) h
@[wpe_peep] theorem shl64_23 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 23) = some [uN.«%» (a * 8388608 % 2 ^ 64)] := shl64_k 23 8388608 rfl (by decide)
@[wpe_peep] theorem shr64_23 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 23) = some [uN.«%» (a / 8388608)] := shr64_k 23 8388608 rfl (by decide) h
@[wpe_peep] theorem shl64_24 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 24) = some [uN.«%» (a * 16777216 % 2 ^ 64)] := shl64_k 24 16777216 rfl (by decide)
@[wpe_peep] theorem shr64_24 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 24) = some [uN.«%» (a / 16777216)] := shr64_k 24 16777216 rfl (by decide) h
@[wpe_peep] theorem shl64_25 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 25) = some [uN.«%» (a * 33554432 % 2 ^ 64)] := shl64_k 25 33554432 rfl (by decide)
@[wpe_peep] theorem shr64_25 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 25) = some [uN.«%» (a / 33554432)] := shr64_k 25 33554432 rfl (by decide) h
@[wpe_peep] theorem shl64_26 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 26) = some [uN.«%» (a * 67108864 % 2 ^ 64)] := shl64_k 26 67108864 rfl (by decide)
@[wpe_peep] theorem shr64_26 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 26) = some [uN.«%» (a / 67108864)] := shr64_k 26 67108864 rfl (by decide) h
@[wpe_peep] theorem shl64_27 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 27) = some [uN.«%» (a * 134217728 % 2 ^ 64)] := shl64_k 27 134217728 rfl (by decide)
@[wpe_peep] theorem shr64_27 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 27) = some [uN.«%» (a / 134217728)] := shr64_k 27 134217728 rfl (by decide) h
@[wpe_peep] theorem shl64_28 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 28) = some [uN.«%» (a * 268435456 % 2 ^ 64)] := shl64_k 28 268435456 rfl (by decide)
@[wpe_peep] theorem shr64_28 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 28) = some [uN.«%» (a / 268435456)] := shr64_k 28 268435456 rfl (by decide) h
@[wpe_peep] theorem shl64_29 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 29) = some [uN.«%» (a * 536870912 % 2 ^ 64)] := shl64_k 29 536870912 rfl (by decide)
@[wpe_peep] theorem shr64_29 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 29) = some [uN.«%» (a / 536870912)] := shr64_k 29 536870912 rfl (by decide) h
@[wpe_peep] theorem shl64_30 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 30) = some [uN.«%» (a * 1073741824 % 2 ^ 64)] := shl64_k 30 1073741824 rfl (by decide)
@[wpe_peep] theorem shr64_30 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 30) = some [uN.«%» (a / 1073741824)] := shr64_k 30 1073741824 rfl (by decide) h
@[wpe_peep] theorem shl64_31 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 31) = some [uN.«%» (a * 2147483648 % 2 ^ 64)] := shl64_k 31 2147483648 rfl (by decide)
@[wpe_peep] theorem shr64_31 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 31) = some [uN.«%» (a / 2147483648)] := shr64_k 31 2147483648 rfl (by decide) h
@[wpe_peep] theorem shl64_32 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 32) = some [uN.«%» (a * 4294967296 % 2 ^ 64)] := shl64_k 32 4294967296 rfl (by decide)
@[wpe_peep] theorem shr64_32 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 32) = some [uN.«%» (a / 4294967296)] := shr64_k 32 4294967296 rfl (by decide) h
@[wpe_peep] theorem shl64_33 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 33) = some [uN.«%» (a * 8589934592 % 2 ^ 64)] := shl64_k 33 8589934592 rfl (by decide)
@[wpe_peep] theorem shr64_33 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 33) = some [uN.«%» (a / 8589934592)] := shr64_k 33 8589934592 rfl (by decide) h
@[wpe_peep] theorem shl64_34 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 34) = some [uN.«%» (a * 17179869184 % 2 ^ 64)] := shl64_k 34 17179869184 rfl (by decide)
@[wpe_peep] theorem shr64_34 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 34) = some [uN.«%» (a / 17179869184)] := shr64_k 34 17179869184 rfl (by decide) h
@[wpe_peep] theorem shl64_35 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 35) = some [uN.«%» (a * 34359738368 % 2 ^ 64)] := shl64_k 35 34359738368 rfl (by decide)
@[wpe_peep] theorem shr64_35 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 35) = some [uN.«%» (a / 34359738368)] := shr64_k 35 34359738368 rfl (by decide) h
@[wpe_peep] theorem shl64_36 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 36) = some [uN.«%» (a * 68719476736 % 2 ^ 64)] := shl64_k 36 68719476736 rfl (by decide)
@[wpe_peep] theorem shr64_36 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 36) = some [uN.«%» (a / 68719476736)] := shr64_k 36 68719476736 rfl (by decide) h
@[wpe_peep] theorem shl64_37 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 37) = some [uN.«%» (a * 137438953472 % 2 ^ 64)] := shl64_k 37 137438953472 rfl (by decide)
@[wpe_peep] theorem shr64_37 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 37) = some [uN.«%» (a / 137438953472)] := shr64_k 37 137438953472 rfl (by decide) h
@[wpe_peep] theorem shl64_38 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 38) = some [uN.«%» (a * 274877906944 % 2 ^ 64)] := shl64_k 38 274877906944 rfl (by decide)
@[wpe_peep] theorem shr64_38 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 38) = some [uN.«%» (a / 274877906944)] := shr64_k 38 274877906944 rfl (by decide) h
@[wpe_peep] theorem shl64_39 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 39) = some [uN.«%» (a * 549755813888 % 2 ^ 64)] := shl64_k 39 549755813888 rfl (by decide)
@[wpe_peep] theorem shr64_39 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 39) = some [uN.«%» (a / 549755813888)] := shr64_k 39 549755813888 rfl (by decide) h
@[wpe_peep] theorem shl64_40 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 40) = some [uN.«%» (a * 1099511627776 % 2 ^ 64)] := shl64_k 40 1099511627776 rfl (by decide)
@[wpe_peep] theorem shr64_40 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 40) = some [uN.«%» (a / 1099511627776)] := shr64_k 40 1099511627776 rfl (by decide) h
@[wpe_peep] theorem shl64_41 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 41) = some [uN.«%» (a * 2199023255552 % 2 ^ 64)] := shl64_k 41 2199023255552 rfl (by decide)
@[wpe_peep] theorem shr64_41 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 41) = some [uN.«%» (a / 2199023255552)] := shr64_k 41 2199023255552 rfl (by decide) h
@[wpe_peep] theorem shl64_42 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 42) = some [uN.«%» (a * 4398046511104 % 2 ^ 64)] := shl64_k 42 4398046511104 rfl (by decide)
@[wpe_peep] theorem shr64_42 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 42) = some [uN.«%» (a / 4398046511104)] := shr64_k 42 4398046511104 rfl (by decide) h
@[wpe_peep] theorem shl64_43 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 43) = some [uN.«%» (a * 8796093022208 % 2 ^ 64)] := shl64_k 43 8796093022208 rfl (by decide)
@[wpe_peep] theorem shr64_43 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 43) = some [uN.«%» (a / 8796093022208)] := shr64_k 43 8796093022208 rfl (by decide) h
@[wpe_peep] theorem shl64_44 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 44) = some [uN.«%» (a * 17592186044416 % 2 ^ 64)] := shl64_k 44 17592186044416 rfl (by decide)
@[wpe_peep] theorem shr64_44 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 44) = some [uN.«%» (a / 17592186044416)] := shr64_k 44 17592186044416 rfl (by decide) h
@[wpe_peep] theorem shl64_45 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 45) = some [uN.«%» (a * 35184372088832 % 2 ^ 64)] := shl64_k 45 35184372088832 rfl (by decide)
@[wpe_peep] theorem shr64_45 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 45) = some [uN.«%» (a / 35184372088832)] := shr64_k 45 35184372088832 rfl (by decide) h
@[wpe_peep] theorem shl64_46 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 46) = some [uN.«%» (a * 70368744177664 % 2 ^ 64)] := shl64_k 46 70368744177664 rfl (by decide)
@[wpe_peep] theorem shr64_46 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 46) = some [uN.«%» (a / 70368744177664)] := shr64_k 46 70368744177664 rfl (by decide) h
@[wpe_peep] theorem shl64_47 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 47) = some [uN.«%» (a * 140737488355328 % 2 ^ 64)] := shl64_k 47 140737488355328 rfl (by decide)
@[wpe_peep] theorem shr64_47 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 47) = some [uN.«%» (a / 140737488355328)] := shr64_k 47 140737488355328 rfl (by decide) h
@[wpe_peep] theorem shl64_48 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 48) = some [uN.«%» (a * 281474976710656 % 2 ^ 64)] := shl64_k 48 281474976710656 rfl (by decide)
@[wpe_peep] theorem shr64_48 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 48) = some [uN.«%» (a / 281474976710656)] := shr64_k 48 281474976710656 rfl (by decide) h
@[wpe_peep] theorem shl64_49 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 49) = some [uN.«%» (a * 562949953421312 % 2 ^ 64)] := shl64_k 49 562949953421312 rfl (by decide)
@[wpe_peep] theorem shr64_49 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 49) = some [uN.«%» (a / 562949953421312)] := shr64_k 49 562949953421312 rfl (by decide) h
@[wpe_peep] theorem shl64_50 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 50) = some [uN.«%» (a * 1125899906842624 % 2 ^ 64)] := shl64_k 50 1125899906842624 rfl (by decide)
@[wpe_peep] theorem shr64_50 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 50) = some [uN.«%» (a / 1125899906842624)] := shr64_k 50 1125899906842624 rfl (by decide) h
@[wpe_peep] theorem shl64_51 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 51) = some [uN.«%» (a * 2251799813685248 % 2 ^ 64)] := shl64_k 51 2251799813685248 rfl (by decide)
@[wpe_peep] theorem shr64_51 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 51) = some [uN.«%» (a / 2251799813685248)] := shr64_k 51 2251799813685248 rfl (by decide) h
@[wpe_peep] theorem shl64_52 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 52) = some [uN.«%» (a * 4503599627370496 % 2 ^ 64)] := shl64_k 52 4503599627370496 rfl (by decide)
@[wpe_peep] theorem shr64_52 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 52) = some [uN.«%» (a / 4503599627370496)] := shr64_k 52 4503599627370496 rfl (by decide) h
@[wpe_peep] theorem shl64_53 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 53) = some [uN.«%» (a * 9007199254740992 % 2 ^ 64)] := shl64_k 53 9007199254740992 rfl (by decide)
@[wpe_peep] theorem shr64_53 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 53) = some [uN.«%» (a / 9007199254740992)] := shr64_k 53 9007199254740992 rfl (by decide) h
@[wpe_peep] theorem shl64_54 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 54) = some [uN.«%» (a * 18014398509481984 % 2 ^ 64)] := shl64_k 54 18014398509481984 rfl (by decide)
@[wpe_peep] theorem shr64_54 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 54) = some [uN.«%» (a / 18014398509481984)] := shr64_k 54 18014398509481984 rfl (by decide) h
@[wpe_peep] theorem shl64_55 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 55) = some [uN.«%» (a * 36028797018963968 % 2 ^ 64)] := shl64_k 55 36028797018963968 rfl (by decide)
@[wpe_peep] theorem shr64_55 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 55) = some [uN.«%» (a / 36028797018963968)] := shr64_k 55 36028797018963968 rfl (by decide) h
@[wpe_peep] theorem shl64_56 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 56) = some [uN.«%» (a * 72057594037927936 % 2 ^ 64)] := shl64_k 56 72057594037927936 rfl (by decide)
@[wpe_peep] theorem shr64_56 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 56) = some [uN.«%» (a / 72057594037927936)] := shr64_k 56 72057594037927936 rfl (by decide) h
@[wpe_peep] theorem shl64_57 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 57) = some [uN.«%» (a * 144115188075855872 % 2 ^ 64)] := shl64_k 57 144115188075855872 rfl (by decide)
@[wpe_peep] theorem shr64_57 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 57) = some [uN.«%» (a / 144115188075855872)] := shr64_k 57 144115188075855872 rfl (by decide) h
@[wpe_peep] theorem shl64_58 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 58) = some [uN.«%» (a * 288230376151711744 % 2 ^ 64)] := shl64_k 58 288230376151711744 rfl (by decide)
@[wpe_peep] theorem shr64_58 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 58) = some [uN.«%» (a / 288230376151711744)] := shr64_k 58 288230376151711744 rfl (by decide) h
@[wpe_peep] theorem shl64_59 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 59) = some [uN.«%» (a * 576460752303423488 % 2 ^ 64)] := shl64_k 59 576460752303423488 rfl (by decide)
@[wpe_peep] theorem shr64_59 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 59) = some [uN.«%» (a / 576460752303423488)] := shr64_k 59 576460752303423488 rfl (by decide) h
@[wpe_peep] theorem shl64_60 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 60) = some [uN.«%» (a * 1152921504606846976 % 2 ^ 64)] := shl64_k 60 1152921504606846976 rfl (by decide)
@[wpe_peep] theorem shr64_60 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 60) = some [uN.«%» (a / 1152921504606846976)] := shr64_k 60 1152921504606846976 rfl (by decide) h
@[wpe_peep] theorem shl64_61 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 61) = some [uN.«%» (a * 2305843009213693952 % 2 ^ 64)] := shl64_k 61 2305843009213693952 rfl (by decide)
@[wpe_peep] theorem shr64_61 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 61) = some [uN.«%» (a / 2305843009213693952)] := shr64_k 61 2305843009213693952 rfl (by decide) h
@[wpe_peep] theorem shl64_62 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 62) = some [uN.«%» (a * 4611686018427387904 % 2 ^ 64)] := shl64_k 62 4611686018427387904 rfl (by decide)
@[wpe_peep] theorem shr64_62 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 62) = some [uN.«%» (a / 4611686018427387904)] := shr64_k 62 4611686018427387904 rfl (by decide) h
@[wpe_peep] theorem shl64_63 {a : Nat} :
    «$binop_» .I64 binop_.inst0.SHL (uN.«%» a) (uN.«%» 63) = some [uN.«%» (a * 9223372036854775808 % 2 ^ 64)] := shl64_k 63 9223372036854775808 rfl (by decide)
@[wpe_peep] theorem shr64_63 {a : Nat} (h : a < 2 ^ 64) :
    «$binop_» .I64 (binop_.inst0.SHR .U) (uN.«%» a) (uN.«%» 63) = some [uN.«%» (a / 9223372036854775808)] := shr64_k 63 9223372036854775808 rfl (by decide) h

end
end Jeongbon.Rules
