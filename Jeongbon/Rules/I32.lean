import Jeongbon.Rules.Gen

/-!
# i32 연산의 뜻 (무신뢰, design.md 8.8)

의미론 함수(`$binop_`, `$relop_`, `$testop_`)를 기호 값 `uN.% a`(`a < 2^32`)에서 계산한 결과를
자연수·정수 식으로 적는다. 엘라보레이터는 이 보조정리들로 `simp only`를 한 번 돌린다(판별 트리 색인).
연산 하나에 보조정리 하나를 더하는 것이 단순 개발이다. 증명은 `i32_sem`(부호 비트로 경우를 나눈 뒤
정의를 펼치고 참·거짓 값을 `b01`로 맞춘다) 하나로 한다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm

/-- 32비트 부호 있는 해석 -/
def sgn32 (a : Nat) : Int := if a < 2^31 then a else (a : Int) - 2^32

/-- 참·거짓을 0·1로 -/
def b01 (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem b01_lt (p : Prop) [Decidable p] : b01 p < 2^32 := by unfold b01; split <;> omega
theorem b01_le (p : Prop) [Decidable p] : b01 p ≤ 4294967295 := by unfold b01; split <;> omega
@[simp] theorem b01_ne_zero {p : Prop} [Decidable p] : b01 p ≠ 0 ↔ p := by unfold b01; split <;> simp_all
@[simp] theorem b01_eq_zero {p : Prop} [Decidable p] : b01 p = 0 ↔ ¬ p := by unfold b01; split <;> simp_all
theorem bool_b01 (p : Prop) [Decidable p] : «$bool» (decide p) = b01 p := by
  unfold b01; by_cases h : p <;> simp [h, «$bool»]
theorem bool_not_b01 (p : Prop) [Decidable p] : «$bool» (!decide p) = b01 (¬ p) := by
  unfold b01; by_cases h : p <;> simp [h, «$bool»]
theorem b01_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : b01 p = b01 q := by
  unfold b01; by_cases hp : p <;> simp_all
theorem sgn_small {a : Nat} (h : a < 2147483648) : sgn32 a = a := by simp [sgn32, h]
theorem sgn_big {a : Nat} (h : ¬ a < 2147483648) : sgn32 a = a - 4294967296 := by simp [sgn32, h]
theorem ge_of_not {a : Nat} (h : ¬ a < 2147483648) : 2147483648 ≤ a := by omega

set_option hygiene false in
/-- `a`, `b`(보조정리의 변수)의 부호 비트로 나눈 뒤 정의를 펼친다. -/
macro "i32_sem " f:ident : tactic => `(tactic| (
  have ha' : a < 4294967296 := ha
  have hb' : b < 4294967296 := hb
  by_cases h1 : a < 2147483648 <;> by_cases h2 : b < 2147483648 <;>
  simp [«$relop_», $f:ident,
    «$signed_», bool_b01, bool_not_b01, b01_le, uN.«%».ok?, Option.bind, bind, h1, h2, ha', hb', ge_of_not, intToNat, natMod,
    «$sizenn», Inn.to_numtype, «$size», sgn_small, sgn_big] <;>
  first | done | (apply b01_congr; omega) | (apply b01_congr; simp) | omega))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {a b : Nat} (ha : a < 2^32) (hb : b < 2^32)
include ha hb

theorem i32_add : «$binop_» .I32 binop_.inst0.ADD (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a + b) % 2^32)] := by
  have h : (a + b) % 4294967296 ≤ 4294967295 := by omega
  simp [h, Option.bind, «$binop_», «$iadd_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
  rfl
theorem i32_mul : «$binop_» .I32 binop_.inst0.MUL (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a * b) % 2^32)] := by
  have h : (a * b) % 4294967296 ≤ 4294967295 := by omega
  simp [h, Option.bind, «$binop_», «$imul_», natMod, uN.«%».ok?, «$sizenn», Inn.to_numtype, intToNat, «$size»]
  rfl
theorem i32_eq : «$relop_» .I32 relop_.inst0.EQ (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a = b))) := by i32_sem «$ieq_»
theorem i32_ne : «$relop_» .I32 relop_.inst0.NE (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a ≠ b))) := by i32_sem «$ine_»
theorem i32_lt_u : «$relop_» .I32 (relop_.inst0.LT .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a < b))) := by
  i32_sem «$ilt_»
theorem i32_gt_u : «$relop_» .I32 (relop_.inst0.GT .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a > b))) := by
  i32_sem «$igt_»
theorem i32_le_u : «$relop_» .I32 (relop_.inst0.LE .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a ≤ b))) := by
  i32_sem «$ile_»
theorem i32_ge_u : «$relop_» .I32 (relop_.inst0.GE .U) (uN.«%» a) (uN.«%» b) = some (uN.«%» (b01 (a ≥ b))) := by
  i32_sem «$ige_»
theorem i32_lt_s : «$relop_» .I32 (relop_.inst0.LT .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn32 a < sgn32 b))) := by i32_sem «$ilt_»
theorem i32_gt_s : «$relop_» .I32 (relop_.inst0.GT .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn32 a > sgn32 b))) := by i32_sem «$igt_»
theorem i32_le_s : «$relop_» .I32 (relop_.inst0.LE .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn32 a ≤ sgn32 b))) := by i32_sem «$ile_»
theorem i32_ge_s : «$relop_» .I32 (relop_.inst0.GE .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn32 a ≥ sgn32 b))) := by i32_sem «$ige_»
end

end Jeongbon.Rules
