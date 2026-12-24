import Jeongbon.Rules.Div
import Jeongbon.Rules.Attr

/-!
# 실수 연산의 뜻 (무신뢰, design.md 8.8)

실수 연산의 결과는 의미론이 정한 허용 집합의 원소 하나다(NaN의 비트가 자유롭기 때문이다). 여기서는 연산마다
그 집합이 비지 않고(항상 진행) 원소가 모두 잘 형성됨(`OkL`)만 보인다. 값이 무엇인지는 의미론 함수
(`$fadd_` 등)가 그대로 말하므로 명세와 계약도 그 함수로 적는다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab
set_option linter.unusedSectionVars false

/-- 비지 않고 모두 잘 형성된 결과 집합 -/
def OkL (t : numtype) (l : List (num_ t)) : Prop := l ≠ [] ∧ ∀ c ∈ l, num_.wf t c

def FW (N : Nat) : Prop := N = 32 ∨ N = 64
theorem fw32 : FW 32 := .inl rfl
theorem fw64 : FW 64 := .inr rfl

section
variable {N : Nat}

theorem fmk_wf {neg : Bool} {a : fNmag N} (h : fNmag.wf N a) : fN.wf N (fmk neg a) := by
  unfold fmk; split
  · exact .NEG h
  · exact .POS h
theorem fmag_wf {z : fN N} (h : fN.wf N z) : fNmag.wf N (fmag z) := by cases h <;> assumption
theorem fflip_wf {z : fN N} (h : fN.wf N z) : fN.wf N (fflip z) := fmk_wf (fmag_wf h)
theorem fInf_wf {b : Bool} : fN.wf N (fInf N b) := fmk_wf .INF
theorem fZero_wf (hN : FW N) {b : Bool} : fN.wf N (fZero N b) := by
  refine fmk_wf ?_
  rcases hN with rfl | rfl
  · exact .SUBNORM ⟨-126, by decide⟩
  · exact .SUBNORM ⟨-1022, by decide⟩
theorem nan_wf (hN : FW N) {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ sigM N) : fNmag.wf N (.NAN m) := by
  rcases hN with rfl | rfl
  · refine .NAN ?_
    have e : «$M» 32 = some 23 := by decide
    have h3 : m < 2 ^ 23 := h2
    simp only [e, bind, Option.bind, h1, h3]; decide
  · refine .NAN ?_
    have e : «$M» 64 = some 52 := by decide
    have h3 : m < 2 ^ 52 := h2
    simp only [e, bind, Option.bind, h1, h3]; decide
theorem exactF_wf {q : Rat} : fN.wf N (exactF N q) := by
  unfold exactF; split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact fInf_wf
theorem rectify_wf (hN : FW N) {r : Real'} {q : Rat} : fN.wf N (rectify N r q) := by
  unfold rectify
  repeat' split
  all_goals first | exact fInf_wf | exact fZero_wf hN | exact exactF_wf
theorem ieeeR_wf (hN : FW N) {r : Real'} : fN.wf N (ieeeR N r) := by
  unfold ieeeR
  repeat' (first | split | dsimp only)
  all_goals first | exact fInf_wf | exact fZero_wf hN | exact exactF_wf | exact rectify_wf hN
theorem ieeeQ_wf (hN : FW N) {q : Rat} : fN.wf N (ieeeQ N q) := ieeeR_wf hN

/-- `OkL`의 폭 꼴 -/
def OkF (N : Nat) (l : List (fN N)) : Prop := l ≠ [] ∧ ∀ c ∈ l, fN.wf N c
theorem ok1 {z : fN N} (h : fN.wf N z) : OkF N [z] := ⟨by simp, by simpa using h⟩
variable [«$ND.Impl»]
theorem nansL_ok (hN : FW N) {zs : List (fN N)} : OkF N (nansL N zs) := by
  have h0 : 1 ≤ canonN N ∧ canonN N + 1 < 2 ^ sigM N := by rcases hN with rfl | rfl <;> decide
  have h1 := fun n => nan_wf hN (m := canonN N + n) (by omega)
  have h2 := nan_wf hN (m := canonN N) h0.1 (by omega)
  unfold nansL
  repeat' split
  · refine ⟨by simp, ?_⟩
    intro c hc; simp at hc; rcases hc with rfl | rfl
    · exact .POS h2
    · exact .NEG h2
  · refine ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, 2 ^ sigM N - canonN N = k + 1 := ⟨2 ^ sigM N - canonN N - 1, by omega⟩
      rw [hk, List.range_succ_eq_map]; simp
    · intro c hc
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨k, hk, rfl | rfl⟩ := hc
      · exact .POS (h1 k (by omega))
      · exact .NEG (h1 k (by omega))
  · exact ok1 (.POS h2)

/-- 갈래마다 허용 집합 하나: 모두 위의 꼴이다 -/
macro "fokl" hN:term : tactic => `(tactic| (
  repeat' (first | split | dsimp only)
  all_goals first
    | exact nansL_ok $hN
    | (refine ok1 ?_; first
        | assumption | exact fInf_wf | exact fZero_wf $hN | exact ieeeQ_wf $hN | exact ieeeR_wf $hN
        | (refine fflip_wf ?_; assumption) | (refine fmk_wf (fmag_wf ?_); assumption))))

variable (hN : FW N) {z1 z2 : fN N}
include hN
section
variable (h1 : fN.wf N z1)
include h1
theorem fabs_ok : OkF N («$fabs_» N z1) := by unfold «$fabs_»; fokl hN
theorem fneg_ok : OkF N («$fneg_» N z1) := by unfold «$fneg_»; fokl hN
theorem fsqrt_ok : OkF N («$fsqrt_» N z1) := by unfold «$fsqrt_»; fokl hN
theorem fceil_ok : OkF N («$fceil_» N z1) := by unfold «$fceil_»; fokl hN
theorem ffloor_ok : OkF N («$ffloor_» N z1) := by unfold «$ffloor_»; fokl hN
theorem ftrunc_ok : OkF N («$ftrunc_» N z1) := by unfold «$ftrunc_»; fokl hN
theorem fnearest_ok : OkF N («$fnearest_» N z1) := by unfold «$fnearest_»; fokl hN
variable (h2 : fN.wf N z2)
include h2
theorem fadd_ok : OkF N («$fadd_» N z1 z2) := by unfold «$fadd_»; fokl hN
theorem fsub_ok : OkF N («$fsub_» N z1 z2) := by unfold «$fsub_»; fokl hN
theorem fmul_ok : OkF N («$fmul_» N z1 z2) := by unfold «$fmul_»; fokl hN
theorem fdiv_ok : OkF N («$fdiv_» N z1 z2) := by unfold «$fdiv_»; fokl hN
theorem fmin_ok : OkF N («$fmin_» N z1 z2) := by unfold «$fmin_»; fokl hN
theorem fmax_ok : OkF N («$fmax_» N z1 z2) := by unfold «$fmax_»; fokl hN
theorem fpmin_ok : OkF N («$fpmin_» N z1 z2) := by unfold «$fpmin_»; fokl hN
theorem fpmax_ok : OkF N («$fpmax_» N z1 z2) := by unfold «$fpmax_»; fokl hN
theorem fcopysign_ok : OkF N («$fcopysign_» N z1 z2) := by unfold «$fcopysign_»; fokl hN
end
theorem demote_ok {M : Nat} {z : fN M} : OkF N («$demote__» M N z) := by unfold «$demote__»; fokl hN
theorem promote_ok {M : Nat} {z : fN M} : OkF N («$promote__» M N z) := by unfold «$promote__»; fokl hN
theorem convert_ok {M : Nat} {s : sx} {i : iN M} : OkF N [«$convert__» M N s i] := by unfold «$convert__»; fokl hN
end


/-- 정해진 정수 결과 (없으면 0) -/
@[irreducible] def trv {N : Nat} (o : Option (iN N)) : Nat := match o with | some c => uval c | none => 0
theorem trv_eq {N : Nat} {o : Option (iN N)} : some (Option.toList o) = some (if o = none then [] else [uN.«%» (trv o)]) := by
  unfold trv; cases o with
  | none => rfl
  | some c => cases c; rfl
theorem trs_eq {N : Nat} {o : Option (iN N)} {c : iN N} (h : o = some c) :
    some (Option.toList o) = some [uN.«%» (trv o)] := by subst h; unfold trv; cases c; rfl
@[wpe_bnd] theorem trunc_lt {M N : Nat} {s : sx} {z : fN M} : trv («$trunc__» M N s z) < 2 ^ N := by
  have hp := Nat.two_pow_pos N
  cases h : «$trunc__» M N s z with
  | none => unfold trv; exact hp
  | some c =>
    unfold trv; dsimp only
    unfold «$trunc__» at h; dsimp only at h
    split at h
    · cases h
    · cases s <;> dsimp only at h <;> split at h <;> first
        | (injection h with h; subst h; exact Nat.mod_lt _ hp)
        | cases h
@[wpe_bnd] theorem trunc_sat_lt {M N : Nat} {s : sx} {z : fN M} : trv («$trunc_sat__» M N s z) < 2 ^ N := by
  have hp := Nat.two_pow_pos N
  unfold trv «$trunc_sat__»
  dsimp only
  repeat' (first | split | dsimp only)
  all_goals exact Nat.mod_lt _ hp
theorem uNwf {N i : Nat} (h : i < 2 ^ N) : uN.wf N (uN.«%» i) := by
  have h2 : (((2 : Nat) ^ N : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
  refine .«%» ?_
  simp only [h2, i2n, obind, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  omega
theorem reint_wf {t1 t2 : numtype} {c : num_ t1} : num_.wf t2 («$reinterpret__» t1 t2 c) := by
  unfold «$reinterpret__»; split
  · rename_i h; exact (Classical.choose_spec h).1
  · cases t2
    · exact uNwf (N := 32) (by decide)
    · exact uNwf (N := 64) (by decide)
    · exact fZero_wf fw32
    · exact fZero_wf fw64
theorem uval_lt {N : Nat} {c : uN N} (h : uN.wf N c) : uval c < 2 ^ N := by
  have hp := Nat.two_pow_pos N
  cases h with
  | «%» h =>
    have h2 : (((2 : Nat) ^ N : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
    simp only [h2, i2n, obind, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [uval]; omega

/-! ## 명령마다 한 줄 -/

@[wpe_bnd] theorem i32_reinterpret_lt {z1 : num_ .F32} : uval («$reinterpret__» .F32 .I32 z1) < 2 ^ 32 := uval_lt (reint_wf (t2 := .I32))
@[wpe_bnd] theorem i64_reinterpret_lt {z1 : num_ .F64} : uval («$reinterpret__» .F64 .I64 z1) < 2 ^ 64 := uval_lt (reint_wf (t2 := .I64))
@[wpe_bnd] theorem feq_lt {N : Nat} {z1 z2 : fN N} : uval («$feq_» N z1 z2) < 2 ^ 32 := Nat.mod_lt _ (by decide)
@[wpe_bnd] theorem fne_lt {N : Nat} {z1 z2 : fN N} : uval («$fne_» N z1 z2) < 2 ^ 32 := Nat.mod_lt _ (by decide)
@[wpe_bnd] theorem flt_lt {N : Nat} {z1 z2 : fN N} : uval («$flt_» N z1 z2) < 2 ^ 32 := Nat.mod_lt _ (by decide)
@[wpe_bnd] theorem fgt_lt {N : Nat} {z1 z2 : fN N} : uval («$fgt_» N z1 z2) < 2 ^ 32 := Nat.mod_lt _ (by decide)
@[wpe_bnd] theorem fle_lt {N : Nat} {z1 z2 : fN N} : uval («$fle_» N z1 z2) < 2 ^ 32 := Nat.mod_lt _ (by decide)
@[wpe_bnd] theorem fge_lt {N : Nat} {z1 z2 : fN N} : uval («$fge_» N z1 z2) < 2 ^ 32 := Nat.mod_lt _ (by decide)
section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

@[wpe_set] theorem f32_abs {z1 : num_ .F32} : «$unop_» .F32 .ABS z1 = some («$fabs_» 32 z1) := rfl
@[wpe_okl] theorem f32_abs_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$fabs_» 32 z1) := fabs_ok fw32 h1
@[wpe_set] theorem f32_neg {z1 : num_ .F32} : «$unop_» .F32 .NEG z1 = some («$fneg_» 32 z1) := rfl
@[wpe_okl] theorem f32_neg_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$fneg_» 32 z1) := fneg_ok fw32 h1
@[wpe_set] theorem f32_sqrt {z1 : num_ .F32} : «$unop_» .F32 .SQRT z1 = some («$fsqrt_» 32 z1) := rfl
@[wpe_okl] theorem f32_sqrt_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$fsqrt_» 32 z1) := fsqrt_ok fw32 h1
@[wpe_set] theorem f32_ceil {z1 : num_ .F32} : «$unop_» .F32 .CEIL z1 = some («$fceil_» 32 z1) := rfl
@[wpe_okl] theorem f32_ceil_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$fceil_» 32 z1) := fceil_ok fw32 h1
@[wpe_set] theorem f32_floor {z1 : num_ .F32} : «$unop_» .F32 .FLOOR z1 = some («$ffloor_» 32 z1) := rfl
@[wpe_okl] theorem f32_floor_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$ffloor_» 32 z1) := ffloor_ok fw32 h1
@[wpe_set] theorem f32_trunc {z1 : num_ .F32} : «$unop_» .F32 .TRUNC z1 = some («$ftrunc_» 32 z1) := rfl
@[wpe_okl] theorem f32_trunc_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$ftrunc_» 32 z1) := ftrunc_ok fw32 h1
@[wpe_set] theorem f32_nearest {z1 : num_ .F32} : «$unop_» .F32 .NEAREST z1 = some («$fnearest_» 32 z1) := rfl
@[wpe_okl] theorem f32_nearest_ok {z1 : num_ .F32} (h1 : num_.wf .F32 z1) : OkL .F32 («$fnearest_» 32 z1) := fnearest_ok fw32 h1
@[wpe_set] theorem f32_add {z1 z2 : num_ .F32} : «$binop_» .F32 .ADD z1 z2 = some («$fadd_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_add_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fadd_» 32 z1 z2) := fadd_ok fw32 h1 h2
@[wpe_set] theorem f32_sub {z1 z2 : num_ .F32} : «$binop_» .F32 .SUB z1 z2 = some («$fsub_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_sub_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fsub_» 32 z1 z2) := fsub_ok fw32 h1 h2
@[wpe_set] theorem f32_mul {z1 z2 : num_ .F32} : «$binop_» .F32 .MUL z1 z2 = some («$fmul_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_mul_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fmul_» 32 z1 z2) := fmul_ok fw32 h1 h2
@[wpe_set] theorem f32_div {z1 z2 : num_ .F32} : «$binop_» .F32 .DIV z1 z2 = some («$fdiv_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_div_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fdiv_» 32 z1 z2) := fdiv_ok fw32 h1 h2
@[wpe_set] theorem f32_min {z1 z2 : num_ .F32} : «$binop_» .F32 .MIN z1 z2 = some («$fmin_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_min_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fmin_» 32 z1 z2) := fmin_ok fw32 h1 h2
@[wpe_set] theorem f32_max {z1 z2 : num_ .F32} : «$binop_» .F32 .MAX z1 z2 = some («$fmax_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_max_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fmax_» 32 z1 z2) := fmax_ok fw32 h1 h2
@[wpe_set] theorem f32_copysign {z1 z2 : num_ .F32} : «$binop_» .F32 .COPYSIGN z1 z2 = some («$fcopysign_» 32 z1 z2) := rfl
@[wpe_okl] theorem f32_copysign_ok {z1 z2 : num_ .F32} (h1 : num_.wf .F32 z1) (h2 : num_.wf .F32 z2) : OkL .F32 («$fcopysign_» 32 z1 z2) := fcopysign_ok fw32 h1 h2
@[wpe_sem] theorem f32_eq {z1 z2 : num_ .F32} : «$relop_» .F32 .EQ z1 z2 = some (uN.«%» (uval («$feq_» 32 z1 z2))) := rfl
@[wpe_sem] theorem f32_ne {z1 z2 : num_ .F32} : «$relop_» .F32 .NE z1 z2 = some (uN.«%» (uval («$fne_» 32 z1 z2))) := rfl
@[wpe_sem] theorem f32_lt {z1 z2 : num_ .F32} : «$relop_» .F32 .LT z1 z2 = some (uN.«%» (uval («$flt_» 32 z1 z2))) := rfl
@[wpe_sem] theorem f32_gt {z1 z2 : num_ .F32} : «$relop_» .F32 .GT z1 z2 = some (uN.«%» (uval («$fgt_» 32 z1 z2))) := rfl
@[wpe_sem] theorem f32_le {z1 z2 : num_ .F32} : «$relop_» .F32 .LE z1 z2 = some (uN.«%» (uval («$fle_» 32 z1 z2))) := rfl
@[wpe_sem] theorem f32_ge {z1 z2 : num_ .F32} : «$relop_» .F32 .GE z1 z2 = some (uN.«%» (uval («$fge_» 32 z1 z2))) := rfl
@[wpe_part] theorem i32_trunc_f32_u {z1 : num_ .F32} : «$cvtop__» .F32 .I32 (.TRUNC .U) z1 = some (if «$trunc__» 32 32 .U z1 = none then [] else [uN.«%» (trv («$trunc__» 32 32 .U z1))]) := by
  show some (Option.toList («$trunc__» 32 32 .U z1)) = _; exact trv_eq
@[wpe_sem] theorem i32_trunc_sat_f32_u {z1 : num_ .F32} : «$cvtop__» .F32 .I32 (.TRUNC_SAT .U) z1 = some [uN.«%» (trv («$trunc_sat__» 32 32 .U z1))] := by
  show some (Option.toList («$trunc_sat__» 32 32 .U z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f32_convert_i32_u {c : num_ .I32} : «$cvtop__» .I32 .F32 (.CONVERT .U) c = some [«$convert__» 32 32 .U c] := rfl
@[wpe_okl] theorem f32_convert_i32_u_ok {c : num_ .I32} : OkL .F32 [«$convert__» 32 32 .U c] := convert_ok fw32
@[wpe_part] theorem i32_trunc_f32_s {z1 : num_ .F32} : «$cvtop__» .F32 .I32 (.TRUNC .S) z1 = some (if «$trunc__» 32 32 .S z1 = none then [] else [uN.«%» (trv («$trunc__» 32 32 .S z1))]) := by
  show some (Option.toList («$trunc__» 32 32 .S z1)) = _; exact trv_eq
@[wpe_sem] theorem i32_trunc_sat_f32_s {z1 : num_ .F32} : «$cvtop__» .F32 .I32 (.TRUNC_SAT .S) z1 = some [uN.«%» (trv («$trunc_sat__» 32 32 .S z1))] := by
  show some (Option.toList («$trunc_sat__» 32 32 .S z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f32_convert_i32_s {c : num_ .I32} : «$cvtop__» .I32 .F32 (.CONVERT .S) c = some [«$convert__» 32 32 .S c] := rfl
@[wpe_okl] theorem f32_convert_i32_s_ok {c : num_ .I32} : OkL .F32 [«$convert__» 32 32 .S c] := convert_ok fw32
@[wpe_part] theorem i64_trunc_f32_u {z1 : num_ .F32} : «$cvtop__» .F32 .I64 (.TRUNC .U) z1 = some (if «$trunc__» 32 64 .U z1 = none then [] else [uN.«%» (trv («$trunc__» 32 64 .U z1))]) := by
  show some (Option.toList («$trunc__» 32 64 .U z1)) = _; exact trv_eq
@[wpe_sem] theorem i64_trunc_sat_f32_u {z1 : num_ .F32} : «$cvtop__» .F32 .I64 (.TRUNC_SAT .U) z1 = some [uN.«%» (trv («$trunc_sat__» 32 64 .U z1))] := by
  show some (Option.toList («$trunc_sat__» 32 64 .U z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f32_convert_i64_u {c : num_ .I64} : «$cvtop__» .I64 .F32 (.CONVERT .U) c = some [«$convert__» 64 32 .U c] := rfl
@[wpe_okl] theorem f32_convert_i64_u_ok {c : num_ .I64} : OkL .F32 [«$convert__» 64 32 .U c] := convert_ok fw32
@[wpe_part] theorem i64_trunc_f32_s {z1 : num_ .F32} : «$cvtop__» .F32 .I64 (.TRUNC .S) z1 = some (if «$trunc__» 32 64 .S z1 = none then [] else [uN.«%» (trv («$trunc__» 32 64 .S z1))]) := by
  show some (Option.toList («$trunc__» 32 64 .S z1)) = _; exact trv_eq
@[wpe_sem] theorem i64_trunc_sat_f32_s {z1 : num_ .F32} : «$cvtop__» .F32 .I64 (.TRUNC_SAT .S) z1 = some [uN.«%» (trv («$trunc_sat__» 32 64 .S z1))] := by
  show some (Option.toList («$trunc_sat__» 32 64 .S z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f32_convert_i64_s {c : num_ .I64} : «$cvtop__» .I64 .F32 (.CONVERT .S) c = some [«$convert__» 64 32 .S c] := rfl
@[wpe_okl] theorem f32_convert_i64_s_ok {c : num_ .I64} : OkL .F32 [«$convert__» 64 32 .S c] := convert_ok fw32
@[wpe_sem] theorem i32_reinterpret {z1 : num_ .F32} : «$cvtop__» .F32 .I32 .REINTERPRET z1 = some [uN.«%» (uval («$reinterpret__» .F32 .I32 z1))] := rfl
@[wpe_set] theorem f32_reinterpret {c : num_ .I32} : «$cvtop__» .I32 .F32 .REINTERPRET c = some [«$reinterpret__» .I32 .F32 c] := rfl
@[wpe_okl] theorem f32_reinterpret_ok {c : num_ .I32} : OkL .F32 [«$reinterpret__» .I32 .F32 c] := ok1 (N := 32) (reint_wf (t2 := .F32))
@[wpe_set] theorem f64_abs {z1 : num_ .F64} : «$unop_» .F64 .ABS z1 = some («$fabs_» 64 z1) := rfl
@[wpe_okl] theorem f64_abs_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$fabs_» 64 z1) := fabs_ok fw64 h1
@[wpe_set] theorem f64_neg {z1 : num_ .F64} : «$unop_» .F64 .NEG z1 = some («$fneg_» 64 z1) := rfl
@[wpe_okl] theorem f64_neg_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$fneg_» 64 z1) := fneg_ok fw64 h1
@[wpe_set] theorem f64_sqrt {z1 : num_ .F64} : «$unop_» .F64 .SQRT z1 = some («$fsqrt_» 64 z1) := rfl
@[wpe_okl] theorem f64_sqrt_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$fsqrt_» 64 z1) := fsqrt_ok fw64 h1
@[wpe_set] theorem f64_ceil {z1 : num_ .F64} : «$unop_» .F64 .CEIL z1 = some («$fceil_» 64 z1) := rfl
@[wpe_okl] theorem f64_ceil_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$fceil_» 64 z1) := fceil_ok fw64 h1
@[wpe_set] theorem f64_floor {z1 : num_ .F64} : «$unop_» .F64 .FLOOR z1 = some («$ffloor_» 64 z1) := rfl
@[wpe_okl] theorem f64_floor_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$ffloor_» 64 z1) := ffloor_ok fw64 h1
@[wpe_set] theorem f64_trunc {z1 : num_ .F64} : «$unop_» .F64 .TRUNC z1 = some («$ftrunc_» 64 z1) := rfl
@[wpe_okl] theorem f64_trunc_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$ftrunc_» 64 z1) := ftrunc_ok fw64 h1
@[wpe_set] theorem f64_nearest {z1 : num_ .F64} : «$unop_» .F64 .NEAREST z1 = some («$fnearest_» 64 z1) := rfl
@[wpe_okl] theorem f64_nearest_ok {z1 : num_ .F64} (h1 : num_.wf .F64 z1) : OkL .F64 («$fnearest_» 64 z1) := fnearest_ok fw64 h1
@[wpe_set] theorem f64_add {z1 z2 : num_ .F64} : «$binop_» .F64 .ADD z1 z2 = some («$fadd_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_add_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fadd_» 64 z1 z2) := fadd_ok fw64 h1 h2
@[wpe_set] theorem f64_sub {z1 z2 : num_ .F64} : «$binop_» .F64 .SUB z1 z2 = some («$fsub_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_sub_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fsub_» 64 z1 z2) := fsub_ok fw64 h1 h2
@[wpe_set] theorem f64_mul {z1 z2 : num_ .F64} : «$binop_» .F64 .MUL z1 z2 = some («$fmul_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_mul_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fmul_» 64 z1 z2) := fmul_ok fw64 h1 h2
@[wpe_set] theorem f64_div {z1 z2 : num_ .F64} : «$binop_» .F64 .DIV z1 z2 = some («$fdiv_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_div_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fdiv_» 64 z1 z2) := fdiv_ok fw64 h1 h2
@[wpe_set] theorem f64_min {z1 z2 : num_ .F64} : «$binop_» .F64 .MIN z1 z2 = some («$fmin_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_min_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fmin_» 64 z1 z2) := fmin_ok fw64 h1 h2
@[wpe_set] theorem f64_max {z1 z2 : num_ .F64} : «$binop_» .F64 .MAX z1 z2 = some («$fmax_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_max_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fmax_» 64 z1 z2) := fmax_ok fw64 h1 h2
@[wpe_set] theorem f64_copysign {z1 z2 : num_ .F64} : «$binop_» .F64 .COPYSIGN z1 z2 = some («$fcopysign_» 64 z1 z2) := rfl
@[wpe_okl] theorem f64_copysign_ok {z1 z2 : num_ .F64} (h1 : num_.wf .F64 z1) (h2 : num_.wf .F64 z2) : OkL .F64 («$fcopysign_» 64 z1 z2) := fcopysign_ok fw64 h1 h2
@[wpe_sem] theorem f64_eq {z1 z2 : num_ .F64} : «$relop_» .F64 .EQ z1 z2 = some (uN.«%» (uval («$feq_» 64 z1 z2))) := rfl
@[wpe_sem] theorem f64_ne {z1 z2 : num_ .F64} : «$relop_» .F64 .NE z1 z2 = some (uN.«%» (uval («$fne_» 64 z1 z2))) := rfl
@[wpe_sem] theorem f64_lt {z1 z2 : num_ .F64} : «$relop_» .F64 .LT z1 z2 = some (uN.«%» (uval («$flt_» 64 z1 z2))) := rfl
@[wpe_sem] theorem f64_gt {z1 z2 : num_ .F64} : «$relop_» .F64 .GT z1 z2 = some (uN.«%» (uval («$fgt_» 64 z1 z2))) := rfl
@[wpe_sem] theorem f64_le {z1 z2 : num_ .F64} : «$relop_» .F64 .LE z1 z2 = some (uN.«%» (uval («$fle_» 64 z1 z2))) := rfl
@[wpe_sem] theorem f64_ge {z1 z2 : num_ .F64} : «$relop_» .F64 .GE z1 z2 = some (uN.«%» (uval («$fge_» 64 z1 z2))) := rfl
@[wpe_part] theorem i32_trunc_f64_u {z1 : num_ .F64} : «$cvtop__» .F64 .I32 (.TRUNC .U) z1 = some (if «$trunc__» 64 32 .U z1 = none then [] else [uN.«%» (trv («$trunc__» 64 32 .U z1))]) := by
  show some (Option.toList («$trunc__» 64 32 .U z1)) = _; exact trv_eq
@[wpe_sem] theorem i32_trunc_sat_f64_u {z1 : num_ .F64} : «$cvtop__» .F64 .I32 (.TRUNC_SAT .U) z1 = some [uN.«%» (trv («$trunc_sat__» 64 32 .U z1))] := by
  show some (Option.toList («$trunc_sat__» 64 32 .U z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f64_convert_i32_u {c : num_ .I32} : «$cvtop__» .I32 .F64 (.CONVERT .U) c = some [«$convert__» 32 64 .U c] := rfl
@[wpe_okl] theorem f64_convert_i32_u_ok {c : num_ .I32} : OkL .F64 [«$convert__» 32 64 .U c] := convert_ok fw64
@[wpe_part] theorem i32_trunc_f64_s {z1 : num_ .F64} : «$cvtop__» .F64 .I32 (.TRUNC .S) z1 = some (if «$trunc__» 64 32 .S z1 = none then [] else [uN.«%» (trv («$trunc__» 64 32 .S z1))]) := by
  show some (Option.toList («$trunc__» 64 32 .S z1)) = _; exact trv_eq
@[wpe_sem] theorem i32_trunc_sat_f64_s {z1 : num_ .F64} : «$cvtop__» .F64 .I32 (.TRUNC_SAT .S) z1 = some [uN.«%» (trv («$trunc_sat__» 64 32 .S z1))] := by
  show some (Option.toList («$trunc_sat__» 64 32 .S z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f64_convert_i32_s {c : num_ .I32} : «$cvtop__» .I32 .F64 (.CONVERT .S) c = some [«$convert__» 32 64 .S c] := rfl
@[wpe_okl] theorem f64_convert_i32_s_ok {c : num_ .I32} : OkL .F64 [«$convert__» 32 64 .S c] := convert_ok fw64
@[wpe_part] theorem i64_trunc_f64_u {z1 : num_ .F64} : «$cvtop__» .F64 .I64 (.TRUNC .U) z1 = some (if «$trunc__» 64 64 .U z1 = none then [] else [uN.«%» (trv («$trunc__» 64 64 .U z1))]) := by
  show some (Option.toList («$trunc__» 64 64 .U z1)) = _; exact trv_eq
@[wpe_sem] theorem i64_trunc_sat_f64_u {z1 : num_ .F64} : «$cvtop__» .F64 .I64 (.TRUNC_SAT .U) z1 = some [uN.«%» (trv («$trunc_sat__» 64 64 .U z1))] := by
  show some (Option.toList («$trunc_sat__» 64 64 .U z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f64_convert_i64_u {c : num_ .I64} : «$cvtop__» .I64 .F64 (.CONVERT .U) c = some [«$convert__» 64 64 .U c] := rfl
@[wpe_okl] theorem f64_convert_i64_u_ok {c : num_ .I64} : OkL .F64 [«$convert__» 64 64 .U c] := convert_ok fw64
@[wpe_part] theorem i64_trunc_f64_s {z1 : num_ .F64} : «$cvtop__» .F64 .I64 (.TRUNC .S) z1 = some (if «$trunc__» 64 64 .S z1 = none then [] else [uN.«%» (trv («$trunc__» 64 64 .S z1))]) := by
  show some (Option.toList («$trunc__» 64 64 .S z1)) = _; exact trv_eq
@[wpe_sem] theorem i64_trunc_sat_f64_s {z1 : num_ .F64} : «$cvtop__» .F64 .I64 (.TRUNC_SAT .S) z1 = some [uN.«%» (trv («$trunc_sat__» 64 64 .S z1))] := by
  show some (Option.toList («$trunc_sat__» 64 64 .S z1)) = _; exact trs_eq rfl
@[wpe_set] theorem f64_convert_i64_s {c : num_ .I64} : «$cvtop__» .I64 .F64 (.CONVERT .S) c = some [«$convert__» 64 64 .S c] := rfl
@[wpe_okl] theorem f64_convert_i64_s_ok {c : num_ .I64} : OkL .F64 [«$convert__» 64 64 .S c] := convert_ok fw64
@[wpe_sem] theorem i64_reinterpret {z1 : num_ .F64} : «$cvtop__» .F64 .I64 .REINTERPRET z1 = some [uN.«%» (uval («$reinterpret__» .F64 .I64 z1))] := rfl
@[wpe_set] theorem f64_reinterpret {c : num_ .I64} : «$cvtop__» .I64 .F64 .REINTERPRET c = some [«$reinterpret__» .I64 .F64 c] := rfl
@[wpe_okl] theorem f64_reinterpret_ok {c : num_ .I64} : OkL .F64 [«$reinterpret__» .I64 .F64 c] := ok1 (N := 64) (reint_wf (t2 := .F64))
@[wpe_set] theorem f32_demote {z1 : num_ .F64} : «$cvtop__» .F64 .F32 .DEMOTE z1 = some («$demote__» 64 32 z1) := rfl
@[wpe_okl] theorem f32_demote_ok {z1 : num_ .F64} : OkL .F32 («$demote__» 64 32 z1) := demote_ok fw32
@[wpe_set] theorem f64_promote {z1 : num_ .F32} : «$cvtop__» .F32 .F64 .PROMOTE z1 = some («$promote__» 32 64 z1) := rfl
@[wpe_okl] theorem f64_promote_ok {z1 : num_ .F32} : OkL .F64 («$promote__» 32 64 z1) := promote_ok fw64
end
/- 값은 이름으로만 다룬다: 정의를 펼쳐 견주기 시작하면 유리수 반올림을 끝없이 계산한다 -/
set_option allowUnsafeReducibility true in
attribute [irreducible] «$convert__»

end Jeongbon.Rules
