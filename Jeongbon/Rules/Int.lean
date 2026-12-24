import Jeongbon.Rules.Div
import Jeongbon.Rules.Attr

/-!
# 나머지 정수 연산의 뜻 (무신뢰, design.md 8.8)

`ctz`, `popcnt`, `xor`, `shr_s`, `rotl`, `rotr`, `extend`와 i64의 빠진 연산. 비트 폭 `N`마다 한 번만 증명하고,
명령마다 한 줄로 `@[wpe_sem]`에 단다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab
set_option linter.unusedSectionVars false

/-- 뒤쪽 0비트의 수 -/
@[irreducible] def ctzN (N a : Nat) : Nat := ((bitsOf N a).reverse.takeWhile (fun d => bitv d == 0)).length
/-- 1인 비트의 수 -/
@[irreducible] def popN (N a : Nat) : Nat := ((bitsOf N a).filter (fun d => bitv d == 1)).length
@[irreducible] def clz64 (a : Nat) : Nat := if a = 0 then 64 else 63 - a.log2
@[wpe_bnd] theorem ctzN_le (N a : Nat) : ctzN N a ≤ N := by
  unfold ctzN
  refine Nat.le_trans (List.takeWhile_sublist _).length_le ?_
  rw [List.length_reverse, bitsOf_length]; exact Nat.le_refl _
@[wpe_bnd] theorem popN_le (N a : Nat) : popN N a ≤ N := by
  unfold popN
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [bitsOf_length]; exact Nat.le_refl _
@[wpe_bnd] theorem clz64_le (a : Nat) : clz64 a ≤ 64 := by unfold clz64; split <;> omega
theorem le_lt_pow {n N : Nat} (h : n ≤ N) : n < 2 ^ N := Nat.lt_of_le_of_lt h Nat.lt_two_pow_self

/-- 부호 있는 오른쪽 밀기 -/
@[irreducible] def shrs (N a k : Nat) : Nat := if a < 2 ^ (N - 1) then a / 2 ^ k else 2 ^ N - 2 ^ (N - k) + a / 2 ^ k
@[irreducible] def rotl (N a k : Nat) : Nat := a % 2 ^ (N - k) * 2 ^ k + a / 2 ^ (N - k)
@[irreducible] def rotr (N a k : Nat) : Nat := a % 2 ^ k * 2 ^ (N - k) + a / 2 ^ k

theorem ofBits_xor (N a b : Nat) :
    ofBits (List.zipWith (fun x y => bit.«%» ((bitv x + bitv y) % 2)) (bitsOf N a) (bitsOf N b)) = (a ^^^ b) % 2 ^ N := by
  induction N with
  | zero => simp [bitsOf, ofBits, Nat.mod_one]
  | succ N ih =>
    rw [bitsOf_succ, bitsOf_succ, List.zipWith_cons_cons, ofBits_cons, ih, mod_two_pow_succ (a ^^^ b) N,
      List.length_zipWith, bitsOf_length, bitsOf_length, Nat.min_self, Nat.xor_div_two_pow]
    simp only [bitv]
    congr 2
    have h := Nat.xor_mod_two_pow (a := a / 2 ^ N) (b := b / 2 ^ N) (n := 1)
    rw [Nat.pow_one] at h; rw [h]
    have h1 := Nat.mod_two_eq_zero_or_one (a / 2 ^ N)
    have h2 := Nat.mod_two_eq_zero_or_one (b / 2 ^ N)
    rw [Nat.add_mod]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> rfl

theorem ofBits_lt (ds : List bit) (h : ∀ d ∈ ds, bitv d < 2) : ofBits ds < 2 ^ ds.length := by
  induction ds with
  | nil => simp [ofBits]
  | cons d ds ih =>
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := h d List.mem_cons_self
    rw [ofBits_cons, List.length_cons, Nat.pow_succ]
    have : bitv d * 2 ^ ds.length ≤ 1 * 2 ^ ds.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem ofBits_take (N a k : Nat) (hk : k ≤ N) (ha : a < 2 ^ N) : ofBits ((bitsOf N a).take k) = a / 2 ^ (N - k) := by
  have h := ofBits_shr N a (N - k) (by omega) ha
  rw [ofBits_append, ofBits_zeros, Nat.zero_mul, Nat.zero_add, Nat.sub_sub_self hk] at h; exact h
theorem ofBits_drop (N a k : Nat) (hk : k ≤ N) : ofBits ((bitsOf N a).drop k) = a % 2 ^ (N - k) := by
  have e : N = k + (N - k) := by omega
  conv => lhs; rw [e]
  rw [bitsOf_add, List.drop_left' (bitsOf_length _ _), ofBits_bitsOf]

theorem ofBits_ones (k : Nat) : ofBits (List.replicate k (bit.«%» 1)) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ofBits_cons, ih, List.length_replicate, Nat.pow_succ]
    have := Nat.two_pow_pos k
    simp only [bitv]; omega

theorem rotl_eq {N a k : Nat} (hk : k ≤ N) (ha : a < 2 ^ N) : ofBits ((bitsOf N a).drop k ++ (bitsOf N a).take k) = rotl N a k := by
  unfold rotl
  rw [ofBits_append, ofBits_take N a k hk ha, ofBits_drop N a k hk, List.length_take, bitsOf_length, Nat.min_eq_left hk]
theorem rotr_eq {N a k : Nat} (hk : k ≤ N) (ha : a < 2 ^ N) :
    ofBits ((bitsOf N a).drop (N - k) ++ (bitsOf N a).take (N - k)) = rotr N a k := by
  have h := rotl_eq (N := N) (a := a) (k := N - k) (by omega) ha
  rw [h]; unfold rotr rotl; rw [Nat.sub_sub_self hk]

theorem bits_mem {N a : Nat} {d : bit} (h : d ∈ bitsOf N a) : bitv d < 2 := by
  unfold bitsOf at h; simp only [List.mem_map] at h
  obtain ⟨k, -, rfl⟩ := h; exact Nat.mod_lt _ (by decide)

@[wpe_bnd] theorem rotl_lt {N a k : Nat} (hk : k ≤ N) (ha : a < 2 ^ N) : rotl N a k < 2 ^ N := by
  rw [← rotl_eq hk ha]
  have := ofBits_lt ((bitsOf N a).drop k ++ (bitsOf N a).take k) (by
    intro d hd; rw [List.mem_append] at hd
    rcases hd with hd | hd
    · exact bits_mem (List.mem_of_mem_drop hd)
    · exact bits_mem (List.mem_of_mem_take hd))
  rw [List.length_append, List.length_drop, List.length_take, bitsOf_length] at this
  rwa [show N - k + min k N = N by omega] at this
@[wpe_bnd] theorem rotr_lt {N a k : Nat} (hk : k ≤ N) (ha : a < 2 ^ N) : rotr N a k < 2 ^ N := by
  have h := rotl_lt (N := N) (a := a) (k := N - k) (by omega) ha
  unfold rotl at h; unfold rotr; rwa [Nat.sub_sub_self hk] at h

@[wpe_bnd] theorem shrs_lt {N a k : Nat} (hk : k ≤ N) (ha : a < 2 ^ N) : shrs N a k < 2 ^ N := by
  unfold shrs
  have h1 : a / 2 ^ k < 2 ^ (N - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hk]; exact ha
  have h2 : 2 ^ (N - k) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
  split <;> omega

theorem shrs_eq {N a k : Nat} (hN : 0 < N) (hk : k < N) (ha : a < 2 ^ N) :
    ofBits (List.replicate (k + 1) ((bitsOf N a).headD (bit.«%» 0)) ++ ((bitsOf N a).drop 1).take (N - k - 1)) = shrs N a k := by
  have h0 := ofBits_take N a (N - k) (by omega) ha
  rw [Nat.sub_sub_self (by omega)] at h0
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have e : List.replicate (k + 1) ((bitsOf (M + 1) a).headD (bit.«%» 0)) ++ ((bitsOf (M + 1) a).drop 1).take (M + 1 - k - 1) =
      List.replicate k (bit.«%» (a / 2 ^ M % 2)) ++ (bitsOf (M + 1) a).take (M + 1 - k) := by
    rw [bitsOf_succ]
    show List.replicate (k + 1) (bit.«%» (a / 2 ^ M % 2)) ++ (bitsOf M a).take (M + 1 - k - 1) = _
    rw [show M + 1 - k = (M + 1 - k - 1) + 1 by omega, List.take_succ_cons, List.replicate_succ', List.append_assoc]
    rfl
  rw [e, ofBits_append, h0, List.length_take, bitsOf_length, Nat.min_eq_left (by omega)]
  unfold shrs
  by_cases h : a < 2 ^ M
  · rw [Nat.div_eq_of_lt h, Nat.zero_mod, ofBits_zeros]; simp [h]
  · have hp := Nat.two_pow_pos M
    have h1 : a / 2 ^ M = 1 := by
      have h2 : a / 2 ^ M < 2 := by rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_succ']; exact ha
      have h3 : 1 ≤ a / 2 ^ M := by rw [Nat.le_div_iff_mul_le hp]; omega
      omega
    rw [h1, show 1 % 2 = 1 from rfl, ofBits_ones, Nat.sub_mul, ← Nat.pow_add, show k + (M + 1 - k) = M + 1 by omega]
    simp [h]

/-- 아래 `K`비트를 부호 확장 -/
theorem iextend_eq {N K a : Nat} (hK : 0 < K) (hKN : K ≤ N) :
    «$iextend_» N K .S (uN.«%» a) = some (uN.«%» (sext K N (a % 2 ^ K))) := by
  have hm : a % 2 ^ K < 2 ^ K := Nat.mod_lt _ (Nat.two_pow_pos K)
  have hp : 2 ^ (K - 1) ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := sgnN_lo hK hm
  have h2 := sgnN_hi hK hm
  have h3 : (2 : Nat) ^ K ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos K)
  have e : unsgnN N (sgnN K (a % 2 ^ K)) = sext K N (a % 2 ^ K) := by
    have h4 : 2 ^ K ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hKN
    unfold unsgnN sgnN sext
    split
    · rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [«$iextend_», natMod, h3, ne_eq, not_false_eq_true, ite_true, obind, signed_eq hK hm,
    inv_signed_eq (Nat.lt_of_lt_of_le hK hKN) (Int.le_trans (by omega) h1) (Int.lt_of_lt_of_le h2 (by omega)),
    e, uok' (e ▸ unsgnN_lt N _ : sext K N (a % 2 ^ K) < 2 ^ N)]

@[wpe_bnd] theorem sext_lt {M N v : Nat} (hM : M ≤ N) (hv : v < 2 ^ M) : sext M N v < 2 ^ N := by
  have h4 : 2 ^ M ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hM
  unfold sext; split <;> omega
@[wpe_bnd] theorem sext_mod_lt {M N a : Nat} (hM : M ≤ N) : sext M N (a % 2 ^ M) < 2 ^ N :=
  sext_lt hM (Nat.mod_lt _ (Nat.two_pow_pos M))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {a b : Nat}

theorem mk1 {N n : Nat} (h : n < 2 ^ N) : some [mkuN N n] = some [uN.«%» n] := by unfold mkuN; rw [Nat.mod_eq_of_lt h]

theorem un1 {α : Type} {x : Option α} {v : α} (h : x = some v) :
    ((x >>= fun v => some [v]) >>= fun v => some v) = some [v] := by subst h; rfl
theorem un2 {α : Type} {x : Option (Option α)} {p : Prop} [Decidable p] {v : α} (h : x = some (if p then none else some v)) :
    ((x >>= fun v => some (Option.toList v)) >>= fun v => some v) = some (if p then [] else [v]) := by
  subst h; split <;> rfl

/-! ## 명령마다 한 줄 -/

@[wpe_sem] theorem i32_ctz : «$unop_» .I32 .CTZ (uN.«%» a) = some [uN.«%» (ctzN 32 a)] := by
  have h := mk1 (le_lt_pow (ctzN_le 32 a)); unfold ctzN at h ⊢; exact h
@[wpe_sem] theorem i64_ctz : «$unop_» .I64 .CTZ (uN.«%» a) = some [uN.«%» (ctzN 64 a)] := by
  have h := mk1 (le_lt_pow (ctzN_le 64 a)); unfold ctzN at h ⊢; exact h
@[wpe_sem] theorem i32_popcnt : «$unop_» .I32 .POPCNT (uN.«%» a) = some [uN.«%» (popN 32 a)] := by
  have h := mk1 (le_lt_pow (popN_le 32 a)); unfold popN at h ⊢; exact h
@[wpe_sem] theorem i64_popcnt : «$unop_» .I64 .POPCNT (uN.«%» a) = some [uN.«%» (popN 64 a)] := by
  have h := mk1 (le_lt_pow (popN_le 64 a)); unfold popN at h ⊢; exact h
@[wpe_sem] theorem i64_clz (ha : a < 2 ^ 64) : «$unop_» .I64 .CLZ (uN.«%» a) = some [uN.«%» (clz64 a)] := by
  have h := mk1 (le_lt_pow (clz64_le a)); unfold clz64 at h ⊢; refine Eq.trans ?_ h; rw [← clz_len 64 a ha]; rfl
@[wpe_sem] theorem i32_ext8 : «$unop_» .I32 (.EXTEND (.«%» 8)) (uN.«%» a) = some [uN.«%» (sext 8 32 (a % 2 ^ 8))] := by
  exact un1 (iextend_eq (by decide) (by decide))
@[wpe_sem] theorem i32_ext16 : «$unop_» .I32 (.EXTEND (.«%» 16)) (uN.«%» a) = some [uN.«%» (sext 16 32 (a % 2 ^ 16))] := by
  exact un1 (iextend_eq (by decide) (by decide))
@[wpe_sem] theorem i64_ext8 : «$unop_» .I64 (.EXTEND (.«%» 8)) (uN.«%» a) = some [uN.«%» (sext 8 64 (a % 2 ^ 8))] := by
  exact un1 (iextend_eq (by decide) (by decide))
@[wpe_sem] theorem i64_ext16 : «$unop_» .I64 (.EXTEND (.«%» 16)) (uN.«%» a) = some [uN.«%» (sext 16 64 (a % 2 ^ 16))] := by
  exact un1 (iextend_eq (by decide) (by decide))
@[wpe_sem] theorem i64_ext32 : «$unop_» .I64 (.EXTEND (.«%» 32)) (uN.«%» a) = some [uN.«%» (sext 32 64 (a % 2 ^ 32))] := by
  exact un1 (iextend_eq (by decide) (by decide))

@[wpe_sem] theorem i32_xor : «$binop_» .I32 .XOR (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a ^^^ b) % 2 ^ 32)] := by
  show some [uN.«%» (ofBits (List.zipWith _ (bitsOf 32 a) (bitsOf 32 b)) % 2 ^ 32)] = _
  rw [ofBits_xor, Nat.mod_mod]
@[wpe_sem] theorem i64_xor : «$binop_» .I64 .XOR (uN.«%» a) (uN.«%» b) = some [uN.«%» ((a ^^^ b) % 2 ^ 64)] := by
  show some [uN.«%» (ofBits (List.zipWith _ (bitsOf 64 a) (bitsOf 64 b)) % 2 ^ 64)] = _
  rw [ofBits_xor, Nat.mod_mod]
@[wpe_sem] theorem i32_rotl (ha : a < 2 ^ 32) : «$binop_» .I32 .ROTL (uN.«%» a) (uN.«%» b) = some [uN.«%» (rotl 32 a (b % 32))] := by
  have hk : b % 32 ≤ 32 := by omega
  refine Eq.trans ?_ (mk1 (rotl_lt hk ha)); rw [← rotl_eq hk ha]; rfl
@[wpe_sem] theorem i64_rotl (ha : a < 2 ^ 64) : «$binop_» .I64 .ROTL (uN.«%» a) (uN.«%» b) = some [uN.«%» (rotl 64 a (b % 64))] := by
  have hk : b % 64 ≤ 64 := by omega
  refine Eq.trans ?_ (mk1 (rotl_lt hk ha)); rw [← rotl_eq hk ha]; rfl
@[wpe_sem] theorem i32_rotr (ha : a < 2 ^ 32) : «$binop_» .I32 .ROTR (uN.«%» a) (uN.«%» b) = some [uN.«%» (rotr 32 a (b % 32))] := by
  have hk : b % 32 ≤ 32 := by omega
  refine Eq.trans ?_ (mk1 (rotr_lt hk ha)); rw [← rotr_eq hk ha]; rfl
@[wpe_sem] theorem i64_rotr (ha : a < 2 ^ 64) : «$binop_» .I64 .ROTR (uN.«%» a) (uN.«%» b) = some [uN.«%» (rotr 64 a (b % 64))] := by
  have hk : b % 64 ≤ 64 := by omega
  refine Eq.trans ?_ (mk1 (rotr_lt hk ha)); rw [← rotr_eq hk ha]; rfl
@[wpe_sem] theorem i32_shr_s (ha : a < 2 ^ 32) : «$binop_» .I32 (.SHR .S) (uN.«%» a) (uN.«%» b) = some [uN.«%» (shrs 32 a (b % 32))] := by
  have hk : b % 32 < 32 := by omega
  refine Eq.trans ?_ (mk1 (shrs_lt (by omega) ha)); rw [← shrs_eq (by decide) hk ha]; rfl
@[wpe_sem] theorem i64_shr_s (ha : a < 2 ^ 64) : «$binop_» .I64 (.SHR .S) (uN.«%» a) (uN.«%» b) = some [uN.«%» (shrs 64 a (b % 64))] := by
  have hk : b % 64 < 64 := by omega
  refine Eq.trans ?_ (mk1 (shrs_lt (by omega) ha)); rw [← shrs_eq (by decide) hk ha]; rfl

theorem isub_eq {N a b : Nat} (hb : b < 2 ^ N) :
    «$isub_» N (uN.«%» a) (uN.«%» b) = some (uN.«%» ((2 ^ N + a - b) % 2 ^ N)) := by
  have e1 : (((2 ^ N + a : Nat) : Int) - ((b : Nat) : Int)) = ((2 ^ N + a - b : Nat) : Int) := by omega
  have e4 : (((2 ^ N + a - b : Nat) : Int).tmod ((2 ^ N : Nat) : Int)) = (((2 ^ N + a - b) % 2 ^ N : Nat) : Int) :=
    (Int.ofNat_tmod _ _).symm
  have e5 : ((2 ^ N : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos N; omega
  simp only [«$isub_», intMod, e5, ne_eq, not_false_eq_true, ite_true, e1, e4, obind, i2n, uok' (Nat.mod_lt _ (Nat.two_pow_pos N))]
@[wpe_sem] theorem i64_sub (hb : b < 2 ^ 64) :
    «$binop_» .I64 .SUB (uN.«%» a) (uN.«%» b) = some [uN.«%» ((2^64 + a - b) % 2^64)] := by
  exact un1 (isub_eq hb)

/-- 부호 있는 몫과 나머지 (0 쪽으로 자름, 결과는 2의 보수) -/
@[irreducible] def divs (N a b : Nat) : Nat := unsgnN N ((sgnN N a).tdiv (sgnN N b))
@[irreducible] def rems (N a b : Nat) : Nat := unsgnN N ((sgnN N a).tmod (sgnN N b))
/-- 부호 있는 나눗셈이 trap하는 경우: 0으로 나누거나, 가장 작은 수를 -1로 나눌 때 -/
def divsBad (N a b : Nat) : Prop := b = 0 ∨ (sgnN N a).tdiv (sgnN N b) = ((2 ^ (N - 1) : Nat) : Int)
instance (N a b : Nat) : Decidable (divsBad N a b) := by unfold divsBad; infer_instance
@[wpe_bnd] theorem divs_lt (N a b : Nat) : divs N a b < 2 ^ N := by unfold divs; exact unsgnN_lt _ _
@[wpe_bnd] theorem rems_lt (N a b : Nat) : rems N a b < 2 ^ N := by unfold rems; exact unsgnN_lt _ _


@[wpe_part] theorem i32_div_u (ha : a < 2 ^ 32) : «$binop_» .I32 (.DIV .U) (uN.«%» a) (uN.«%» b) = some (if b = 0 then [] else [uN.«%» (a / b)]) := by
  exact un2 (idiv_u ha)
@[wpe_part] theorem i64_div_u (ha : a < 2 ^ 64) : «$binop_» .I64 (.DIV .U) (uN.«%» a) (uN.«%» b) = some (if b = 0 then [] else [uN.«%» (a / b)]) := by
  exact un2 (idiv_u ha)
@[wpe_part] theorem i32_rem_u (ha : a < 2 ^ 32) : «$binop_» .I32 (.REM .U) (uN.«%» a) (uN.«%» b) = some (if b = 0 then [] else [uN.«%» (a % b)]) := by
  exact un2 (irem_u ha)
@[wpe_part] theorem i64_rem_u (ha : a < 2 ^ 64) : «$binop_» .I64 (.REM .U) (uN.«%» a) (uN.«%» b) = some (if b = 0 then [] else [uN.«%» (a % b)]) := by
  exact un2 (irem_u ha)
@[wpe_part] theorem i32_div_s (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    «$binop_» .I32 (.DIV .S) (uN.«%» a) (uN.«%» b) = some (if divsBad 32 a b then [] else [uN.«%» (divs 32 a b)]) := by
  unfold divs; exact un2 (idiv_s (by decide) ha hb)
@[wpe_part] theorem i64_div_s (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    «$binop_» .I64 (.DIV .S) (uN.«%» a) (uN.«%» b) = some (if divsBad 64 a b then [] else [uN.«%» (divs 64 a b)]) := by
  unfold divs; exact un2 (idiv_s (by decide) ha hb)
@[wpe_part] theorem i32_rem_s (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    «$binop_» .I32 (.REM .S) (uN.«%» a) (uN.«%» b) = some (if b = 0 then [] else [uN.«%» (rems 32 a b)]) := by
  unfold rems; exact un2 (irem_s (by decide) ha hb)
@[wpe_part] theorem i64_rem_s (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    «$binop_» .I64 (.REM .S) (uN.«%» a) (uN.«%» b) = some (if b = 0 then [] else [uN.«%» (rems 64 a b)]) := by
  unfold rems; exact un2 (irem_s (by decide) ha hb)

section
variable (ha : a < 2^64) (hb : b < 2^64)
include ha hb
@[wpe_sem] theorem i64_le_s : «$relop_» .I64 (relop_.inst0.LE .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn64 a ≤ sgn64 b))) := by i64_sem «$ile_»
@[wpe_sem] theorem i64_ge_s : «$relop_» .I64 (relop_.inst0.GE .S) (uN.«%» a) (uN.«%» b) =
    some (uN.«%» (b01 (sgn64 a ≥ sgn64 b))) := by i64_sem «$ige_»
end

/-- 32비트를 64비트로 부호 확장 -/
@[wpe_sem] theorem cvt_extend_s (ha : a < 2 ^ 32) :
    «$cvtop__» .I32 .I64 (cvtop__.inst0.EXTEND .S) (uN.«%» a) = some [uN.«%» (sext 32 64 a)] := by
  have h : unsgnN 64 (sgnN 32 a) = sext 32 64 a := by unfold unsgnN sgnN sext; split <;> omega
  refine Eq.trans ?_ (mk1 (sext_lt (by decide) ha)); rw [← h]; rfl
end
end Jeongbon.Rules
