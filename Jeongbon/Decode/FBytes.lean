import Jeongbon.Decode.IBytes

/-! # 부동소수 바이트 역함수 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 2)

명세의 `$inv_fbytes_`는 고전 선택으로 값을 고른다. 커널은 계산하지 못한다.
비트 열을 부호·지수·가수로 직접 나누는 `fdec`가 그 유일한 값임을 보여 계산되는 `invFB`와 같음을 증명한다.
32·64비트 밖의 폭은 명세 그대로 둔다(디코더는 이 둘만 쓴다).
-/

namespace Jeongbon.Decode
open Jeongbon.Wasm

/-- 비트 값 `n`(폭 `N`)을 부동소수로 -/
def fdec (N : Nat) (n : Nat) : fN N :=
  let E := expE N
  let M := sigM N
  let f := n / 2 ^ M % 2 ^ E
  let m := n % 2 ^ M
  let a : fNmag N :=
    if f = 0 then .SUBNORM m
    else if f = 2 ^ E - 1 then (if m = 0 then .INF else .NAN m)
    else .NORM m ((f : Int) - (fbias N : Int))
  if n / 2 ^ M / 2 ^ E % 2 = 1 then .NEG a else .POS a

/-- 부동소수의 지수 칸 값 -/
def ffield (N : Nat) : fNmag N → Nat
  | .NORM _ e => (e + (fbias N : Int)).toNat
  | .SUBNORM _ => 0
  | .INF => 2 ^ expE N - 1
  | .NAN _ => 2 ^ expE N - 1

/-- 부동소수의 가수 칸 값 -/
def fmant (N : Nat) : fNmag N → Nat
  | .NORM m _ => m
  | .SUBNORM m => m
  | .INF => 0
  | .NAN m => m

/-- 부동소수의 비트 값 -/
def fenc (N : Nat) (z : fN N) : Nat :=
  ((if fneg? z then 1 else 0) * 2 ^ expE N + ffield N (fmag z)) * 2 ^ sigM N + fmant N (fmag z)

/-- 컴파일된 코드용(무신뢰 도구가 값을 뽑을 때만 쓴다): 32·64비트 밖은 없음 -/
def invFBc (N : Nat) (bs : List byte) : Option (fN N) :=
  if N = 32 ∨ N = 64 then
    (if 8 * bs.length = N ∧ bs.all (fun b => decide (bval b < 256)) = true then some (fdec N (leNat bs)) else none)
  else none

/-- 계산되는 `$inv_fbytes_` -/
@[implemented_by invFBc]
def invFB (N : Nat) (bs : List byte) : Option (fN N) :=
  if N = 32 ∨ N = 64 then
    (if 8 * bs.length = N ∧ bs.all (fun b => decide (bval b < 256)) = true then some (fdec N (leNat bs)) else none)
  else «$inv_fbytes_» N bs

theorem bitsOf_split (a b n : Nat) : bitsOf (b + a) n = bitsOf a (n / 2 ^ b) ++ bitsOf b n := by
  unfold bitsOf
  rw [List.range_add, List.reverse_append, List.map_append]
  congr 1
  simp only [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, Nat.pow_add, Nat.div_div_eq_div_mul]

theorem bit_mod (b k n : Nat) (hk : k < b) : n / 2 ^ k % 2 = n % 2 ^ b / 2 ^ k % 2 := by
  have hb : 2 ^ b = 2 ^ k * (2 * 2 ^ (b - k - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hn : n = n % 2 ^ b + 2 ^ k * (2 * (2 ^ (b - k - 1) * (n / 2 ^ b))) := by
    have h0 := Nat.mod_add_div n (2 ^ b)
    rw [hb] at h0 ⊢
    rw [Nat.mul_assoc (2 ^ k), Nat.mul_assoc 2] at h0
    exact h0.symm
  conv => lhs; rw [hn]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]

theorem bitsOf_mod (b n : Nat) : bitsOf b n = bitsOf b (n % 2 ^ b) := by
  unfold bitsOf
  apply List.map_congr_left
  intro k hk
  rw [List.mem_reverse, List.mem_range] at hk
  rw [bit_mod b k n hk]

theorem bitsOf_one (x : Nat) : bitsOf 1 x = [.«%» (x % 2)] := by
  simp [bitsOf]

/-- 폭 `M + (E + 1)`의 비트 열 = 부호 :: 지수 칸 ++ 가수 칸 -/
theorem bits_dec (E M n : Nat) : bitsOf (M + (E + 1)) n =
    .«%» (n / 2 ^ M / 2 ^ E % 2) :: (bitsOf E (n / 2 ^ M % 2 ^ E) ++ bitsOf M (n % 2 ^ M)) := by
  rw [bitsOf_split, bitsOf_split, bitsOf_one, ← bitsOf_mod, ← bitsOf_mod]
  simp only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append]

theorem cons_app_eq {a a' x x' y y' E M : Nat} (h1 : a = a') (h2 : x = x') (h3 : y = y') :
    bit.«%» a :: (bitsOf E x ++ bitsOf M y) = bit.«%» a' :: (bitsOf E x' ++ bitsOf M y') := by
  subst h1 h2 h3; rfl

/-! ### 32비트 -/

theorem bits32 (n : Nat) : bitsOf 32 n =
    .«%» (n / 2 ^ 23 / 2 ^ 8 % 2) :: (bitsOf 8 (n / 2 ^ 23 % 2 ^ 8) ++ bitsOf 23 (n % 2 ^ 23)) := bits_dec 8 23 n

theorem sub_wf32 (m : Nat) (hm : m < 8388608) : fNmag.wf 32 (.SUBNORM m) := by
  refine fNmag.wf.SUBNORM ⟨-126, ?_⟩
  simp [«$M», «$E», «$signif», «$expon», intToNat]
  exact hm

theorem nan_wf32 (m : Nat) (h0 : ¬m = 0) (hm : m < 8388608) : fNmag.wf 32 (.NAN m) := by
  refine fNmag.wf.NAN ?_
  simp [«$M», «$signif»]
  exact ⟨Nat.pos_of_ne_zero h0, hm⟩

theorem norm_wf32 (m f : Nat) (hm : m < 8388608) (h0 : ¬f = 0) (h1 : ¬f = 255) (hf : f < 256) :
    fNmag.wf 32 (.NORM m ((f : Int) - ((127 : Nat) : Int))) := by
  refine fNmag.wf.NORM ?_
  simp [«$M», «$E», «$signif», «$expon», intToNat]
  show m < 8388608 ∧ (-126 : Int) ≤ (f : Int) - 127 ∧ (f : Int) - 127 ≤ 127
  omega

theorem norm_bnd32 {m : Nat} {e : Int} (h : fNmag.wf 32 (.NORM m e)) : m < 8388608 ∧ -126 ≤ e ∧ e ≤ 127 := by
  cases h with
  | NORM h =>
    simp [«$M», «$E», «$signif», «$expon», intToNat] at h
    omega

theorem sub_bnd32 {m : Nat} (h : fNmag.wf 32 (.SUBNORM m)) : m < 8388608 := by
  cases h with
  | SUBNORM h =>
    obtain ⟨_, h⟩ := h
    simp [«$M», «$E», «$signif», «$expon», intToNat] at h
    exact h.1

theorem nan_bnd32 {m : Nat} (h : fNmag.wf 32 (.NAN m)) : 1 ≤ m ∧ m < 8388608 := by
  cases h with
  | NAN h =>
    simp [«$M», «$signif»] at h
    omega

theorem norm_exp32 (k : Nat) (e : Int) (hk : k = (e + ((127 : Nat) : Int)).toNat) (he : -126 ≤ e) :
    (k : Int) - ((127 : Nat) : Int) = e := by
  subst hk; show ((e + 127).toNat : Int) - 127 = e; omega

/-- 비트 값을 부동소수로 풀면 올바른 값이고 같은 비트가 된다 -/
theorem dec32 (n : Nat) (hn : n < 2 ^ 32) : fN.wf 32 (fdec 32 n) ∧ fbitsOf 32 (fdec 32 n) = bitsOf 32 n := by
  have hE : expE 32 = 8 := rfl
  have hM : sigM 32 = 23 := rfl
  have hB : fbias 32 = 127 := rfl
  simp only [fdec, hE, hM, hB]
  rw [bits32]
  simp only [Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at *
  repeat' split
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | (refine fN.wf.NEG ?_) | (refine fN.wf.POS ?_)
    | (simp only [fbitsOf, fneg?, fmag, hE, hM, hB, Nat.reducePow, Nat.reduceSub, Bool.false_eq_true, ↓reduceIte]
       refine cons_app_eq ?_ ?_ ?_ <;> omega)
  all_goals first
    | exact fNmag.wf.INF
    | exact sub_wf32 _ (Nat.mod_lt _ (by decide))
    | (apply nan_wf32 <;> first | assumption | exact Nat.mod_lt _ (by decide))
    | (apply norm_wf32 <;> first | assumption | exact Nat.mod_lt _ (by decide))

/-- 올바른 부동소수의 비트 값: 범위 안이고, 비트 열이 같고, 다시 풀면 제자리 -/
theorem enc32 (z : fN 32) (hz : fN.wf 32 z) :
    fenc 32 z < 2 ^ 32 ∧ fbitsOf 32 z = bitsOf 32 (fenc 32 z) ∧ fdec 32 (fenc 32 z) = z := by
  have hE : expE 32 = 8 := rfl
  have hM : sigM 32 = 23 := rfl
  have hB : fbias 32 = 127 := rfl
  have key : ∀ (s F m : Nat), s ≤ 1 → F < 256 → m < 8388608 →
      ((s * 2 ^ 8 + F) * 2 ^ 23 + m) / 2 ^ 23 / 2 ^ 8 % 2 = s ∧
      ((s * 2 ^ 8 + F) * 2 ^ 23 + m) / 2 ^ 23 % 2 ^ 8 = F ∧
      ((s * 2 ^ 8 + F) * 2 ^ 23 + m) % 2 ^ 23 = m ∧
      (s * 2 ^ 8 + F) * 2 ^ 23 + m < 2 ^ 32 := by
    intro s F m hs hF hm
    simp only [Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceMul]
    omega
  cases hz with
  | POS h =>
    rename_i a
    cases a with
    | NORM m e =>
      obtain ⟨hm, he1, he2⟩ := norm_bnd32 h
      have hF : (e + ((127 : Nat) : Int)).toNat < 2 ^ 8 := by simp only [Nat.reducePow]; omega
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
    | SUBNORM m =>
      have hm := sub_bnd32 h
      have hF : 0 < 2 ^ 8 := Nat.two_pow_pos _
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
    | INF =>
      have hm : 0 < 2 ^ 23 := Nat.two_pow_pos _
      have hF : 2 ^ 8 - 1 < 2 ^ 8 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
    | NAN m =>
      obtain ⟨hm1, hm⟩ := nan_bnd32 h
      have hF : 2 ^ 8 - 1 < 2 ^ 8 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
  | NEG h =>
    rename_i a
    cases a with
    | NORM m e =>
      obtain ⟨hm, he1, he2⟩ := norm_bnd32 h
      have hF : (e + ((127 : Nat) : Int)).toNat < 2 ^ 8 := by simp only [Nat.reducePow]; omega
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
    | SUBNORM m =>
      have hm := sub_bnd32 h
      have hF : 0 < 2 ^ 8 := Nat.two_pow_pos _
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
    | INF =>
      have hm : 0 < 2 ^ 23 := Nat.two_pow_pos _
      have hF : 2 ^ 8 - 1 < 2 ^ 8 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)
    | NAN m =>
      obtain ⟨hm1, hm⟩ := nan_bnd32 h
      have hF : 2 ^ 8 - 1 < 2 ^ 8 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits32]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp32 _ _ rfl he1) | (exfalso; simp_all; done)

theorem inv32 (bs : List byte) : «$inv_fbytes_» 32 bs =
    (if 8 * bs.length = 32 ∧ bs.all (fun b => decide (bval b < 256)) = true then some (fdec 32 (leNat bs)) else none) := by
  have lb : ∀ x, littleEndian (bitsOf 32 x) = leBytes 4 x := fun x => le_bits 4 x
  unfold «$inv_fbytes_»
  by_cases hc : 8 * bs.length = 32 ∧ bs.all (fun b => decide (bval b < 256)) = true
  · rw [if_pos hc]
    have hm : bs.length = 4 := by omega
    have hl : leNat bs < 2 ^ 32 := by have := leNat_lt bs hc.2; rw [hm] at this; exact this
    obtain ⟨hw0, hb0⟩ := dec32 (leNat bs) hl
    have hz : ∃ z : fN 32, fN.wf 32 z ∧ «$fbytes_» 32 z = bs :=
      ⟨fdec 32 (leNat bs), hw0, by simp only [«$fbytes_», hb0, lb]; rw [← hm]; exact leBytes_leNat bs hc.2⟩
    rw [dif_pos hz]
    congr 1
    obtain ⟨hw, he⟩ := Classical.choose_spec hz
    revert hw he
    generalize Classical.choose hz = w
    intro hw he
    obtain ⟨hlt, hbits, hdec⟩ := enc32 w hw
    simp only [«$fbytes_», hbits, lb] at he
    have := congrArg leNat he
    rw [leNat_leBytes, Nat.mod_eq_of_lt hlt] at this
    rw [← this, hdec]
  · rw [if_neg hc, dif_neg]
    rintro ⟨w, hw, he⟩
    obtain ⟨_, hbits, _⟩ := enc32 w hw
    simp only [«$fbytes_», hbits, lb] at he
    subst he
    exact hc ⟨by rw [leBytes_len], leBytes_all 4 _⟩

/-! ### 64비트 -/

theorem bits64 (n : Nat) : bitsOf 64 n =
    .«%» (n / 2 ^ 52 / 2 ^ 11 % 2) :: (bitsOf 11 (n / 2 ^ 52 % 2 ^ 11) ++ bitsOf 52 (n % 2 ^ 52)) := bits_dec 11 52 n

theorem sub_wf64 (m : Nat) (hm : m < 4503599627370496) : fNmag.wf 64 (.SUBNORM m) := by
  refine fNmag.wf.SUBNORM ⟨-1022, ?_⟩
  simp [«$M», «$E», «$signif», «$expon», intToNat]
  exact hm

theorem nan_wf64 (m : Nat) (h0 : ¬m = 0) (hm : m < 4503599627370496) : fNmag.wf 64 (.NAN m) := by
  refine fNmag.wf.NAN ?_
  simp [«$M», «$signif»]
  exact ⟨Nat.pos_of_ne_zero h0, hm⟩

theorem norm_wf64 (m f : Nat) (hm : m < 4503599627370496) (h0 : ¬f = 0) (h1 : ¬f = 2047) (hf : f < 2048) :
    fNmag.wf 64 (.NORM m ((f : Int) - ((1023 : Nat) : Int))) := by
  refine fNmag.wf.NORM ?_
  simp [«$M», «$E», «$signif», «$expon», intToNat]
  show m < 4503599627370496 ∧ (-1022 : Int) ≤ (f : Int) - 1023 ∧ (f : Int) - 1023 ≤ 1023
  omega

theorem norm_bnd64 {m : Nat} {e : Int} (h : fNmag.wf 64 (.NORM m e)) : m < 4503599627370496 ∧ -1022 ≤ e ∧ e ≤ 1023 := by
  cases h with
  | NORM h =>
    simp [«$M», «$E», «$signif», «$expon», intToNat] at h
    omega

theorem sub_bnd64 {m : Nat} (h : fNmag.wf 64 (.SUBNORM m)) : m < 4503599627370496 := by
  cases h with
  | SUBNORM h =>
    obtain ⟨_, h⟩ := h
    simp [«$M», «$E», «$signif», «$expon», intToNat] at h
    exact h.1

theorem nan_bnd64 {m : Nat} (h : fNmag.wf 64 (.NAN m)) : 1 ≤ m ∧ m < 4503599627370496 := by
  cases h with
  | NAN h =>
    simp [«$M», «$signif»] at h
    omega

theorem norm_exp64 (k : Nat) (e : Int) (hk : k = (e + ((1023 : Nat) : Int)).toNat) (he : -1022 ≤ e) :
    (k : Int) - ((1023 : Nat) : Int) = e := by
  subst hk; show ((e + 1023).toNat : Int) - 1023 = e; omega

/-- 비트 값을 부동소수로 풀면 올바른 값이고 같은 비트가 된다 -/
theorem dec64 (n : Nat) (hn : n < 2 ^ 64) : fN.wf 64 (fdec 64 n) ∧ fbitsOf 64 (fdec 64 n) = bitsOf 64 n := by
  have hE : expE 64 = 11 := rfl
  have hM : sigM 64 = 52 := rfl
  have hB : fbias 64 = 1023 := rfl
  simp only [fdec, hE, hM, hB]
  rw [bits64]
  simp only [Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at *
  repeat' split
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | (refine fN.wf.NEG ?_) | (refine fN.wf.POS ?_)
    | (simp only [fbitsOf, fneg?, fmag, hE, hM, hB, Nat.reducePow, Nat.reduceSub, Bool.false_eq_true, ↓reduceIte]
       refine cons_app_eq ?_ ?_ ?_ <;> omega)
  all_goals first
    | exact fNmag.wf.INF
    | exact sub_wf64 _ (Nat.mod_lt _ (by decide))
    | (apply nan_wf64 <;> first | assumption | exact Nat.mod_lt _ (by decide))
    | (apply norm_wf64 <;> first | assumption | exact Nat.mod_lt _ (by decide))

/-- 올바른 부동소수의 비트 값: 범위 안이고, 비트 열이 같고, 다시 풀면 제자리 -/
theorem enc64 (z : fN 64) (hz : fN.wf 64 z) :
    fenc 64 z < 2 ^ 64 ∧ fbitsOf 64 z = bitsOf 64 (fenc 64 z) ∧ fdec 64 (fenc 64 z) = z := by
  have hE : expE 64 = 11 := rfl
  have hM : sigM 64 = 52 := rfl
  have hB : fbias 64 = 1023 := rfl
  have key : ∀ (s F m : Nat), s ≤ 1 → F < 2048 → m < 4503599627370496 →
      ((s * 2 ^ 11 + F) * 2 ^ 52 + m) / 2 ^ 52 / 2 ^ 11 % 2 = s ∧
      ((s * 2 ^ 11 + F) * 2 ^ 52 + m) / 2 ^ 52 % 2 ^ 11 = F ∧
      ((s * 2 ^ 11 + F) * 2 ^ 52 + m) % 2 ^ 52 = m ∧
      (s * 2 ^ 11 + F) * 2 ^ 52 + m < 2 ^ 64 := by
    intro s F m hs hF hm
    simp only [Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceMul]
    omega
  cases hz with
  | POS h =>
    rename_i a
    cases a with
    | NORM m e =>
      obtain ⟨hm, he1, he2⟩ := norm_bnd64 h
      have hF : (e + ((1023 : Nat) : Int)).toNat < 2 ^ 11 := by simp only [Nat.reducePow]; omega
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
    | SUBNORM m =>
      have hm := sub_bnd64 h
      have hF : 0 < 2 ^ 11 := Nat.two_pow_pos _
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
    | INF =>
      have hm : 0 < 2 ^ 52 := Nat.two_pow_pos _
      have hF : 2 ^ 11 - 1 < 2 ^ 11 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
    | NAN m =>
      obtain ⟨hm1, hm⟩ := nan_bnd64 h
      have hF : 2 ^ 11 - 1 < 2 ^ 11 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 0 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
  | NEG h =>
    rename_i a
    cases a with
    | NORM m e =>
      obtain ⟨hm, he1, he2⟩ := norm_bnd64 h
      have hF : (e + ((1023 : Nat) : Int)).toNat < 2 ^ 11 := by simp only [Nat.reducePow]; omega
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
    | SUBNORM m =>
      have hm := sub_bnd64 h
      have hF : 0 < 2 ^ 11 := Nat.two_pow_pos _
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
    | INF =>
      have hm : 0 < 2 ^ 52 := Nat.two_pow_pos _
      have hF : 2 ^ 11 - 1 < 2 ^ 11 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)
    | NAN m =>
      obtain ⟨hm1, hm⟩ := nan_bnd64 h
      have hF : 2 ^ 11 - 1 < 2 ^ 11 := by decide
      simp only [fenc, ffield, fmant, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4⟩ := key 1 _ _ (by decide) hF hm
      refine ⟨k4, ?_, ?_⟩
      · rw [bits64]
        simp only [k1, k2, k3, fbitsOf, fneg?, fmag, hE, hM, hB, Bool.false_eq_true, ↓reduceIte]
      · simp only [fdec, hE, hM, hB, k1, k2, k3, Nat.reducePow, Nat.reduceSub]
        repeat' split
        all_goals first | rfl | (exfalso; omega) | (congr 2; exact norm_exp64 _ _ rfl he1) | (exfalso; simp_all; done)

theorem inv64 (bs : List byte) : «$inv_fbytes_» 64 bs =
    (if 8 * bs.length = 64 ∧ bs.all (fun b => decide (bval b < 256)) = true then some (fdec 64 (leNat bs)) else none) := by
  have lb : ∀ x, littleEndian (bitsOf 64 x) = leBytes 8 x := fun x => le_bits 8 x
  unfold «$inv_fbytes_»
  by_cases hc : 8 * bs.length = 64 ∧ bs.all (fun b => decide (bval b < 256)) = true
  · rw [if_pos hc]
    have hm : bs.length = 8 := by omega
    have hl : leNat bs < 2 ^ 64 := by have := leNat_lt bs hc.2; rw [hm] at this; exact this
    obtain ⟨hw0, hb0⟩ := dec64 (leNat bs) hl
    have hz : ∃ z : fN 64, fN.wf 64 z ∧ «$fbytes_» 64 z = bs :=
      ⟨fdec 64 (leNat bs), hw0, by simp only [«$fbytes_», hb0, lb]; rw [← hm]; exact leBytes_leNat bs hc.2⟩
    rw [dif_pos hz]
    congr 1
    obtain ⟨hw, he⟩ := Classical.choose_spec hz
    revert hw he
    generalize Classical.choose hz = w
    intro hw he
    obtain ⟨hlt, hbits, hdec⟩ := enc64 w hw
    simp only [«$fbytes_», hbits, lb] at he
    have := congrArg leNat he
    rw [leNat_leBytes, Nat.mod_eq_of_lt hlt] at this
    rw [← this, hdec]
  · rw [if_neg hc, dif_neg]
    rintro ⟨w, hw, he⟩
    obtain ⟨_, hbits, _⟩ := enc64 w hw
    simp only [«$fbytes_», hbits, lb] at he
    subst he
    exact hc ⟨by rw [leBytes_len], leBytes_all 8 _⟩

theorem inv_fbytes_eq (N : Nat) (bs : List byte) : «$inv_fbytes_» N bs = invFB N bs := by
  unfold invFB
  by_cases hN : N = 32 ∨ N = 64
  · rw [if_pos hN]
    rcases hN with rfl | rfl
    · exact inv32 bs
    · exact inv64 bs
  · rw [if_neg hN]

end Jeongbon.Decode
