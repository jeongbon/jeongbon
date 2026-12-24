import Jeongbon.Trusted.Wasm.Spec

/-! # 정수 바이트 역함수 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 2)

명세의 `$inv_ibytes_`는 고전 선택으로 값을 고른다. 커널은 계산하지 못한다.
리틀 엔디언 값 `leNat`이 그 유일한 값임을 보여 계산되는 `invIB`와 같음을 증명한다.
-/

namespace Jeongbon.Decode
open Jeongbon.Wasm

def bval : byte → Nat
  | .«%» n => n

/-- 리틀 엔디언 바이트 열의 값 -/
def leNat : List byte → Nat
  | [] => 0
  | b :: bs => bval b + 256 * leNat bs

/-- 값의 아래 `m`바이트(리틀 엔디언) -/
def leBytes : Nat → Nat → List byte
  | 0, _ => []
  | m + 1, n => .«%» (n % 256) :: leBytes m (n / 256)

/-- 계산되는 `$inv_ibytes_` -/
def invIB (N : Nat) (bs : List byte) : Option (iN N) :=
  if 8 * bs.length = N ∧ bs.all (fun b => decide (bval b < 256)) = true then some (.«%» (leNat bs)) else none

theorem uwf_iff (N i : Nat) : uN.wf N (uN.«%» i) ↔ i < 2 ^ N := by
  have hP := Nat.one_le_two_pow (n := N)
  constructor
  · intro h
    cases h with
    | «%» h =>
      revert h hP
      generalize 2 ^ N = P
      intro hP h
      simp only [intToNat] at h
      rw [if_pos (by omega)] at h
      simp at h
      omega
  · intro h
    refine uN.wf.«%» ?_
    revert h hP
    generalize 2 ^ N = P
    intro hP h
    simp only [intToNat]
    rw [if_pos (by omega)]
    simp
    omega

theorem bits8 (x : Nat) : bitsOf 8 x =
    [.«%» (x / 128 % 2), .«%» (x / 64 % 2), .«%» (x / 32 % 2), .«%» (x / 16 % 2),
     .«%» (x / 8 % 2), .«%» (x / 4 % 2), .«%» (x / 2 % 2), .«%» (x / 1 % 2)] := by
  simp [bitsOf, List.range, List.range.loop]

theorem bitsOf_add8 (m n : Nat) : bitsOf (8 * m + 8) n = bitsOf 8 (n / 2 ^ (8 * m)) ++ bitsOf (8 * m) n := by
  unfold bitsOf
  rw [show 8 * m + 8 = 8 * m + 8 from rfl, List.range_add, List.reverse_append, List.map_append]
  congr 1
  simp only [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, Nat.pow_add, Nat.div_div_eq_div_mul]

theorem le_cons8 (d0 d1 d2 d3 d4 d5 d6 d7 : bit) (ds : List bit) :
    littleEndian (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: ds) =
      littleEndian ds ++ [.«%» (ofBits [d0, d1, d2, d3, d4, d5, d6, d7])] := by
  rw [littleEndian]

theorem le_append8 (x : Nat) (ds : List bit) :
    littleEndian (bitsOf 8 x ++ ds) = littleEndian ds ++ [.«%» (x % 256)] := by
  have e : ofBits [.«%» (x / 128 % 2), .«%» (x / 64 % 2), .«%» (x / 32 % 2), .«%» (x / 16 % 2),
      .«%» (x / 8 % 2), .«%» (x / 4 % 2), .«%» (x / 2 % 2), .«%» (x / 1 % 2)] = x % 256 := by
    have hy : ∀ y, y < 256 → ofBits [.«%» (y / 128 % 2), .«%» (y / 64 % 2), .«%» (y / 32 % 2), .«%» (y / 16 % 2),
        .«%» (y / 8 % 2), .«%» (y / 4 % 2), .«%» (y / 2 % 2), .«%» (y / 1 % 2)] = y := by decide +kernel
    have := hy (x % 256) (Nat.mod_lt _ (by decide))
    rw [show x % 256 / 128 % 2 = x / 128 % 2 by omega, show x % 256 / 64 % 2 = x / 64 % 2 by omega,
      show x % 256 / 32 % 2 = x / 32 % 2 by omega, show x % 256 / 16 % 2 = x / 16 % 2 by omega,
      show x % 256 / 8 % 2 = x / 8 % 2 by omega, show x % 256 / 4 % 2 = x / 4 % 2 by omega,
      show x % 256 / 2 % 2 = x / 2 % 2 by omega, show x % 256 / 1 % 2 = x / 1 % 2 by omega] at this
    exact this
  rw [bits8, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.cons_append, List.cons_append, List.cons_append, List.nil_append, le_cons8, e]

theorem leBytes_snoc : ∀ (m n : Nat), leBytes (m + 1) n = leBytes m n ++ [.«%» (n / 2 ^ (8 * m) % 256)]
  | 0, n => by simp [leBytes]
  | m + 1, n => by
    rw [leBytes, leBytes_snoc m (n / 256), leBytes]
    simp only [List.cons_append]
    congr 3
    rw [Nat.div_div_eq_div_mul, show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add]

theorem le_bits : ∀ (m n : Nat), littleEndian (bitsOf (8 * m) n) = leBytes m n
  | 0, n => by simp [bitsOf, littleEndian, leBytes]
  | m + 1, n => by
    rw [show 8 * (m + 1) = 8 * m + 8 by omega, bitsOf_add8, le_append8, le_bits m n, leBytes_snoc]

theorem leNat_leBytes : ∀ (m n : Nat), leNat (leBytes m n) = n % 2 ^ (8 * m)
  | 0, n => by simp [leBytes, leNat, Nat.mod_one]
  | m + 1, n => by
    rw [leBytes, leNat, leNat_leBytes m, bval, show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add,
      Nat.mod_mul]

theorem leBytes_leNat : ∀ (bs : List byte), (bs.all (fun b => decide (bval b < 256)) = true) →
    leBytes bs.length (leNat bs) = bs
  | [], _ => rfl
  | .«%» b :: bs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 : b < 256 := of_decide_eq_true h.1
    rw [List.length_cons, leBytes, leNat, bval]
    have e1 : (b + 256 * leNat bs) % 256 = b := by omega
    have e2 : (b + 256 * leNat bs) / 256 = leNat bs := by omega
    rw [e1, e2, leBytes_leNat bs h.2]

theorem leNat_lt : ∀ (bs : List byte), (bs.all (fun b => decide (bval b < 256)) = true) →
    leNat bs < 2 ^ (8 * bs.length)
  | [], _ => by simp [leNat]
  | .«%» b :: bs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 : b < 256 := of_decide_eq_true h.1
    have ih := leNat_lt bs h.2
    rw [List.length_cons, leNat, bval, show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, Nat.pow_add]
    simp only [Nat.reducePow]
    omega

theorem leBytes_len : ∀ (m n : Nat), (leBytes m n).length = m
  | 0, _ => rfl
  | m + 1, n => by simp [leBytes, leBytes_len m]

theorem leBytes_all : ∀ (m n : Nat), (leBytes m n).all (fun b => decide (bval b < 256)) = true
  | 0, _ => rfl
  | m + 1, n => by
    have := leBytes_all m (n / 256)
    rw [leBytes, List.all_cons, this, Bool.and_true]
    exact decide_eq_true (Nat.mod_lt _ (by decide))

theorem inv_ibytes_eq (N : Nat) (bs : List byte) (hN : N % 8 = 0) : «$inv_ibytes_» N bs = invIB N bs := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 8 * m := ⟨N / 8, by omega⟩
  unfold «$inv_ibytes_» invIB
  by_cases hc : 8 * bs.length = 8 * m ∧ bs.all (fun b => decide (bval b < 256)) = true
  · rw [if_pos hc]
    have hm : bs.length = m := by omega
    have hz : ∃ i : iN (8 * m), iN.wf (8 * m) i ∧ «$ibytes_» (8 * m) i = bs :=
      ⟨.«%» (leNat bs), (uwf_iff _ _).2 (hm ▸ leNat_lt bs hc.2),
       by simp only [«$ibytes_», uval, le_bits]; rw [← hm]; exact leBytes_leNat bs hc.2⟩
    rw [dif_pos hz]
    congr 1
    obtain ⟨hw, he⟩ := Classical.choose_spec hz
    revert hw he
    generalize Classical.choose hz = z
    intro hw he
    cases z with
    | «%» i =>
      have hi := (uwf_iff _ _).1 hw
      simp only [«$ibytes_», uval, le_bits] at he
      have := congrArg leNat he
      rw [leNat_leBytes, Nat.mod_eq_of_lt hi] at this
      rw [this]
  · rw [if_neg hc, dif_neg]
    rintro ⟨⟨i⟩, _, he⟩
    simp only [«$ibytes_», uval, le_bits] at he
    apply hc
    subst he
    exact ⟨by rw [leBytes_len], leBytes_all m i⟩

end Jeongbon.Decode
