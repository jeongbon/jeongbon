import CartEx.Spec
import CartEx.Link
import Jeongbon.Tool.Export

/-! # cart 모듈의 최종 정리: 사람이 쓰는 것은 명세의 상태와 메모리의 관계 `J`와 표현 함수의 셈뿐이다 -/

set_option linter.unusedSectionVars false

namespace CartEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool

/-- 품목 목록이 메모리에 놓이는 꼴 -/
def flat (l : List (Nat × Nat)) : List Nat := l.flatMap fun i => [i.1, i.2]
@[jb_norm] theorem flat_nil : flat [] = [] := rfl
@[jb_norm] theorem flat_snoc (l : List (Nat × Nat)) (x y : Nat) : flat (l ++ [(x, y)]) = flat l ++ [x, y] := by simp [flat]

/-- 문장의 바이트 -/
abbrev TX : List Nat := TEXT.toUTF8.toList.map (·.toNat)

/-- 명세의 상태와 메모리의 관계: 정적 `Vec` 둘과 문장 -/
def J (a : St) (s : store) : Prop :=
  VecS H F m s 1048620 8 a.items.length (own (sld32 s m x0 1048632) 4 (sld32 s m x0 1048636) []) G ∧
  VecS H F m s 1048632 4 a.nums.length (own (sld32 s m x0 1048620) 8 (sld32 s m x0 1048624) []) G ∧
  wds s m (sld32 s m x0 1048624) (2 * a.items.length) = flat a.items ∧
  wds s m (sld32 s m x0 1048636) a.nums.length = a.nums ∧
  txt s m 1048576 43 = TX

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- `total`의 합과 명세의 합 -/
theorem tot_eq' {s : store} {p : Nat} : ∀ (n : Nat) (l : List (Nat × Nat)), l.length = n → wds s m p (2 * n) = flat l →
    tot s m p n = (l.map fun i => i.1 * i.2).sum
  | 0, l, hl, _ => by obtain rfl := List.eq_nil_of_length_eq_zero hl; rfl
  | n + 1, l, hl, h => by
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat l).resolve_left (by rintro rfl; cases hl)
    rw [List.concat_eq_append] at hl h ⊢
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_right_cancel_iff] at hl
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, wds_succ, wds_succ, List.append_assoc, flat_snoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h2
    rw [show p + 4 * (2 * n) = p + 8 * n by omega, show p + 4 * (2 * n + 1) = p + 8 * n + 4 by omega] at h2
    rw [tot, tot_eq' n l hl h1, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ← h2.1, ← h2.2]
    rw [Nat.mul_comm]
@[jb_norm] theorem tot_eq {s : store} {p : Nat} {l : List (Nat × Nat)} (h : wds s m p (2 * l.length) = flat l) :
    tot s m p l.length = (l.map fun i => i.1 * i.2).sum := tot_eq' _ l rfl h

/-- `count_byte`의 셈과 명세의 셈 -/
@[jb_norm] theorem cnt_eq {s : store} {p b : Nat} : ∀ {k}, cnt s m p b k = (txt s m p k).count b
  | 0 => rfl
  | k + 1 => by
    rw [cnt, cnt_eq]; unfold txt; rw [List.range_succ, List.map_append, List.count_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, b01, beq_iff_eq]
    by_cases h : b = sld 1 s m x0 (p + k) <;> simp [h, eq_comm]
@[jb_norm] theorem cnt_mod (b : Nat) : TX.count b % 2 ^ 32 = TX.count b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt List.count_le_length (of_decide_eq_true (by kernel_rfl)))

end

jb_module CartEx

end CartEx
