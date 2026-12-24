import Jeongbon.Logic.Lift

/-!
# 공유 메모리 접근 규칙의 틀 (무신뢰, design.md 8.6·8.8)

`memActs`의 load·store·원자 접근은 모두 `accActs`(길이 읽기 하나 + 데이터 동작 하나)다.
- `actAt_accActs`: 데이터 영역의 동작은 그 메모리의 `[ea, ea + nb)` 안에 있다.
- `acc_own`: 주인이 그 범위를 쥐면(쓰기면 온전히) 접근 규율(`StepA.acc`)의 첫 갈래가 선다.
- `acc_inv`: 원자 접근의 범위가 아는 불변식 위치와 꼭 같으면 둘째 갈래가 선다.
명령어별 규칙은 이 둘 가운데 하나를 고르고, 값 갱신을 `StepW`에 채우는 것뿐이다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-- 접근 종류의 순서 -/
def kindOrd : Kind → Ord
  | .rd o => o
  | .wr o => o
  | .rmw => .SEQCST

theorem actAt_accActs {sρ s' : store} {a ea nb : Nat} {k : Kind} {nt al : Bool} {e : Relaxed.Event}
    (he : e.acts = accActs sρ s' a ea nb k nt al) {a' : Nat} {x0 : Act}
    (h : actAt (dataReg a') e = some x0) :
    a' = a ∧ loc? x0 = some (dataLoc a ea) ∧ (read x0).length ≤ nb ∧ (write x0).length ≤ nb ∧
      ord? x0 = some (kindOrd k) := by
  unfold actAt at h
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  rw [he] at hm
  unfold accActs at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · simp [lenRd, isQueue, loc?, lenLoc, dataReg] at hp
  · split at hm
    · cases k <;> simp at hm <;> subst hm <;>
        simp [isQueue, loc?, dataLoc, dataReg] at hp <;>
        refine ⟨hp.symm, rfl, ?_⟩ <;>
        simp [Relaxed.read, Relaxed.write, StoreVal.elems, bsv, slice, kindOrd, ord?] <;> omega
    · simp at hm

theorem range_acc {x0 : Act} {a ea nb : Nat} (hl : loc? x0 = some (dataLoc a ea))
    (hr : (read x0).length ≤ nb) (hw : (write x0).length ≤ nb) {k : Nat} (hk : k ∈ range x0) :
    ea ≤ k ∧ k < ea + nb := by
  unfold range at hk
  rw [hl] at hk
  simp [dataLoc, List.mem_range'_1] at hk
  omega

section

variable {G : Type} {acts : Nat → Option (Actor × WAct)} {n t : Nat}
  {rs : Option Nat → OwnR G} {W : World G}

/-- **자기 권한 안의 접근** -/
theorem acc_own {sρ s' : store} {a ea nb : Nat} {k : Kind} {nt al : Bool} {e : Relaxed.Event}
    (he : e.acts = accActs sρ s' a ea nb k nt al) {q : Rat}
    (hown : ∀ i, ea ≤ i → i < ea + nb → ∃ v, (rs (some t)).heap (a, i) = .own q v)
    (hq : (∃ o, k = .wr o) ∨ k = .rmw → q = 1) :
    ∀ a' x0 i, actAt (dataReg a') e = some x0 → i ∈ range x0 → ord? x0 ≠ some .INIT →
      (∃ q v, (rs (some t)).heap (a', i) = .own q v ∧ (writing x0 → q = 1)) ∨
      (∃ ι y c, W.reg ι = some (y, c) ∧ (rs (some t)).know ι = some (y, c) ∧ y.a = a' ∧ ExactSC y x0) ∨
      Virgin acts n a' i := by
  intro a' x0 i hx hi _
  obtain ⟨rfl, hl, hr, hw, _⟩ := actAt_accActs he hx
  obtain ⟨h1, h2⟩ := range_acc hl hr hw hi
  obtain ⟨v, hv⟩ := hown i h1 h2
  refine .inl ⟨q, v, hv, fun hwr => hq ?_⟩
  -- 쓰는 동작은 쓰기나 읽기-수정-쓰기에서만 나온다
  have hm := List.mem_of_find?_eq_some hx
  rw [he] at hm
  unfold accActs at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · simp [writing, Relaxed.write, lenRd] at hwr
  · split at hm
    · cases k with
      | rd o => simp at hm; subst hm; simp [writing, Relaxed.write] at hwr
      | wr o => exact .inl ⟨o, rfl⟩
      | rmw => exact .inr rfl
    · simp at hm

/-- **불변식 위치의 원자 접근** -/
theorem acc_inv {sρ s' : store} {a ea nb : Nat} {k : Kind} {nt al : Bool} {e : Relaxed.Event}
    (he : e.acts = accActs sρ s' a ea nb k nt al) {ι c : Nat} {y : ILoc}
    (hreg : W.reg ι = some (y, c)) (hkn : (rs (some t)).know ι = some (y, c))
    (hy : y = ⟨a, ea, nb⟩) (hsc : kindOrd k = .SEQCST)
    (hexact : ∀ x0, actAt (dataReg a) e = some x0 → max (read x0).length (write x0).length = nb) :
    ∀ a' x0 i, actAt (dataReg a') e = some x0 → i ∈ range x0 → ord? x0 ≠ some .INIT →
      (∃ q v, (rs (some t)).heap (a', i) = .own q v ∧ (writing x0 → q = 1)) ∨
      (∃ ι y c, W.reg ι = some (y, c) ∧ (rs (some t)).know ι = some (y, c) ∧ y.a = a' ∧ ExactSC y x0) ∨
      Virgin acts n a' i := by
  intro a' x0 i hx _ _
  obtain ⟨rfl, hl, -, -, ho⟩ := actAt_accActs he hx
  refine .inr (.inl ⟨ι, y, c, hreg, hkn, by subst hy; rfl, ⟨by rw [ho, hsc], ?_⟩⟩)
  subst hy
  unfold range; rw [hl, hexact x0 hx]; rfl

end

end Jeongbon.Logic.Conc
