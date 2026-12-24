import Jeongbon.Logic.LenShape

/-!
# 데이터 동작의 경계 모양 (무신뢰, design.md 8.6 `memory.grow` 근거)

의미론의 모든 스텝에서, 사건의 공유 메모리 데이터 동작마다 같은 사건에 그 메모리의 길이 동작이 있고,
데이터 범위는 그 길이 값 아래에 있다(`step_bounded`). 길이 값은 읽기면 읽은 값, 초기화 쓰기면 쓴 값,
읽기-수정-쓰기(`memory.grow`)면 새 값이다. `Logic/Grow.lean`의 `fresh_of_len`이 쓰는 `hData`의 근거다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Relaxed

/-- 길이 동작의 경계 값 -/
def lenBnd : Act → Nat
  | .RD _ _ (.val l) _ => l
  | .WR _ _ (.val l) _ => l
  | .RMW _ _ (.val l) => l
  | _ => 0

/-- 동작 목록의 경계 모양 -/
def Bounded (xs : List Act) : Prop :=
  ∀ x ∈ xs, ∀ a off, isQueue x = false → loc? x = some ⟨⟨a, .DATA⟩, off⟩ →
    ∃ y ∈ xs, loc? y = some (lenLoc a) ∧ ∀ k ∈ range x, k < lenBnd y

theorem littleEndian_length : ∀ ds : List bit, (littleEndian ds).length = ds.length / 8
  | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: ds => by
    simp only [littleEndian, List.length_append, List.length_cons, List.length_nil]
    rw [littleEndian_length ds]; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => by simp [littleEndian]

theorem ibytes_length (N : Nat) (i : iN N) : («$ibytes_» N i).length = N / 8 := by
  simp [«$ibytes_», littleEndian_length, bitsOf]

theorem bounded_append {xs ys : List Act} (h1 : Bounded xs) (h2 : Bounded ys) : Bounded (xs ++ ys) := by
  intro x hx a off hq hl
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, h⟩ := h1 x hx a off hq hl; exact ⟨y, List.mem_append_left _ hy, h⟩
  · obtain ⟨y, hy, h⟩ := h2 x hx a off hq hl; exact ⟨y, List.mem_append_right _ hy, h⟩

/-- 데이터 동작이 없는 목록 -/
theorem bounded_noData {xs : List Act}
    (h : ∀ x ∈ xs, isQueue x = true ∨ ∀ a off, loc? x ≠ some ⟨⟨a, .DATA⟩, off⟩) : Bounded xs := by
  intro x hx a off hq hl
  rcases h x hx with h | h
  · rw [h] at hq; cases hq
  · exact absurd hl (h a off)

theorem range_le {x : Act} {l : Loc} (hl : loc? x = some l) {k : Nat} (hk : k ∈ range x) :
    l.off ≤ k ∧ k < l.off + max (read x).length (write x).length := by
  unfold range at hk; rw [hl] at hk
  simp [List.mem_range'_1] at hk; omega

/-- 길이 동작 하나와 데이터 동작 하나 -/
theorem bounded_two {y x : Act} {a off : Nat} (hy : loc? y = some (lenLoc a))
    (hx : loc? x = some (dataLoc a off))
    (hb : max (read x).length (write x).length = 0 ∨ off + max (read x).length (write x).length ≤ lenBnd y) :
    Bounded [y, x] := by
  intro z hz a' off' hq hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · rw [hy] at hl; simp [lenLoc] at hl
  · rw [hx] at hl; simp [dataLoc] at hl; obtain ⟨rfl, rfl⟩ := hl
    refine ⟨y, by simp, hy, fun k hk => ?_⟩
    have := range_le hx hk; simp [dataLoc] at this; omega

theorem bounded_lenOnly {y : Act} {a : Nat} (hy : loc? y = some (lenLoc a)) : Bounded [y] :=
  bounded_noData fun x hx => by
    simp at hx; subst hx; right; intro a' off'; rw [hy]; simp [lenLoc]

theorem bounded_accActs (sρ s' : store) (a ea nb : Nat) (k : Kind) (nt al : Bool) :
    Bounded (accActs sρ s' a ea nb k nt al) := by
  simp only [accActs]
  by_cases hc : ea + nb ≤ (bytesOf sρ a).length ∧ al = true
  · rw [if_pos hc]
    have hl : loc? (lenRd a (bytesOf sρ a).length) = some (lenLoc a) := by simp [lenRd, loc?]
    cases k with
    | rd o => exact bounded_two (off := ea) hl (by simp [loc?]) (by
        simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv, slice]; omega)
    | wr o => exact bounded_two (off := ea) hl (by simp [loc?]) (by
        simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv, slice]; omega)
    | rmw => exact bounded_two (off := ea) hl (by simp [loc?]) (by
        simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv, slice]; omega)
  · rw [if_neg hc]; exact bounded_lenOnly (a := a) (by simp [lenRd, loc?])

theorem bounded_lenActs (sρ : store) (g : frame) (x : memidx) (o : Ord) : Bounded (lenActs sρ g x o) := by
  unfold lenActs; split
  · rename_i a _; exact bounded_lenOnly (a := a) (by simp [loc?])
  · apply bounded_noData; simp

theorem bounded_acc (sρ s' : store) (g : frame) (vs : List instr) (x : memidx) (ao : memarg) (pos N : Nat)
    (k : Kind) (int seq : Bool) : Bounded (acc sρ s' g vs x ao pos N k int seq) := by
  unfold acc; split
  · exact bounded_accActs _ _ _ _ _ _ _ _
  · exact bounded_noData (by simp)

theorem bounded_memActs (sρ s' : store) (g : frame) (vs : List instr) (failed : Prop) (i : instr) :
    Bounded (memActs sρ s' g vs failed i) := by
  unfold memActs
  split
  all_goals first
    | exact bounded_acc _ _ _ _ _ _ _ _ _ _ _
    | exact bounded_lenActs _ _ _ _
    | (apply bounded_append (bounded_lenActs _ _ _ _)
       split
       · apply bounded_noData; simp
       · exact bounded_lenActs _ _ _ _
       done)
    | (apply bounded_noData; simp [isQueue, loc?]; done)
    | skip
  -- memory.grow
  split
  · rename_i a _
    split
    · apply bounded_lenOnly (a := a); simp [loc?]
    · apply bounded_two (a := a) (off := (bytesOf sρ a).length)
      · simp [loc?]
      · simp [loc?]
      simp [lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv, slice]; omega
  · apply bounded_noData; simp

theorem bounded_sharedAccess {s : store} {x : Access} {acts : List Act} {s' : store}
    (h : SharedAccess s x acts s') : Bounded acts := by
  cases x <;> simp only [SharedAccess] at h
  · obtain ⟨_, _, _, l, hl, rfl⟩ := h
    apply bounded_two (off := _) rfl rfl
    simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv]; omega
  · obtain ⟨_, _, _, l, hl, rfl⟩ := h
    apply bounded_two (off := _) rfl rfl
    simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv]; omega
  · obtain ⟨mi, l, _, _, h⟩ := h
    split at h
    · obtain ⟨mi', _, rfl, _⟩ := h
      apply bounded_two (off := l) rfl rfl
      simp [lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv]; omega
    · obtain ⟨rfl, _⟩ := h
      exact bounded_lenOnly rfl
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := h; exact bounded_lenOnly rfl)
    | exact h.elim

theorem bounded_flatMap {β : Type} {L : List β} {f : β → List Act} (h : ∀ b ∈ L, Bounded (f b)) :
    Bounded (L.flatMap f) := by
  intro x hx a off hq hl
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, hy, h1⟩ := h b hb x hxb a off hq hl
  exact ⟨y, List.mem_flatMap.mpr ⟨b, hb, hy⟩, h1⟩

theorem bounded_initActs (old new : store) : Bounded (initActs old new) := by
  unfold initActs
  apply bounded_flatMap
  intro a _
  split
  · split
    · apply bounded_two (a := a) (off := 0) rfl rfl
      simp [lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv]
    · apply bounded_noData; simp
  · apply bounded_noData; simp

/-- **의미론의 모든 스텝의 데이터 동작은 같은 사건의 길이 값 아래에 있다** -/
theorem step_bounded {I : Impl} {eb : EngineBounds} {c c' : Cfg} {α : Actor} {x : WAct}
    (h : WStep I eb c α x c') : Bounded x.mem := by
  cases h
  all_goals first
    | (apply bounded_noData; simp [isQueue, loc?]; done)
    | exact bounded_initActs _ _
    | (rename_i hm; subst hm; exact bounded_memActs _ _ _ _ _ _)
    | exact bounded_sharedAccess (by assumption)
    | exact bounded_lenOnly rfl
    | skip
  · exact bounded_append (xs := [_]) (bounded_lenOnly rfl) (bounded_noData (by simp [isQueue]))
  · refine bounded_append (xs := [_, _]) (bounded_two rfl rfl ?_) (bounded_noData (by simp [isQueue]))
    simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv, ibytes_length]; omega
  · refine bounded_two rfl rfl ?_
    simp [lenRd, lenBnd, Relaxed.read, Relaxed.write, StoreVal.elems, bsv]; omega

end Jeongbon.Logic.Conc
