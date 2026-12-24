import Jeongbon.Logic.Own

/-!
# 길이 영역 동작의 모양 (무신뢰, design.md 8.6)

의미론의 모든 스텝이 길이 필드(`LEN`)에 내는 동작은 초기화 쓰기, 비원자 길이 읽기, 또는 범위가 `[0]`인
순차 일관 동작(`memory.size`, 실패한 `memory.grow`의 읽기, `memory.grow`의 읽기-수정-쓰기)뿐이다.
그래서 길이 영역에서는 레이스가 나지 않는다(`noRace_of_cover`의 마지막 가정).
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

def LenOk (a : Act) : Prop :=
  isQueue a = false → ∀ l, loc? a = some l → l.reg.fld = .LEN → LenShape a ∧ l.off = 0

theorem lenOk_queue {a : Act} (h : isQueue a = true) : LenOk a := fun h' => by rw [h] at h'; cases h'

theorem lenOk_data {a : Act} (h : ∀ l, loc? a = some l → l.reg.fld = .DATA) : LenOk a := by
  intro _ l hl hf; have := h l hl; rw [hf] at this; cases this

theorem lenOk_lenRd (a n : Nat) : LenOk (lenRd a n) := fun _ l hl _ =>
  ⟨.inr (.inl ⟨_, _, _, rfl⟩), by simp only [lenRd, loc?, Option.some.injEq] at hl; subst hl; rfl⟩

theorem lenOk_rdLen (o : Ord) (ho : o = .UNORD ∨ o = .SEQCST) (a n : Nat) :
    LenOk (.RD o (lenLoc a) (.val n) false) := by
  intro _ l hl _
  have h0 : l.off = 0 := by simp only [loc?, Option.some.injEq] at hl; subst hl; rfl
  rcases ho with rfl | rfl
  · exact ⟨.inr (.inl ⟨_, _, _, rfl⟩), h0⟩
  · exact ⟨.inr (.inr ⟨rfl, by simp [range, loc?, Relaxed.read, Relaxed.write, StoreVal.elems, lenLoc]⟩), h0⟩

theorem lenOk_rmwLen (a n n' : Nat) : LenOk (.RMW (lenLoc a) (.val n) (.val n')) :=
  fun _ l hl _ => ⟨.inr (.inr ⟨rfl, by simp [range, loc?, Relaxed.read, Relaxed.write, StoreVal.elems, lenLoc]⟩),
    by simp only [loc?, Option.some.injEq] at hl; subst hl; rfl⟩

theorem lenOk_dataLoc {a : Act} {m i : Nat} (h : loc? a = some (dataLoc m i)) : LenOk a :=
  lenOk_data fun l hl => by rw [h] at hl; cases hl; rfl

theorem lenOk_initLen (a v : Nat) : LenOk (.WR .INIT (lenLoc a) (.val v) false) := fun _ l hl _ =>
  ⟨.inl rfl, by simp only [loc?, Option.some.injEq] at hl; subst hl; rfl⟩

theorem lenOk_noLoc {a : Act} (h : loc? a = none) : LenOk a := fun _ l hl => by rw [h] at hl; cases hl

theorem accActs_lenOk (sρ s' : store) (a ea nb : Nat) (k : Kind) (nt aligned : Bool) :
    ∀ x ∈ accActs sρ s' a ea nb k nt aligned, LenOk x := by
  intro x hx
  simp only [accActs, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lenOk_lenRd _ _
  · split at hx
    · simp only [List.mem_singleton] at hx; subst hx
      cases k <;> exact lenOk_dataLoc rfl
    · cases hx

theorem acc_lenOk (sρ s' : store) (g : frame) (vs : List instr) (x : memidx) (ao : memarg)
    (pos N : Nat) (k : Kind) (int seq : Bool) : ∀ y ∈ acc sρ s' g vs x ao pos N k int seq, LenOk y := by
  intro y hy
  unfold acc at hy
  split at hy
  · exact accActs_lenOk _ _ _ _ _ _ _ _ y hy
  · cases hy

theorem lenActs_lenOk (sρ : store) (g : frame) (x : memidx) (o : Ord) (ho : o = .UNORD ∨ o = .SEQCST) :
    ∀ y ∈ lenActs sρ g x o, LenOk y := by
  intro y hy
  unfold lenActs at hy
  split at hy
  · simp only [List.mem_singleton] at hy; subst hy; exact lenOk_rdLen o ho _ _
  · cases hy

theorem memActs_lenOk (sρ s' : store) (g : frame) (vs : List instr) (failed : Prop) (i : instr) :
    ∀ y ∈ memActs sρ s' g vs failed i, LenOk y := by
  intro y hy
  unfold memActs at hy
  split at hy <;> first
    | exact acc_lenOk _ _ _ _ _ _ _ _ _ _ _ y hy
    | exact lenActs_lenOk _ _ _ _ (by simp) y hy
    | (simp only [List.mem_singleton] at hy; subst hy; exact lenOk_noLoc rfl)
    | (cases hy)
    | skip
  · -- memory.grow
    split at hy
    · split at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact lenOk_rdLen _ (by simp) _ _
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact lenOk_rmwLen _ _ _
        · exact lenOk_dataLoc rfl
    · cases hy
  · -- memory.copy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · exact lenActs_lenOk _ _ _ _ (by simp) y hy
    · split at hy
      · cases hy
      · exact lenActs_lenOk _ _ _ _ (by simp) y hy

theorem initActs_lenOk (old new : store) : ∀ y ∈ initActs old new, LenOk y := by
  intro y hy
  simp only [initActs, List.mem_flatMap] at hy
  obtain ⟨a, _, hy⟩ := hy
  split at hy
  · split at hy
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact lenOk_initLen _ _
      · exact lenOk_dataLoc rfl
    · cases hy
  · cases hy

theorem sharedAccess_lenOk {s : store} {x : Access} {acts : List Act} {s' : store}
    (h : SharedAccess s x acts s') : ∀ y ∈ acts, LenOk y := by
  intro y hy
  cases x <;> simp only [SharedAccess] at h
  · obtain ⟨_, _, _, l, _, rfl⟩ := h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact lenOk_lenRd _ _
    · exact lenOk_dataLoc rfl
  · obtain ⟨_, _, _, l, _, rfl⟩ := h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact lenOk_lenRd _ _
    · exact lenOk_dataLoc rfl
  · obtain ⟨mi, l, _, _, h⟩ := h
    split at h
    · obtain ⟨mi', _, rfl, _⟩ := h
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact lenOk_rmwLen _ _ _
      · exact lenOk_dataLoc rfl
    · obtain ⟨rfl, _⟩ := h
      simp only [List.mem_singleton] at hy; subst hy; exact lenOk_rdLen _ (by simp) _ _
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := h; simp only [List.mem_singleton] at hy; subst hy;
       exact lenOk_rdLen _ (by simp) _ _)
    | exact h.elim

/-- 의미론의 모든 스텝의 길이 영역 동작은 `LenShape`다 -/
theorem step_lenOk {I : Impl} {eb : EngineBounds} {c c' : Cfg} {α : Actor} {x : WAct}
    (h : WStep I eb c α x c') : ∀ y ∈ x.mem, LenOk y := by
  cases h <;> simp only [List.not_mem_nil, false_implies, implies_true]
  · exact initActs_lenOk _ _
  · next acts _ _ hm => subst hm; exact memActs_lenOk _ _ _ _ _ _
  all_goals first
    | exact sharedAccess_lenOk (by assumption)
    | (intro y hy
       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
       repeat' rcases hy with rfl | hy
       all_goals first
         | exact lenOk_lenRd _ _
         | exact lenOk_queue rfl
         | exact lenOk_dataLoc rfl
         | (subst hy; first | exact lenOk_lenRd _ _ | exact lenOk_queue rfl | exact lenOk_dataLoc rfl))

theorem actAt_spec {r : Reg} {e : Relaxed.Event} {a : Act} (h : actAt r e = some a) :
    a ∈ e.acts ∧ isQueue a = false ∧ (loc? a).map (·.reg) = some r := by
  unfold actAt at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h1
  exact ⟨h2, h1.1, h1.2⟩

theorem trace_some {acts : Nat → Option (Actor × WAct)} {j : Nat} {e : Relaxed.Event}
    (h : trace acts j = some e) : ∃ y, acts j = some y ∧ e.acts = y.2.mem := by
  unfold trace at h
  cases hj : acts j with
  | none => rw [hj] at h; cases h
  | some y => rw [hj] at h; cases h; exact ⟨y, rfl, rfl⟩

/-- 기록의 모든 스텝이 의미론의 스텝이면 길이 영역 동작은 `LenShape`다 -/
theorem lenShape_of {acts : Nat → Option (Actor × WAct)} {n : Nat}
    (hs : ∀ j y, j ≤ n → acts j = some y → ∀ z ∈ y.2.mem, LenOk z) :
    ∀ j e r a, j ≤ n → trace acts j = some e → r.fld = .LEN → actAt r e = some a → LenShape a := by
  intro j e r a hj he hf ha
  obtain ⟨y, hy, hacts⟩ := trace_some he
  obtain ⟨hm, hq, hl⟩ := actAt_spec ha
  rw [hacts] at hm
  cases hla : loc? a with
  | none => rw [hla] at hl; cases hl
  | some l =>
    rw [hla] at hl; simp only [Option.map_some, Option.some.injEq] at hl
    exact (hs j y hj hy a hm hq l hla (by rw [hl]; exact hf)).1

/-- 기록의 모든 스텝이 의미론의 스텝이면 길이 영역 동작의 오프셋은 0이다 -/
theorem lenOff_of {acts : Nat → Option (Actor × WAct)} {n : Nat}
    (hs : ∀ j y, j ≤ n → acts j = some y → ∀ z ∈ y.2.mem, LenOk z) :
    ∀ j e r a, j ≤ n → trace acts j = some e → r.fld = .LEN → actAt r e = some a → offset a = 0 := by
  intro j e r a hj he hf ha
  obtain ⟨y, hy, hacts⟩ := trace_some he
  obtain ⟨hm, hq, hl⟩ := actAt_spec ha
  rw [hacts] at hm
  cases hla : loc? a with
  | none => rw [hla] at hl; cases hl
  | some l =>
    rw [hla] at hl; simp only [Option.map_some, Option.some.injEq] at hl
    have := (hs j y hj hy a hm hq l hla (by rw [hl]; exact hf)).2
    simp [offset, hla, this]

end Jeongbon.Logic.Conc
