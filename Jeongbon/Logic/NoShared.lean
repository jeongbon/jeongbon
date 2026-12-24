import Jeongbon.Logic.Assemble

/-!
# 공유 메모리가 없는 저장소 (무신뢰)

공유 메모리가 없으면 스냅숏과 커밋은 저장소를 바꾸지 않고, 스레드 스텝은 위치 있는 메모리 동작을
내지 않는다. 그래서 레이스가 없다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

def NoShared (s : store) : Prop := ∀ mi ∈ s.MEMS, isShared mi = false

theorem withSnap_of {s : store} (h : NoShared s) (ρ : Snap) : withSnap s ρ = s := by
  unfold withSnap
  have : s.MEMS.mapIdx (fun a mi => if isShared mi then { mi with BYTES := ρ a } else mi) = s.MEMS := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx]
    rw [h _ (List.getElem_mem _)]; rfl
  rw [this]

theorem commit_of {old s' : store} (h : NoShared s') (acts : List Relaxed.Act) : commit old s' acts = s' := by
  unfold commit
  have : s'.MEMS.mapIdx (fun a mi => if isShared mi then
      { mi with BYTES := List.replicate (lenAfter old acts a) (.«%» 0) } else mi) = s'.MEMS := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx]
    rw [h _ (List.getElem_mem _)]; rfl
  rw [this]

theorem sharedAddr_of {s : store} (h : NoShared s) (g : frame) (x : memidx) : sharedAddr s g x = none := by
  unfold sharedAddr
  split
  · rename_i a _
    cases hm : s.MEMS[a]? with
    | none => simp
    | some mi => simp [h mi (List.mem_of_getElem? hm)]
  · rfl

theorem memActs_of {sρ s' : store} (h : NoShared sρ) (g : frame) (vs : List instr) (failed : Prop)
    (i : instr) : ∀ a ∈ memActs sρ s' g vs failed i, loc? a = none := by
  have ha : ∀ x ao pos N k int seq, acc sρ s' g vs x ao pos N k int seq = [] := by
    intro x ao pos N k int seq; unfold acc; rw [sharedAddr_of h]
  have hl : ∀ x o, lenActs sρ g x o = [] := by intro x o; unfold lenActs; rw [sharedAddr_of h]
  cases i <;> simp [memActs, ha, hl, sharedAddr_of h, loc?]

theorem initActs_of {old new : store} (h : NoShared new) : initActs old new = [] := by
  unfold initActs
  simp only [List.flatMap_eq_nil_iff]
  intro a _
  cases hm : new.MEMS[a]? with
  | none => rfl
  | some mi => simp [h mi (List.mem_of_getElem? hm)]

/-- 위치 있는 동작을 내지 않는 스텝은 레이스가 없다. -/
theorem noRace_noLoc {acts : Nat → Option (Actor × WAct)} {n : Nat} {α : Actor} {x : WAct}
    (h : ∀ a ∈ x.mem, loc? a = none) : NoRaceAt (upd acts n (some (α, x))) n := by
  intro r j hr
  obtain ⟨-, eI, eJ, a, b, -, hJ, -, hb, -⟩ := hr
  simp [trace, upd] at hJ
  subst hJ
  simp only [actAt] at hb
  have := List.find?_some hb
  have hm := List.mem_of_find?_eq_some hb
  simp [h b hm] at this

end Jeongbon.Logic.Conc
