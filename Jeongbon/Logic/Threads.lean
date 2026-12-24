import Jeongbon.Trusted.Wasm.Sem

/-!
# 스레드 전이의 정리 (무신뢰, design.md 8.2 "스레드 전이")

공유 메모리가 없는 저장소에서는 스레드 스텝이 IL `Step` 그대로다:
스냅숏을 넣어도 저장소가 같고, 스텝 뒤 저장소를 고치지 않으며, 메모리 동작은 `fence` 말고는 없다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 저장소에 공유 메모리가 없다 -/
def NoShared (s : store) : Prop := ∀ mi ∈ s.MEMS, isShared mi = false

theorem mapIdx_id {α : Type} (l : List α) (f : Nat → α → α) (h : ∀ i x, x ∈ l → f i x = x) :
    l.mapIdx f = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  exact h i _ (List.getElem_mem _)

theorem withSnap_noShared {s : store} (h : NoShared s) (ρ : Snap) : withSnap s ρ = s := by
  have : s.MEMS.mapIdx (fun a mi => if isShared mi then { mi with BYTES := ρ a } else mi) = s.MEMS :=
    mapIdx_id _ _ fun _ mi hm => by simp [h mi hm]
  simp only [withSnap, this]

theorem commit_noShared {old s' : store} (h : NoShared s') (acts : List Relaxed.Act) :
    commit old s' acts = s' := by
  have : s'.MEMS.mapIdx (fun a mi =>
      if isShared mi then { mi with BYTES := List.replicate (lenAfter old acts a) (.«%» 0) } else mi)
      = s'.MEMS :=
    mapIdx_id _ _ fun _ mi hm => by simp [h mi hm]
  simp only [commit, this]

theorem sharedAddr_noShared {s : store} (h : NoShared s) (g : frame) (x : memidx) :
    sharedAddr s g x = none := by
  unfold sharedAddr
  split
  · next a _ =>
    have : (s.MEMS[a]?).any isShared = false := by
      cases hm : s.MEMS[a]? with
      | none => rfl
      | some mi => simpa using h mi (List.mem_of_getElem? hm)
    simp [this]
  · rfl

/-- 공유 메모리가 없으면 메모리 동작은 `fence`의 `FENCE`뿐이다. -/
theorem memActs_noShared {sρ s' : store} (h : NoShared sρ) (g : frame) (vs : List instr)
    (failed : Prop) (i : instr) :
    memActs sρ s' g vs failed i = [] ∨ memActs sρ s' g vs failed i = [.FENCE] := by
  have hs := sharedAddr_noShared h g
  cases i <;> simp [memActs, acc, lenActs, hs]

end Jeongbon.Logic
