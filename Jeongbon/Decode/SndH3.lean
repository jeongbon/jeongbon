import Jeongbon.Decode.Hand3
import Jeongbon.Decode.SndG3

/-! # 이름 파서(Hand3)의 건전성 -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

theorem snd_Bname {f : Nat} {s : List Nat} {v : name} {r : List Nat} (h : pname f s = some (v, r)) (hs : AllB s) :
    name.wf v ∧ ∃ b, s = b ++ r ∧ Bname b v := by
  unfold pname at h
  split at h
  · rename_i bs s1 e1
    obtain ⟨wb, b, rfl, d⟩ := snd_list' (fun h hs => snd_byteF' h hs) e1 hs
    split at h
    · rename_i cs hu
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hok, hb⟩ := hc
        have he := utf8_of_ok hok
        rw [hb, ← bval_inj rfl] at he
        have hlen := Blist_lwf d
        cases hlen with | «%» hl =>
        have wc : ∀ ch ∈ cs, char.wf ch := by
          intro ch hch
          have := List.all_eq_true.mp hok ch hch
          cases ch with | «%» n =>
          simp only [cval, charOk, Bool.or_eq_true, Bool.and_eq_true] at this
          refine char.wf.«%» ?_
          rcases this with h1 | ⟨h1, h2⟩
          · have := of_decide_eq_true h1; simp; omega
          · have := of_decide_eq_true h1; have := of_decide_eq_true h2; simp; omega
        have hw : name.wf (name.«%» cs) := name.wf.«%» wc (by simp [he]; simpa using hl)
        exact ⟨hw, b, rfl, Bname.prod0 hw wb d (by simp [he])⟩
      · cases h
    · cases h
  · cases h

end Jeongbon.Decode
