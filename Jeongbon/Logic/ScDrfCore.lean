import Jeongbon.Logic.ScDrf

/-!
# SC-DRF 증명의 핵심 보조정리 (design.md 8.6)

읽기 `R`이 바이트 `k`를 쓰기 `W`에서 읽고(`readsfrom`), `L`이 `R` 앞에서 `k`를 마지막으로 쓴
쓰기라 하자. `L`과 `W`가 모두 `R`에 hb로 이어지거나 `R`과 동기이고, `W`가 `L`보다 앞이면 `W`와 `L`도
hb로 이어지거나 동기이면, `W = L`이다. 공식 공리 `hbconsistent`와 `sclastvisible`만 쓴다.
-/

namespace Jeongbon.Wasm.Relaxed

theorem actAt_loc {r : Reg} {e : Event} {a : Act} (h : actAt r e = some a) : ∃ l, loc? a = some l := by
  unfold actAt at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  rcases hl : loc? a with _ | l
  · simp [hl] at this
  · exact ⟨l, rfl⟩

theorem mem_range_of_write {a : Act} {j v : Nat} (hl : ∃ l, loc? a = some l)
    (hj : (write a)[j]? = some v) : offset a + j ∈ range a := by
  obtain ⟨l, hl⟩ := hl
  have hlt : j < (write a).length := (List.getElem?_eq_some_iff.mp hj).1
  simp only [offset, range, hl, List.mem_range'_1]
  omega

theorem lift2_sync_trans {r : Reg} {e1 e2 e3 : Event}
    (h12 : lift2 r sync e1 e2) (h23 : lift2 r sync e2 e3) : lift2 r sync e1 e3 := by
  obtain ⟨a1, a2, h1, h2, s12, o1, _⟩ := h12
  obtain ⟨b2, b3, h2', h3, s23, _, o3⟩ := h23
  rw [h2] at h2'; cases h2'
  exact ⟨a1, b3, h1, h3, s12.trans s23, o1, o3⟩

/-- 핵심 보조정리 -/
theorem reads_last {hb : HB} {tr : Trace} {r : Reg} {p k : Nat} {eR eW eL : Event}
    (tinj : ∀ e1 e2, tr.mem e1 → tr.mem e2 → time e1 = time e2 → e1 = e2)
    (tprec : ∀ e1 e2, tr.mem e1 → tr.mem e2 → time e1 < time e2 → prectot tr e1 e2)
    (hbord : ∀ e1 e2, tr.mem e1 → tr.mem e2 → prechb hb e1 e2 → time e1 < time e2)
    (hR : tr.mem eR) (hW : writingIn tr r eW)
    (hv : valueconsistent r p k eR eW) (hc : hbconsistent hb tr r k eR eW)
    (hs : sclastvisible hb tr r eR eW)
    (hL : writingIn tr r eL) (hLk : lift r (fun a => k ∈ range a) eL) (hLR : time eL < time eR)
    (hlast : ∀ e, writingIn tr r e → lift r (fun a => k ∈ range a) e → time eL < time e →
      ¬ time e < time eR)
    (h1 : prechb hb eL eR ∨ lift2 r sync eL eR)
    (h2 : prechb hb eW eR ∨ lift2 r sync eW eR)
    (h3 : time eW < time eL → prechb hb eW eL ∨ lift2 r sync eW eL) :
    eW = eL := by
  obtain ⟨aR, aW, _, hAW, j, v, _, hj, _, hk⟩ := hv
  have hWk : lift r (fun a => k ∈ range a) eW := ⟨aW, hAW, hk ▸ mem_range_of_write (actAt_loc hAW) hj⟩
  have hWR : prechb hb eW eR := h2.elim id hc.2.1
  have tWR : time eW < time eR := hbord _ _ hW.1 hR hWR
  apply Classical.byContradiction; intro hWL
  have tWL : time eW < time eL := by
    rcases Nat.lt_trichotomy (time eW) (time eL) with h | h | h
    · exact h
    · exact absurd (tinj _ _ hW.1 hL.1 h) hWL
    · exact absurd tWR (hlast eW hW hWk h)
  have pWL := tprec _ _ hW.1 hL.1 tWL
  have pLR := tprec _ _ hL.1 hR hLR
  have hsl := hs eL hL hWR
  rcases h3 tWL with A | B
  · rcases h1 with h1 | h1
    · exact hc.2.2 eL hL A h1 hLk
    · exact hsl.2.1 A pLR h1
  · rcases h1 with h1 | h1
    · exact hsl.2.2 pWL h1 B
    · exact hsl.1 pWL pLR (lift2_sync_trans B h1) h1

end Jeongbon.Wasm.Relaxed
