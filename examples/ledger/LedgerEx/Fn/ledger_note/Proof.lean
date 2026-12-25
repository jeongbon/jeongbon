import LedgerEx.Fn.ledger_note.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.ledger_note
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb d : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock1 K busy)
    {kp Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E d ledger.depth) (hd : 1 ≤ d) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : noteC m Fs cb [] c r S fun c' r' S' vs => TW ledger I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW ledger I K busy kp Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hR, hEv, hk⟩ := h
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_lock L
  · intro S1 s hz1 hV hO hl1 hsh1 _
    rw [hlen] at hl1
    obtain ⟨hkn', πy', πs', πD', htok', hdb'⟩ := hR.lock L s
    tw_go
    tw_land
    tw_unlock L to s
    intro S2 hz2 hV2 hO2 hl2 hsh2
    tw_go
    tw_end
    rw [show ((r.lock D1 s 1 false).unlock D1 (r.lock D1 s 1 false).st 1 false) = r from hR.back s r.st]
    refine hk S2 (hEv.virt (virt_trans hV (virt_trans (virt_smemSet hmem hsh1) hV2)) (store_of_wf hz2)) ?_
    refine hO.comp (D' := D1) (.comp (sameOut_smemSet hmem ?_ ?_ ?_) hO2 (by simp)) fun _ h => h
    · rw [leb_length, hl1]; decide
    · rw [leb_length]; decide
    · rw [leb_length]; intro i h1 h2; simp only [rng_iff]; exact ⟨trivial, h1, h2⟩
  · intro S1 w hw0 hwl hz1 hV hl1
    tw_open
    wpe
    exact ⟨rfl, rfl⟩

end LedgerEx.Fn.ledger_note
