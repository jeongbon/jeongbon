import LedgerEx.Fn.ledger_Mutex_unlock.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.ledger_Mutex_unlock
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb d : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock0 K busy m)
    {kp Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E d ledger.depth) (hd : 1 ≤ d) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : unlockC (Env m Fs) y0 D0 (Inv0 m) 0 cb true [] c r S fun c' r' S' vs => TW ledger I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW ledger I K busy kp Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, s, s', st', hR, hEv, hlin, hInv, hk⟩ := h
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  obtain ⟨hkn, πy, πs, πD, htok, hdb⟩ := id hR
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_unlock L to s'
  case ok =>
    intro S1 w hw0 hwl hz1 hV hO hl1 hsh1
    rw [hlen] at hl1
    have hk := hk S1 (hEv.virt hV (store_of_wf hz1)) hV hO
    by_cases h2 : w = 2
    · subst h2
      rw [due_pos rfl]
      tw_go
      tw_land
      tw_wake_pay 0
      intro j hj
      tw_go
      tw_end
      rw [payR_back (r := r.unlock D0 st' 0) hdb]
      exact hk
    · rw [due_neg h2]
      tw_go
      tw_end
      exact hk

end LedgerEx.Fn.ledger_Mutex_unlock
