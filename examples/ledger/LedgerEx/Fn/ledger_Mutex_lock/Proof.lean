import LedgerEx.Fn.ledger_Mutex_lock.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.ledger_Mutex_lock
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock0 K busy m)
    {k : Nat} (hf : ι.f 0 = .«%» k) (hkw : k < 2 ^ 32) (hc : m.FUNCS[k]? = some 2) (T : ThrFn ledger I K busy Fs 2 0 1 (lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb))
    {kp Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E 2 ledger.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb true [] c r S fun c' r' S' vs => TW ledger I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW ledger I K busy kp Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hR, hEv, hk⟩ := h
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  unfold body; simp only [hm0, hf]
  tw_go
  tw_land
  tw_atom L
  case got =>
    intro _ S1 s hz1 hV hO hl1 hsh1 hinv
    simp only [↓reduceIte]
    rw [pay_nil (show (r.lock D0 s 0).debt = [] from hdb)]
    tw_go
    tw_end
    exact hk S1 s (hEv.virt hV (store_of_wf hz1)) hV hO hinv
  case held =>
    intro S1 w hw0 hwl hz1 hV hO hl1 hsh1
    simp only [hw0, ↓reduceIte]
    refine ⟨hw0, id, nx_go ?_⟩
    rw [pay_nil hdb]
    tw_go
    tw_land
    tw_call
    refine ⟨rfl, rfl, hR, hEv.virt hV (store_of_wf hz1), fun S2 s hEv2 hV2 hO2 hinv => ?_⟩
    have hz2 := wf_at hz1 hEv2.wf
    tw_go
    tw_end
    exact hk S2 s hEv2 (virt_trans hV hV2) (sameOut_trans hO hO2) hinv

end LedgerEx.Fn.ledger_Mutex_lock
