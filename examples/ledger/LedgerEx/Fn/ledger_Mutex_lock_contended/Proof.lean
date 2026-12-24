import LedgerEx.Fn.ledger_Mutex_lock_contended.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.ledger_Mutex_lock_contended
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

/-- 지역 변수 셋 -/
abbrev Lc (m : moduleinst) (a b c : Nat) : frame := ⟨[some (.CONST .I32 (uN.«%» a)), some (.CONST .I32 (uN.«%» b)), some (.CONST .I32 (uN.«%» c))], m⟩

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb d : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock0 K busy m)
    {kp Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : Fits E d ledger.depth) (hd : 1 ≤ d) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S (Lc m 0 0 0)))
    (h : lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb true [] c r S fun c' r' S' vs => TW ledger I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW ledger I K busy kp Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 (Lc m 0 0 0) [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hR, hEv, hk⟩ := h
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  unfold body; simp only [hm0]
  tw_go
  tw_land
  trace_state
  sorry

end LedgerEx.Fn.ledger_Mutex_lock_contended
