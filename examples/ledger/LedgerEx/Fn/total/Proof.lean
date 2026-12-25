import LedgerEx.Fn.total.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.total
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock0 K busy m)
    {k0 k1 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1) (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32)
    (hc0 : m.FUNCS[k0]? = some 3) (hc1 : m.FUNCS[k1]? = some 4)
    (T0 : ThrFn ledger I K busy Fs 3 0 2 (lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb))
    (T1 : ThrFn ledger I K busy Fs 4 0 1 (unlockC (Env m Fs) y0 D0 (Inv0 m) 0 cb))
    {r} {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (.CONST .I32 (uN.«%» 0))], m⟩))
    (hR : Rdy r y0 D0 0 cb) (hho : r.hold = []) (hst : r.st = .pend "total" []) (hEv : Env m Fs S) :
    TW ledger I K busy True (CPost ledger Unit) none r (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (.CONST .I32 (uN.«%» 0))], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 ledger.depth := .nil (Nat.le_refl _)
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  have hho' : (0 :: r.hold).erase 0 = [] := by rw [hho]; rfl
  unfold body; simp only [hm0, hf0', hf1']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hR, hEv, fun S1 s hE1 hV1 hO1 hinv => ?_⟩
  obtain ⟨hw1, -, hsh1, hlen1, hfs1⟩ := id hE1
  tw_ret hw1
  obtain ⟨hkn', πy', πs', πD', htok', hdb'⟩ := hR.lock L s
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, s, s, .done [i32v s], hR.lock L s, hE1, ?_, hinv, fun S2 hE2 _ _ => ?_⟩
  · rw [if_pos rfl]
    show Lin ledger s s r.st _
    rw [hst]
    exact lin_ret rfl rfl
  tw_ret hE2.wf
  tw_go
  tw_end
  refine tw_done ⟨.«%;%» hE2.wf hf0, hho', hR.debt, _, rfl, .inl ?_⟩
  show CallSt.done [i32v s] = _
  rw [← hinv]; rfl

end LedgerEx.Fn.total
