import LedgerEx.Fn.add.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.add
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb a n : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (hn : n < 2 ^ 32) (L : Lock0 K busy m)
    {k0 k1 k2 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1) (hf2' : ι.f 2 = .«%» k2) (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hk2 : k2 < 2 ^ 32)
    (hc0 : m.FUNCS[k0]? = some 3) (hc1 : m.FUNCS[k1]? = some 1) (hc2 : m.FUNCS[k2]? = some 4)
    (T0 : ThrFn ledger I K busy Fs 3 0 2 (lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb)) (T1 : ThrFn ledger I K busy Fs 1 0 1 (noteC m Fs cb))
    (T2 : ThrFn ledger I K busy Fs 4 0 1 (unlockC (Env m Fs) y0 D0 (Inv0 m) 0 cb))
    {r} {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (.CONST .I32 (uN.«%» n))], m⟩))
    (hR : Rdy r y0 D0 0 cb) (hR1 : Rdy r y1 D1 1 cb false) (hho : r.hold = []) (hst : r.st = .pend "add" [.CONST .I32 (uN.«%» n)]) (hEv : Env m Fs S) :
    TW ledger I K busy True (CPost ledger Unit) none r (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (.CONST .I32 (uN.«%» n))], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : Fits .nil 1000 ledger.depth := .nil (Nat.le_refl _)
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  unfold body; simp only [hm0, hf0', hf1', hf2']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hR, hEv, fun S1 s hE1 hV1 hO1 hinv => ?_⟩
  obtain ⟨hw1, -, hsh1, hlen1, hfs1⟩ := id hE1
  have hz1 := wf_at hz hw1
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hR1.lock_other (by decide) (by intro i h; simp [rng, inY] at h ⊢; omega) (by rintro ⟨a, i⟩ h; simp [rng] at h ⊢; omega) (fun c h => (rng_iff.1 h).1) s true, hE1, fun S2 hE2 hO2 => ?_⟩
  obtain ⟨hw2, -, hsh2, hlen2, hfs2⟩ := id hE2
  have hz2 := wf_at hz hw2
  have h2 : sld32 S2 m x0 65548 = s := (hO2.sld hmem (by intro i h1 h2; simp [rng, inY]; omega)).trans hinv
  tw_go
  tw_land
  trace_state
  sorry

end LedgerEx.Fn.add
