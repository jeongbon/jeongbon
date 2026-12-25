import LedgerEx.Fn.add.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.add
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb n : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (hn : n < 2 ^ 32) (L : Lock0 K busy m)
    {k0 k1 k2 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1) (hf2' : ι.f 2 = .«%» k2) (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hk2 : k2 < 2 ^ 32)
    (hc0 : m.FUNCS[k0]? = some 3) (hc1 : m.FUNCS[k1]? = some 1) (hc2 : m.FUNCS[k2]? = some 4)
    (T0 : ThrFn ledger I K busy Fs 3 0 2 (lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb)) (T1 : ThrFn ledger I K busy Fs 1 0 1 (noteC m Fs cb))
    (T2 : ThrFn ledger I K busy Fs 4 0 1 (unlockC (Env m Fs) y0 D0 (Inv0 m) 0 cb))
    {r} {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (.CONST .I32 (uN.«%» n))], m⟩))
    (hR : Rdy r y0 D0 0 cb) (hR1 : Rdy r y1 D1 1 cb false) (hho : r.hold = []) (hst : r.st = .pend "add" [.CONST .I32 (uN.«%» n)]) (hEv : Env m Fs S) :
    TW ledger I K busy True (CPost ledger Unit) none r (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (.CONST .I32 (uN.«%» n))], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 ledger.depth := .nil (Nat.le_refl _)
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  have hho' : (0 :: r.hold).erase 0 = [] := by rw [hho]; rfl
  unfold body; simp only [hm0, hf0', hf1', hf2']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hR, hEv, fun S1 s hE1 hV1 hO1 hinv => ?_⟩
  obtain ⟨hw1, -, hsh1, hlen1, hfs1⟩ := id hE1
  tw_ret hw1
  subst hinv
  obtain ⟨hkn', πy', πs', πD', htok', hdb'⟩ := hR.lock L (sld32 S1 m x0 65548)
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hR1.lock_other (by decide) (by intro i h; simp [rng, inY] at h ⊢; omega) (by rintro ⟨a, i⟩ h; simp [rng] at h ⊢; omega) (fun c h => (rng_iff.1 h).1) _ true, hE1, fun S2 hE2 hO2 => ?_⟩
  obtain ⟨hw2, -, hsh2, hlen2, hfs2⟩ := id hE2
  tw_ret hw2
  have h2 : sld32 S2 m x0 65548 = sld32 S1 m x0 65548 := (hO2.sld hmem (by intro i h1 h2; simp [rng, inY]; omega))
  tw_go
  tw_land
  tw_call
  have hE3 := hE2.virt (virt_smemSet hmem hsh2) (store_of_wf (by assumption) : store.wf (smemSet S2 m x0 65548 (leb 4 ((sld32 S2 m x0 65548 + n) % 2 ^ 32))))
  refine ⟨rfl, sld32 S1 m x0 65548, (sld32 S1 m x0 65548 + n) % 2 ^ 32, .done [i32v ((sld32 S1 m x0 65548 + n) % 2 ^ 32)], hR.lock L _, hE3, ?_, ?_, fun S3 hE4 _ _ => ?_⟩
  · rw [if_pos rfl]
    show Lin ledger _ _ r.st _
    rw [hst]
    exact lin_ret rfl rfl
  · show sld32 _ m x0 65548 = _
    rw [sld32_set_same (Nat.mod_lt _ (by decide)) (by rw [hlen2]; decide), h2]; rfl
  tw_ret hE4.wf
  tw_go
  tw_end
  refine tw_done ⟨.«%;%» hE4.wf hf0, hho', hR.debt, _, rfl, .inl ?_⟩
  show CallSt.done [i32v _] = _
  rw [h2]; rfl

end LedgerEx.Fn.add
