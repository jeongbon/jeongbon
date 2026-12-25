import PerThreadEx.Fn.__wasm_init_tls.Body
import PerThreadEx.Inv
import Jeongbon.Elab.ParInit

/-! `__wasm_init_tls`: 받은 자리를 TLS의 자리로 정하고 처음 값을 채운다 -/

namespace PerThreadEx.Fn.__wasm_init_tls
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (hg0 : ι.g 0 = .«%» 1) (hd0 : ι.data 0 = .«%» 0) {t : Nat}
    {Φ c r} {S : store} {f0 : frame} {E : Cx} {dq : Nat} (hE : CxFits E dq perthread.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v t)], m⟩))
    (h : tlsC m Fs [i32v t] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[some (i32v t)], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨t', ht, rfl, htl, hπ, hEv, hk⟩ := h
  obtain rfl : t' = t := by simpa [i32v] using ht.symm
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, hseg, ⟨v1, hg1⟩, ⟨v0, hg0'⟩, hnd⟩ := id hEv
  have hs2 : (sdbytes S m (.«%» 0)).length = 8 := by rw [hseg]; rfl
  unfold i32v at *
  unfold body; simp only [hm0, hg0, hd0]
  tw_go
  tw_end
  rename_i hw8
  rw [sdbytes_sgSet, hseg, List.drop_zero, show List.take 8 seg = leb 8 34359738370 from by decide] at hw8 ⊢
  have e0 : sgval (smemSet (sgSet S m (.«%» 1) (.CONST .I32 (.«%» t'))) m x0 t' (leb 8 34359738370)) m (.«%» 0) = sgval S m (.«%» 0) := by
    rw [sgval_smemSet, sgval_sgSet_ne hnd (by decide)]
  have e1 : sgval (smemSet (sgSet S m (.«%» 1) (.CONST .I32 (.«%» t'))) m x0 t' (leb 8 34359738370)) m (.«%» 1) = some (.CONST .I32 (.«%» t')) := by
    rw [sgval_smemSet]; exact sgval_sgSet_same (by rw [hg1]; rfl)
  have hE' : Env m Fs (smemSet (sgSet S m (.«%» 1) (.CONST .I32 (.«%» t'))) m x0 t' (leb 8 34359738370)) :=
    (hEv.glob0 (S' := sgSet S m (.«%» 1) (.CONST .I32 (.«%» t'))) (store_of_wf (by assumption)) sgSet_mems (sgSet_FUNCS ..) sgSet_datas ⟨_, sgval_sgSet_same (by rw [hg1]; rfl)⟩
      ⟨_, (sgval_sgSet_ne hnd (by decide)).trans hg0'⟩).set hw8
  refine hk _ hE' e0 e1 ?_ ?_
  · rw [← sld_four, ← Nat.add_zero t', sld_set_in 4 8 0 rfl (by decide) (by simp only [len_sgSet, hlen]; omega)]
  · rw [← sld_four, sld_set_in 4 8 4 rfl (by decide) (by simp only [len_sgSet, hlen]; omega)]

end PerThreadEx.Fn.__wasm_init_tls
