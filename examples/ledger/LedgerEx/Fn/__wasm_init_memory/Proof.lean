import LedgerEx.Fn.__wasm_init_memory.Body
import LedgerEx.Spec
import Jeongbon.Elab.Par

namespace LedgerEx.Fn.__wasm_init_memory
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hmem : m.MEMS[0]? = some 0)
    {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (hsh : Shr S 0) (hlen : (smbytes S m x0).length = 131072) (h0 : sld32 S m x0 65552 = 0)
    {Φ : TR ledger.A Unit → state → List instr → Prop} {kn st}
    (hΦ : ∀ S', store.wf S' → S'.FUNCS = S.FUNCS → Shr S' 0 → (smbytes S' m x0).length = 131072 →
      sld32 S' m x0 65536 = 0 → sld32 S' m x0 65540 = 0 → sld32 S' m x0 65548 = 0 → Φ ⟨πall S, kn, some ledger.init, RA.unit, st, [], []⟩ (.«%;%» S' f0) []) :
    TW ledger I K busy False Φ none ⟨πall S, kn, some ledger.init, RA.unit, st, [], []⟩ (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 ledger.depth := .nil (Nat.le_refl _)
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_own_step
  case no => exact fun h => absurd h0 h
  intro hz1
  tw_go
  tw_land
  tw_own_step
  intro hz2
  tw_go
  tw_land
  tw_own_step
  intro j hj
  tw_go
  tw_end
  refine tw_done ?_
  rw [show filB 0 16 = leb 16 0 from rfl]
  refine hΦ _ (store_of_wf (by assumption)) ?_ (by simpa using hsh) (by simpa only [len_smemSet'] using hlen) ?_ ?_ ?_
  · simp only [smemSet_FUNCS]
  · simp (disch := wpe_mem) only [wpe_ld]
    rw [← sld_four, sld_set_in 4 16 0 rfl (by decide) (by simp only [len_smemSet', hlen]; try decide)]
  · simp (disch := wpe_mem) only [wpe_ld]
    rw [← sld_four, sld_set_in 4 16 4 rfl (by decide) (by simp only [len_smemSet', hlen]; try decide)]
  · simp (disch := wpe_mem) only [wpe_ld]
    rw [← sld_four, sld_set_in 4 16 12 rfl (by decide) (by simp only [len_smemSet', hlen]; try decide)]

end LedgerEx.Fn.__wasm_init_memory
