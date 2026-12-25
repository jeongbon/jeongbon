import PerThreadEx.Fn.cube.Body
import PerThreadEx.Inv

/-! `cube`: 마지막 답을 자기 TLS에 기억한다. 공유하는 것에 닿지 않으므로 호출은 끝나는 순간에 일어난 것으로 한다. -/

namespace PerThreadEx.Fn.cube
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {cb : Nat} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hg0 : ι.g 0 = .«%» 1) {n : Nat} (hn : n < 2 ^ 32)
    {lo tb a : Nat} {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v n), some (i32v 0)], m⟩)) (hB : Base m S) (hmem : m.MEMS[0]? = some 0) (hZ : Zone m S lo tb a) :
    TW perthread I K busy False (fun r z l => CPost perthread T3 r z l ∧ («$sof» z).FUNCS = S.FUNCS ∧ Base m («$sof» z) ∧ Keeps perthread T3 (Rest m) r («$sof» z)) none (callP perthread T3 Ys cb "cube" [i32v n] (own lo tb) RA.unit) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (i32v n), some (i32v 0)], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 perthread.depth := .nil (Nat.le_refl _)
  obtain ⟨hsh, hlen⟩ := id hB
  obtain ⟨hr1, hr2, hn', hsp, htls, hw0, hw1⟩ := id hZ
  have hπ : ∀ k, tb ≤ k → k < tb + 8 → (callP perthread T3 Ys cb "cube" [i32v n] (own lo tb) RA.unit).π (0, k) = some 1 := fun k h1 h2 => own_in (by omega) h2
  unfold i32v at *
  unfold body; simp only [hm0, hg0]
  tw_go
  · -- 새로 셈하고 기억한다
    tw_end
    have e : n * n % 2 ^ 32 * n % 2 ^ 32 = n ^ 3 % 2 ^ 32 := by rw [Nat.mod_mul_mod]; congr 1; simp [Nat.pow_succ]
    have ll : ∀ v, (leb 4 v).length = 4 := leb_length 4
    refine tw_done ⟨⟨.«%;%» (by assumption) hf0, rfl, rfl, _, rfl, .inr ⟨_, _, rfl, fun a => ⟨.inr (.inl ⟨rfl, n, rfl, by rw [e]; rfl⟩), rfl⟩⟩⟩, ?_, ?_, own lo tb, RA.unit, ⟨rfl, lo, tb, n, ?_, rfl⟩, fun _ _ h => h, RA.Upd.refl _⟩
    · simp only [sof_mk, smemSet_FUNCS]
    · exact ⟨by simpa only [sof_mk, shr_smemSet] using hsh, by simpa only [sof_mk, len_smemSet'] using hlen⟩
    refine ⟨hr1, hr2, hn, by simp only [sof_mk, sgval_smemSet]; exact hsp, by simp only [sof_mk, sgval_smemSet]; exact htls, ?_, ?_⟩
    · rw [sof_mk, sld32_set_disj (by rw [len_smemSet', hlen, ll]; omega) (by omega)]; exact sld32_set_same hn (by rw [hlen]; omega)
    · rw [sof_mk, sld32_set_same (Nat.mod_lt _ (by decide)) (by rw [len_smemSet', hlen]; omega)]; exact e
  · -- 마지막에 물은 수와 같다: 기억해 둔 답
    rename_i e0
    subst e0
    tw_end
    exact tw_done ⟨⟨.«%;%» (by assumption) hf0, rfl, rfl, _, rfl, .inr ⟨_, _, rfl, fun s => ⟨.inr (.inl ⟨rfl, a, rfl, rfl⟩), rfl⟩⟩⟩, rfl, hB, own lo tb, RA.unit, ⟨rfl, lo, tb, a, hZ, rfl⟩, fun _ _ h => h, RA.Upd.refl _⟩

end PerThreadEx.Fn.cube
