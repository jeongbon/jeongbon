import PerThreadEx.Fn.tick.Body
import PerThreadEx.Inv

/-! `tick`: 원자 명령 하나로 세고, 그 순간 호출이 일어난다. 자기 구역은 다른 스레드가 건드리지 못한다. -/

namespace PerThreadEx.Fn.tick
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {cb : Nat} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0)
    {lo tb a : Nat} {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩)) (hB : Base m S) (hmem : m.MEMS[0]? = some 0) (hZ : Zone m S lo tb a) :
    TW perthread I K busy False (fun r z l => CPost perthread T3 r z l ∧ («$sof» z).FUNCS = S.FUNCS ∧ Base m («$sof» z) ∧ Keeps perthread T3 (Rest m) r («$sof» z)) none (callP perthread T3 Ys cb "tick" [] (own lo tb) RA.unit) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 perthread.depth := .nil (Nat.le_refl _)
  obtain ⟨hsh, hlen⟩ := id hB
  obtain ⟨hr1, hr2, hn', hsp, htls, hw0, hw1⟩ := id hZ
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_shared cell1
  case πy => intro i hi; simp only [inY] at hi; exact own_out (by simp only; omega)
  case πs => intro a k q h; obtain rfl : a = 0 := (own_iff h).1; exact hsh
  intro S1 w u hR hw hz1 hV hO hl1 hsh1
  subst hR
  refine ⟨some ((w + 1) % 2 ^ 32), .done [i32v ((w + 1) % 2 ^ 32)], .inr ⟨w, "tick", [], _, rfl, rfl, .inl ⟨rfl, rfl⟩, rfl, rfl⟩, ?_, ?_⟩
  · exact congrArg some (by rw [aop_add]; simp [wd]; rfl)
  tw_go
  tw_end
  have hm1 := virt_facts hmem hV hsh
  refine tw_done ⟨⟨.«%;%» (by assumption) hf0, rfl, rfl, _, rfl, .inl rfl⟩, virt_FUNCS hV, ⟨hm1.1, hm1.2.trans hlen⟩, own lo tb, RA.unit, ⟨rfl, lo, tb, a, ?_, rfl⟩, fun _ _ h => h, RA.Upd.refl _⟩
  refine ⟨hr1, hr2, hn', by rw [sof_mk, virt_sgval hV]; exact hsp, by rw [sof_mk, virt_sgval hV]; exact htls, ?_, ?_⟩
  · exact (hO.sld (k := 4) hmem fun i h1 h2 => ⟨rfl, fun h => by have := h.2; simp only [inY] at this; omega⟩).trans hw0
  · exact (hO.sld (k := 4) hmem fun i h1 h2 => ⟨rfl, fun h => by have := h.2; simp only [inY] at this; omega⟩).trans hw1

end PerThreadEx.Fn.tick
