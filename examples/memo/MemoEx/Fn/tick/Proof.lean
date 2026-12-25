import MemoEx.Fn.tick.Body
import MemoEx.Inv

/-! `tick`: 원자 명령 하나로 세고, 그 순간 호출이 일어난다 -/

namespace MemoEx.Fn.tick
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {cb : Nat} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hmem : m.MEMS[0]? = some 0)
    {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩)) (hB : Base m S) :
    TW memo I K busy False (fun r z l => CPost memo Unit r z l ∧ («$sof» z).FUNCS = S.FUNCS ∧ Base m («$sof» z)) none (callR memo Unit Ys cb "tick" []) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 memo.depth := .nil (Nat.le_refl _)
  obtain ⟨hsh, hlen, -⟩ := id hB
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_shared cell0
  intro S1 w u hR hw hz1 hV hO hl1 hsh1
  subst hR
  refine ⟨some ((w + 1) % 2 ^ 32), .done [i32v ((w + 1) % 2 ^ 32)], .inr ⟨w, "tick", [], _, rfl, rfl, .inl ⟨rfl, rfl⟩, rfl, rfl⟩, ?_, ?_⟩
  · exact congrArg some (by rw [aop_add]; simp [wd]; rfl)
  tw_go
  tw_end
  exact tw_done ⟨⟨.«%;%» (by assumption) hf0, rfl, rfl, _, rfl, .inl rfl⟩, virt_FUNCS hV, hB.virt hmem hV⟩

end MemoEx.Fn.tick
