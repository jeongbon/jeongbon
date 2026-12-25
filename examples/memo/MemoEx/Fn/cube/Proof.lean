import MemoEx.Fn.cube.Body
import MemoEx.Inv

/-! `cube`: 인스턴스의 전역 변수만 읽고 쓴다. 공유하는 것에 닿지 않으므로 호출은 끝나는 순간에 일어난 것으로 한다. -/

namespace MemoEx.Fn.cube
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {cb : Nat} {m : moduleinst} (ι : Ix) (hg0 : ι.g 0 = .«%» 0) (hg1 : ι.g 1 = .«%» 2) (hg2 : ι.g 2 = .«%» 3) (hnd : m.GLOBALS.Nodup)
    {n : Nat} (hn : n < 2 ^ 32)
    {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v n), some (i32v 0), some (i32v 0), some (i32v 0)], m⟩)) (hB : Base m S) :
    TW memo I K busy False (fun r z l => CPost memo Unit r z l ∧ («$sof» z).FUNCS = S.FUNCS ∧ Base m («$sof» z)) none (callR memo Unit Ys cb "cube" [i32v n]) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (i32v n), some (i32v 0), some (i32v 0), some (i32v 0)], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 memo.depth := .nil (Nat.le_refl _)
  obtain ⟨hsh, hlen, sp, k, hk, h0, h2, h3⟩ := id hB
  unfold i32v at *
  unfold body; simp only [hg0, hg1, hg2]
  tw_go
  · -- 마지막에 물은 수와 같다: 기억해 둔 답
    have hkn : k = n := by omega
    subst hkn
    tw_end
    refine tw_done ⟨⟨.«%;%» (by assumption) hf0, rfl, rfl, _, rfl, .inr ⟨_, _, rfl, fun a => ⟨.inr ⟨rfl, k, rfl, rfl⟩, rfl⟩⟩⟩, sgSet_FUNCS .., ?_⟩
    refine ⟨shr_sgSet.2 hsh, len_sgSet.trans hlen, sp, k, hk, sgval_sgSet_same (by rw [h0]; rfl), ?_, ?_⟩
    · exact (sgval_sgSet_ne hnd (by decide)).trans h2
    · exact (sgval_sgSet_ne hnd (by decide)).trans h3
  · -- 새로 셈하고 기억한다
    tw_end
    have e : n * n % 2 ^ 32 * n % 2 ^ 32 = n ^ 3 % 2 ^ 32 := by rw [Nat.mod_mul_mod]; congr 1; simp [Nat.pow_succ]
    rw [e]
    refine tw_done ⟨⟨.«%;%» (by rw [← e]; assumption) hf0, rfl, rfl, _, rfl, .inr ⟨_, _, rfl, fun a => ⟨.inr ⟨rfl, n, rfl, rfl⟩, rfl⟩⟩⟩, ?_, ?_⟩
    · exact (sgSet_FUNCS ..).trans ((sgSet_FUNCS ..).trans (sgSet_FUNCS ..))
    refine ⟨shr_sgSet.2 (shr_sgSet.2 (shr_sgSet.2 hsh)), len_sgSet.trans (len_sgSet.trans (len_sgSet.trans hlen)), sp, n, hn, sgval_sgSet_same ?_, ?_, ?_⟩
    · simp only [isSome_sgval_sgSet]; rw [h0]; rfl
    · exact (sgval_sgSet_ne hnd (by decide)).trans ((sgval_sgSet_ne hnd (by decide)).trans (sgval_sgSet_same (by rw [h2]; rfl)))
    · exact (sgval_sgSet_ne hnd (by decide)).trans <| sgval_sgSet_same (by simp only [isSome_sgval_sgSet]; rw [h3]; rfl)

end MemoEx.Fn.cube
