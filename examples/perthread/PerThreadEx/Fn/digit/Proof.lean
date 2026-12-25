import PerThreadEx.Fn.digit.Body
import PerThreadEx.Inv

/-! `digit`: 숫자 여덟 개를 섀도 스택의 배열에 두고 하나를 읽는다. -/

namespace PerThreadEx.Fn.digit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

/-- 배열에 둔 숫자 가운데 `q`번째 -/
theorem val (I : Impl) {S : store} {m : moduleinst} {b n q : Nat} (hlen : (smbytes S m x0).length = 131072) (hb : b + 40 ≤ 131072) (hn : n < 2 ^ 32) (hq : q < 8) :
    sld32 (smemSet (smemSet (smemSet (smemSet (smemSet (smemSet (smemSet (smemSet S m x0 (b + 28) (leb 4 (n / 268435456))) m x0 b (leb 4 (n % 16)))
      m x0 (b + 24) (leb 4 (n / 16777216 % 16))) m x0 (b + 20) (leb 4 (n / 1048576 % 16))) m x0 (b + 16) (leb 4 (n / 65536 % 16)))
      m x0 (b + 12) (leb 4 (n / 4096 % 16))) m x0 (b + 8) (leb 4 (n / 256 % 16))) m x0 (b + 4) (leb 4 (n / 16 % 16))) m x0 (b + q * 4) = n / 16 ^ q % 16 := by
  useI I, noHost
  have ll : ∀ v, (leb 4 v).length = 4 := leb_length 4
  by_cases h7 : q = 7
  · subst h7
    simp (disch := (simp only [len_smemSet', leb_length, hlen]; omega)) only [sld32_set_disj]
    rw [show b + 7 * 4 = b + 28 by omega, sld32_set_same (by omega) (by omega)]
    have : 16 ^ 7 = 268435456 := rfl
    rw [this]; omega
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (disch := first | omega | (simp only [len_smemSet', leb_length, hlen]; omega)) only [sld32_set_same', sld32_set_disj]
  all_goals omega

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {cb : Nat} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hg0 : ι.g 0 = .«%» 0) {n j : Nat} (hn : n < 2 ^ 32) (hj : j < 2 ^ 32)
    {lo tb a : Nat} {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v n), some (i32v j), some (i32v 0)], m⟩)) (hB : Base m S) (hmem : m.MEMS[0]? = some 0) (hZ : Zone m S lo tb a) :
    TW perthread I K busy False (fun r z l => CPost perthread T3 r z l ∧ («$sof» z).FUNCS = S.FUNCS ∧ Base m («$sof» z) ∧ Keeps perthread T3 (Rest m) r («$sof» z)) none (callP perthread T3 Ys cb "digit" [i32v n, i32v j] (own lo tb) RA.unit) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (i32v n), some (i32v j), some (i32v 0)], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : Fits .nil 1000 perthread.depth := .nil (Nat.le_refl _)
  obtain ⟨hsh, hlen⟩ := id hB
  obtain ⟨hr1, hr2, hn', hsp, htls, hw0, hw1⟩ := id hZ
  have hπ : ∀ k, tb - 32 ≤ k → k < tb → (callP perthread T3 Ys cb "digit" [i32v n, i32v j] (own lo tb) RA.unit).π (0, k) = some 1 := fun k h1 h2 => own_in (by omega) (by omega)
  unfold i32v at *
  unfold body; simp only [hm0, hg0]
  tw_go
  tw_end
  rename_i hwf
  have hv := val I (q := j % 8) hlen (b := tb - 32) (by omega) hn (Nat.mod_lt _ (by decide))
  have ll : ∀ v, (leb 4 v).length = 4 := leb_length 4
  refine tw_done ⟨⟨.«%;%» (by assumption) hf0, rfl, rfl, _, rfl, .inr ⟨_, _, rfl, fun s => ⟨.inr (.inr ⟨rfl, n, j, rfl, by rw [hv]; rfl⟩), rfl⟩⟩⟩, ?_, ?_, own lo tb, RA.unit, ⟨rfl, lo, tb, a, ?_, rfl⟩, fun _ _ h => h, RA.Upd.refl _⟩
  · simp only [sof_mk, smemSet_FUNCS]
  · exact ⟨by simpa only [sof_mk, shr_smemSet] using hsh, by simpa only [sof_mk, len_smemSet'] using hlen⟩
  refine ⟨hr1, hr2, hn', by simp only [sof_mk, sgval_smemSet]; exact hsp, by simp only [sof_mk, sgval_smemSet]; exact htls, ?_, ?_⟩
  · simp (disch := (simp only [len_smemSet', leb_length, hlen]; omega)) only [sof_mk, sld32_set_disj]; exact hw0
  · simp (disch := (simp only [len_smemSet', leb_length, hlen]; omega)) only [sof_mk, sld32_set_disj]; exact hw1

end PerThreadEx.Fn.digit
