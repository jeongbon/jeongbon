import BestEx.Fn.best.Deps
import BestEx.Mem

/-! # `best`: 값이 가장 큰 물건을 고르고, 나머지 이름과 목록을 치운다 -/

namespace BestEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

local macro "asm" : tactic => `(tactic| with_reducible assumption)

set_option maxRecDepth 8000 in
jb_fn BestEx.Fn.best (p : Nat) (n : Nat) (L : List (Nat × Nat)) may_trap
  requires args = [i32c p, i32c n] ∧ World H fs m S (bk p (n * 16) (nms S m p 0 n L)) G ∧ p < 2 ^ 32 ∧ n < 2 ^ 32
  ensures vs = [i32c 1048576] ∧
    (n = 0 → sld32 S' m x0 1048576 = 0 ∧ World H fs m S' L G ∧ Eff m S S' (fun a => Kept H L a ∧ (a < 1048576 ∨ 1048596 ≤ a))) ∧
    (n ≠ 0 → sld32 S' m x0 1048576 = 1 ∧ sld32 S' m x0 1048580 = nmA S m p (bi S m p n) ∧ sld32 S' m x0 1048584 = nmL S m p (bi S m p n) ∧
      sld32 S' m x0 1048588 = prc S m p (bi S m p n) ∧ sld32 S' m x0 1048592 = qty S m p (bi S m p n) ∧
      World H fs m S' (bk (nmA S m p (bi S m p n)) (nmL S m p (bi S m p n)) L) G ∧
      Eff m S S' (fun a => Kept H (bk (nmA S m p (bi S m p n)) (nmL S m p (bi S m p n)) L) a ∧ (a < 1048576 ∨ 1048596 ≤ a)))
  by
    have hw : World H fs m S (bk p (n * 16) (nms S m p 0 n L)) G := by assumption
    by_cases h0 : n = 0
    · subst h0; rw [bk_zero (by rfl), nms] at hw; wpe_run
    rw [bk_pos (show n * 16 ≠ 0 by omega)] at hw
    have hb := hw.ai.nonzero (List.mem_cons_self ..)
    have hu := two_ub hb.2.2.2.2; have hc := le_cls (n * 16)
    have hn1 : n * 16 ≤ 268435456 := by omega
    have hn2 : p + n * 16 ≤ mlen S m := by omega
    clear hb hu hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [nms] at hw
    by_cases h1 : k = 0
    · subst h1; rw [nms] at hw; rw [show bi S m p (0 + 1) = 0 by simp [bi]]; wpe_run
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [nms] at hw
    jb_loop 0 (X : store) (q r l a c u t8 t9 t10 t11 : Nat)
      locals [i32c p, i32c (k + 1 + 1), i32c q, i32c r, i32c l, i32c a, i32c c, i32c u, i32c t8, i32c t9, i32c t10, i32c t11]
      invariant ∃ i b, c = p + 16 * i ∧ u + i = k + 2 ∧ 1 ≤ i ∧ i < k + 2 ∧ b = bi S m p i ∧ mlen S m ≤ mlen X m ∧
        q = qty S m p b ∧ r = prc S m p b ∧ l = nmL S m p b ∧ a = nmA S m p b ∧
        World H fs m X (bk a l ((p, cls ((k + 1 + 1) * 16)) :: bk (sld32 X m x0 c) (sld32 X m x0 (c + 4)) (nms S m p (i + 1) (k + 1 - i) L))) G ∧
        Eff m S X (Kept H (bk a l ((p, cls ((k + 1 + 1) * 16)) :: bk (sld32 X m x0 c) (sld32 X m x0 (c + 4)) (nms S m p (i + 1) (k + 1 - i) L))))
      decreasing u
    wpe_deep (
      wpe
      all_goals wpe_cases
      all_goals first
        | (refine back (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by omega) (by asm)
            (Eff.refl (by asm)) (by asm) (.inl ⟨by asm, rfl, rfl, rfl, rfl⟩) ?_
           rw [bk_zero (by asm)]; exact bk_cons.symm)
        | exact back (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by omega) (by asm)
            (by asm) (by asm) (.inl ⟨by asm, rfl, rfl, rfl, rfl⟩) bk_cons.symm
        | (refine back (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by omega) (by asm)
            (Eff.refl (by asm)) (by asm) (.inr ⟨by asm, rfl, rfl, rfl, rfl⟩) (bk_perm (.cons _ ?_))
           rw [bk_zero (by asm)])
        | exact back (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by omega) (by asm)
            (by asm) (by asm) (.inr ⟨by asm, rfl, rfl, rfl, rfl⟩) (.refl _)
        | (refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
           refine cps (done (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by asm)
             (Eff.refl (by asm)) (by asm) (by asm) (.inl ⟨by asm, rfl, rfl, rfl, rfl⟩) (.refl _) (bk_skip (by asm))) ?_; intro hh; obtain ⟨q1, q2, q3, q4, hW, hE⟩ := hh
           rw [← q1, ← q2, ← q3, ← q4]; clear q1 q2 q3 q4; (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wpe_fin))
        | (refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
           refine cps (done (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by asm)
             (by asm) (by asm) (by asm) (.inl ⟨by asm, rfl, rfl, rfl, rfl⟩) (bk_cons.symm) (.refl _)) ?_; intro hh; obtain ⟨q1, q2, q3, q4, hW, hE⟩ := hh
           rw [← q1, ← q2, ← q3, ← q4]; clear q1 q2 q3 q4; (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wpe_fin))
        | (refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
           refine cps (done (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by asm)
             (Eff.refl (by asm)) (by asm) (by asm) (.inr ⟨by asm, rfl, rfl, rfl, rfl⟩) (.refl _) (bk_perm (bk_skip (by asm)))) ?_; intro hh; obtain ⟨q1, q2, q3, q4, hW, hE⟩ := hh
           rw [← q1, ← q2, ← q3, ← q4]; clear q1 q2 q3 q4; (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wpe_fin))
        | (refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
           refine cps (done (by asm) (by asm) hn2 (by asm) (by omega) (by omega) (by asm)
             (by asm) (by asm) (by asm) (.inr ⟨by asm, rfl, rfl, rfl, rfl⟩) (.refl _) (.refl _)) ?_; intro hh; obtain ⟨q1, q2, q3, q4, hW, hE⟩ := hh
           rw [← q1, ← q2, ← q3, ← q4]; clear q1 q2 q3 q4; (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wpe_fin))
        | exact init (by omega) (hw.mem) hw
      )

end BestEx
