import MathKit.Fn.mathkit_new_half.Deps

/-! # `new_half`: 새 블록에 절반을 놓는다 -/

namespace MathKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn MathKit.Fn.mathkit_new_half (n : Nat) (L : List (Nat × Nat)) (g : Option val) may_trap
  requires args = [.CONST .I64 (.«%» n)] ∧ World H fs m S L g ∧ n < 2 ^ 64
  ensures ∃ p, vs = [i32c p] ∧ p < 2 ^ 32 ∧ H.lo ≤ p ∧ p + 8 ≤ mlen S' m ∧ World H fs m S' ((p, cls 8) :: L) g ∧ (n / 2 < 2 ^ 32 → sld32 S' m x0 p = n / 2) ∧ Eff m S S' (Kept H L)
  by
    wpe_run

end MathKit
