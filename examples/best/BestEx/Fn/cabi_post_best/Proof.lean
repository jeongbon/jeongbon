import BestEx.Fn.cabi_post_best.Deps
import BestEx.Mem

/-! # `cabi_post_best`: 돌려준 이름을 치운다 -/

namespace BestEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn BestEx.Fn.cabi_post_best (L : List (Nat × Nat))
  requires args = [i32c 1048576] ∧
    World H fs m S (if sld32 S m x0 1048576 = 0 then L else bk (sld32 S m x0 1048580) (sld32 S m x0 1048584) L) G
  ensures vs = [] ∧ World H fs m S' L G ∧ Eff m S S' (Kept H L)
  by
    by_cases h0 : sld32 S m x0 1048576 = 0
    · rw [if_pos h0] at *; wpe_run
    · rw [if_neg h0] at *
      by_cases h1 : sld32 S m x0 1048584 = 0
      · rw [bk_zero h1] at *; wpe_run
      · wpe_run

end BestEx
