import CartEx.Fn.sort.Deps
import Jeongbon.Lib.Sort

/-! # `sort`: 끼워 넣기 정렬. 앞 `i`개가 정렬된 꼴이고 나머지는 처음 그대로다 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.sort (n : Nat) (L : List (Nat × Nat)) (g : Option val)
  requires args = [] ∧ VecS H fs m S 1048632 4 n L g
  ensures vs = [] ∧ VecS H fs m S' 1048632 4 n L g ∧ sld32 S' m x0 1048636 = sld32 S m x0 1048636 ∧
    wds S' m (sld32 S m x0 1048636) n = srt (wds S m (sld32 S m x0 1048636) n) ∧ Eff m S S' (Kept H L)
  by
    jb_loop 0 (X : store) (c i u v w t : Nat)
      locals [i32c n, i32c (sld32 S m x0 1048636), i32c c, i32c i, i32c u, i32c v, i32c w, i32c t]
      invariant c + 4 = sld32 S m x0 1048636 + 4 * i ∧ 1 ≤ i ∧ i < n ∧
        VecS H fs m X 1048632 4 n L g ∧ sld32 X m x0 1048636 = sld32 S m x0 1048636 ∧
        wds X m (sld32 S m x0 1048636) n = srt ((wds S m (sld32 S m x0 1048636) n).take i) ++ (wds S m (sld32 S m x0 1048636) n).drop i ∧
        Eff m S X (Kept H L)
      decreasing n - i
    jb_loop 1 [c i x] (X : store) (j q t : Nat)
      locals [i32c n, i32c (sld32 S m x0 1048636), i32c c, i32c j, i32c (i + 1), i32c x, i32c q, i32c t]
      invariant q + 4 = sld32 S m x0 1048636 + 4 * j ∧ 1 ≤ j ∧ j ≤ i ∧
        VecS H fs m X 1048632 4 n L g ∧ sld32 X m x0 1048636 = sld32 S m x0 1048636 ∧
        Gap (wds X m (sld32 S m x0 1048636) n) (srt ((wds S m (sld32 S m x0 1048636) n).take i))
          ((wds S m (sld32 S m x0 1048636) n).drop (i + 1)) j x ∧ Eff m S X (Kept H L)
      decreasing j
    wpe_run

end CartEx
