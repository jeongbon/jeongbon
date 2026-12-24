import CartEx.Fn.build_sum.Deps

/-! # `build_sum`: 스택에 머리를 둔 `Vec`을 채우고 합한 뒤 버린다 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.build_sum (n : Nat) (L : List (Nat × Nat)) may_trap
  requires args = [i32c n] ∧ World H fs m S L G ∧ n < 2 ^ 32
  ensures vs = [i32c ((List.range n).sum % 2 ^ 32)] ∧ World H fs m S' L G ∧
    Eff m S S' (fun a => Kept H L a ∧ (a < 1048528 ∨ 1048576 ≤ a))
  by
    jb_loop 0 (X : store) (i c p k t : Nat)
      locals [i32c n, i32c 1048560, i32c i, i32c c, i32c p, i32c k, i32c t]
      invariant i < n ∧ c = 4 * i % 2 ^ 32 ∧ p = sld32 X m x0 1048568 ∧ k = sld32 X m x0 1048564 ∧
        VecS H fs m X 1048564 4 i L (some (i32c 1048560)) ∧ wds X m (sld32 X m x0 1048568) i = List.range i ∧
        Eff m S X (fun a => Kept H L a ∧ (a < 1048528 ∨ 1048576 ≤ a))
      decreasing n - i
    wpe_run

end CartEx
