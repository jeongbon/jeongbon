import UseKit.Fn.tally.Deps

/-! # `tally`: 평균을 제 칸에 더한다 -/

namespace UseKit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn UseKit.Fn.tally (k a b : Nat) (L : List (Nat × Nat)) may_trap
  requires args = [i32c k, i32c a, i32c b] ∧ World H fs m S L G ∧ k < 2 ^ 32 ∧ a < 2 ^ 32 ∧ b < 2 ^ 32
  ensures ∃ v, vs = [i32c v] ∧ World H fs m S' L G ∧ v = ((wds S m 1048576 16).getD (k % 16) 0 + (a + b) / 2) % 2 ^ 32 ∧
    wds S' m 1048576 16 = (wds S m 1048576 16).set (k % 16) v

end UseKit
