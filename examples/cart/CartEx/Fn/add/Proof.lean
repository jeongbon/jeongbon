import CartEx.Fn.add.Deps

/-! # `add`: 가득 찼으면 키우고 끝에 품목(두 단어)을 쓴다 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.add (x y n : Nat) (L : List (Nat × Nat)) may_trap
  requires args = [i32c x, i32c y] ∧ VecS H fs m S 1048620 8 n L G ∧ x < 2 ^ 32 ∧ y < 2 ^ 32
  ensures vs = [] ∧ VecS H fs m S' 1048620 8 (n + 1) L G ∧
    wds S' m (sld32 S' m x0 1048624) (2 * n + 2) = wds S m (sld32 S m x0 1048624) (2 * n) ++ [x, y] ∧
    Eff m S S' (fun a => Kept H L a ∧ (a < 1048544 ∨ 1048576 ≤ a) ∧ (a < 1048620 ∨ 1048632 ≤ a))

end CartEx
