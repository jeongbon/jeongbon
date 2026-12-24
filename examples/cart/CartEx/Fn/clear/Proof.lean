import CartEx.Fn.clear.Deps

/-! # `clear`: 블록을 돌려주고 머리를 빈 `Vec`으로 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.clear (n : Nat) (L : List (Nat × Nat)) (g : Option val)
  requires args = [] ∧ VecS H fs m S 1048620 8 n L g
  ensures vs = [] ∧ VecS H fs m S' 1048620 8 0 L g ∧ Eff m S S' (fun a => Kept H L a ∧ (a < 1048620 ∨ 1048632 ≤ a))

end CartEx
