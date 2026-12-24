import CartEx.Fn.push.Deps

/-! # `push`: 가득 찼으면 키우고 끝에 쓴다 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.push (x n : Nat) (L : List (Nat × Nat)) may_trap
  requires args = [i32c x] ∧ VecS H fs m S 1048632 4 n L G ∧ x < 2 ^ 32
  ensures vs = [] ∧ VecS H fs m S' 1048632 4 (n + 1) L G ∧
    wds S' m (sld32 S' m x0 1048636) (n + 1) = wds S m (sld32 S m x0 1048636) n ++ [x] ∧
    Eff m S S' (fun a => Kept H L a ∧ (a < 1048544 ∨ 1048576 ≤ a) ∧ (a < 1048632 ∨ 1048644 ≤ a))

end CartEx
