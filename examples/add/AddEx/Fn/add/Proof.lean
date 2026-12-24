import AddEx.Fn.add.Deps

/-! # `add`: 두 수의 합 (2^32로 나눈 나머지) -/

namespace AddEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn AddEx.Fn.add (a0 : Nat) (a1 : Nat)
  requires args = [i32c a0, i32c a1] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 32 ∧ a1 < 2 ^ 32
  ensures S' = S ∧ vs = [i32c ((a0 + a1) % 2 ^ 32)]

end AddEx
