import NumEx.Fn.mul.Deps

/-! # `mul`: 64비트 곱 -/

namespace NumEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn NumEx.Fn.mul (a0 : Nat) (a1 : Nat)
  requires args = [.CONST .I64 (uN.«%» a0), .CONST .I64 (uN.«%» a1)] ∧ S.FUNCS = fs ∧ a0 < 2 ^ 64 ∧ a1 < 2 ^ 64
  ensures S' = S ∧ vs = [.CONST .I64 (uN.«%» ((a0 * a1) % 2 ^ 64))]

end NumEx
