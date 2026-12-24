import CartEx.Fn.count_byte.Deps

/-! # `count_byte`: 문장에 든 바이트 `b`의 수 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

/-- `p`부터 `k`바이트에서 `b`의 수 -/
def cnt (S : store) (m : moduleinst) (p b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt S m p b k + b01 (b = sld 1 S m x0 (p + k))

jb_fn CartEx.Fn.count_byte (b : Nat)
  requires args = [i32c b] ∧ S.FUNCS = fs ∧ 1048620 ≤ mlen S m ∧ mlen S m ≤ capB ∧ MemOk S m x0 ∧ b < 2 ^ 32
  ensures S' = S ∧ vs = [i32c (cnt S m 1048576 b 43 % 2 ^ 32)]
  by wpe_auto [cnt]

end CartEx
