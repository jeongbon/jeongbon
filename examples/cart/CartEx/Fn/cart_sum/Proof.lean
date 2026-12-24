import CartEx.Fn.cart_sum.Deps

/-! # `cart_sum`: 슬라이스의 합 -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

jb_fn CartEx.Fn.cart_sum (p n : Nat)
  requires args = [i32c p, i32c n] ∧ S.FUNCS = fs ∧ p + 4 * n ≤ mlen S m ∧ mlen S m ≤ capB ∧ MemOk S m x0
  ensures S' = S ∧ vs = [i32c (wsum S m p n % 2 ^ 32)]
  by wpe_auto

end CartEx
