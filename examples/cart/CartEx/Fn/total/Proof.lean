import CartEx.Fn.total.Deps

/-! # `total`: 품목마다 가격 × 수량의 합 (mod 2^64) -/

namespace CartEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

/-- 품목 `k`개의 총액 -/
def tot (S : store) (m : moduleinst) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tot S m p k + sld32 S m x0 (p + 8 * k + 4) * sld32 S m x0 (p + 8 * k)

jb_fn CartEx.Fn.total (n : Nat) (L : List (Nat × Nat)) (g : Option val)
  requires args = [] ∧ VecS H fs m S 1048620 8 n L g
  ensures S' = S ∧ vs = [.CONST .I64 (.«%» (tot S m (sld32 S m x0 1048624) n % 2 ^ 64))]
  by wpe_auto [tot]

end CartEx
