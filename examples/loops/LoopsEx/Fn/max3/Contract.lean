import LoopsEx.Spec

/-! # `max3`의 계약: 저장소를 바꾸지 않고 부호 있는 최댓값을 낸다 -/

namespace LoopsEx.Fn.max3
open Jeongbon.Wasm

def pre (a : addr) (fi : funcinst) (p q r : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v p, i32v q, i32v r] ∧ S.FUNCS[a]? = some fi ∧ p < 2^32 ∧ q < 2^32 ∧ r < 2^32
def post (p q r : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ ∃ m, vs = [i32v m] ∧ sgn m = max (max (sgn p) (sgn q)) (sgn r)

end LoopsEx.Fn.max3
