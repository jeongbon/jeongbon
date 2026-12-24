import LoopsEx.Spec

/-! # `sumsq`의 계약: 저장소를 바꾸지 않고 `p² + q² mod 2^32`를 낸다 -/

namespace LoopsEx.Fn.sumsq
open Jeongbon.Wasm

def pre (a : addr) (fi : funcinst) (p q : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v p, i32v q] ∧ S.FUNCS[a]? = some fi ∧ p < 2^32 ∧ q < 2^32
def post (p q : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v ((p * p + q * q) % 2^32)]

end LoopsEx.Fn.sumsq
