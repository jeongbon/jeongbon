import LoopsEx.Spec

/-! # `sum`의 계약: 저장소를 바꾸지 않고 `1 + … + n mod 2^32`를 낸다 -/

namespace LoopsEx.Fn.sum
open Jeongbon.Wasm

def pre (a : addr) (fi : funcinst) (n : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v n] ∧ S.FUNCS[a]? = some fi ∧ n < 2^32 - 1
def post (n : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (tri n % 2^32)]

end LoopsEx.Fn.sum
