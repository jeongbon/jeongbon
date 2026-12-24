import LoopsEx.Spec

/-! # `fib`의 계약: 저장소를 바꾸지 않고 `fibN v mod 2^32`를 낸다 -/

namespace LoopsEx.Fn.fib
open Jeongbon.Wasm

def pre (a : addr) (fi : funcinst) (v : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v v] ∧ S.FUNCS[a]? = some fi ∧ v < 2^32
def post (v : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (fibN v % 2^32)]

end LoopsEx.Fn.fib
