import LoopsEx.Spec

/-! # `sq`의 계약 (인자 값 `v`로 색인): 저장소를 바꾸지 않고 `v * v mod 2^32`를 낸다 -/

namespace LoopsEx.Fn.loops_sq
open Jeongbon.Wasm

def pre (a : addr) (fi : funcinst) (v : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v v] ∧ S.FUNCS[a]? = some fi ∧ v < 2^32
def post (v : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (v * v % 2^32)]

end LoopsEx.Fn.loops_sq
