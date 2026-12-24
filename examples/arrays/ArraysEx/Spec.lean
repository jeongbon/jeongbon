import Jeongbon.Trusted.Wasm.Seq

/-!
# arrays 예제의 명세 (신뢰 대상)

모듈의 상태는 수 1000개짜리 배열 둘 `x`, `y`이다. 처음에는 모두 0이다. 셈은 2^32를 법으로 한다.
-/

namespace ArraysEx
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

structure St where
  x : List Nat
  y : List Nat

/-- 맞는 결과 -/
def ok (a : St) (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "sum", _ => vs = [i32v (a.x.sum % 2^32)]
  | "largest", _ => vs = [i32v (a.x.foldl max 0)]
  | "count", [.CONST .I32 v] => vs = [i32v (a.x.countP (· == v.1))]
  -- 처음 나오는 자리, 없으면 1000
  | "find", [.CONST .I32 v] => vs = [i32v (a.x.findIdx (· == v.1))]
  | "same", _ => vs = [i32v (if a.x = a.y then 1 else 0)]
  | "keep", [.CONST .I32 k] => vs = [i32v (a.x.filter (decide <| · < k.1)).length]
  | _, _ => vs = []

/-- 부른 뒤의 상태 -/
def next (a : St) (nm : String) (args _ : List val) : St :=
  match nm, args with
  | "fill", [.CONST .I32 v] => { a with x := List.replicate 1000 v.1 }
  | "iota", _ => { a with x := List.range 1000 }
  | "bump", [.CONST .I32 k] => { a with x := a.x.map fun v => (v + k.1) % 2^32 }
  | "zip", _ => { a with x := List.zipWith (fun v w => v * w % 2^32) a.x a.y }
  | "copy", _ => { a with y := a.x }
  | "swap", _ => { x := a.y, y := a.x }
  | "prefix", _ => { a with x := (List.range 1000).map fun i => (a.x.take (i + 1)).sum % 2^32 }
  | "rev", _ => { a with y := a.x.reverse }
  -- `k`보다 작은 것만 앞에서부터 모은다. 뒤는 그대로다
  | "keep", [.CONST .I32 k] =>
    let l := a.x.filter (decide <| · < k.1)
    { a with y := l ++ a.y.drop l.length }
  | _, _ => a

def seq : SeqSpec where
  names := ["fill", "iota", "bump", "zip", "copy", "swap", "prefix", "rev", "sum", "largest", "count", "find", "same", "keep"]
  A := St
  init := ⟨List.replicate 1000 0, List.replicate 1000 0⟩
  ok := ok
  next := next

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["Cargo.toml", "Cargo.lock", "src/lib.rs"] }

end ArraysEx
