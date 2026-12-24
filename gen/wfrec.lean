import Jeongbon.Trusted.Wasm.Spec
import Lean

/-! 정초 재귀로 컴파일된 명세 함수 목록 (커널이 계산하지 못한다). `gen/fixgen.py`가 읽는다. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n.getPrefix == `Jeongbon.Wasm then
      let s := n.getString!
      if s.startsWith "$" then
        let cs := (ci.value?.map (·.getUsedConstants)).getD #[]
        if cs.any (fun c => c.isStr && (c.getString! == "_mutual" || c.getString! == "_unary")) ||
            cs.contains ``WellFounded.fix then
          out := out.push s
  for s in out.qsort (· < ·) do
    IO.println s!"«{s}»"
