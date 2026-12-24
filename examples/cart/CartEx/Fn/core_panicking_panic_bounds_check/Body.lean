-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace CartEx.Fn.core_panicking_panic_bounds_check
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := (@List.nil.{0} (@Jeongbon.Wasm.local))

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.CALL (ι.f 0)), (@Jeongbon.Wasm.instr.UNREACHABLE)]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  results := []
  extra := []
  defaults := []
  callees := [("core_panicking_panic_nounwind_fmt", 0, 0)]
  nums := []

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end CartEx.Fn.core_panicking_panic_bounds_check
