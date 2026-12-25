-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace PerThreadEx.Fn.__wasm_init_tls
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := (@List.nil.{0} (@Jeongbon.Wasm.local))

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.SET» (ι.g 0)), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (8 : Nat))), (@Jeongbon.Wasm.instr.«MEMORY.INIT» (ι.mem 0) (ι.data 0))]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32)]
  results := []
  extra := []
  defaults := []
  callees := []
  nums := [("g", [1]), ("mem", [0]), ("data", [0])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end PerThreadEx.Fn.__wasm_init_tls
