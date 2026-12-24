-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace LoopsEx.Fn.max3
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := (@List.nil.{0} (@Jeongbon.Wasm.local))

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.RELOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.relop_.inst0.GT (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.sx.S))), (@Jeongbon.Wasm.instr.SELECT (@Option.none.{0} (@List.{0} (@Jeongbon.Wasm.valtype)))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.RELOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.relop_.inst0.GT (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.sx.S))), (@Jeongbon.Wasm.instr.SELECT (@Option.none.{0} (@List.{0} (@Jeongbon.Wasm.valtype))))]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  results := [(@Jeongbon.Wasm.valtype.I32)]
  extra := []
  defaults := []
  callees := []
  nums := []

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end LoopsEx.Fn.max3
