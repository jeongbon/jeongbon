-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace MemoEx.Fn.cube
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := [(@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32)), (@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32)), (@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32))]

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.«GLOBAL.GET» (ι.g 0)), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.GET» (ι.g 1)), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.GET» (ι.g 2)), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.BLOCK (@Jeongbon.Wasm.blocktype._RESULT (@Option.none.{0} (@Jeongbon.Wasm.valtype))) [(@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.RELOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.relop_.inst0.EQ (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.BR_IF (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.MUL (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.MUL (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.SET» (ι.g 1)), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.SET» (ι.g 2))]), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.SET» (ι.g 0)), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)))]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32)]
  results := [(@Jeongbon.Wasm.valtype.I32)]
  extra := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  defaults := [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))]
  callees := []
  nums := [("g", [0, 2, 3])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end MemoEx.Fn.cube
