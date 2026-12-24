-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace CartEx.Fn.total
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := [(@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32)), (@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32)), (@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I64))]

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.BLOCK (@Jeongbon.Wasm.blocktype._RESULT (@Option.none.{0} (@Jeongbon.Wasm.valtype))) [(@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (1048628 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.BR_IF (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.RETURN)]), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (1048624 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.LOOP (@Jeongbon.Wasm.blocktype._RESULT (@Option.none.{0} (@Jeongbon.Wasm.valtype))) [(@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I64) (@Option.some.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I64)) (@Jeongbon.Wasm.loadop_.inst0.«%_%» (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sz.«%» (32 : Nat)) (@Jeongbon.Wasm.sx.U))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I64) (@Option.some.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I64)) (@Jeongbon.Wasm.loadop_.inst0.«%_%» (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sz.«%» (32 : Nat)) (@Jeongbon.Wasm.sx.U))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.binop_.inst0.MUL (@Jeongbon.Wasm.Inn.I64))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I64))), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (8 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.SET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (4294967295 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.BR_IF (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)))]), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)))]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := []
  results := [(@Jeongbon.Wasm.valtype.I64)]
  extra := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)]
  defaults := [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0))]
  callees := []
  nums := [("mem", [0])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end CartEx.Fn.total
