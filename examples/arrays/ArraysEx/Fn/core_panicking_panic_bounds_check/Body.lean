-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace ArraysEx.Fn.core_panicking_panic_bounds_check
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := [(@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32)), (@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I64))]

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.«GLOBAL.GET» (ι.g 0)), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (32 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.SUB (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.SET» (ι.g 0)), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (12 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (8 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.CVTOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.cvtop__.inst0.EXTEND (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sx.U))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ (32 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.binop_.inst0.SHL (@Jeongbon.Wasm.Inn.I64))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (8 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.CVTOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.cvtop__.inst0.EXTEND (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sx.U))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.binop_.inst0.OR (@Jeongbon.Wasm.Inn.I64))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I64) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I64))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (3 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (24 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (12 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.CVTOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.cvtop__.inst0.EXTEND (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sx.U))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.binop_.inst0.OR (@Jeongbon.Wasm.Inn.I64))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I64) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I64))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (3 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (16 : Nat)))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (1048576 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (16 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.CALL (ι.f 0)), (@Jeongbon.Wasm.instr.UNREACHABLE)]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  results := []
  extra := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)]
  defaults := [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0))]
  callees := [("core_panicking_panic_fmt", 3, 0)]
  nums := [("g", [0]), ("mem", [0])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end ArraysEx.Fn.core_panicking_panic_bounds_check
