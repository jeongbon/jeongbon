-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace MathKit.Fn.core_panicking_panic_nounwind_fmt
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := [(@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32))]

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.«GLOBAL.GET» (ι.g 0)), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (32 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.SUB (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«GLOBAL.SET» (ι.g 0)), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (16 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (12 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.some.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32)) (@Jeongbon.Wasm.storeop_.inst0.«%» (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.sz.«%» (8 : Nat)))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (29 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.some.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32)) (@Jeongbon.Wasm.storeop_.inst0.«%» (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.sz.«%» (8 : Nat)))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (28 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (24 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (12 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (20 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (4 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (20 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.CALL (ι.f 0)), (@Jeongbon.Wasm.instr.UNREACHABLE)]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  results := []
  extra := [(@Jeongbon.Wasm.valtype.I32)]
  defaults := [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))]
  callees := [("__rustc_rust_begin_unwind", 1, 0)]
  nums := [("g", [0]), ("mem", [0])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end MathKit.Fn.core_panicking_panic_nounwind_fmt
