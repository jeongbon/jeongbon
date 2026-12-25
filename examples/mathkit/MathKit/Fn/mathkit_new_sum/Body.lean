-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace MathKit.Fn.mathkit_new_sum
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := [(@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32))]

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.CALL (ι.f 0)), (@Jeongbon.Wasm.instr.BLOCK (@Jeongbon.Wasm.blocktype._RESULT (@Option.none.{0} (@Jeongbon.Wasm.valtype))) [(@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (16 : Nat))), (@Jeongbon.Wasm.instr.CALL (ι.f 1)), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.BR_IF (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (8 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (16 : Nat))), (@Jeongbon.Wasm.instr.CALL (ι.f 2)), (@Jeongbon.Wasm.instr.UNREACHABLE)]), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I64) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I64))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (3 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (8 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.CVTOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.cvtop__.inst0.EXTEND (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sx.U))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CVTOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.cvtop__.inst0.EXTEND (@Jeongbon.Wasm.Inn.I32) (@Jeongbon.Wasm.Inn.I64) (@Jeongbon.Wasm.sx.U))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I64))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I64) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I64))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (3 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)))]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  results := [(@Jeongbon.Wasm.valtype.I32)]
  extra := [(@Jeongbon.Wasm.valtype.I32)]
  defaults := [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))]
  callees := [("__rustc___rust_no_alloc_shim_is_unstable_v2", 0, 0), ("jb_alloc", 1, 1), ("alloc_alloc_handle_alloc_error", 2, 0)]
  nums := [("mem", [0])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end MathKit.Fn.mathkit_new_sum
