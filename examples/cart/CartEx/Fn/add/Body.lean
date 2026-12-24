-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

set_option linter.unusedVariables false

namespace CartEx.Fn.add
open Jeongbon.Wasm Jeongbon.Tool

/-- 함수 타입 번호 -/
def ty (ι : Ix) : typeidx := (ι.t 0)

/-- 지역 변수 -/
def locals (ι : Ix) : List «local» := [(@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32)), (@Jeongbon.Wasm.local.LOCAL (@Jeongbon.Wasm.valtype.I32))]

/-- 본문 -/
def body (ι : Ix) : List instr := [(@Jeongbon.Wasm.instr.BLOCK (@Jeongbon.Wasm.blocktype._RESULT (@Option.none.{0} (@Jeongbon.Wasm.valtype))) [(@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (1048628 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (1048620 : Nat)))), (@Jeongbon.Wasm.instr.RELOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.relop_.inst0.NE (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.BR_IF (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.CALL (ι.f 0))]), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.LOAD (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.loadop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (1048624 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.SHL (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.«LOCAL.TEE» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (4 : Nat)))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (3 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat)))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (0 : Nat))), (@Jeongbon.Wasm.instr.«LOCAL.GET» (@Jeongbon.Wasm.uN.«%» _ (2 : Nat))), (@Jeongbon.Wasm.instr.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ (1 : Nat))), (@Jeongbon.Wasm.instr.BINOP (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.binop_.inst0.ADD (@Jeongbon.Wasm.Inn.I32))), (@Jeongbon.Wasm.instr.STORE (@Jeongbon.Wasm.numtype.I32) (@Option.none.{0} (@Jeongbon.Wasm.storeop_ (@Jeongbon.Wasm.numtype.I32))) (ι.mem 0) (@Jeongbon.Wasm.memarg.mk (@Jeongbon.Wasm.uN.«%» _ (2 : Nat)) (@Jeongbon.Wasm.uN.«%» _ (1048628 : Nat))))]

/-- 겉모양과 부르는 함수들 -/
def sig : Sig where
  params := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  results := []
  extra := [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
  defaults := [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))]
  callees := [("alloc_raw_vec_RawVec_cart_Item_grow_one", 0, 0)]
  nums := [("mem", [0])]

def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)

end CartEx.Fn.add
