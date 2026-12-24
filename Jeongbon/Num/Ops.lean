import Jeongbon.Num.Twin

/-!
# 수 연산 전부의 계산 가능한 쌍둥이 (무신뢰, design.md 8.4)

`T.Wasm.«$binop_»` 들은 신뢰 대상 `«$binop_»`와 같다고 증명된, 실제로 돌아가는 함수다.
공식 시험(`scripts/numtest.py`)은 이것을 돌려 신뢰 대상 의미론이 표준과 맞는지 본다.
-/

namespace Jeongbon.Num
open Jeongbon.Wasm

deriving instance DecidableEq for uN
deriving instance DecidableEq for fNmag
deriving instance DecidableEq for fN

def cfsqrt [«$ND.Impl»] (N : Nat) (z : fN N) : List (fN N) :=
  if isNan z then nansL N [z]
  else if isInf z && fneg? z then nansL N []
  else if isInf z then [fInf N false]
  else if isZero z then [z]
  else if fneg? z then nansL N []
  else [cieeeA N (sqrtR (qOf z))]

theorem fsqrt_all : @«$fsqrt_» = @cfsqrt := by
  funext nd N z
  unfold «$fsqrt_» cfsqrt
  rw [ieeeR_all N .sqrt]

num_leaf ieeeQ cieeeQA ieeeQ_all
num_leaf «$reinterpret__» creint reint_all
num_leaf «$irem_» cirem irem_all
num_leaf «$fsqrt_» cfsqrt fsqrt_all

#jb_twin «$unop_» «$binop_» «$testop_» «$relop_» «$cvtop__»

end Jeongbon.Num
