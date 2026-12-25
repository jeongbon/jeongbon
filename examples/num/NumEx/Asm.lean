-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import NumEx.Lock
import NumEx.Fn.Index
import NumEx.Fn.addf.Body
import NumEx.Fn.mul.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace NumEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 13, 2, 96, 2, 124, 124, 1, 124, 96, 2, 126, 126, 1, 126, 3, 3, 2, 0, 1, 5, 3, 1, 0, 16, 7, 23, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 4, 97, 100, 100, 102, 0, 0, 3, 109, 117, 108, 0, 1, 10, 17, 2, 7, 0, 32, 0, 32, 1, 160, 11, 7, 0, 32, 1, 32, 0, 126, 11, 0, 30, 4, 110, 97, 109, 101, 0, 9, 8, 110, 117, 109, 46, 119, 97, 115, 109, 1, 12, 2, 0, 4, 97, 100, 100, 102, 1, 3, 109, 117, 108, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("addf", 0), ("mul", 1)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("addf", 0), ("mul", 1)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.F64), (@Jeongbon.Wasm.valtype.F64)], [(@Jeongbon.Wasm.valtype.F64)]),
  ([(@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I64)], [(@Jeongbon.Wasm.valtype.I64)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_addf {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.addf.ty Fn.Index.addf) []
      (Fn.addf.body Fn.Index.addf) [(@Jeongbon.Wasm.valtype.F64), (@Jeongbon.Wasm.valtype.F64)] [(@Jeongbon.Wasm.valtype.F64)] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_mul {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.mul.ty Fn.Index.mul) []
      (Fn.mul.body Fn.Index.mul) [(@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I64)] [(@Jeongbon.Wasm.valtype.I64)] [] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end NumEx.Asm
