-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import TallyEx.Lock
import TallyEx.Fn.Index
import TallyEx.Fn.add.Body
import TallyEx.Fn.largest.Body
import TallyEx.Fn.reset.Body
import TallyEx.Fn.sum.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace TallyEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 13, 3, 96, 1, 127, 1, 127, 96, 0, 1, 127, 96, 0, 0, 3, 5, 4, 0, 1, 2, 1, 4, 5, 1, 112, 1, 1, 1, 5, 3, 1, 0, 17, 6, 9, 1, 127, 1, 65, 128, 128, 192, 0, 11, 7, 40, 5, 6, 109, 101, 109, 111, 114, 121, 2, 0, 3, 97, 100, 100, 0, 0, 3, 115, 117, 109, 0, 3, 7, 108, 97, 114, 103, 101, 115, 116, 0, 1, 5, 114, 101, 115, 101, 116, 0, 2, 10, 223, 1, 4, 62, 1, 2, 127, 65, 0, 33, 1, 2, 64, 65, 0, 40, 2, 128, 128, 192, 128, 0, 34, 2, 65, 128, 2, 70, 13, 0, 32, 2, 65, 2, 116, 32, 0, 54, 2, 144, 128, 192, 128, 0, 65, 1, 33, 1, 65, 0, 32, 2, 65, 1, 106, 54, 2, 128, 128, 192, 128, 0, 11, 32, 1, 11, 75, 1, 4, 127, 65, 0, 33, 0, 2, 64, 65, 0, 40, 2, 128, 128, 192, 128, 0, 34, 1, 69, 13, 0, 65, 0, 33, 0, 65, 144, 128, 192, 128, 0, 33, 2, 3, 64, 32, 2, 40, 2, 0, 34, 3, 32, 0, 32, 3, 32, 0, 75, 27, 33, 0, 32, 2, 65, 4, 106, 33, 2, 32, 1, 65, 127, 106, 34, 1, 13, 0, 11, 11, 32, 0, 11, 13, 0, 65, 0, 65, 0, 54, 2, 128, 128, 192, 128, 0, 11, 68, 1, 3, 127, 65, 0, 33, 0, 2, 64, 65, 0, 40, 2, 128, 128, 192, 128, 0, 34, 1, 69, 13, 0, 65, 0, 33, 0, 65, 144, 128, 192, 128, 0, 33, 2, 3, 64, 32, 2, 40, 2, 0, 32, 0, 106, 33, 0, 32, 2, 65, 4, 106, 33, 2, 32, 1, 65, 127, 106, 34, 1, 13, 0, 11, 11, 32, 0, 11]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("add", 0), ("largest", 1), ("reset", 2), ("sum", 3)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("add", 0), ("sum", 3), ("largest", 1), ("reset", 2)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_add {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.add.ty Fn.Index.add) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.add.body Fn.Index.add) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_largest {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.largest.ty Fn.Index.largest) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.largest.body Fn.Index.largest) [] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_reset {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.reset.ty Fn.Index.reset) []
      (Fn.reset.body Fn.Index.reset) [] [] [] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_sum {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.sum.ty Fn.Index.sum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.sum.body Fn.Index.sum) [] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end TallyEx.Asm
