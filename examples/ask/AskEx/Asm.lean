-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import AskEx.Lock
import AskEx.Fn.Index
import AskEx.Fn._async_lift_ask.Body
import AskEx.Fn.ask_take.Body
import AskEx.Fn.ask_sleep.Body
import AskEx.Fn.ask_answer.Body
import AskEx.Fn._callback__async_lift_ask.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace AskEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 36, 7, 96, 0, 1, 126, 96, 1, 127, 0, 96, 2, 127, 127, 1, 127, 96, 0, 1, 127, 96, 2, 127, 127, 0, 96, 1, 127, 1, 127, 96, 3, 127, 127, 127, 1, 127, 2, 195, 3, 13, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 17, 91, 102, 117, 116, 117, 114, 101, 45, 110, 101, 119, 45, 49, 93, 97, 115, 107, 0, 0, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 16, 91, 116, 97, 115, 107, 45, 114, 101, 116, 117, 114, 110, 93, 97, 115, 107, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 18, 91, 102, 117, 116, 117, 114, 101, 45, 114, 101, 97, 100, 45, 48, 93, 97, 115, 107, 0, 2, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 27, 91, 102, 117, 116, 117, 114, 101, 45, 100, 114, 111, 112, 45, 114, 101, 97, 100, 97, 98, 108, 101, 45, 48, 93, 97, 115, 107, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 19, 91, 102, 117, 116, 117, 114, 101, 45, 119, 114, 105, 116, 101, 45, 49, 93, 97, 115, 107, 0, 2, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 27, 91, 102, 117, 116, 117, 114, 101, 45, 100, 114, 111, 112, 45, 119, 114, 105, 116, 97, 98, 108, 101, 45, 49, 93, 97, 115, 107, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 31, 91, 97, 115, 121, 110, 99, 45, 108, 111, 119, 101, 114, 93, 91, 102, 117, 116, 117, 114, 101, 45, 114, 101, 97, 100, 45, 48, 93, 97, 115, 107, 0, 2, 5, 36, 114, 111, 111, 116, 15, 91, 99, 111, 110, 116, 101, 120, 116, 45, 103, 101, 116, 45, 48, 93, 0, 3, 5, 36, 114, 111, 111, 116, 15, 91, 119, 97, 105, 116, 97, 98, 108, 101, 45, 106, 111, 105, 110, 93, 0, 4, 5, 36, 114, 111, 111, 116, 19, 91, 119, 97, 105, 116, 97, 98, 108, 101, 45, 115, 101, 116, 45, 100, 114, 111, 112, 93, 0, 1, 5, 36, 114, 111, 111, 116, 18, 91, 119, 97, 105, 116, 97, 98, 108, 101, 45, 115, 101, 116, 45, 110, 101, 119, 93, 0, 3, 5, 36, 114, 111, 111, 116, 15, 91, 99, 111, 110, 116, 101, 120, 116, 45, 115, 101, 116, 45, 48, 93, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 32, 91, 97, 115, 121, 110, 99, 45, 108, 111, 119, 101, 114, 93, 91, 102, 117, 116, 117, 114, 101, 45, 119, 114, 105, 116, 101, 45, 49, 93, 97, 115, 107, 0, 2, 3, 6, 5, 5, 5, 2, 6, 6, 5, 3, 1, 0, 17, 7, 56, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 15, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 97, 115, 107, 0, 13, 25, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 97, 115, 107, 0, 17, 10, 252, 4, 5, 166, 1, 2, 1, 126, 3, 127, 16, 128, 128, 128, 128, 0, 34, 1, 167, 16, 129, 128, 128, 128, 0, 32, 1, 66, 32, 136, 167, 34, 2, 16, 142, 128, 128, 128, 0, 34, 3, 65, 2, 116, 65, 128, 130, 192, 128, 0, 106, 33, 4, 2, 64, 32, 3, 65, 192, 0, 71, 13, 0, 32, 0, 32, 4, 16, 130, 128, 128, 128, 0, 33, 3, 32, 0, 16, 131, 128, 128, 128, 0, 32, 4, 65, 0, 32, 4, 40, 2, 0, 65, 1, 116, 65, 1, 114, 32, 3, 27, 54, 2, 0, 32, 2, 32, 4, 16, 132, 128, 128, 128, 0, 26, 32, 2, 16, 133, 128, 128, 128, 0, 65, 0, 15, 11, 2, 64, 32, 0, 32, 4, 16, 134, 128, 128, 128, 0, 34, 4, 65, 127, 71, 13, 0, 32, 3, 32, 0, 16, 143, 128, 128, 128, 0, 15, 11, 32, 3, 32, 0, 32, 4, 16, 144, 128, 128, 128, 0, 11, 202, 1, 1, 4, 127, 65, 0, 33, 1, 65, 3, 33, 2, 65, 128, 126, 33, 3, 2, 64, 2, 64, 2, 64, 2, 64, 3, 64, 32, 1, 65, 2, 116, 33, 4, 32, 3, 65, 128, 130, 192, 128, 0, 106, 40, 2, 0, 69, 13, 1, 32, 3, 65, 132, 130, 192, 128, 0, 106, 40, 2, 0, 69, 13, 2, 32, 3, 65, 136, 130, 192, 128, 0, 106, 40, 2, 0, 69, 13, 3, 32, 3, 65, 140, 130, 192, 128, 0, 106, 40, 2, 0, 69, 13, 4, 32, 2, 65, 4, 106, 33, 2, 32, 1, 65, 4, 106, 33, 1, 32, 3, 65, 16, 106, 34, 3, 13, 0, 11, 65, 192, 0, 15, 11, 32, 4, 65, 128, 128, 192, 128, 0, 106, 32, 0, 54, 2, 0, 32, 2, 65, 125, 106, 15, 11, 32, 4, 65, 132, 128, 192, 128, 0, 106, 32, 0, 54, 2, 0, 32, 2, 65, 126, 106, 15, 11, 32, 4, 65, 136, 128, 192, 128, 0, 106, 32, 0, 54, 2, 0, 32, 2, 65, 127, 106, 15, 11, 32, 3, 65, 140, 130, 192, 128, 0, 106, 32, 0, 54, 2, 0, 32, 2, 11, 53, 1, 1, 127, 32, 1, 16, 138, 128, 128, 128, 0, 34, 2, 16, 136, 128, 128, 128, 0, 32, 0, 65, 2, 116, 65, 132, 132, 192, 128, 0, 106, 32, 2, 54, 2, 0, 32, 0, 16, 139, 128, 128, 128, 0, 32, 2, 65, 4, 116, 65, 2, 114, 11, 110, 1, 1, 127, 32, 1, 16, 131, 128, 128, 128, 0, 32, 0, 65, 2, 116, 34, 3, 65, 128, 130, 192, 128, 0, 106, 34, 1, 65, 0, 32, 1, 40, 2, 0, 65, 1, 116, 65, 1, 114, 32, 2, 27, 54, 2, 0, 2, 64, 32, 3, 65, 128, 128, 192, 128, 0, 106, 34, 2, 40, 2, 0, 34, 3, 32, 1, 16, 140, 128, 128, 128, 0, 65, 127, 71, 13, 0, 32, 0, 32, 3, 16, 143, 128, 128, 128, 0, 15, 11, 32, 2, 40, 2, 0, 16, 133, 128, 128, 128, 0, 32, 2, 65, 0, 54, 2, 0, 65, 0, 11, 97, 1, 2, 127, 16, 135, 128, 128, 128, 0, 33, 3, 32, 1, 65, 0, 16, 136, 128, 128, 128, 0, 32, 3, 65, 2, 116, 34, 4, 65, 132, 132, 192, 128, 0, 106, 40, 2, 0, 16, 137, 128, 128, 128, 0, 2, 64, 32, 0, 65, 4, 71, 13, 0, 32, 3, 32, 1, 32, 2, 16, 144, 128, 128, 128, 0, 15, 11, 32, 4, 65, 128, 128, 192, 128, 0, 106, 34, 1, 40, 2, 0, 16, 133, 128, 128, 128, 0, 32, 1, 65, 0, 54, 2, 0, 65, 0, 11, 0, 216, 4, 4, 110, 97, 109, 101, 0, 9, 8, 97, 115, 107, 46, 119, 97, 115, 109, 1, 197, 4, 18, 0, 33, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 48, 102, 117, 116, 117, 114, 101, 95, 110, 101, 119, 1, 34, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 49, 116, 97, 115, 107, 95, 114, 101, 116, 117, 114, 110, 2, 31, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 57, 114, 101, 97, 100, 95, 119, 97, 105, 116, 3, 36, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 51, 100, 114, 111, 112, 95, 114, 101, 97, 100, 97, 98, 108, 101, 4, 33, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 48, 119, 114, 105, 116, 101, 95, 119, 97, 105, 116, 5, 36, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 51, 100, 114, 111, 112, 95, 119, 114, 105, 116, 97, 98, 108, 101, 6, 33, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 48, 114, 101, 97, 100, 95, 115, 116, 97, 114, 116, 7, 34, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 49, 99, 111, 110, 116, 101, 120, 116, 95, 103, 101, 116, 8, 26, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 52, 106, 111, 105, 110, 9, 30, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 56, 115, 101, 116, 95, 100, 114, 111, 112, 10, 29, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 55, 115, 101, 116, 95, 110, 101, 119, 11, 34, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 49, 99, 111, 110, 116, 101, 120, 116, 95, 115, 101, 116, 12, 34, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 49, 49, 119, 114, 105, 116, 101, 95, 115, 116, 97, 114, 116, 13, 15, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 97, 115, 107, 14, 26, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 52, 116, 97, 107, 101, 15, 27, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 53, 115, 108, 101, 101, 112, 16, 28, 95, 82, 78, 118, 67, 115, 54, 76, 101, 89, 85, 86, 55, 79, 84, 69, 95, 51, 97, 115, 107, 54, 97, 110, 115, 119, 101, 114, 17, 25, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 97, 115, 107, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("_async_lift_ask", 13), ("ask_take", 14), ("ask_sleep", 15), ("ask_answer", 16), ("_callback__async_lift_ask", 17)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("[async-lift]ask", 13), ("[callback][async-lift]ask", 17)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([], [(@Jeongbon.Wasm.valtype.I64)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn__async_lift_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[13]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._async_lift_ask.ty Fn.Index._async_lift_ask) [(@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn._async_lift_ask.body Fn.Index._async_lift_ask) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_ask_take {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[14]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ask_take.ty Fn.Index.ask_take) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.ask_take.body Fn.Index.ask_take) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_ask_sleep {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[15]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ask_sleep.ty Fn.Index.ask_sleep) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.ask_sleep.body Fn.Index.ask_sleep) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_ask_answer {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[16]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ask_answer.ty Fn.Index.ask_answer) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.ask_answer.body Fn.Index.ask_answer) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn__callback__async_lift_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[17]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._callback__async_lift_ask.ty Fn.Index._callback__async_lift_ask) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn._callback__async_lift_ask.body Fn.Index._callback__async_lift_ask) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[future-new-1]ask` -/
theorem imp__future_new_1_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ HostFacts fi 0 [] [(@Jeongbon.Wasm.valtype.I64)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[task-return]ask` -/
theorem imp__task_return_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ HostFacts fi 1 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[future-read-0]ask` -/
theorem imp__future_read_0_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ HostFacts fi 2 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[future-drop-readable-0]ask` -/
theorem imp__future_drop_readable_0_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ HostFacts fi 3 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[future-write-1]ask` -/
theorem imp__future_write_1_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ HostFacts fi 4 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[future-drop-writable-1]ask` -/
theorem imp__future_drop_writable_1_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ HostFacts fi 5 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[async-lower][future-read-0]ask` -/
theorem imp__async_lower__future_read_0_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ HostFacts fi 6 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[context-get-0]` -/
theorem imp__context_get_0_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ HostFacts fi 7 [] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[waitable-join]` -/
theorem imp__waitable_join_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ HostFacts fi 8 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[waitable-set-drop]` -/
theorem imp__waitable_set_drop_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[9]? = some fi ∧ HostFacts fi 9 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[waitable-set-new]` -/
theorem imp__waitable_set_new_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[10]? = some fi ∧ HostFacts fi 10 [] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[context-set-0]` -/
theorem imp__context_set_0_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[11]? = some fi ∧ HostFacts fi 11 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[async-lower][future-write-1]ask` -/
theorem imp__async_lower__future_write_1_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[12]? = some fi ∧ HostFacts fi 12 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- 바깥 함수들의 이름 (번호 순서) -/
def imps : List String := ["[export]$root.[future-new-1]ask", "[export]$root.[task-return]ask", "[export]$root.[future-read-0]ask", "[export]$root.[future-drop-readable-0]ask", "[export]$root.[future-write-1]ask", "[export]$root.[future-drop-writable-1]ask", "[export]$root.[async-lower][future-read-0]ask", "$root.[context-get-0]", "$root.[waitable-join]", "$root.[waitable-set-drop]", "$root.[waitable-set-new]", "$root.[context-set-0]", "[export]$root.[async-lower][future-write-1]ask"]

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end AskEx.Asm
