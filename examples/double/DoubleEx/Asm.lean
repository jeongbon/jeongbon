-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import DoubleEx.Lock
import DoubleEx.Fn.Index
import DoubleEx.Fn._async_lift_double.Body
import DoubleEx.Fn.double_twice.Body
import DoubleEx.Fn._callback__async_lift_double.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace DoubleEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 21, 4, 96, 0, 1, 126, 96, 1, 127, 0, 96, 3, 127, 127, 127, 1, 127, 96, 1, 127, 1, 127, 2, 245, 1, 6, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 20, 91, 115, 116, 114, 101, 97, 109, 45, 110, 101, 119, 45, 49, 93, 100, 111, 117, 98, 108, 101, 0, 0, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 19, 91, 116, 97, 115, 107, 45, 114, 101, 116, 117, 114, 110, 93, 100, 111, 117, 98, 108, 101, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 21, 91, 115, 116, 114, 101, 97, 109, 45, 114, 101, 97, 100, 45, 48, 93, 100, 111, 117, 98, 108, 101, 0, 2, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 22, 91, 115, 116, 114, 101, 97, 109, 45, 119, 114, 105, 116, 101, 45, 49, 93, 100, 111, 117, 98, 108, 101, 0, 2, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 30, 91, 115, 116, 114, 101, 97, 109, 45, 100, 114, 111, 112, 45, 114, 101, 97, 100, 97, 98, 108, 101, 45, 48, 93, 100, 111, 117, 98, 108, 101, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 30, 91, 115, 116, 114, 101, 97, 109, 45, 100, 114, 111, 112, 45, 119, 114, 105, 116, 97, 98, 108, 101, 45, 49, 93, 100, 111, 117, 98, 108, 101, 0, 1, 3, 4, 3, 3, 1, 2, 5, 3, 1, 0, 17, 7, 62, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 18, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 100, 111, 117, 98, 108, 101, 0, 6, 28, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 100, 111, 117, 98, 108, 101, 0, 8, 10, 187, 2, 3, 158, 1, 2, 1, 126, 5, 127, 16, 128, 128, 128, 128, 0, 34, 1, 167, 16, 129, 128, 128, 128, 0, 32, 1, 66, 32, 136, 167, 33, 2, 2, 64, 3, 64, 32, 0, 65, 128, 128, 192, 128, 0, 65, 192, 0, 16, 130, 128, 128, 128, 0, 34, 3, 65, 4, 118, 34, 4, 16, 135, 128, 128, 128, 0, 2, 64, 32, 4, 69, 13, 0, 65, 0, 33, 5, 3, 64, 32, 2, 32, 5, 65, 2, 116, 65, 128, 128, 192, 128, 0, 106, 32, 4, 32, 5, 107, 16, 131, 128, 128, 128, 0, 34, 6, 65, 15, 113, 65, 1, 70, 13, 3, 32, 6, 65, 4, 118, 32, 5, 106, 34, 5, 32, 4, 73, 13, 0, 11, 11, 32, 3, 65, 15, 113, 65, 1, 71, 13, 0, 11, 11, 32, 0, 16, 132, 128, 128, 128, 0, 32, 2, 16, 133, 128, 128, 128, 0, 65, 0, 11, 147, 1, 1, 3, 127, 2, 64, 32, 0, 69, 13, 0, 2, 64, 2, 64, 32, 0, 65, 127, 106, 34, 0, 13, 0, 65, 0, 33, 0, 12, 1, 11, 32, 0, 65, 63, 32, 0, 65, 63, 73, 27, 34, 1, 65, 1, 106, 65, 2, 116, 65, 120, 113, 33, 2, 65, 0, 33, 0, 3, 64, 32, 0, 65, 128, 128, 192, 128, 0, 106, 34, 3, 32, 3, 40, 2, 0, 65, 1, 116, 54, 2, 0, 32, 0, 65, 132, 128, 192, 128, 0, 106, 34, 3, 32, 3, 40, 2, 0, 65, 1, 116, 54, 2, 0, 32, 2, 32, 0, 65, 8, 106, 34, 0, 71, 13, 0, 11, 32, 1, 65, 1, 113, 13, 1, 11, 32, 0, 32, 0, 40, 2, 128, 128, 192, 128, 0, 65, 1, 116, 54, 2, 128, 128, 192, 128, 0, 11, 11, 4, 0, 65, 0, 11, 0, 236, 2, 4, 110, 97, 109, 101, 0, 12, 11, 100, 111, 117, 98, 108, 101, 46, 119, 97, 115, 109, 1, 214, 2, 9, 0, 37, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 49, 48, 115, 116, 114, 101, 97, 109, 95, 110, 101, 119, 1, 38, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 49, 49, 116, 97, 115, 107, 95, 114, 101, 116, 117, 114, 110, 2, 38, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 49, 49, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 3, 39, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 49, 50, 115, 116, 114, 101, 97, 109, 95, 119, 114, 105, 116, 101, 4, 47, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 50, 48, 115, 116, 114, 101, 97, 109, 95, 100, 114, 111, 112, 95, 114, 101, 97, 100, 97, 98, 108, 101, 5, 47, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 50, 48, 115, 116, 114, 101, 97, 109, 95, 100, 114, 111, 112, 95, 119, 114, 105, 116, 97, 98, 108, 101, 6, 18, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 100, 111, 117, 98, 108, 101, 7, 31, 95, 82, 78, 118, 67, 115, 56, 106, 115, 70, 97, 84, 72, 54, 77, 107, 105, 95, 54, 100, 111, 117, 98, 108, 101, 53, 116, 119, 105, 99, 101, 8, 28, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 100, 111, 117, 98, 108, 101, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("_async_lift_double", 6), ("double_twice", 7), ("_callback__async_lift_double", 8)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("[async-lift]double", 6), ("[callback][async-lift]double", 8)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([], [(@Jeongbon.Wasm.valtype.I64)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn__async_lift_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._async_lift_double.ty Fn.Index._async_lift_double) [(@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn._async_lift_double.body Fn.Index._async_lift_double) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_double_twice {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.double_twice.ty Fn.Index.double_twice) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.double_twice.body Fn.Index.double_twice) [(@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn__callback__async_lift_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._callback__async_lift_double.ty Fn.Index._callback__async_lift_double) []
      (Fn._callback__async_lift_double.body Fn.Index._callback__async_lift_double) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-new-1]double` -/
theorem imp__stream_new_1_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ HostFacts fi 0 [] [(@Jeongbon.Wasm.valtype.I64)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[task-return]double` -/
theorem imp__task_return_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ HostFacts fi 1 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-read-0]double` -/
theorem imp__stream_read_0_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ HostFacts fi 2 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-write-1]double` -/
theorem imp__stream_write_1_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ HostFacts fi 3 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-drop-readable-0]double` -/
theorem imp__stream_drop_readable_0_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ HostFacts fi 4 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-drop-writable-1]double` -/
theorem imp__stream_drop_writable_1_double {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ HostFacts fi 5 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- 바깥 함수들의 이름 (번호 순서) -/
def imps : List String := ["[export]$root.[stream-new-1]double", "[export]$root.[task-return]double", "[export]$root.[stream-read-0]double", "[export]$root.[stream-write-1]double", "[export]$root.[stream-drop-readable-0]double", "[export]$root.[stream-drop-writable-1]double"]

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end DoubleEx.Asm
