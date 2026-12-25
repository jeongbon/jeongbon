-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import CountEx.Lock
import CountEx.Fn.Index
import CountEx.Fn._async_lift_count.Body
import CountEx.Fn.count_fill.Body
import CountEx.Fn._callback__async_lift_count.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace CountEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 26, 5, 96, 0, 1, 126, 96, 1, 127, 0, 96, 3, 127, 127, 127, 1, 127, 96, 1, 127, 1, 127, 96, 2, 127, 127, 0, 2, 156, 1, 4, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 19, 91, 115, 116, 114, 101, 97, 109, 45, 110, 101, 119, 45, 48, 93, 99, 111, 117, 110, 116, 0, 0, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 18, 91, 116, 97, 115, 107, 45, 114, 101, 116, 117, 114, 110, 93, 99, 111, 117, 110, 116, 0, 1, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 21, 91, 115, 116, 114, 101, 97, 109, 45, 119, 114, 105, 116, 101, 45, 48, 93, 99, 111, 117, 110, 116, 0, 2, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 29, 91, 115, 116, 114, 101, 97, 109, 45, 100, 114, 111, 112, 45, 119, 114, 105, 116, 97, 98, 108, 101, 45, 48, 93, 99, 111, 117, 110, 116, 0, 1, 3, 4, 3, 3, 4, 2, 5, 3, 1, 0, 17, 7, 60, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 17, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 99, 111, 117, 110, 116, 0, 4, 27, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 99, 111, 117, 110, 116, 0, 6, 10, 204, 2, 3, 122, 2, 1, 126, 3, 127, 16, 128, 128, 128, 128, 0, 34, 1, 167, 16, 129, 128, 128, 128, 0, 32, 1, 66, 32, 136, 167, 33, 2, 2, 64, 32, 0, 69, 13, 0, 65, 0, 33, 3, 3, 64, 32, 0, 32, 3, 107, 34, 4, 65, 192, 0, 32, 4, 65, 192, 0, 73, 27, 34, 4, 32, 3, 16, 133, 128, 128, 128, 0, 32, 2, 65, 128, 128, 192, 128, 0, 32, 4, 16, 130, 128, 128, 128, 0, 34, 4, 65, 15, 113, 65, 1, 70, 13, 1, 32, 4, 65, 4, 118, 32, 3, 106, 34, 3, 32, 0, 73, 13, 0, 11, 11, 32, 2, 16, 131, 128, 128, 128, 0, 65, 0, 11, 201, 1, 1, 3, 127, 2, 64, 32, 0, 69, 13, 0, 32, 0, 65, 127, 106, 34, 2, 65, 63, 32, 2, 65, 63, 73, 27, 65, 1, 106, 34, 3, 65, 3, 113, 33, 4, 65, 0, 33, 2, 2, 64, 32, 0, 65, 4, 73, 13, 0, 32, 3, 65, 2, 116, 65, 112, 113, 33, 0, 65, 0, 33, 2, 3, 64, 32, 2, 65, 140, 128, 192, 128, 0, 106, 32, 1, 65, 3, 106, 54, 2, 0, 32, 2, 65, 136, 128, 192, 128, 0, 106, 32, 1, 65, 2, 106, 54, 2, 0, 32, 2, 65, 132, 128, 192, 128, 0, 106, 32, 1, 65, 1, 106, 54, 2, 0, 32, 2, 65, 128, 128, 192, 128, 0, 106, 32, 1, 54, 2, 0, 32, 1, 65, 4, 106, 33, 1, 32, 0, 32, 2, 65, 16, 106, 34, 2, 71, 13, 0, 11, 32, 4, 69, 13, 1, 11, 32, 2, 65, 128, 128, 192, 128, 0, 106, 33, 2, 3, 64, 32, 2, 32, 1, 54, 2, 0, 32, 2, 65, 4, 106, 33, 2, 32, 1, 65, 1, 106, 33, 1, 32, 4, 65, 127, 106, 34, 4, 13, 0, 11, 11, 11, 4, 0, 65, 0, 11, 0, 129, 2, 4, 110, 97, 109, 101, 0, 11, 10, 99, 111, 117, 110, 116, 46, 119, 97, 115, 109, 1, 236, 1, 7, 0, 36, 95, 82, 78, 118, 67, 115, 101, 65, 55, 105, 101, 84, 115, 118, 77, 116, 120, 95, 53, 99, 111, 117, 110, 116, 49, 48, 115, 116, 114, 101, 97, 109, 95, 110, 101, 119, 1, 37, 95, 82, 78, 118, 67, 115, 101, 65, 55, 105, 101, 84, 115, 118, 77, 116, 120, 95, 53, 99, 111, 117, 110, 116, 49, 49, 116, 97, 115, 107, 95, 114, 101, 116, 117, 114, 110, 2, 38, 95, 82, 78, 118, 67, 115, 101, 65, 55, 105, 101, 84, 115, 118, 77, 116, 120, 95, 53, 99, 111, 117, 110, 116, 49, 50, 115, 116, 114, 101, 97, 109, 95, 119, 114, 105, 116, 101, 3, 37, 95, 82, 78, 118, 67, 115, 101, 65, 55, 105, 101, 84, 115, 118, 77, 116, 120, 95, 53, 99, 111, 117, 110, 116, 49, 49, 115, 116, 114, 101, 97, 109, 95, 100, 114, 111, 112, 4, 17, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 99, 111, 117, 110, 116, 5, 29, 95, 82, 78, 118, 67, 115, 101, 65, 55, 105, 101, 84, 115, 118, 77, 116, 120, 95, 53, 99, 111, 117, 110, 116, 52, 102, 105, 108, 108, 6, 27, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 99, 111, 117, 110, 116, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("_async_lift_count", 4), ("count_fill", 5), ("_callback__async_lift_count", 6)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("[async-lift]count", 4), ("[callback][async-lift]count", 6)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([], [(@Jeongbon.Wasm.valtype.I64)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn__async_lift_count {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._async_lift_count.ty Fn.Index._async_lift_count) [(@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn._async_lift_count.body Fn.Index._async_lift_count) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_count_fill {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.count_fill.ty Fn.Index.count_fill) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.count_fill.body Fn.Index.count_fill) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn__callback__async_lift_count {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._callback__async_lift_count.ty Fn.Index._callback__async_lift_count) []
      (Fn._callback__async_lift_count.body Fn.Index._callback__async_lift_count) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-new-0]count` -/
theorem imp__stream_new_0_count {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ HostFacts fi 0 [] [(@Jeongbon.Wasm.valtype.I64)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[task-return]count` -/
theorem imp__task_return_count {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ HostFacts fi 1 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-write-0]count` -/
theorem imp__stream_write_0_count {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ HostFacts fi 2 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[stream-drop-writable-0]count` -/
theorem imp__stream_drop_writable_0_count {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ HostFacts fi 3 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- 바깥 함수들의 이름 (번호 순서) -/
def imps : List String := ["[export]$root.[stream-new-0]count", "[export]$root.[task-return]count", "[export]$root.[stream-write-0]count", "[export]$root.[stream-drop-writable-0]count"]

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end CountEx.Asm
