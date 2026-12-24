-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import RelayEx.Lock
import RelayEx.Fn.Index
import RelayEx.Fn._async_lift_run.Body
import RelayEx.Fn._callback__async_lift_run.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace RelayEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 32, 6, 96, 2, 127, 127, 1, 127, 96, 1, 127, 0, 96, 0, 1, 127, 96, 2, 127, 127, 0, 96, 1, 127, 1, 127, 96, 3, 127, 127, 127, 1, 127, 2, 207, 1, 8, 3, 115, 118, 99, 16, 91, 97, 115, 121, 110, 99, 45, 108, 111, 119, 101, 114, 93, 97, 115, 107, 0, 0, 13, 91, 101, 120, 112, 111, 114, 116, 93, 36, 114, 111, 111, 116, 16, 91, 116, 97, 115, 107, 45, 114, 101, 116, 117, 114, 110, 93, 114, 117, 110, 0, 1, 5, 36, 114, 111, 111, 116, 15, 91, 99, 111, 110, 116, 101, 120, 116, 45, 115, 101, 116, 45, 48, 93, 0, 1, 5, 36, 114, 111, 111, 116, 18, 91, 119, 97, 105, 116, 97, 98, 108, 101, 45, 115, 101, 116, 45, 110, 101, 119, 93, 0, 2, 5, 36, 114, 111, 111, 116, 15, 91, 119, 97, 105, 116, 97, 98, 108, 101, 45, 106, 111, 105, 110, 93, 0, 3, 5, 36, 114, 111, 111, 116, 14, 91, 115, 117, 98, 116, 97, 115, 107, 45, 100, 114, 111, 112, 93, 0, 1, 5, 36, 114, 111, 111, 116, 19, 91, 119, 97, 105, 116, 97, 98, 108, 101, 45, 115, 101, 116, 45, 100, 114, 111, 112, 93, 0, 1, 5, 36, 114, 111, 111, 116, 15, 91, 99, 111, 110, 116, 101, 120, 116, 45, 103, 101, 116, 45, 48, 93, 0, 2, 3, 3, 2, 4, 5, 5, 3, 1, 0, 17, 7, 56, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 15, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 114, 117, 110, 0, 8, 25, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 114, 117, 110, 0, 9, 10, 195, 1, 2, 111, 1, 1, 127, 2, 64, 32, 0, 65, 128, 128, 192, 128, 0, 16, 128, 128, 128, 128, 0, 34, 1, 65, 15, 113, 65, 2, 71, 13, 0, 65, 0, 40, 2, 128, 128, 192, 128, 0, 32, 0, 106, 16, 129, 128, 128, 128, 0, 65, 0, 15, 11, 32, 0, 16, 130, 128, 128, 128, 0, 32, 1, 65, 4, 118, 34, 1, 16, 131, 128, 128, 128, 0, 34, 0, 16, 132, 128, 128, 128, 0, 65, 0, 32, 0, 54, 2, 132, 128, 192, 128, 0, 65, 0, 32, 1, 54, 2, 136, 128, 192, 128, 0, 32, 0, 65, 4, 116, 65, 2, 114, 11, 81, 1, 1, 127, 65, 0, 40, 2, 132, 128, 192, 128, 0, 33, 3, 2, 64, 32, 2, 65, 2, 71, 13, 0, 65, 0, 40, 2, 136, 128, 192, 128, 0, 16, 133, 128, 128, 128, 0, 32, 3, 16, 134, 128, 128, 128, 0, 65, 0, 40, 2, 128, 128, 192, 128, 0, 16, 135, 128, 128, 128, 0, 106, 16, 129, 128, 128, 128, 0, 65, 0, 15, 11, 32, 3, 65, 4, 116, 65, 2, 114, 11, 0, 225, 2, 4, 110, 97, 109, 101, 0, 11, 10, 114, 101, 108, 97, 121, 46, 119, 97, 115, 109, 1, 204, 2, 10, 0, 28, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 51, 97, 115, 107, 1, 37, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 49, 49, 116, 97, 115, 107, 95, 114, 101, 116, 117, 114, 110, 2, 37, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 49, 49, 99, 111, 110, 116, 101, 120, 116, 95, 115, 101, 116, 3, 32, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 55, 115, 101, 116, 95, 110, 101, 119, 4, 29, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 52, 106, 111, 105, 110, 5, 38, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 49, 50, 115, 117, 98, 116, 97, 115, 107, 95, 100, 114, 111, 112, 6, 33, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 56, 115, 101, 116, 95, 100, 114, 111, 112, 7, 37, 95, 82, 78, 118, 67, 115, 97, 86, 115, 104, 116, 121, 66, 85, 105, 55, 78, 95, 53, 114, 101, 108, 97, 121, 49, 49, 99, 111, 110, 116, 101, 120, 116, 95, 103, 101, 116, 8, 15, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 114, 117, 110, 9, 25, 91, 99, 97, 108, 108, 98, 97, 99, 107, 93, 91, 97, 115, 121, 110, 99, 45, 108, 105, 102, 116, 93, 114, 117, 110, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("_async_lift_run", 8), ("_callback__async_lift_run", 9)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("[async-lift]run", 8), ("[callback][async-lift]run", 9)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn__async_lift_run {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._async_lift_run.ty Fn.Index._async_lift_run) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn._async_lift_run.body Fn.Index._async_lift_run) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn__callback__async_lift_run {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[9]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn._callback__async_lift_run.ty Fn.Index._callback__async_lift_run) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn._callback__async_lift_run.body Fn.Index._callback__async_lift_run) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

/-- `svc.[async-lower]ask` -/
theorem imp__async_lower_ask {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ HostFacts fi 0 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `[export]$root.[task-return]run` -/
theorem imp__task_return_run {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ HostFacts fi 1 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[context-set-0]` -/
theorem imp__context_set_0_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ HostFacts fi 2 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[waitable-set-new]` -/
theorem imp__waitable_set_new_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ HostFacts fi 3 [] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[waitable-join]` -/
theorem imp__waitable_join_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ HostFacts fi 4 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[subtask-drop]` -/
theorem imp__subtask_drop_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ HostFacts fi 5 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[waitable-set-drop]` -/
theorem imp__waitable_set_drop_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ HostFacts fi 6 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[context-get-0]` -/
theorem imp__context_get_0_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ HostFacts fi 7 [] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- 바깥 함수들의 이름 (번호 순서) -/
def imps : List String := ["svc.[async-lower]ask", "[export]$root.[task-return]run", "$root.[context-set-0]", "$root.[waitable-set-new]", "$root.[waitable-join]", "$root.[subtask-drop]", "$root.[waitable-set-drop]", "$root.[context-get-0]"]

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end RelayEx.Asm
