-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import GreetEx.Lock
import GreetEx.Fn.Index
import GreetEx.Fn.greet_alloc_Heap_give.Body
import GreetEx.Fn.greet_alloc_Heap_take.Body
import GreetEx.Fn.cabi_post_greet.Body
import GreetEx.Fn.cabi_realloc.Body
import GreetEx.Fn.greet.Body
import GreetEx.Fn.alloc_raw_vec_capacity_overflow.Body
import GreetEx.Fn.core_panicking_panic_nounwind_fmt.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace GreetEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 32, 6, 96, 2, 127, 127, 0, 96, 1, 127, 1, 127, 96, 1, 127, 0, 96, 4, 127, 127, 127, 127, 1, 127, 96, 2, 127, 127, 1, 127, 96, 0, 0, 3, 8, 7, 0, 1, 2, 3, 4, 5, 5, 5, 3, 1, 0, 17, 7, 51, 4, 6, 109, 101, 109, 111, 114, 121, 2, 0, 15, 99, 97, 98, 105, 95, 112, 111, 115, 116, 95, 103, 114, 101, 101, 116, 0, 2, 12, 99, 97, 98, 105, 95, 114, 101, 97, 108, 108, 111, 99, 0, 3, 5, 103, 114, 101, 101, 116, 0, 4, 10, 184, 4, 7, 61, 0, 2, 64, 32, 1, 65, 128, 128, 128, 128, 1, 75, 13, 0, 32, 0, 65, 32, 32, 1, 65, 8, 32, 1, 65, 8, 75, 27, 65, 127, 106, 103, 107, 65, 2, 116, 34, 1, 40, 2, 148, 128, 192, 128, 0, 54, 2, 0, 32, 1, 32, 0, 54, 2, 148, 128, 192, 128, 0, 11, 11, 212, 1, 1, 4, 127, 65, 0, 33, 1, 2, 64, 2, 64, 2, 64, 32, 0, 65, 128, 128, 128, 128, 1, 75, 13, 0, 65, 32, 32, 0, 65, 8, 32, 0, 65, 8, 75, 27, 65, 127, 106, 103, 107, 34, 2, 65, 2, 116, 34, 1, 40, 2, 148, 128, 192, 128, 0, 34, 0, 13, 1, 65, 1, 32, 2, 116, 33, 0, 65, 0, 33, 1, 65, 0, 40, 2, 144, 128, 192, 128, 0, 33, 2, 63, 0, 33, 3, 2, 64, 32, 2, 69, 13, 0, 32, 0, 32, 2, 106, 65, 127, 106, 65, 0, 32, 0, 107, 113, 34, 2, 32, 0, 106, 34, 4, 32, 3, 65, 16, 116, 77, 13, 3, 11, 32, 3, 32, 0, 65, 255, 255, 3, 106, 65, 16, 118, 34, 2, 106, 65, 128, 192, 3, 75, 13, 0, 32, 2, 64, 0, 65, 127, 70, 13, 0, 65, 0, 32, 3, 65, 16, 116, 34, 1, 32, 0, 106, 54, 2, 144, 128, 192, 128, 0, 11, 32, 1, 15, 11, 32, 1, 65, 148, 128, 192, 128, 0, 106, 32, 0, 40, 2, 0, 54, 2, 0, 32, 0, 15, 11, 65, 0, 32, 4, 54, 2, 144, 128, 192, 128, 0, 32, 2, 11, 30, 1, 1, 127, 2, 64, 32, 0, 40, 2, 4, 34, 1, 69, 13, 0, 32, 0, 40, 2, 0, 32, 1, 16, 128, 128, 128, 128, 0, 11, 11, 73, 0, 2, 64, 2, 64, 32, 3, 69, 13, 0, 32, 3, 16, 129, 128, 128, 128, 0, 34, 2, 69, 13, 1, 32, 1, 69, 13, 0, 2, 64, 32, 1, 32, 3, 32, 1, 32, 3, 73, 27, 34, 3, 69, 13, 0, 32, 2, 32, 0, 32, 3, 252, 10, 0, 0, 11, 32, 0, 32, 1, 16, 128, 128, 128, 128, 0, 11, 32, 2, 15, 11, 0, 11, 170, 1, 1, 3, 127, 2, 64, 2, 64, 32, 1, 65, 8, 106, 34, 2, 65, 127, 76, 13, 0, 32, 2, 16, 129, 128, 128, 128, 0, 34, 3, 69, 13, 1, 32, 3, 65, 0, 40, 0, 131, 128, 192, 128, 0, 54, 0, 3, 32, 3, 65, 0, 40, 0, 128, 128, 192, 128, 0, 54, 0, 0, 32, 3, 65, 7, 106, 33, 4, 2, 64, 2, 64, 32, 1, 13, 0, 32, 4, 65, 33, 58, 0, 0, 12, 1, 11, 2, 64, 32, 1, 69, 13, 0, 32, 4, 32, 0, 32, 1, 252, 10, 0, 0, 11, 32, 3, 32, 1, 106, 65, 33, 58, 0, 7, 32, 0, 32, 1, 16, 128, 128, 128, 128, 0, 11, 65, 0, 32, 2, 54, 2, 140, 128, 192, 128, 0, 65, 0, 32, 3, 54, 2, 136, 128, 192, 128, 0, 65, 136, 128, 192, 128, 0, 15, 11, 16, 133, 128, 128, 128, 0, 0, 11, 16, 134, 128, 128, 128, 0, 0, 11, 9, 0, 16, 134, 128, 128, 128, 0, 0, 11, 3, 0, 0, 11, 11, 16, 1, 0, 65, 128, 128, 192, 0, 11, 7, 72, 101, 108, 108, 111, 44, 32, 0, 155, 2, 4, 110, 97, 109, 101, 0, 11, 10, 103, 114, 101, 101, 116, 46, 119, 97, 115, 109, 1, 250, 1, 7, 0, 48, 95, 82, 78, 118, 77, 78, 116, 67, 115, 53, 103, 99, 79, 103, 107, 66, 98, 52, 67, 67, 95, 53, 103, 114, 101, 101, 116, 53, 97, 108, 108, 111, 99, 78, 116, 66, 50, 95, 52, 72, 101, 97, 112, 52, 103, 105, 118, 101, 1, 48, 95, 82, 78, 118, 77, 78, 116, 67, 115, 53, 103, 99, 79, 103, 107, 66, 98, 52, 67, 67, 95, 53, 103, 114, 101, 101, 116, 53, 97, 108, 108, 111, 99, 78, 116, 66, 50, 95, 52, 72, 101, 97, 112, 52, 116, 97, 107, 101, 2, 15, 99, 97, 98, 105, 95, 112, 111, 115, 116, 95, 103, 114, 101, 101, 116, 3, 12, 99, 97, 98, 105, 95, 114, 101, 97, 108, 108, 111, 99, 4, 5, 103, 114, 101, 101, 116, 5, 53, 95, 82, 78, 118, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 49, 55, 99, 97, 112, 97, 99, 105, 116, 121, 95, 111, 118, 101, 114, 102, 108, 111, 119, 6, 54, 95, 82, 78, 118, 78, 116, 67, 115, 122, 109, 90, 122, 114, 107, 65, 54, 68, 67, 95, 52, 99, 111, 114, 101, 57, 112, 97, 110, 105, 99, 107, 105, 110, 103, 49, 56, 112, 97, 110, 105, 99, 95, 110, 111, 117, 110, 119, 105, 110, 100, 95, 102, 109, 116, 9, 10, 1, 0, 7, 46, 114, 111, 100, 97, 116, 97, 0, 78, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 2, 8, 108, 97, 110, 103, 117, 97, 103, 101, 1, 4, 82, 117, 115, 116, 0, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("greet_alloc_Heap_give", 0), ("greet_alloc_Heap_take", 1), ("cabi_post_greet", 2), ("cabi_realloc", 3), ("greet", 4), ("alloc_raw_vec_capacity_overflow", 5), ("core_panicking_panic_nounwind_fmt", 6)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("cabi_post_greet", 2), ("cabi_realloc", 3), ("greet", 4)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], []),
  ([], [])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_greet_alloc_Heap_give {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.greet_alloc_Heap_give.ty Fn.Index.greet_alloc_Heap_give) []
      (Fn.greet_alloc_Heap_give.body Fn.Index.greet_alloc_Heap_give) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_greet_alloc_Heap_take {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.greet_alloc_Heap_take.ty Fn.Index.greet_alloc_Heap_take) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.greet_alloc_Heap_take.body Fn.Index.greet_alloc_Heap_take) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_cabi_post_greet {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cabi_post_greet.ty Fn.Index.cabi_post_greet) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.cabi_post_greet.body Fn.Index.cabi_post_greet) [(@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_cabi_realloc {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cabi_realloc.ty Fn.Index.cabi_realloc) []
      (Fn.cabi_realloc.body Fn.Index.cabi_realloc) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_greet {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.greet.ty Fn.Index.greet) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.greet.body Fn.Index.greet) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_capacity_overflow {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_capacity_overflow.ty Fn.Index.alloc_raw_vec_capacity_overflow) []
      (Fn.alloc_raw_vec_capacity_overflow.body Fn.Index.alloc_raw_vec_capacity_overflow) [] [] [] :=
  fnFacts_of (k := 5) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_core_panicking_panic_nounwind_fmt {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.core_panicking_panic_nounwind_fmt.ty Fn.Index.core_panicking_panic_nounwind_fmt) []
      (Fn.core_panicking_panic_nounwind_fmt.body Fn.Index.core_panicking_panic_nounwind_fmt) [] [] [] :=
  fnFacts_of (k := 6) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end GreetEx.Asm
