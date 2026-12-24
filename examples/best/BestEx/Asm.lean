-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import BestEx.Lock
import BestEx.Fn.Index
import BestEx.Fn.best_alloc_Heap_give.Body
import BestEx.Fn.best_alloc_Heap_take.Body
import BestEx.Fn.best.Body
import BestEx.Fn.cabi_post_best.Body
import BestEx.Fn.cabi_realloc.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace BestEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 29, 5, 96, 2, 127, 127, 0, 96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127, 96, 1, 127, 0, 96, 4, 127, 127, 127, 127, 1, 127, 3, 6, 5, 0, 1, 2, 3, 4, 5, 3, 1, 0, 17, 7, 49, 4, 6, 109, 101, 109, 111, 114, 121, 2, 0, 4, 98, 101, 115, 116, 0, 2, 14, 99, 97, 98, 105, 95, 112, 111, 115, 116, 95, 98, 101, 115, 116, 0, 3, 12, 99, 97, 98, 105, 95, 114, 101, 97, 108, 108, 111, 99, 0, 4, 10, 173, 5, 5, 61, 0, 2, 64, 32, 1, 65, 128, 128, 128, 128, 1, 75, 13, 0, 32, 0, 65, 32, 32, 1, 65, 8, 32, 1, 65, 8, 75, 27, 65, 127, 106, 103, 107, 65, 2, 116, 34, 1, 40, 2, 152, 128, 192, 128, 0, 54, 2, 0, 32, 1, 32, 0, 54, 2, 152, 128, 192, 128, 0, 11, 11, 212, 1, 1, 4, 127, 65, 0, 33, 1, 2, 64, 2, 64, 2, 64, 32, 0, 65, 128, 128, 128, 128, 1, 75, 13, 0, 65, 32, 32, 0, 65, 8, 32, 0, 65, 8, 75, 27, 65, 127, 106, 103, 107, 34, 2, 65, 2, 116, 34, 1, 40, 2, 152, 128, 192, 128, 0, 34, 0, 13, 1, 65, 1, 32, 2, 116, 33, 0, 65, 0, 33, 1, 65, 0, 40, 2, 148, 128, 192, 128, 0, 33, 2, 63, 0, 33, 3, 2, 64, 32, 2, 69, 13, 0, 32, 0, 32, 2, 106, 65, 127, 106, 65, 0, 32, 0, 107, 113, 34, 2, 32, 0, 106, 34, 4, 32, 3, 65, 16, 116, 77, 13, 3, 11, 32, 3, 32, 0, 65, 255, 255, 3, 106, 65, 16, 118, 34, 2, 106, 65, 128, 192, 3, 75, 13, 0, 32, 2, 64, 0, 65, 127, 70, 13, 0, 65, 0, 32, 3, 65, 16, 116, 34, 1, 32, 0, 106, 54, 2, 148, 128, 192, 128, 0, 11, 32, 1, 15, 11, 32, 1, 65, 152, 128, 192, 128, 0, 106, 32, 0, 40, 2, 0, 54, 2, 0, 32, 0, 15, 11, 65, 0, 32, 4, 54, 2, 148, 128, 192, 128, 0, 32, 2, 11, 165, 2, 1, 10, 127, 2, 64, 2, 64, 32, 1, 13, 0, 65, 0, 65, 0, 54, 2, 128, 128, 192, 128, 0, 12, 1, 11, 32, 0, 40, 2, 12, 33, 2, 32, 0, 40, 2, 8, 33, 3, 32, 0, 40, 2, 4, 33, 4, 32, 0, 40, 2, 0, 33, 5, 65, 16, 33, 6, 2, 64, 2, 64, 32, 1, 65, 1, 70, 13, 0, 32, 0, 65, 16, 106, 33, 6, 32, 1, 65, 127, 106, 33, 7, 3, 64, 32, 6, 65, 4, 106, 40, 2, 0, 33, 8, 32, 6, 40, 2, 0, 33, 9, 2, 64, 2, 64, 32, 6, 65, 12, 106, 40, 2, 0, 34, 10, 173, 32, 6, 65, 8, 106, 40, 2, 0, 34, 11, 173, 126, 32, 3, 173, 32, 2, 173, 126, 86, 13, 0, 32, 8, 69, 13, 1, 32, 9, 32, 8, 16, 128, 128, 128, 128, 0, 12, 1, 11, 2, 64, 32, 4, 69, 13, 0, 32, 5, 32, 4, 16, 128, 128, 128, 128, 0, 11, 32, 10, 33, 2, 32, 11, 33, 3, 32, 8, 33, 4, 32, 9, 33, 5, 11, 32, 6, 65, 16, 106, 33, 6, 32, 7, 65, 127, 106, 34, 7, 13, 0, 11, 32, 1, 65, 4, 116, 34, 6, 69, 13, 1, 11, 32, 0, 32, 6, 16, 128, 128, 128, 128, 0, 11, 65, 0, 32, 2, 54, 2, 144, 128, 192, 128, 0, 65, 0, 32, 3, 54, 2, 140, 128, 192, 128, 0, 65, 0, 32, 4, 54, 2, 136, 128, 192, 128, 0, 65, 0, 32, 5, 54, 2, 132, 128, 192, 128, 0, 65, 0, 65, 1, 54, 2, 128, 128, 192, 128, 0, 11, 65, 128, 128, 192, 128, 0, 11, 38, 1, 1, 127, 2, 64, 32, 0, 40, 2, 0, 69, 13, 0, 32, 0, 40, 2, 8, 34, 1, 69, 13, 0, 32, 0, 40, 2, 4, 32, 1, 16, 128, 128, 128, 128, 0, 11, 11, 73, 0, 2, 64, 32, 3, 69, 13, 0, 32, 3, 16, 129, 128, 128, 128, 0, 34, 2, 13, 0, 0, 11, 2, 64, 32, 1, 13, 0, 32, 2, 15, 11, 2, 64, 32, 1, 32, 3, 32, 1, 32, 3, 73, 27, 34, 3, 69, 13, 0, 32, 2, 32, 0, 32, 3, 252, 10, 0, 0, 11, 32, 0, 32, 1, 16, 128, 128, 128, 128, 0, 32, 2, 11, 0, 155, 1, 4, 110, 97, 109, 101, 0, 10, 9, 98, 101, 115, 116, 46, 119, 97, 115, 109, 1, 135, 1, 5, 0, 47, 95, 82, 78, 118, 77, 78, 116, 67, 115, 54, 69, 83, 116, 69, 78, 88, 106, 80, 100, 114, 95, 52, 98, 101, 115, 116, 53, 97, 108, 108, 111, 99, 78, 116, 66, 50, 95, 52, 72, 101, 97, 112, 52, 103, 105, 118, 101, 1, 47, 95, 82, 78, 118, 77, 78, 116, 67, 115, 54, 69, 83, 116, 69, 78, 88, 106, 80, 100, 114, 95, 52, 98, 101, 115, 116, 53, 97, 108, 108, 111, 99, 78, 116, 66, 50, 95, 52, 72, 101, 97, 112, 52, 116, 97, 107, 101, 2, 4, 98, 101, 115, 116, 3, 14, 99, 97, 98, 105, 95, 112, 111, 115, 116, 95, 98, 101, 115, 116, 4, 12, 99, 97, 98, 105, 95, 114, 101, 97, 108, 108, 111, 99, 0, 78, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 2, 8, 108, 97, 110, 103, 117, 97, 103, 101, 1, 4, 82, 117, 115, 116, 0, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("best_alloc_Heap_give", 0), ("best_alloc_Heap_take", 1), ("best", 2), ("cabi_post_best", 3), ("cabi_realloc", 4)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("best", 2), ("cabi_post_best", 3), ("cabi_realloc", 4)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_best_alloc_Heap_give {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.best_alloc_Heap_give.ty Fn.Index.best_alloc_Heap_give) []
      (Fn.best_alloc_Heap_give.body Fn.Index.best_alloc_Heap_give) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_best_alloc_Heap_take {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.best_alloc_Heap_take.ty Fn.Index.best_alloc_Heap_take) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.best_alloc_Heap_take.body Fn.Index.best_alloc_Heap_take) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_best {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.best.ty Fn.Index.best) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.best.body Fn.Index.best) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_cabi_post_best {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cabi_post_best.ty Fn.Index.cabi_post_best) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.cabi_post_best.body Fn.Index.cabi_post_best) [(@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_cabi_realloc {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cabi_realloc.ty Fn.Index.cabi_realloc) []
      (Fn.cabi_realloc.body Fn.Index.cabi_realloc) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end BestEx.Asm
