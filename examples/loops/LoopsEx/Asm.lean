-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import LoopsEx.Lock
import LoopsEx.Fn.Index
import LoopsEx.Fn.loops_sq.Body
import LoopsEx.Fn.loops_area_of.Body
import LoopsEx.Fn.loops_Sq_Shape_area.Body
import LoopsEx.Fn.loops_Rect_Shape_area.Body
import LoopsEx.Fn.areas.Body
import LoopsEx.Fn.asum.Body
import LoopsEx.Fn.fib.Body
import LoopsEx.Fn.fill.Body
import LoopsEx.Fn.max3.Body
import LoopsEx.Fn.sum.Body
import LoopsEx.Fn.sumsq.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace LoopsEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 25, 4, 96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127, 96, 3, 127, 127, 127, 0, 96, 3, 127, 127, 127, 1, 127, 3, 12, 11, 0, 1, 0, 0, 1, 1, 0, 2, 3, 0, 1, 4, 5, 1, 112, 1, 3, 3, 5, 3, 1, 0, 16, 6, 9, 1, 127, 1, 65, 128, 128, 192, 0, 11, 7, 59, 8, 6, 109, 101, 109, 111, 114, 121, 2, 0, 5, 97, 114, 101, 97, 115, 0, 4, 4, 97, 115, 117, 109, 0, 5, 3, 102, 105, 98, 0, 6, 4, 102, 105, 108, 108, 0, 7, 4, 109, 97, 120, 51, 0, 8, 3, 115, 117, 109, 0, 9, 5, 115, 117, 109, 115, 113, 0, 10, 9, 8, 1, 0, 65, 1, 11, 2, 2, 3, 10, 152, 5, 11, 7, 0, 32, 0, 32, 0, 108, 11, 17, 0, 32, 0, 32, 1, 17, 128, 128, 128, 128, 0, 128, 128, 128, 128, 0, 11, 12, 0, 32, 0, 40, 2, 0, 34, 0, 32, 0, 108, 11, 13, 0, 32, 0, 40, 2, 4, 32, 0, 40, 2, 0, 108, 11, 96, 1, 1, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 2, 36, 128, 128, 128, 128, 0, 32, 2, 32, 0, 54, 2, 4, 32, 2, 32, 1, 54, 2, 12, 32, 2, 32, 0, 54, 2, 8, 32, 2, 65, 4, 106, 65, 129, 128, 128, 128, 0, 16, 129, 128, 128, 128, 0, 33, 0, 32, 2, 65, 8, 106, 65, 130, 128, 128, 128, 0, 16, 129, 128, 128, 128, 0, 33, 1, 32, 2, 65, 16, 106, 36, 128, 128, 128, 128, 0, 32, 1, 32, 0, 106, 11, 166, 1, 1, 4, 127, 2, 64, 32, 1, 13, 0, 65, 0, 15, 11, 32, 1, 65, 3, 113, 33, 2, 65, 0, 33, 3, 65, 0, 33, 4, 2, 64, 2, 64, 32, 1, 65, 4, 73, 13, 0, 32, 1, 65, 124, 113, 33, 5, 65, 0, 33, 3, 32, 0, 33, 1, 65, 0, 33, 4, 3, 64, 32, 1, 65, 12, 106, 40, 2, 0, 32, 1, 65, 8, 106, 40, 2, 0, 32, 1, 65, 4, 106, 40, 2, 0, 32, 1, 40, 2, 0, 32, 3, 106, 106, 106, 106, 33, 3, 32, 1, 65, 16, 106, 33, 1, 32, 5, 32, 4, 65, 4, 106, 34, 4, 71, 13, 0, 11, 32, 2, 69, 13, 1, 11, 32, 0, 32, 4, 65, 2, 116, 106, 33, 1, 3, 64, 32, 1, 40, 2, 0, 32, 3, 106, 33, 3, 32, 1, 65, 4, 106, 33, 1, 32, 2, 65, 127, 106, 34, 2, 13, 0, 11, 11, 32, 3, 11, 58, 1, 1, 127, 65, 0, 33, 1, 2, 64, 32, 0, 65, 2, 73, 13, 0, 65, 0, 33, 1, 3, 64, 32, 0, 65, 127, 106, 16, 134, 128, 128, 128, 0, 32, 1, 106, 33, 1, 32, 0, 65, 126, 106, 34, 0, 65, 1, 75, 13, 0, 11, 11, 32, 0, 32, 1, 106, 11, 188, 1, 1, 3, 127, 2, 64, 32, 1, 69, 13, 0, 32, 1, 65, 7, 113, 33, 3, 65, 0, 33, 4, 2, 64, 32, 1, 65, 8, 73, 13, 0, 32, 1, 65, 120, 113, 33, 5, 65, 0, 33, 4, 32, 0, 33, 1, 3, 64, 32, 1, 32, 2, 54, 2, 0, 32, 1, 65, 28, 106, 32, 2, 54, 2, 0, 32, 1, 65, 24, 106, 32, 2, 54, 2, 0, 32, 1, 65, 20, 106, 32, 2, 54, 2, 0, 32, 1, 65, 16, 106, 32, 2, 54, 2, 0, 32, 1, 65, 12, 106, 32, 2, 54, 2, 0, 32, 1, 65, 8, 106, 32, 2, 54, 2, 0, 32, 1, 65, 4, 106, 32, 2, 54, 2, 0, 32, 1, 65, 32, 106, 33, 1, 32, 5, 32, 4, 65, 8, 106, 34, 4, 71, 13, 0, 11, 32, 3, 69, 13, 1, 11, 32, 0, 32, 4, 65, 2, 116, 106, 33, 1, 3, 64, 32, 1, 32, 2, 54, 2, 0, 32, 1, 65, 4, 106, 33, 1, 32, 3, 65, 127, 106, 34, 3, 13, 0, 11, 11, 11, 22, 0, 32, 0, 32, 1, 32, 0, 32, 1, 74, 27, 34, 1, 32, 2, 32, 1, 32, 2, 74, 27, 11, 52, 1, 2, 127, 2, 64, 2, 64, 32, 0, 13, 0, 65, 0, 33, 1, 12, 1, 11, 65, 0, 33, 1, 65, 1, 33, 2, 3, 64, 32, 2, 32, 1, 106, 33, 1, 32, 2, 65, 1, 106, 34, 2, 32, 0, 77, 13, 0, 11, 11, 32, 1, 11, 19, 0, 32, 0, 16, 128, 128, 128, 128, 0, 32, 1, 16, 128, 128, 128, 128, 0, 106, 11, 0, 254, 1, 4, 110, 97, 109, 101, 0, 11, 10, 108, 111, 111, 112, 115, 46, 119, 97, 115, 109, 1, 213, 1, 11, 0, 27, 95, 82, 78, 118, 67, 115, 51, 107, 120, 53, 90, 84, 80, 100, 84, 84, 51, 95, 53, 108, 111, 111, 112, 115, 50, 115, 113, 1, 32, 95, 82, 78, 118, 67, 115, 51, 107, 120, 53, 90, 84, 80, 100, 84, 84, 51, 95, 53, 108, 111, 111, 112, 115, 55, 97, 114, 101, 97, 95, 111, 102, 2, 49, 95, 82, 78, 118, 88, 67, 115, 51, 107, 120, 53, 90, 84, 80, 100, 84, 84, 51, 95, 53, 108, 111, 111, 112, 115, 78, 116, 66, 50, 95, 50, 83, 113, 78, 116, 66, 50, 95, 53, 83, 104, 97, 112, 101, 52, 97, 114, 101, 97, 3, 54, 95, 82, 78, 118, 88, 115, 48, 95, 67, 115, 51, 107, 120, 53, 90, 84, 80, 100, 84, 84, 51, 95, 53, 108, 111, 111, 112, 115, 78, 116, 66, 53, 95, 52, 82, 101, 99, 116, 78, 116, 66, 53, 95, 53, 83, 104, 97, 112, 101, 52, 97, 114, 101, 97, 4, 5, 97, 114, 101, 97, 115, 5, 4, 97, 115, 117, 109, 6, 3, 102, 105, 98, 7, 4, 102, 105, 108, 108, 8, 4, 109, 97, 120, 51, 9, 3, 115, 117, 109, 10, 5, 115, 117, 109, 115, 113, 7, 18, 1, 0, 15, 95, 95, 115, 116, 97, 99, 107, 95, 112, 111, 105, 110, 116, 101, 114, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("loops_sq", 0), ("loops_area_of", 1), ("loops_Sq_Shape_area", 2), ("loops_Rect_Shape_area", 3), ("areas", 4), ("asum", 5), ("fib", 6), ("fill", 7), ("max3", 8), ("sum", 9), ("sumsq", 10)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("areas", 4), ("asum", 5), ("fib", 6), ("fill", 7), ("max3", 8), ("sum", 9), ("sumsq", 10)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_loops_sq {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.loops_sq.ty Fn.Index.loops_sq) []
      (Fn.loops_sq.body Fn.Index.loops_sq) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_loops_area_of {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.loops_area_of.ty Fn.Index.loops_area_of) []
      (Fn.loops_area_of.body Fn.Index.loops_area_of) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_loops_Sq_Shape_area {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.loops_Sq_Shape_area.ty Fn.Index.loops_Sq_Shape_area) []
      (Fn.loops_Sq_Shape_area.body Fn.Index.loops_Sq_Shape_area) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_loops_Rect_Shape_area {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.loops_Rect_Shape_area.ty Fn.Index.loops_Rect_Shape_area) []
      (Fn.loops_Rect_Shape_area.body Fn.Index.loops_Rect_Shape_area) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_areas {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.areas.ty Fn.Index.areas) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.areas.body Fn.Index.areas) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_asum {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.asum.ty Fn.Index.asum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.asum.body Fn.Index.asum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 5) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_fib {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.fib.ty Fn.Index.fib) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.fib.body Fn.Index.fib) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 6) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_fill {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.fill.ty Fn.Index.fill) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.fill.body Fn.Index.fill) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 7) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_max3 {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.max3.ty Fn.Index.max3) []
      (Fn.max3.body Fn.Index.max3) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 8) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_sum {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[9]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.sum.ty Fn.Index.sum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.sum.body Fn.Index.sum) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 9) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_sumsq {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[10]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.sumsq.ty Fn.Index.sumsq) []
      (Fn.sumsq.body Fn.Index.sumsq) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 10) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end LoopsEx.Asm
