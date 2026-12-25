-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import UseKit.Lock
import UseKit.Fn.Index
import UseKit.Fn.gcd3.Body
import UseKit.Fn.gcd.Body
import UseKit.Fn.lcm_gcd.Body
import UseKit.Fn.lcm.Body
import UseKit.Fn.tally.Body
import UseKit.Fn.mean.Body
import UseKit.Fn.core_panicking_panic_nounwind_fmt.Body
import UseKit.Fn.jb_alloc.Body
import UseKit.Fn.jb_dealloc.Body
import UseKit.Fn.mathkit_new_sum.Body
import UseKit.Fn.mathkit_new_half.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace UseKit.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 32, 6, 96, 3, 127, 127, 127, 1, 127, 96, 2, 127, 127, 1, 127, 96, 0, 0, 96, 1, 127, 1, 127, 96, 2, 127, 127, 0, 96, 1, 126, 1, 127, 3, 12, 11, 0, 1, 1, 1, 0, 1, 2, 3, 4, 1, 5, 5, 3, 1, 0, 17, 7, 78, 9, 6, 109, 101, 109, 111, 114, 121, 2, 0, 4, 103, 99, 100, 51, 0, 0, 3, 103, 99, 100, 0, 1, 7, 108, 99, 109, 95, 103, 99, 100, 0, 2, 3, 108, 99, 109, 0, 3, 5, 116, 97, 108, 108, 121, 0, 4, 4, 109, 101, 97, 110, 0, 5, 8, 106, 98, 95, 97, 108, 108, 111, 99, 0, 7, 10, 106, 98, 95, 100, 101, 97, 108, 108, 111, 99, 0, 8, 10, 198, 4, 11, 20, 0, 32, 0, 32, 1, 16, 129, 128, 128, 128, 0, 32, 2, 16, 129, 128, 128, 128, 0, 11, 36, 1, 1, 127, 2, 64, 32, 1, 69, 13, 0, 3, 64, 32, 0, 32, 1, 112, 33, 2, 32, 1, 33, 0, 32, 2, 33, 1, 32, 2, 13, 0, 11, 11, 32, 0, 11, 23, 0, 32, 0, 32, 1, 16, 131, 128, 128, 128, 0, 32, 0, 32, 1, 16, 129, 128, 128, 128, 0, 108, 11, 32, 1, 1, 127, 2, 64, 32, 0, 32, 1, 16, 129, 128, 128, 128, 0, 34, 2, 13, 0, 65, 0, 15, 11, 32, 0, 32, 2, 110, 32, 1, 108, 11, 43, 0, 32, 0, 65, 15, 113, 65, 2, 116, 34, 0, 32, 1, 32, 2, 16, 133, 128, 128, 128, 0, 32, 0, 40, 2, 128, 128, 192, 128, 0, 106, 34, 0, 54, 2, 128, 128, 192, 128, 0, 32, 0, 11, 54, 1, 1, 127, 32, 0, 32, 1, 16, 137, 128, 128, 128, 0, 34, 1, 41, 3, 0, 16, 138, 128, 128, 128, 0, 34, 0, 40, 2, 0, 33, 2, 32, 0, 65, 8, 16, 136, 128, 128, 128, 0, 32, 1, 65, 16, 16, 136, 128, 128, 128, 0, 32, 2, 11, 3, 0, 0, 11, 212, 1, 1, 4, 127, 65, 0, 33, 1, 2, 64, 2, 64, 2, 64, 32, 0, 65, 128, 128, 128, 128, 1, 75, 13, 0, 65, 32, 32, 0, 65, 8, 32, 0, 65, 8, 75, 27, 65, 127, 106, 103, 107, 34, 2, 65, 2, 116, 34, 1, 40, 2, 196, 128, 192, 128, 0, 34, 0, 13, 1, 65, 1, 32, 2, 116, 33, 0, 65, 0, 33, 1, 65, 0, 40, 2, 192, 128, 192, 128, 0, 33, 2, 63, 0, 33, 3, 2, 64, 32, 2, 69, 13, 0, 32, 0, 32, 2, 106, 65, 127, 106, 65, 0, 32, 0, 107, 113, 34, 2, 32, 0, 106, 34, 4, 32, 3, 65, 16, 116, 77, 13, 3, 11, 32, 3, 32, 0, 65, 255, 255, 3, 106, 65, 16, 118, 34, 2, 106, 65, 128, 192, 3, 75, 13, 0, 32, 2, 64, 0, 65, 127, 70, 13, 0, 65, 0, 32, 3, 65, 16, 116, 34, 1, 32, 0, 106, 54, 2, 192, 128, 192, 128, 0, 11, 32, 1, 15, 11, 32, 1, 65, 196, 128, 192, 128, 0, 106, 32, 0, 40, 2, 0, 54, 2, 0, 32, 0, 15, 11, 65, 0, 32, 4, 54, 2, 192, 128, 192, 128, 0, 32, 2, 11, 61, 0, 2, 64, 32, 1, 65, 128, 128, 128, 128, 1, 75, 13, 0, 32, 0, 65, 32, 32, 1, 65, 8, 32, 1, 65, 8, 75, 27, 65, 127, 106, 103, 107, 65, 2, 116, 34, 1, 40, 2, 196, 128, 192, 128, 0, 54, 2, 0, 32, 1, 32, 0, 54, 2, 196, 128, 192, 128, 0, 11, 11, 47, 1, 1, 127, 2, 64, 65, 16, 16, 135, 128, 128, 128, 0, 34, 2, 13, 0, 16, 134, 128, 128, 128, 0, 0, 11, 32, 2, 66, 0, 55, 3, 8, 32, 2, 32, 1, 173, 32, 0, 173, 124, 55, 3, 0, 32, 2, 11, 38, 1, 1, 127, 2, 64, 65, 8, 16, 135, 128, 128, 128, 0, 34, 1, 13, 0, 16, 134, 128, 128, 128, 0, 0, 11, 32, 1, 32, 0, 66, 1, 136, 55, 3, 0, 32, 1, 11, 0, 212, 1, 4, 110, 97, 109, 101, 0, 12, 11, 117, 115, 101, 107, 105, 116, 46, 119, 97, 115, 109, 1, 190, 1, 11, 0, 4, 103, 99, 100, 51, 1, 3, 103, 99, 100, 2, 7, 108, 99, 109, 95, 103, 99, 100, 3, 3, 108, 99, 109, 4, 5, 116, 97, 108, 108, 121, 5, 4, 109, 101, 97, 110, 6, 54, 95, 82, 78, 118, 78, 116, 67, 115, 122, 109, 90, 122, 114, 107, 65, 54, 68, 67, 95, 52, 99, 111, 114, 101, 57, 112, 97, 110, 105, 99, 107, 105, 110, 103, 49, 56, 112, 97, 110, 105, 99, 95, 110, 111, 117, 110, 119, 105, 110, 100, 95, 102, 109, 116, 7, 8, 106, 98, 95, 97, 108, 108, 111, 99, 8, 10, 106, 98, 95, 100, 101, 97, 108, 108, 111, 99, 9, 34, 95, 82, 78, 118, 67, 115, 105, 98, 103, 68, 71, 48, 90, 69, 89, 56, 86, 95, 55, 109, 97, 116, 104, 107, 105, 116, 55, 110, 101, 119, 95, 115, 117, 109, 10, 35, 95, 82, 78, 118, 67, 115, 105, 98, 103, 68, 71, 48, 90, 69, 89, 56, 86, 95, 55, 109, 97, 116, 104, 107, 105, 116, 56, 110, 101, 119, 95, 104, 97, 108, 102, 0, 78, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 2, 8, 108, 97, 110, 103, 117, 97, 103, 101, 1, 4, 82, 117, 115, 116, 0, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("gcd3", 0), ("gcd", 1), ("lcm_gcd", 2), ("lcm", 3), ("tally", 4), ("mean", 5), ("core_panicking_panic_nounwind_fmt", 6), ("jb_alloc", 7), ("jb_dealloc", 8), ("mathkit_new_sum", 9), ("mathkit_new_half", 10)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("gcd3", 0), ("gcd", 1), ("lcm_gcd", 2), ("lcm", 3), ("tally", 4), ("mean", 5), ("jb_alloc", 7), ("jb_dealloc", 8)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I64)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_gcd3 {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.gcd3.ty Fn.Index.gcd3) []
      (Fn.gcd3.body Fn.Index.gcd3) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_gcd {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.gcd.ty Fn.Index.gcd) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.gcd.body Fn.Index.gcd) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_lcm_gcd {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.lcm_gcd.ty Fn.Index.lcm_gcd) []
      (Fn.lcm_gcd.body Fn.Index.lcm_gcd) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_lcm {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.lcm.ty Fn.Index.lcm) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.lcm.body Fn.Index.lcm) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_tally {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.tally.ty Fn.Index.tally) []
      (Fn.tally.body Fn.Index.tally) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_mean {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.mean.ty Fn.Index.mean) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.mean.body Fn.Index.mean) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 5) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_core_panicking_panic_nounwind_fmt {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.core_panicking_panic_nounwind_fmt.ty Fn.Index.core_panicking_panic_nounwind_fmt) []
      (Fn.core_panicking_panic_nounwind_fmt.body Fn.Index.core_panicking_panic_nounwind_fmt) [] [] [] :=
  fnFacts_of (k := 6) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_jb_alloc {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.jb_alloc.ty Fn.Index.jb_alloc) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.jb_alloc.body Fn.Index.jb_alloc) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 7) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_jb_dealloc {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.jb_dealloc.ty Fn.Index.jb_dealloc) []
      (Fn.jb_dealloc.body Fn.Index.jb_dealloc) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 8) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_mathkit_new_sum {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[9]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.mathkit_new_sum.ty Fn.Index.mathkit_new_sum) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.mathkit_new_sum.body Fn.Index.mathkit_new_sum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 9) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_mathkit_new_half {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[10]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.mathkit_new_half.ty Fn.Index.mathkit_new_half) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.mathkit_new_half.body Fn.Index.mathkit_new_half) [(@Jeongbon.Wasm.valtype.I64)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 10) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end UseKit.Asm
