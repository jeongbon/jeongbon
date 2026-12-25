-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import PairEx.Lock
import PairEx.Fn.Index
import PairEx.Fn.pair_worker.Body
import PairEx.Fn.run.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace PairEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 20, 4, 96, 1, 127, 0, 96, 0, 1, 127, 96, 2, 127, 127, 1, 127, 96, 1, 127, 1, 127, 2, 124, 4, 5, 36, 114, 111, 111, 116, 21, 91, 116, 104, 114, 101, 97, 100, 45, 114, 101, 115, 117, 109, 101, 45, 108, 97, 116, 101, 114, 93, 0, 0, 5, 36, 114, 111, 111, 116, 14, 91, 116, 104, 114, 101, 97, 100, 45, 105, 110, 100, 101, 120, 93, 0, 1, 5, 36, 114, 111, 111, 116, 24, 91, 116, 104, 114, 101, 97, 100, 45, 110, 101, 119, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 118, 48, 93, 0, 2, 5, 36, 114, 111, 111, 116, 28, 91, 116, 104, 114, 101, 97, 100, 45, 115, 117, 115, 112, 101, 110, 100, 45, 116, 104, 101, 110, 45, 114, 101, 115, 117, 109, 101, 93, 0, 3, 3, 3, 2, 0, 3, 4, 5, 1, 112, 1, 2, 2, 5, 3, 1, 0, 17, 7, 44, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 3, 114, 117, 110, 0, 5, 25, 95, 95, 105, 110, 100, 105, 114, 101, 99, 116, 95, 102, 117, 110, 99, 116, 105, 111, 110, 95, 116, 97, 98, 108, 101, 1, 0, 9, 7, 1, 0, 65, 1, 11, 1, 4, 10, 101, 2, 31, 0, 65, 0, 32, 0, 32, 0, 108, 54, 2, 128, 128, 192, 128, 0, 65, 0, 40, 2, 132, 128, 192, 128, 0, 16, 128, 128, 128, 128, 0, 11, 67, 1, 1, 127, 65, 0, 16, 129, 128, 128, 128, 0, 54, 2, 132, 128, 192, 128, 0, 2, 64, 65, 129, 128, 128, 128, 0, 32, 0, 16, 130, 128, 128, 128, 0, 34, 1, 65, 127, 71, 13, 0, 32, 0, 32, 0, 108, 15, 11, 32, 1, 16, 131, 128, 128, 128, 0, 26, 65, 0, 40, 2, 128, 128, 192, 128, 0, 11, 0, 219, 1, 4, 110, 97, 109, 101, 0, 10, 9, 112, 97, 105, 114, 46, 119, 97, 115, 109, 1, 199, 1, 6, 0, 37, 95, 82, 78, 118, 67, 115, 49, 70, 85, 69, 77, 121, 65, 103, 105, 81, 80, 95, 52, 112, 97, 105, 114, 49, 50, 114, 101, 115, 117, 109, 101, 95, 108, 97, 116, 101, 114, 1, 37, 95, 82, 78, 118, 67, 115, 49, 70, 85, 69, 77, 121, 65, 103, 105, 81, 80, 95, 52, 112, 97, 105, 114, 49, 50, 116, 104, 114, 101, 97, 100, 95, 105, 110, 100, 101, 120, 2, 35, 95, 82, 78, 118, 67, 115, 49, 70, 85, 69, 77, 121, 65, 103, 105, 81, 80, 95, 52, 112, 97, 105, 114, 49, 48, 116, 104, 114, 101, 97, 100, 95, 110, 101, 119, 3, 44, 95, 82, 78, 118, 67, 115, 49, 70, 85, 69, 77, 121, 65, 103, 105, 81, 80, 95, 52, 112, 97, 105, 114, 49, 57, 115, 117, 115, 112, 101, 110, 100, 95, 116, 104, 101, 110, 95, 114, 101, 115, 117, 109, 101, 4, 30, 95, 82, 78, 118, 67, 115, 49, 70, 85, 69, 77, 121, 65, 103, 105, 81, 80, 95, 52, 112, 97, 105, 114, 54, 119, 111, 114, 107, 101, 114, 5, 3, 114, 117, 110, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("pair_worker", 4), ("run", 5)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("run", 5)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_pair_worker {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.pair_worker.ty Fn.Index.pair_worker) []
      (Fn.pair_worker.body Fn.Index.pair_worker) [(@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_run {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.run.ty Fn.Index.run) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.run.body Fn.Index.run) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[thread-resume-later]` -/
theorem imp__thread_resume_later_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ HostFacts fi 0 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[thread-index]` -/
theorem imp__thread_index_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ HostFacts fi 1 [] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[thread-new-indirect-v0]` -/
theorem imp__thread_new_indirect_v0_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ HostFacts fi 2 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `$root.[thread-suspend-then-resume]` -/
theorem imp__thread_suspend_then_resume_ {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ HostFacts fi 3 [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- 바깥 함수들의 이름 (번호 순서) -/
def imps : List String := ["$root.[thread-resume-later]", "$root.[thread-index]", "$root.[thread-new-indirect-v0]", "$root.[thread-suspend-then-resume]"]

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end PairEx.Asm
