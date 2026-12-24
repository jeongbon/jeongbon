-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import CounterEx.Lock
import CounterEx.Fn.Index
import CounterEx.Fn.__wasm_init_memory.Body
import CounterEx.Fn.get.Body
import CounterEx.Fn.incr.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace CounterEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 8, 2, 96, 0, 0, 96, 0, 1, 127, 3, 4, 3, 0, 1, 1, 5, 4, 1, 3, 2, 16, 6, 6, 1, 127, 1, 65, 0, 11, 7, 23, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 3, 103, 101, 116, 0, 1, 4, 105, 110, 99, 114, 0, 2, 8, 1, 0, 10, 187, 1, 3, 75, 0, 2, 64, 2, 64, 2, 64, 65, 136, 128, 4, 65, 0, 65, 1, 254, 72, 2, 0, 14, 2, 0, 1, 2, 11, 65, 128, 128, 4, 65, 0, 65, 8, 252, 11, 0, 65, 136, 128, 4, 65, 2, 254, 23, 2, 0, 65, 136, 128, 4, 65, 127, 254, 0, 2, 0, 26, 12, 1, 11, 65, 136, 128, 4, 65, 1, 66, 127, 254, 1, 2, 0, 26, 11, 11, 48, 1, 1, 127, 3, 64, 65, 0, 65, 0, 65, 1, 254, 72, 2, 128, 128, 132, 128, 0, 13, 0, 11, 65, 0, 40, 2, 132, 128, 132, 128, 0, 33, 0, 65, 0, 65, 0, 254, 23, 2, 128, 128, 132, 128, 0, 32, 0, 11, 60, 1, 1, 127, 3, 64, 65, 0, 65, 0, 65, 1, 254, 72, 2, 128, 128, 132, 128, 0, 13, 0, 11, 65, 0, 65, 0, 40, 2, 132, 128, 132, 128, 0, 65, 1, 106, 34, 0, 54, 2, 132, 128, 132, 128, 0, 65, 0, 65, 0, 254, 23, 2, 128, 128, 132, 128, 0, 32, 0, 11, 0, 69, 4, 110, 97, 109, 101, 0, 13, 12, 99, 111, 117, 110, 116, 101, 114, 46, 119, 97, 115, 109, 1, 32, 3, 0, 18, 95, 95, 119, 97, 115, 109, 95, 105, 110, 105, 116, 95, 109, 101, 109, 111, 114, 121, 1, 3, 103, 101, 116, 2, 4, 105, 110, 99, 114, 7, 13, 1, 0, 10, 95, 95, 116, 108, 115, 95, 98, 97, 115, 101, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 157, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 9, 43, 7, 97, 116, 111, 109, 105, 99, 115, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("__wasm_init_memory", 0), ("get", 1), ("incr", 2)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("get", 1), ("incr", 2)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [(@Jeongbon.Wasm.valtype.I32)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem codeP : cI M = startInstrs (startOf M) := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn___wasm_init_memory {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.__wasm_init_memory.ty Fn.Index.__wasm_init_memory) []
      (Fn.__wasm_init_memory.body Fn.Index.__wasm_init_memory) [] [] [] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_get {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.get.ty Fn.Index.get) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.get.body Fn.Index.get) [] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_incr {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.incr.ty Fn.Index.incr) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.incr.body Fn.Index.incr) [] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end CounterEx.Asm
