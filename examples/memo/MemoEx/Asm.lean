-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.InstAt
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import MemoEx.Lock
import MemoEx.Fn.Index
import MemoEx.Fn.__wasm_init_memory.Body
import MemoEx.Fn.cube.Body
import MemoEx.Fn.tick.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace MemoEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 13, 3, 96, 0, 0, 96, 1, 127, 1, 127, 96, 0, 1, 127, 2, 16, 1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 2, 16, 3, 4, 3, 0, 1, 2, 6, 23, 4, 127, 1, 65, 128, 128, 4, 11, 127, 1, 65, 0, 11, 127, 1, 65, 0, 11, 127, 1, 65, 0, 11, 7, 15, 2, 4, 99, 117, 98, 101, 0, 1, 4, 116, 105, 99, 107, 0, 2, 8, 1, 0, 10, 170, 1, 3, 75, 0, 2, 64, 2, 64, 2, 64, 65, 132, 128, 4, 65, 0, 65, 1, 254, 72, 2, 0, 14, 2, 0, 1, 2, 11, 65, 128, 128, 4, 65, 0, 65, 4, 252, 11, 0, 65, 132, 128, 4, 65, 2, 254, 23, 2, 0, 65, 132, 128, 4, 65, 127, 254, 0, 2, 0, 26, 12, 1, 11, 65, 132, 128, 4, 65, 1, 66, 127, 254, 1, 2, 0, 26, 11, 11, 74, 1, 3, 127, 35, 128, 128, 128, 128, 0, 33, 1, 35, 130, 128, 128, 128, 0, 33, 3, 35, 131, 128, 128, 128, 0, 33, 2, 2, 64, 32, 3, 32, 0, 70, 13, 0, 32, 0, 32, 0, 108, 32, 0, 108, 33, 2, 32, 0, 36, 130, 128, 128, 128, 0, 32, 2, 36, 131, 128, 128, 128, 0, 11, 32, 1, 36, 128, 128, 128, 128, 0, 32, 2, 11, 17, 0, 65, 0, 65, 1, 254, 30, 2, 128, 128, 132, 128, 0, 65, 1, 106, 11, 0, 100, 4, 110, 97, 109, 101, 0, 10, 9, 109, 101, 109, 111, 46, 119, 97, 115, 109, 1, 33, 3, 0, 18, 95, 95, 119, 97, 115, 109, 95, 105, 110, 105, 116, 95, 109, 101, 109, 111, 114, 121, 1, 4, 99, 117, 98, 101, 2, 4, 116, 105, 99, 107, 7, 46, 4, 0, 15, 95, 95, 115, 116, 97, 99, 107, 95, 112, 111, 105, 110, 116, 101, 114, 1, 10, 95, 95, 116, 108, 115, 95, 98, 97, 115, 101, 2, 6, 108, 97, 115, 116, 95, 110, 3, 6, 108, 97, 115, 116, 95, 114, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 157, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 9, 43, 7, 97, 116, 111, 109, 105, 99, 115, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("__wasm_init_memory", 0), ("cube", 1), ("tick", 2)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("cube", 1), ("tick", 2)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [(@Jeongbon.Wasm.valtype.I32)])]

/-- import하는 공유 메모리의 타입 -/
def mt : memtype := (@Jeongbon.Wasm.memtype.«%%PAGE%» (@Jeongbon.Wasm.addrtype.I32) (@Jeongbon.Wasm.limits.«[%..%]» (@Jeongbon.Wasm.uN.«%» _ 2) (@Option.some _ (@Jeongbon.Wasm.uN.«%» _ 16))) (@Jeongbon.Wasm.share.SHARED))
/-- 인스턴스화가 도는 코드 -/
def is0 : List instr := [(@Jeongbon.Wasm.instr.CALL (@Jeongbon.Wasm.uN.«%» _ 0))]

/-! 저장소 `A`(다른 인스턴스가 얼마나 있는지)를 기호로 둔 계산 -/
theorem inst : ∀ A, (cinst A ix1 M).isSome = true := by kernel_rfl_all
theorem code : ∀ A, iI A M = is0 := by kernel_rfl_all
theorem linkOk : ∀ A, linkI mt bytes.MT M A = true := by kernel_rfl_all
theorem sepOk : sepB M = true := by kernel_rfl
theorem tysOk : tysI M tys = true := by kernel_rfl

theorem fn___wasm_init_memory {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[0]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.__wasm_init_memory.ty Fn.Index.__wasm_init_memory) []
      (Fn.__wasm_init_memory.body Fn.Index.__wasm_init_memory) [] [] [] :=
  fnFacts_at (k := 0) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_cube {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[1]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.cube.ty Fn.Index.cube) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.cube.body Fn.Index.cube) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_at (k := 1) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_tick {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[2]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.tick.ty Fn.Index.tick) []
      (Fn.tick.body Fn.Index.tick) [] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_at (k := 2) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

end MemoEx.Asm
