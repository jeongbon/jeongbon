-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.InstAt
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import PerThreadEx.Lock
import PerThreadEx.Fn.Index
import PerThreadEx.Fn.__wasm_init_tls.Body
import PerThreadEx.Fn.__wasm_init_memory.Body
import PerThreadEx.Fn.thread_start.Body
import PerThreadEx.Fn.perthread_thread_area.Body
import PerThreadEx.Fn.cube.Body
import PerThreadEx.Fn.digit.Body
import PerThreadEx.Fn.tick.Body
import PerThreadEx.Fn.f7.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace PerThreadEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 23, 5, 96, 1, 127, 0, 96, 0, 0, 96, 0, 1, 127, 96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127, 2, 16, 1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 2, 16, 3, 9, 8, 0, 1, 1, 2, 3, 4, 2, 1, 4, 5, 1, 112, 1, 1, 1, 6, 13, 2, 127, 1, 65, 128, 128, 4, 11, 127, 1, 65, 0, 11, 7, 23, 3, 4, 99, 117, 98, 101, 0, 4, 5, 100, 105, 103, 105, 116, 0, 5, 4, 116, 105, 99, 107, 0, 6, 8, 1, 7, 12, 1, 1, 10, 162, 3, 8, 16, 0, 32, 0, 36, 1, 32, 0, 65, 0, 65, 8, 252, 8, 0, 0, 11, 94, 0, 2, 64, 2, 64, 2, 64, 65, 212, 152, 4, 65, 0, 65, 1, 254, 72, 2, 0, 14, 2, 0, 1, 2, 11, 65, 128, 128, 4, 65, 128, 128, 4, 36, 1, 65, 0, 65, 8, 252, 8, 0, 0, 65, 144, 128, 4, 65, 0, 65, 196, 24, 252, 11, 0, 65, 212, 152, 4, 65, 2, 254, 23, 2, 0, 65, 212, 152, 4, 65, 127, 254, 0, 2, 0, 26, 12, 1, 11, 65, 212, 152, 4, 65, 1, 66, 127, 254, 1, 2, 0, 26, 11, 11, 34, 1, 1, 127, 2, 64, 16, 131, 128, 128, 128, 0, 34, 0, 69, 13, 0, 32, 0, 36, 128, 128, 128, 128, 0, 32, 0, 16, 128, 128, 128, 128, 0, 11, 11, 57, 1, 2, 127, 65, 0, 33, 0, 2, 64, 2, 64, 65, 0, 65, 1, 254, 30, 2, 144, 128, 132, 128, 0, 34, 1, 69, 13, 0, 32, 1, 65, 4, 79, 13, 1, 32, 1, 65, 144, 8, 108, 65, 144, 128, 132, 128, 0, 106, 33, 0, 11, 32, 0, 15, 11, 0, 11, 60, 1, 1, 127, 2, 64, 35, 129, 128, 128, 128, 0, 65, 128, 128, 128, 128, 0, 106, 34, 1, 40, 2, 0, 32, 0, 71, 13, 0, 32, 1, 40, 2, 4, 15, 11, 32, 1, 32, 0, 54, 2, 0, 32, 1, 32, 0, 32, 0, 108, 32, 0, 108, 34, 0, 54, 2, 4, 32, 0, 11, 125, 1, 1, 127, 35, 128, 128, 128, 128, 0, 65, 32, 107, 34, 2, 32, 0, 65, 28, 118, 54, 2, 28, 32, 2, 32, 0, 65, 15, 113, 54, 2, 0, 32, 2, 32, 0, 65, 24, 118, 65, 15, 113, 54, 2, 24, 32, 2, 32, 0, 65, 20, 118, 65, 15, 113, 54, 2, 20, 32, 2, 32, 0, 65, 16, 118, 65, 15, 113, 54, 2, 16, 32, 2, 32, 0, 65, 12, 118, 65, 15, 113, 54, 2, 12, 32, 2, 32, 0, 65, 8, 118, 65, 15, 113, 54, 2, 8, 32, 2, 32, 0, 65, 4, 118, 65, 15, 113, 54, 2, 4, 32, 2, 32, 1, 65, 7, 113, 65, 2, 116, 106, 40, 2, 0, 11, 17, 0, 65, 0, 65, 1, 254, 30, 2, 208, 152, 132, 128, 0, 65, 1, 106, 11, 6, 0, 16, 1, 16, 2, 11, 11, 11, 1, 1, 8, 2, 0, 0, 0, 8, 0, 0, 0, 0, 181, 1, 4, 110, 97, 109, 101, 0, 15, 14, 112, 101, 114, 116, 104, 114, 101, 97, 100, 46, 119, 97, 115, 109, 1, 114, 7, 0, 15, 95, 95, 119, 97, 115, 109, 95, 105, 110, 105, 116, 95, 116, 108, 115, 1, 18, 95, 95, 119, 97, 115, 109, 95, 105, 110, 105, 116, 95, 109, 101, 109, 111, 114, 121, 2, 12, 116, 104, 114, 101, 97, 100, 95, 115, 116, 97, 114, 116, 3, 41, 95, 82, 78, 118, 67, 115, 102, 76, 106, 53, 114, 98, 56, 50, 97, 50, 122, 95, 57, 112, 101, 114, 116, 104, 114, 101, 97, 100, 49, 49, 116, 104, 114, 101, 97, 100, 95, 97, 114, 101, 97, 4, 4, 99, 117, 98, 101, 5, 5, 100, 105, 103, 105, 116, 6, 4, 116, 105, 99, 107, 7, 30, 2, 0, 15, 95, 95, 115, 116, 97, 99, 107, 95, 112, 111, 105, 110, 116, 101, 114, 1, 10, 95, 95, 116, 108, 115, 95, 98, 97, 115, 101, 9, 9, 1, 0, 6, 46, 116, 100, 97, 116, 97, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 157, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 9, 43, 7, 97, 116, 111, 109, 105, 99, 115, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("__wasm_init_tls", 0), ("__wasm_init_memory", 1), ("thread_start", 2), ("perthread_thread_area", 3), ("cube", 4), ("digit", 5), ("tick", 6), ("f7", 7)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("cube", 4), ("digit", 5), ("tick", 6)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([], []),
  ([], []),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [])]

/-- import하는 공유 메모리의 타입 -/
def mt : memtype := (@Jeongbon.Wasm.memtype.«%%PAGE%» (@Jeongbon.Wasm.addrtype.I32) (@Jeongbon.Wasm.limits.«[%..%]» (@Jeongbon.Wasm.uN.«%» _ 2) (@Option.some _ (@Jeongbon.Wasm.uN.«%» _ 16))) (@Jeongbon.Wasm.share.SHARED))
/-- 인스턴스화가 도는 코드 -/
def is0 : List instr := [(@Jeongbon.Wasm.instr.CALL (@Jeongbon.Wasm.uN.«%» _ 7))]

/-! 저장소 `A`(다른 인스턴스가 얼마나 있는지)를 기호로 둔 계산 -/
theorem inst : ∀ A, (cinst A ix1 M).isSome = true := by kernel_rfl_all
theorem code : ∀ A, iI A M = is0 := by kernel_rfl_all
theorem linkOk : ∀ A, linkI mt bytes.MT M A = true := by kernel_rfl_all
theorem sepOk : sepB M = true := by kernel_rfl
theorem tysOk : tysI M tys = true := by kernel_rfl

theorem fn___wasm_init_tls {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[0]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.__wasm_init_tls.ty Fn.Index.__wasm_init_tls) []
      (Fn.__wasm_init_tls.body Fn.Index.__wasm_init_tls) [(@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_at (k := 0) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn___wasm_init_memory {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[1]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.__wasm_init_memory.ty Fn.Index.__wasm_init_memory) []
      (Fn.__wasm_init_memory.body Fn.Index.__wasm_init_memory) [] [] [] :=
  fnFacts_at (k := 1) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_thread_start {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[2]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.thread_start.ty Fn.Index.thread_start) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.thread_start.body Fn.Index.thread_start) [] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_at (k := 2) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_perthread_thread_area {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[3]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.perthread_thread_area.ty Fn.Index.perthread_thread_area) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.perthread_thread_area.body Fn.Index.perthread_thread_area) [] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_at (k := 3) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_cube {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[4]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.cube.ty Fn.Index.cube) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.cube.body Fn.Index.cube) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_at (k := 4) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_digit {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[5]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.digit.ty Fn.Index.digit) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.digit.body Fn.Index.digit) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_at (k := 5) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_tick {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[6]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.tick.ty Fn.Index.tick) []
      (Fn.tick.body Fn.Index.tick) [] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_at (k := 6) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

theorem fn_f7 {mi : moduleinst} {V : store} (hi : IsI M mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[7]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.f7.ty Fn.Index.f7) []
      (Fn.f7.body Fn.Index.f7) [] [] [] :=
  fnFacts_at (k := 7) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw

end PerThreadEx.Asm
