-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import BackupEx.Lock
import BackupEx.Fn.Index
import BackupEx.Fn.backup_now.Body
import BackupEx.Fn.backup_fail.Body
import BackupEx.Fn.backup_open.Body
import BackupEx.Fn.backup_read.Body
import BackupEx.Fn.backup_close.Body
import BackupEx.Fn.backup_write_all.Body
import BackupEx.Fn.backup.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace BackupEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 57, 9, 96, 3, 127, 126, 127, 1, 127, 96, 1, 127, 0, 96, 9, 127, 127, 127, 127, 127, 126, 126, 127, 127, 1, 127, 96, 4, 127, 127, 127, 127, 1, 127, 96, 1, 127, 1, 127, 96, 0, 1, 126, 96, 0, 0, 96, 3, 127, 127, 126, 1, 127, 96, 2, 127, 127, 0, 2, 212, 1, 6, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49, 14, 99, 108, 111, 99, 107, 95, 116, 105, 109, 101, 95, 103, 101, 116, 0, 0, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49, 9, 112, 114, 111, 99, 95, 101, 120, 105, 116, 0, 1, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49, 9, 112, 97, 116, 104, 95, 111, 112, 101, 110, 0, 2, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49, 7, 102, 100, 95, 114, 101, 97, 100, 0, 3, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49, 8, 102, 100, 95, 99, 108, 111, 115, 101, 0, 4, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49, 8, 102, 100, 95, 119, 114, 105, 116, 101, 0, 3, 3, 8, 7, 5, 6, 7, 4, 1, 8, 5, 5, 3, 1, 0, 17, 6, 9, 1, 127, 1, 65, 128, 128, 192, 0, 11, 7, 19, 2, 6, 109, 101, 109, 111, 114, 121, 2, 0, 6, 98, 97, 99, 107, 117, 112, 0, 12, 10, 160, 4, 7, 78, 2, 1, 127, 1, 126, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 0, 36, 128, 128, 128, 128, 0, 32, 0, 66, 0, 55, 3, 8, 2, 64, 65, 1, 66, 0, 32, 0, 65, 8, 106, 16, 128, 128, 128, 128, 0, 13, 0, 32, 0, 41, 3, 8, 33, 1, 32, 0, 65, 16, 106, 36, 128, 128, 128, 128, 0, 32, 1, 15, 11, 16, 135, 128, 128, 128, 0, 0, 11, 11, 0, 65, 1, 16, 129, 128, 128, 128, 0, 0, 11, 88, 1, 1, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 3, 36, 128, 128, 128, 128, 0, 32, 3, 65, 0, 54, 2, 12, 2, 64, 65, 3, 65, 0, 32, 0, 65, 8, 32, 1, 32, 2, 66, 0, 65, 0, 32, 3, 65, 12, 106, 16, 130, 128, 128, 128, 0, 13, 0, 32, 3, 40, 2, 12, 33, 1, 32, 3, 65, 16, 106, 36, 128, 128, 128, 128, 0, 32, 1, 15, 11, 16, 135, 128, 128, 128, 0, 0, 11, 100, 1, 1, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 1, 36, 128, 128, 128, 128, 0, 32, 1, 65, 128, 8, 54, 2, 8, 32, 1, 65, 144, 128, 192, 128, 0, 54, 2, 4, 32, 1, 65, 0, 54, 2, 12, 2, 64, 32, 0, 32, 1, 65, 4, 106, 65, 1, 32, 1, 65, 12, 106, 16, 131, 128, 128, 128, 0, 13, 0, 32, 1, 40, 2, 12, 33, 0, 32, 1, 65, 16, 106, 36, 128, 128, 128, 128, 0, 32, 0, 15, 11, 16, 135, 128, 128, 128, 0, 0, 11, 23, 0, 2, 64, 32, 0, 16, 132, 128, 128, 128, 0, 13, 0, 15, 11, 16, 135, 128, 128, 128, 0, 0, 11, 128, 1, 1, 3, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 2, 36, 128, 128, 128, 128, 0, 65, 144, 128, 192, 128, 0, 33, 3, 2, 64, 3, 64, 32, 2, 32, 1, 54, 2, 8, 32, 2, 32, 3, 54, 2, 4, 32, 2, 65, 0, 54, 2, 12, 32, 0, 32, 2, 65, 4, 106, 65, 1, 32, 2, 65, 12, 106, 16, 133, 128, 128, 128, 0, 13, 1, 32, 2, 40, 2, 12, 34, 4, 65, 127, 106, 32, 1, 79, 13, 1, 32, 3, 32, 4, 106, 33, 3, 32, 1, 32, 4, 107, 34, 1, 13, 0, 11, 32, 2, 65, 16, 106, 36, 128, 128, 128, 128, 0, 15, 11, 16, 135, 128, 128, 128, 0, 0, 11, 107, 2, 1, 126, 3, 127, 16, 134, 128, 128, 128, 0, 33, 0, 65, 128, 128, 192, 128, 0, 65, 0, 66, 2, 16, 136, 128, 128, 128, 0, 33, 1, 65, 136, 128, 192, 128, 0, 65, 9, 66, 192, 0, 16, 136, 128, 128, 128, 0, 33, 2, 2, 64, 3, 64, 32, 1, 16, 137, 128, 128, 128, 0, 34, 3, 69, 13, 1, 32, 2, 32, 3, 16, 139, 128, 128, 128, 0, 12, 0, 11, 11, 32, 1, 16, 138, 128, 128, 128, 0, 32, 2, 16, 138, 128, 128, 128, 0, 16, 134, 128, 128, 128, 0, 32, 0, 125, 11, 11, 25, 1, 0, 65, 128, 128, 192, 0, 11, 16, 110, 111, 116, 101, 46, 116, 120, 116, 110, 111, 116, 101, 46, 98, 97, 107, 0, 228, 3, 4, 110, 97, 109, 101, 0, 12, 11, 98, 97, 99, 107, 117, 112, 46, 119, 97, 115, 109, 1, 174, 3, 13, 0, 41, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 49, 52, 99, 108, 111, 99, 107, 95, 116, 105, 109, 101, 95, 103, 101, 116, 1, 35, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 57, 112, 114, 111, 99, 95, 101, 120, 105, 116, 2, 35, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 57, 112, 97, 116, 104, 95, 111, 112, 101, 110, 3, 33, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 55, 102, 100, 95, 114, 101, 97, 100, 4, 34, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 56, 102, 100, 95, 99, 108, 111, 115, 101, 5, 34, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 56, 102, 100, 95, 119, 114, 105, 116, 101, 6, 29, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 51, 110, 111, 119, 7, 30, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 52, 102, 97, 105, 108, 8, 30, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 52, 111, 112, 101, 110, 9, 30, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 52, 114, 101, 97, 100, 10, 31, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 53, 99, 108, 111, 115, 101, 11, 35, 95, 82, 78, 118, 67, 115, 103, 117, 67, 113, 115, 73, 113, 49, 103, 116, 50, 95, 54, 98, 97, 99, 107, 117, 112, 57, 119, 114, 105, 116, 101, 95, 97, 108, 108, 12, 6, 98, 97, 99, 107, 117, 112, 7, 18, 1, 0, 15, 95, 95, 115, 116, 97, 99, 107, 95, 112, 111, 105, 110, 116, 101, 114, 9, 10, 1, 0, 7, 46, 114, 111, 100, 97, 116, 97, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("backup_now", 6), ("backup_fail", 7), ("backup_open", 8), ("backup_read", 9), ("backup_close", 10), ("backup_write_all", 11), ("backup", 12)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("backup", 12)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], [(@Jeongbon.Wasm.valtype.I64)]),
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([], [(@Jeongbon.Wasm.valtype.I64)])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_backup_now {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup_now.ty Fn.Index.backup_now) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)]
      (Fn.backup_now.body Fn.Index.backup_now) [] [(@Jeongbon.Wasm.valtype.I64)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_backup_fail {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup_fail.ty Fn.Index.backup_fail) []
      (Fn.backup_fail.body Fn.Index.backup_fail) [] [] [] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_backup_open {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup_open.ty Fn.Index.backup_open) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.backup_open.body Fn.Index.backup_open) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_backup_read {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[9]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup_read.ty Fn.Index.backup_read) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.backup_read.body Fn.Index.backup_read) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_backup_close {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[10]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup_close.ty Fn.Index.backup_close) []
      (Fn.backup_close.body Fn.Index.backup_close) [(@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_backup_write_all {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[11]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup_write_all.ty Fn.Index.backup_write_all) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.backup_write_all.body Fn.Index.backup_write_all) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 5) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_backup {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[12]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.backup.ty Fn.Index.backup) [(@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.backup.body Fn.Index.backup) [] [(@Jeongbon.Wasm.valtype.I64)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 6) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

/-- `wasi_snapshot_preview1.clock_time_get` -/
theorem imp_clock_time_get {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ HostFacts fi 0 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `wasi_snapshot_preview1.proc_exit` -/
theorem imp_proc_exit {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ HostFacts fi 1 [(@Jeongbon.Wasm.valtype.I32)] [] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `wasi_snapshot_preview1.path_open` -/
theorem imp_path_open {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ HostFacts fi 2 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I64), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `wasi_snapshot_preview1.fd_read` -/
theorem imp_fd_read {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ HostFacts fi 3 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `wasi_snapshot_preview1.fd_close` -/
theorem imp_fd_close {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ HostFacts fi 4 [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- `wasi_snapshot_preview1.fd_write` -/
theorem imp_fd_write {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ HostFacts fi 5 [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] :=
  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw

/-- 바깥 함수들의 이름 (번호 순서) -/
def imps : List String := ["wasi_snapshot_preview1.clock_time_get", "wasi_snapshot_preview1.proc_exit", "wasi_snapshot_preview1.path_open", "wasi_snapshot_preview1.fd_read", "wasi_snapshot_preview1.fd_close", "wasi_snapshot_preview1.fd_write"]

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end BackupEx.Asm
