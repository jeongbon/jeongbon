-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import LedgerEx.Lock
import LedgerEx.Fn.Index
import LedgerEx.Fn.__wasm_init_memory.Body
import LedgerEx.Fn.ledger_note.Body
import LedgerEx.Fn.ledger_Mutex_lock_contended.Body
import LedgerEx.Fn.ledger_Mutex_lock.Body
import LedgerEx.Fn.ledger_Mutex_unlock.Body
import LedgerEx.Fn.add.Body
import LedgerEx.Fn.total.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace LedgerEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 13, 3, 96, 0, 0, 96, 1, 127, 1, 127, 96, 0, 1, 127, 3, 8, 7, 0, 0, 0, 0, 0, 1, 2, 5, 4, 1, 3, 2, 16, 6, 6, 1, 127, 1, 65, 0, 11, 7, 24, 3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 3, 97, 100, 100, 0, 5, 5, 116, 111, 116, 97, 108, 0, 6, 8, 1, 0, 10, 177, 3, 7, 75, 0, 2, 64, 2, 64, 2, 64, 65, 144, 128, 4, 65, 0, 65, 1, 254, 72, 2, 0, 14, 2, 0, 1, 2, 11, 65, 128, 128, 4, 65, 0, 65, 16, 252, 11, 0, 65, 144, 128, 4, 65, 2, 254, 23, 2, 0, 65, 144, 128, 4, 65, 127, 254, 0, 2, 0, 26, 12, 1, 11, 65, 144, 128, 4, 65, 1, 66, 127, 254, 1, 2, 0, 26, 11, 11, 52, 0, 3, 64, 65, 0, 65, 1, 254, 65, 2, 132, 128, 132, 128, 0, 13, 0, 11, 65, 0, 65, 0, 40, 2, 136, 128, 132, 128, 0, 65, 1, 106, 54, 2, 136, 128, 132, 128, 0, 65, 0, 65, 0, 254, 23, 2, 132, 128, 132, 128, 0, 11, 160, 1, 1, 3, 127, 65, 156, 127, 33, 0, 2, 64, 3, 64, 32, 0, 33, 1, 65, 0, 254, 16, 2, 128, 128, 132, 128, 0, 34, 2, 65, 1, 71, 13, 1, 32, 1, 65, 1, 106, 33, 0, 32, 1, 13, 0, 11, 11, 2, 64, 2, 64, 32, 2, 13, 0, 65, 0, 65, 0, 65, 1, 254, 72, 2, 128, 128, 132, 128, 0, 34, 2, 69, 13, 1, 11, 3, 64, 2, 64, 32, 2, 65, 2, 70, 13, 0, 65, 0, 65, 2, 254, 65, 2, 128, 128, 132, 128, 0, 69, 13, 2, 11, 65, 0, 65, 2, 66, 127, 254, 1, 2, 128, 128, 132, 128, 0, 26, 65, 156, 127, 33, 1, 3, 64, 32, 1, 34, 0, 65, 1, 106, 33, 1, 65, 0, 254, 16, 2, 128, 128, 132, 128, 0, 34, 2, 65, 1, 71, 13, 1, 32, 0, 69, 13, 1, 12, 0, 11, 11, 11, 11, 28, 0, 2, 64, 65, 0, 65, 0, 65, 1, 254, 72, 2, 128, 128, 132, 128, 0, 69, 13, 0, 16, 130, 128, 128, 128, 0, 11, 11, 35, 0, 2, 64, 65, 0, 65, 0, 254, 65, 2, 128, 128, 132, 128, 0, 65, 2, 71, 13, 0, 65, 0, 65, 1, 254, 0, 2, 128, 128, 132, 128, 0, 26, 11, 11, 45, 0, 16, 131, 128, 128, 128, 0, 16, 129, 128, 128, 128, 0, 65, 0, 65, 0, 40, 2, 140, 128, 132, 128, 0, 32, 0, 106, 34, 0, 54, 2, 140, 128, 132, 128, 0, 16, 132, 128, 128, 128, 0, 32, 0, 11, 29, 1, 1, 127, 16, 131, 128, 128, 128, 0, 65, 0, 40, 2, 140, 128, 132, 128, 0, 33, 0, 16, 132, 128, 128, 128, 0, 32, 0, 11, 0, 247, 1, 4, 110, 97, 109, 101, 0, 12, 11, 108, 101, 100, 103, 101, 114, 46, 119, 97, 115, 109, 1, 210, 1, 7, 0, 18, 95, 95, 119, 97, 115, 109, 95, 105, 110, 105, 116, 95, 109, 101, 109, 111, 114, 121, 1, 30, 95, 82, 78, 118, 67, 115, 51, 48, 90, 99, 116, 74, 89, 117, 80, 66, 104, 95, 54, 108, 101, 100, 103, 101, 114, 52, 110, 111, 116, 101, 2, 53, 95, 82, 78, 118, 77, 67, 115, 51, 48, 90, 99, 116, 74, 89, 117, 80, 66, 104, 95, 54, 108, 101, 100, 103, 101, 114, 78, 116, 66, 50, 95, 53, 77, 117, 116, 101, 120, 49, 52, 108, 111, 99, 107, 95, 99, 111, 110, 116, 101, 110, 100, 101, 100, 3, 42, 95, 82, 78, 118, 77, 67, 115, 51, 48, 90, 99, 116, 74, 89, 117, 80, 66, 104, 95, 54, 108, 101, 100, 103, 101, 114, 78, 116, 66, 50, 95, 53, 77, 117, 116, 101, 120, 52, 108, 111, 99, 107, 4, 44, 95, 82, 78, 118, 77, 67, 115, 51, 48, 90, 99, 116, 74, 89, 117, 80, 66, 104, 95, 54, 108, 101, 100, 103, 101, 114, 78, 116, 66, 50, 95, 53, 77, 117, 116, 101, 120, 54, 117, 110, 108, 111, 99, 107, 5, 3, 97, 100, 100, 6, 5, 116, 111, 116, 97, 108, 7, 13, 1, 0, 10, 95, 95, 116, 108, 115, 95, 98, 97, 115, 101, 0, 62, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 1, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 157, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 9, 43, 7, 97, 116, 111, 109, 105, 99, 115, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("__wasm_init_memory", 0), ("ledger_note", 1), ("ledger_Mutex_lock_contended", 2), ("ledger_Mutex_lock", 3), ("ledger_Mutex_unlock", 4), ("add", 5), ("total", 6)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("add", 5), ("total", 6)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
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

theorem fn_ledger_note {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ledger_note.ty Fn.Index.ledger_note) []
      (Fn.ledger_note.body Fn.Index.ledger_note) [] [] [] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_ledger_Mutex_lock_contended {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ledger_Mutex_lock_contended.ty Fn.Index.ledger_Mutex_lock_contended) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.ledger_Mutex_lock_contended.body Fn.Index.ledger_Mutex_lock_contended) [] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_ledger_Mutex_lock {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ledger_Mutex_lock.ty Fn.Index.ledger_Mutex_lock) []
      (Fn.ledger_Mutex_lock.body Fn.Index.ledger_Mutex_lock) [] [] [] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_ledger_Mutex_unlock {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.ledger_Mutex_unlock.ty Fn.Index.ledger_Mutex_unlock) []
      (Fn.ledger_Mutex_unlock.body Fn.Index.ledger_Mutex_unlock) [] [] [] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_add {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.add.ty Fn.Index.add) []
      (Fn.add.body Fn.Index.add) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [] :=
  fnFacts_of (k := 5) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_total {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.total.ty Fn.Index.total) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.total.body Fn.Index.total) [] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 6) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end LedgerEx.Asm
