-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/

namespace LedgerEx.Fn.Index
open Jeongbon.Tool

/-- `__wasm_init_memory` (함수 0) -/
def «__wasm_init_memory» : Ix := Ix.ofLists [] [] [0] [] [0] [] [] []

/-- `ledger_note` (함수 1) -/
def «ledger_note» : Ix := Ix.ofLists [] [] [0] [] [0] [] [] []

/-- `ledger_Mutex_lock_contended` (함수 2) -/
def «ledger_Mutex_lock_contended» : Ix := Ix.ofLists [] [] [0] [] [0] [] [] []

/-- `ledger_Mutex_lock` (함수 3) -/
def «ledger_Mutex_lock» : Ix := Ix.ofLists [2] [] [0] [] [0] [] [] []

/-- `ledger_Mutex_unlock` (함수 4) -/
def «ledger_Mutex_unlock» : Ix := Ix.ofLists [] [] [0] [] [0] [] [] []

/-- `add` (함수 5) -/
def «add» : Ix := Ix.ofLists [3, 1, 4] [] [1] [] [0] [] [] []

/-- `total` (함수 6) -/
def «total» : Ix := Ix.ofLists [3, 4] [] [2] [] [0] [] [] []

end LedgerEx.Fn.Index
