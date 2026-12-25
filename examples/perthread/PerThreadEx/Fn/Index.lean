-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/

namespace PerThreadEx.Fn.Index
open Jeongbon.Tool

/-- `__wasm_init_tls` (함수 0) -/
def «__wasm_init_tls» : Ix := Ix.ofLists [] [1] [0] [] [0] [] [0] []

/-- `__wasm_init_memory` (함수 1) -/
def «__wasm_init_memory» : Ix := Ix.ofLists [] [1] [1] [] [0] [] [0] []

/-- `thread_start` (함수 2) -/
def «thread_start» : Ix := Ix.ofLists [3, 0] [0] [1] [] [] [] [] []

/-- `perthread_thread_area` (함수 3) -/
def «perthread_thread_area» : Ix := Ix.ofLists [] [] [2] [] [0] [] [] []

/-- `cube` (함수 4) -/
def «cube» : Ix := Ix.ofLists [] [1] [3] [] [0] [] [] []

/-- `digit` (함수 5) -/
def «digit» : Ix := Ix.ofLists [] [0] [4] [] [0] [] [] []

/-- `tick` (함수 6) -/
def «tick» : Ix := Ix.ofLists [] [] [2] [] [0] [] [] []

/-- `f7` (함수 7) -/
def «f7» : Ix := Ix.ofLists [1, 2] [] [1] [] [] [] [] []

end PerThreadEx.Fn.Index
