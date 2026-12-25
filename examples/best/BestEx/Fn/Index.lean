-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/

namespace BestEx.Fn.Index
open Jeongbon.Tool

/-- `best_alloc_Heap_give` (함수 0) -/
def «best_alloc_Heap_give» : Ix := Ix.ofLists [] [] [0] [] [0] [] [] []

/-- `best_alloc_Heap_take` (함수 1) -/
def «best_alloc_Heap_take» : Ix := Ix.ofLists [] [] [1] [] [0] [] [] []

/-- `best` (함수 2) -/
def «best» : Ix := Ix.ofLists [0] [] [2] [] [0] [] [] []

/-- `cabi_post_best` (함수 3) -/
def «cabi_post_best» : Ix := Ix.ofLists [0] [] [3] [] [0] [] [] []

/-- `cabi_realloc` (함수 4) -/
def «cabi_realloc» : Ix := Ix.ofLists [1, 0] [] [4] [] [0] [] [] []

end BestEx.Fn.Index
