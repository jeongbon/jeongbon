-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/

namespace GreetEx.Fn.Index
open Jeongbon.Tool

/-- `greet_alloc_Heap_give` (함수 0) -/
def «greet_alloc_Heap_give» : Ix := Ix.ofLists [] [] [0] [] [0] [] [] []

/-- `greet_alloc_Heap_take` (함수 1) -/
def «greet_alloc_Heap_take» : Ix := Ix.ofLists [] [] [1] [] [0] [] [] []

/-- `cabi_post_greet` (함수 2) -/
def «cabi_post_greet» : Ix := Ix.ofLists [0] [] [2] [] [0] [] [] []

/-- `cabi_realloc` (함수 3) -/
def «cabi_realloc» : Ix := Ix.ofLists [1, 0] [] [3] [] [0] [] [] []

/-- `greet` (함수 4) -/
def «greet» : Ix := Ix.ofLists [1, 0, 5, 6] [] [4] [] [0] [] [] []

/-- `alloc_raw_vec_capacity_overflow` (함수 5) -/
def «alloc_raw_vec_capacity_overflow» : Ix := Ix.ofLists [6] [] [5] [] [] [] [] []

/-- `core_panicking_panic_nounwind_fmt` (함수 6) -/
def «core_panicking_panic_nounwind_fmt» : Ix := Ix.ofLists [] [] [5] [] [] [] [] []

end GreetEx.Fn.Index
