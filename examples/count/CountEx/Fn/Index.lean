-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/

namespace CountEx.Fn.Index
open Jeongbon.Tool

/-- `[async-lift]count` (함수 4) -/
def «_async_lift_count» : Ix := Ix.ofLists [0, 1, 5, 2, 3] [] [3] [] [] [] [] []

/-- `count_fill` (함수 5) -/
def «count_fill» : Ix := Ix.ofLists [] [] [4] [] [0] [] [] []

/-- `[callback][async-lift]count` (함수 6) -/
def «_callback__async_lift_count» : Ix := Ix.ofLists [] [] [2] [] [] [] [] []

end CountEx.Fn.Index
