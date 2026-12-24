-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Tool.Ix

/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/

namespace BackupEx.Fn.Index
open Jeongbon.Tool

/-- `backup_now` (함수 6) -/
def «backup_now» : Ix := Ix.ofLists [0, 7] [0] [5] [] [0] [] [] []

/-- `backup_fail` (함수 7) -/
def «backup_fail» : Ix := Ix.ofLists [1] [] [6] [] [] [] [] []

/-- `backup_open` (함수 8) -/
def «backup_open» : Ix := Ix.ofLists [2, 7] [0] [7] [] [0] [] [] []

/-- `backup_read` (함수 9) -/
def «backup_read» : Ix := Ix.ofLists [3, 7] [0] [4] [] [0] [] [] []

/-- `backup_close` (함수 10) -/
def «backup_close» : Ix := Ix.ofLists [4, 7] [] [1] [] [] [] [] []

/-- `backup_write_all` (함수 11) -/
def «backup_write_all» : Ix := Ix.ofLists [5, 7] [0] [8] [] [0] [] [] []

/-- `backup` (함수 12) -/
def «backup» : Ix := Ix.ofLists [6, 8, 9, 11, 10] [] [5] [] [] [] [] []

end BackupEx.Fn.Index
