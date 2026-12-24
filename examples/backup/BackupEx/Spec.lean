import Jeongbon.Trusted.Wasm.WasiSys

/-!
# backup 예제의 명세 (신뢰 대상)

`backup()`은 미리 열린 첫 폴더(3번)의 `note.txt`를 끝까지 읽어 `note.bak`에 그대로 쓰고, 걸린 시간(단조 시계, 나노초)을 돌려준다.
- `note.txt`는 읽기만, `note.bak`은 새로 만들거나 비워서 쓰기만 한다. 다른 이름은 열지 않고, 다른 번호에는 쓰지 않는다.
- 바깥이 마지막 부름에 실패했을 때만 `proc_exit(1)`로 끝낸다. `note.txt`가 끝나지 않으면 끝없이 돌아도 된다. trap은 없다.
-/

namespace BackupEx
open Jeongbon Jeongbon.Wasm Jeongbon.Wasm.Wasi

def i64 (a : Nat) : val := .CONST .I64 (uN.«%» a)

/-- 읽을 권리(2)만으로 연다 -/
def openFrom : Op := .open 3 0 (ascii "note.txt") 0 2 0 0
/-- 만들고(1) 비우며(8), 쓸 권리(64)만으로 연다 -/
def openTo : Op := .open 3 0 (ascii "note.bak") 9 64 0 0

/-- 시켜도 되는 일 -/
def allow (w : Wasi.World) : Op → Prop
  | .clockTime 1 _ => True
  | .read fd _ => w.opened fd = some openFrom
  | .write fd _ => w.opened fd = some openTo
  | .close fd => (w.opened fd).isSome
  | op => op = openFrom ∨ op = openTo

/-- 이번에 `a`로 `note.txt`를, `b`로 `note.bak`을 열었고, `a`를 끝까지 읽어 읽은 것을 빠짐없이 `b`에 썼고, 걸린 시간을 돌려준다 -/
def Copied (w w' : Wasi.World) (vs : List val) : Prop :=
  ∃ l a b t0 t1, w'.sys = w.sys ++ l ∧ ⟨openFrom, 0, .fd a⟩ ∈ l ∧ ⟨openTo, 0, .fd b⟩ ∈ l ∧ a ≠ b ∧ w'.ended a = true ∧ w'.put b = w'.got a ∧
    w'.times = (1, t1) :: (1, t0) :: w.times ∧ t0 ≤ t1 ∧ vs = [i64 (t1 - t0)]

def prog : ImpSpec where
  W := Wasi.World
  init := {}
  imports := Wasi.sysTable allow fun w c => c = 1 ∧ w.sys.getLast?.any Sys.bad = true
  names := ["backup"]
  req _ _ args := args = []
  ok w _ _ w' vs := Copied w w' vs

def spec := impSpec prog { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"] }

end BackupEx
