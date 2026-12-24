/-!
# 표준 어휘: WASI preview1의 부름과 답 (신뢰 대상)

원문: WebAssembly/WASI `legacy/preview1/witx`. 파일, 폴더, 시계, `poll_oneoff`, 소켓 함수마다 `Op` 하나이다.
번호와 깃발은 원문의 수 그대로다(`fd`, `oflags`, `rights`, `whence` …). 경로와 글은 바이트들이다.
-/

set_option autoImplicit false

namespace Jeongbon.Wasm.Wasi

/-- 기다릴 것 -/
inductive Wait where
  | clock (id timeout precision flags : Nat)
  | read (fd : Nat)
  | write (fd : Nat)
  /-- 원문에 없는 번호 -/
  | other (tag : Nat)
  deriving DecidableEq, Repr

def Wait.tag : Wait → Nat
  | .clock .. => 0
  | .read _ => 1
  | .write _ => 2
  | .other t => t

/-- `subscription` -/
structure Sub where
  userdata : Nat
  wait : Wait
  deriving DecidableEq, Repr

/-- `event`. `io`는 읽거나 쓸 수 있는 바이트 수와 깃발(바깥이 적었으면). -/
structure Event where
  userdata : Nat
  error : Nat
  type : Nat
  io : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- 모듈이 바깥에 시킨 일 -/
inductive Op where
  | clockRes (id : Nat)
  | clockTime (id precision : Nat)
  | random (len : Nat)
  | advise (fd offset len advice : Nat)
  | allocate (fd offset len : Nat)
  | close (fd : Nat)
  | datasync (fd : Nat)
  | sync (fd : Nat)
  | fdstat (fd : Nat)
  | setFlags (fd flags : Nat)
  | setRights (fd base inheriting : Nat)
  | filestat (fd : Nat)
  | setSize (fd size : Nat)
  | setTimes (fd atim mtim flags : Nat)
  /-- `len`: 읽을 자리의 바이트 수 -/
  | read (fd len : Nat)
  | pread (fd len offset : Nat)
  /-- `data`: 버퍼들을 이은 것 -/
  | write (fd : Nat) (data : List Nat)
  | pwrite (fd : Nat) (data : List Nat) (offset : Nat)
  | prestat (fd : Nat)
  | prestatName (fd len : Nat)
  | readdir (fd len cookie : Nat)
  | renumber (fd to : Nat)
  /-- `offset`은 2의 보수 64비트 수이다 -/
  | seek (fd offset whence : Nat)
  | tell (fd : Nat)
  | createDir (fd : Nat) (path : List Nat)
  | pathStat (fd flags : Nat) (path : List Nat)
  | pathSetTimes (fd flags : Nat) (path : List Nat) (atim mtim fst : Nat)
  | link (oldFd flags : Nat) (old : List Nat) (newFd : Nat) (new : List Nat)
  | open (dir dirflags : Nat) (path : List Nat) (oflags base inheriting fdflags : Nat)
  | readlink (fd : Nat) (path : List Nat) (len : Nat)
  | removeDir (fd : Nat) (path : List Nat)
  | rename (fd : Nat) (old : List Nat) (newFd : Nat) (new : List Nat)
  | symlink (old : List Nat) (fd : Nat) (new : List Nat)
  | unlink (fd : Nat) (path : List Nat)
  | poll (subs : List Sub)
  | raise (sig : Nat)
  | yield
  | accept (fd flags : Nat)
  | recv (fd len flags : Nat)
  | send (fd : Nat) (data : List Nat) (flags : Nat)
  | shutdown (fd how : Nat)
  deriving DecidableEq, Repr

/-- 바깥이 적어 준 답 -/
inductive Ret where
  /-- 적어 줄 것이 없거나 실패했다 -/
  | unit
  /-- 새 파일 번호 -/
  | fd (n : Nat)
  /-- 개수, 자리, 시각 -/
  | num (n : Nat)
  | bytes (d : List Nat)
  /-- `sock_recv`: 받은 것과 깃발 -/
  | msg (d : List Nat) (flags : Nat)
  | fdstat (filetype flags base inheriting : Nat)
  | filestat (dev ino filetype nlink size atim mtim ctim : Nat)
  /-- 미리 열린 것의 종류(0: 폴더)와 이름의 바이트 수 -/
  | prestat (tag len : Nat)
  | events (l : List Event)
  deriving DecidableEq, Repr

/-- 끝난 부름 하나: 시킨 일, 오류 번호(0이면 성공), 답 -/
structure Sys where
  op : Op
  errno : Nat
  ret : Ret := .unit
  deriving DecidableEq, Repr

end Jeongbon.Wasm.Wasi
