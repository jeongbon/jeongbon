import Jeongbon.Trusted.Wasm.Wasi

/-!
# 표준 어휘: WASI preview1의 나머지 함수 (신뢰 대상)

파일, 폴더, 시계, `poll_oneoff`, 소켓. 원문의 함수 46개가 표 `sysTable`에 모두 있다.

바깥 세계는 믿지 않는다. 파일은 다른 누구라도 언제든 바꿀 수 있으므로 "쓴 것이 그대로 읽힌다"는 약속은 없다. 어떤 부름이든 어떤 오류 번호로든
실패할 수 있고, 성공하면 원문이 정한 꼴의 답이면 무엇이든 올 수 있다. 바깥이 지킨다고 보는 것은 원문에 적힌 것뿐이다:
개수가 자리보다 크지 않다, 새 파일 번호는 2^31보다 작고 지금 열린 번호가 아니다, 단조 시계는 뒤로 가지 않는다, 시계의 눈금은 0이 아니다,
`poll_oneoff`의 사건은 시킨 것 가운데 하나이다.

세상에는 끝난 부름과 답이 차례대로 적힌다(`World.sys`). 명세는 그 목록으로 말한다. 자주 쓰는 말은 `World.got`(파일 번호에서 차례로 읽은 것),
`World.put`(차례로 쓴 것), `World.opened`(무엇으로 연 번호인가)이다.
무엇을 시켜도 되는지는 명세가 `allow`로 정한다. 틀린 파일 번호나 이름은 바깥이 오류로 답하므로 모듈의 의무가 아니다.
-/

set_option autoImplicit false

namespace Jeongbon.Wasm.Wasi

/-! ## 부름이 끝난 뒤의 세상 -/

def World.unstd (w : World) (fd : Nat) : List (Nat × Nat) := w.std.filter fun p => p.1 != fd
def World.unfd (w : World) (fd : Nat) : List Nat := w.fds.filter (· != fd)

/-- 부름 `c`가 끝난 뒤의 세상.
닫거나 옮기는 일은 실패했더라도 그 번호가 아직 그것인지 알 수 없으므로 "확실한 것"에서 뺀다. -/
def World.after (w : World) (c : Sys) : World :=
  let w := { w with sys := w.sys ++ [c] }
  match c with
  | ⟨.read fd n, e, r⟩ =>
    if w.std.lookup fd = some 0 then
      match e, r with
      | 0, .bytes d => { w with inp := w.inp ++ d, eof := w.eof || (d.isEmpty && n != 0) }
      | _, _ => { w with failed := true }
    else w
  | ⟨.write fd d, e, r⟩ =>
    if w.std.lookup fd = some 1 ∨ w.std.lookup fd = some 2 then
      match e, r with
      | 0, .num k =>
        let w := { w with failed := w.failed || (k == 0 && !d.isEmpty) }
        if w.std.lookup fd = some 1 then { w with out := w.out ++ d.take k } else { w with err := w.err ++ d.take k }
      | _, _ => { w with failed := true }
    else w
  | ⟨.close fd, _, _⟩ => { w with std := w.unstd fd, fds := w.unfd fd }
  | ⟨.renumber fd to, e, _⟩ =>
    let std := (w.unstd fd).filter fun p => p.1 != to
    let fds := (w.unfd fd).filter (· != to)
    if e = 0 ∧ fd ≠ to then { w with std := std ++ ((w.std.lookup fd).map fun k => (to, k)).toList, fds := to :: fds }
    else { w with std, fds }
  | ⟨.open .., 0, .fd n⟩ | ⟨.accept .., 0, .fd n⟩ => { w with std := w.unstd n, fds := n :: w.fds }
  | ⟨.prestat fd, 0, _⟩ => { w with fds := fd :: w.fds }
  | ⟨.clockTime id _, 0, .num t⟩ => { w with times := (id, t) :: w.times }
  | ⟨.random _, 0, .bytes d⟩ => { w with rnd := w.rnd ++ d }
  | _ => w

/-! ## 자주 쓰는 말 -/

/-- 번호 `fd`가 새로 열리면 `init`, 다른 부름마다 `f` -/
def track1 {α : Type} (fd : Nat) (init : α) (f : α → Sys → α) (a : α) : Sys → α
  | ⟨.open .., 0, .fd n⟩ | ⟨.accept .., 0, .fd n⟩ => if n = fd then init else a
  | ⟨.renumber _ to, 0, _⟩ => if to = fd then init else a
  | c => f a c

def World.track {α : Type} (w : World) (fd : Nat) (init : α) (f : α → Sys → α) : α := w.sys.foldl (track1 fd init f) init

def Sys.got (fd : Nat) : Sys → List Nat
  | ⟨.read g _, 0, .bytes d⟩ | ⟨.recv g _ _, 0, .msg d _⟩ => if g = fd then d else []
  | _ => []

def Sys.put (fd : Nat) : Sys → List Nat
  | ⟨.write g d, 0, .num k⟩ | ⟨.send g d _, 0, .num k⟩ => if g = fd then d.take k else []
  | _ => []

def Sys.ended (fd : Nat) : Sys → Bool
  | ⟨.read g n, 0, .bytes d⟩ => g == fd && n != 0 && d.isEmpty
  | _ => false

/-- `fd`가 열린 뒤 `fd_read`, `sock_recv`로 차례로 읽은 것 -/
def World.got (w : World) (fd : Nat) : List Nat := w.track fd [] fun a c => a ++ c.got fd

/-- `fd`가 열린 뒤 `fd_write`, `sock_send`로 차례로 쓴 것 -/
def World.put (w : World) (fd : Nat) : List Nat := w.track fd [] fun a c => a ++ c.put fd

/-- `fd`가 열린 뒤 끝을 본 적이 있다: 읽을 자리가 있는데 0바이트를 읽었다 -/
def World.ended (w : World) (fd : Nat) : Bool := w.track fd false fun a c => a || c.ended fd

def opened1 (fd : Nat) (a : Option Op) : Sys → Option Op
  | ⟨op@(.open ..), 0, .fd n⟩ | ⟨op@(.accept ..), 0, .fd n⟩ => if n = fd then some op else a
  | ⟨.renumber _ to, 0, _⟩ => if to = fd then none else a
  | ⟨.close g, _, _⟩ => if g = fd then none else a
  | _ => a

/-- 번호 `fd`를 연 부름 (닫았거나 옮겨 왔으면 없다) -/
def World.opened (w : World) (fd : Nat) : Option Op := w.sys.foldl (opened1 fd) none

/-- 실패한 부름이 있다: 오류 번호가 왔거나, 쓸 것이 있는데 하나도 못 썼다 -/
def Sys.bad : Sys → Bool
  | ⟨.write _ d, 0, .num k⟩ | ⟨.pwrite _ d _, 0, .num k⟩ | ⟨.send _ d _, 0, .num k⟩ => k == 0 && !d.isEmpty
  | ⟨_, e, _⟩ => e != 0

/-- 글(ASCII)의 바이트 -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-- `fd_readdir`가 준 바이트에서 온전한 항목들: 다음 자리(cookie), inode, 종류, 이름. 잘린 마지막 항목은 버린다. -/
def dirents : Nat → List Nat → List (Nat × Nat × Nat × List Nat)
  | 0, _ => []
  | fuel + 1, b =>
    let k := leNat ((b.drop 16).take 4)
    if 24 + k ≤ b.length then
      (leNat (b.take 8), leNat ((b.drop 8).take 8), b.getD 20 0, (b.drop 24).take k) :: dirents fuel (b.drop (24 + k))
    else []

/-! ## 함수 하나 -/

/-- `(포인터, 길이)` 쌍의 배열로 넘기는 버퍼들 -/
inductive Bufs where
  | none
  /-- 바깥이 읽는다 (`ciovec_array`): 배열의 자리와 개수 -/
  | gather (base n : Nat)
  /-- 바깥이 채운다 (`iovec_array`) -/
  | scatter (base n : Nat)

structure SysFn where
  params : List valtype
  /-- 바깥이 읽을 자리 `(포인터, 길이)` -/
  ins : List Nat → List (Nat × Nat) := fun _ => []
  bufs : List Nat → Bufs := fun _ => .none
  /-- 바깥이 적을 자리. `scatter`이면 그 버퍼들 뒤에 온다. -/
  outs : List Nat → List (Nat × Nat) := fun _ => []
  /-- 시킨 일: 인자, `ins`의 바이트들, `gather`로 모은 바이트들(`scatter`이면 자리들의 길이의 합만큼의 0) -/
  op : List Nat → List (List Nat) → List Nat → Op
  /-- 자리마다 적은 내용(`none`은 안 적은 바이트)이 답으로 맞으면 그 답 -/
  ret : World → Op → List (List (Option Nat)) → Option Ret

/-- 다 읽었으면, 시킨 일과 적을 자리들 -/
def SysFn.req (F : SysFn) (a : List Nat) (v : View) : Option (Op × List (Nat × Nat)) := do
  let bs ← (F.ins a).mapM fun r => v.bytes r.1 r.2
  match F.bufs a with
  | .none => pure (F.op a bs [], F.outs a)
  | .gather base n => pure (F.op a bs (← v.gather (← v.iovs base n)), F.outs a)
  | .scatter base n =>
    let l ← v.iovs base n
    pure (F.op a bs (List.replicate (l.map (·.2)).sum 0), l ++ F.outs a)

/-- 인자만으로 아는, 메모리 안이어야 할 자리들 -/
def SysFn.fixed (F : SysFn) (a : List Nat) : List (Nat × Nat) :=
  F.ins a ++ (match F.bufs a with | .none => [] | .gather b n | .scatter b n => [(b, 8 * n)]) ++ F.outs a

/-- 넘긴 자리가 메모리 안이다 (아는 만큼) -/
def SysFn.In (F : SysFn) (a : List Nat) (v : View) : Prop :=
  ∀ sz, v.size = some sz → (∀ r ∈ F.fixed a, r.1 + r.2 ≤ sz) ∧
    match F.bufs a with
    | .none => True
    | .gather b n | .scatter b n => v.IovsIn b n

/-- 시킨 일을 해도 되는가 (아는 만큼) -/
def SysFn.May (F : SysFn) (allow : World → Op → Prop) (w : World) (a : List Nat) (v : View) : Prop :=
  ∀ q, F.req a v = some q → allow w q.1

/-- 바깥은 시킨 일을 다 읽은 다음 자리에 적는다. 적는 차례와 횟수는 정해 두지 않는다. 실패면 자리의 일부를 아무렇게나 적었을 수 있다.
실패라도 읽을 것과 메모리의 길이는 확인했다고 본다 (포인터가 나빠서 실패한 것은 모듈 탓이다). -/
def SysFn.host (F : SysFn) (allow : World → Op → Prop) : HostFn World where
  params := F.params
  results := [.I32]
  P := Fill
  okCall w args := F.May allow w (args.map natOf) {}
  start w args := { w, args := args.map natOf }
  reqAcc p x :=
    match x with
    | .memSize a _ => a = 0
    | .memRead a _ _ _ => a = 0 ∧ p.began = false
    | .memWrite a i bs _ => a = 0 ∧ ∃ q, F.req p.args p.v = some q ∧ ∃ r ∈ q.2, r.1 ≤ i ∧ i + bs.length ≤ r.1 + r.2
    | _ => False
  okAcc p x := F.In p.args (p.v.next x) ∧ F.May allow p.w p.args (p.v.next x)
  nextAcc p x :=
    match x with
    | .memWrite _ i bs _ => { p with began := true, wr := fun a => if i ≤ a ∧ a < i + bs.length then (bs[a - i]?).map byteVal else p.wr a }
    | _ => { p with v := p.v.next x }
  reqRet p vs := ∃ e, vs = [i32v e] ∧ (F.fixed p.args ≠ [] → p.v.size.isSome) ∧
    ∃ q, F.req p.args p.v = some q ∧ (e = 0 → (F.ret p.w q.1 (q.2.map (written p.wr))).isSome)
  done p vs :=
    match vs, F.req p.args p.v with
    | [.CONST .I32 (uN.«%» 0)], some q => p.w.after ⟨q.1, 0, (F.ret p.w q.1 (q.2.map (written p.wr))).getD .unit⟩
    | [.CONST .I32 (uN.«%» e)], some q => p.w.after ⟨q.1, e, .unit⟩
    | _, _ => p.w

/-! ## 적힌 답 읽기 -/

/-- `o`부터 `k`바이트의 수 (모두 적었으면) -/
def rd (d : List (Option Nat)) (o k : Nat) : Option Nat := (full ((d.drop o).take k)).map leNat

/-- 앞의 `c`바이트 (자리 안이고 모두 적었으면) -/
def rdBytes (d : List (Option Nat)) (c : Nat) : Option (List Nat) := if c ≤ d.length then full (d.take c) else none

/-- 적을 것이 없는 함수 -/
def retUnit (_ : World) (_ : Op) (_ : List (List (Option Nat))) : Option Ret := some .unit

/-- 버퍼들과 개수: 앞의 그만큼을 채웠다 -/
def retRead (_ : World) (_ : Op) (ds : List (List (Option Nat))) : Option Ret := do
  .bytes <$> rdBytes ds.dropLast.flatten (← rd (ds.getLastD []) 0 4)

/-- 쓴 개수: 보낸 것보다 많지 않다 -/
def retWrite (data : Op → List Nat) (_ : World) (op : Op) (ds : List (List (Option Nat))) : Option Ret := do
  let k ← rd (ds.getD 0 []) 0 4
  if k ≤ (data op).length then pure (.num k) else none

/-- 수 하나 -/
def retNum (k : Nat) (_ : World) (_ : Op) (ds : List (List (Option Nat))) : Option Ret := .num <$> rd (ds.getD 0 []) 0 k

/-- 새 파일 번호 -/
def retFd (w : World) (_ : Op) (ds : List (List (Option Nat))) : Option Ret := do
  let n ← rd (ds.getD 0 []) 0 4
  if n < 2 ^ 31 ∧ n ∉ w.fds then pure (.fd n) else none

/-- 버퍼 하나와 개수 -/
def retBuf (_ : World) (_ : Op) (ds : List (List (Option Nat))) : Option Ret := do
  .bytes <$> rdBytes (ds.getD 0 []) (← rd (ds.getD 1 []) 0 4)

/-- `filestat` (64바이트) -/
def retStat (_ : World) (_ : Op) (ds : List (List (Option Nat))) : Option Ret :=
  let d := ds.getD 0 []
  do pure (.filestat (← rd d 0 8) (← rd d 8 8) (← rd d 16 1) (← rd d 24 8) (← rd d 32 8) (← rd d 40 8) (← rd d 48 8) (← rd d 56 8))

/-! ## 인자 -/

section
variable (a : List Nat)
def a0 := a.getD 0 0
def a1 := a.getD 1 0
def a2 := a.getD 2 0
def a3 := a.getD 3 0
def a4 := a.getD 4 0
def a5 := a.getD 5 0
def a6 := a.getD 6 0
def a7 := a.getD 7 0
def a8 := a.getD 8 0
end
/-- 읽은 자리 `i`의 바이트 -/
def b0 (b : List (List Nat)) := b.getD 0 []
def b1 (b : List (List Nat)) := b.getD 1 []

/-! ## 함수들 (원문의 차례) -/

/-- `clock_res_get(id) -> resolution`: 0이 아니다 -/
def clockResGet : SysFn where
  params := [.I32, .I32]
  outs a := [(a1 a, 8)]
  op a _ _ := .clockRes (a0 a)
  ret _ _ ds := do
    let t ← rd (ds.getD 0 []) 0 8
    if t ≠ 0 then pure (.num t) else none

/-- `clock_time_get(id, precision) -> time`: 단조 시계(1번)는 뒤로 가지 않는다 -/
def clockTime : SysFn where
  params := [.I32, .I64, .I32]
  outs a := [(a2 a, 8)]
  op a _ _ := .clockTime (a0 a) (a1 a)
  ret w op ds := do
    let t ← rd (ds.getD 0 []) 0 8
    match op with
    | .clockTime 1 _ => if w.times.any fun p => p.1 == 1 && decide (t < p.2) then none else pure (.num t)
    | _ => pure (.num t)

/-- `random_get(buf, len)` -/
def random : SysFn where
  params := [.I32, .I32]
  outs a := [(a0 a, a1 a)]
  op a _ _ := .random (a1 a)
  ret _ _ ds := .bytes <$> full (ds.getD 0 [])

def fdAdvise : SysFn where
  params := [.I32, .I64, .I64, .I32]
  op a _ _ := .advise (a0 a) (a1 a) (a2 a) (a3 a)
  ret := retUnit

def fdAllocate : SysFn where
  params := [.I32, .I64, .I64]
  op a _ _ := .allocate (a0 a) (a1 a) (a2 a)
  ret := retUnit

def fdClose : SysFn where
  params := [.I32]
  op a _ _ := .close (a0 a)
  ret := retUnit

def fdDatasync : SysFn where
  params := [.I32]
  op a _ _ := .datasync (a0 a)
  ret := retUnit

/-- `fd_fdstat_get(fd) -> fdstat` (24바이트) -/
def fdFdstatGet : SysFn where
  params := [.I32, .I32]
  outs a := [(a1 a, 24)]
  op a _ _ := .fdstat (a0 a)
  ret _ _ ds := let d := ds.getD 0 []; do pure (.fdstat (← rd d 0 1) (← rd d 2 2) (← rd d 8 8) (← rd d 16 8))

def fdFdstatSetFlags : SysFn where
  params := [.I32, .I32]
  op a _ _ := .setFlags (a0 a) (a1 a)
  ret := retUnit

def fdFdstatSetRights : SysFn where
  params := [.I32, .I64, .I64]
  op a _ _ := .setRights (a0 a) (a1 a) (a2 a)
  ret := retUnit

def fdFilestatGet : SysFn where
  params := [.I32, .I32]
  outs a := [(a1 a, 64)]
  op a _ _ := .filestat (a0 a)
  ret := retStat

def fdFilestatSetSize : SysFn where
  params := [.I32, .I64]
  op a _ _ := .setSize (a0 a) (a1 a)
  ret := retUnit

def fdFilestatSetTimes : SysFn where
  params := [.I32, .I64, .I64, .I32]
  op a _ _ := .setTimes (a0 a) (a1 a) (a2 a) (a3 a)
  ret := retUnit

/-- `fd_pread(fd, iovs, iovs_len, offset) -> size` -/
def fdPread : SysFn where
  params := [.I32, .I32, .I32, .I64, .I32]
  bufs a := .scatter (a1 a) (a2 a)
  outs a := [(a4 a, 4)]
  op a _ d := .pread (a0 a) d.length (a3 a)
  ret := retRead

/-- `fd_prestat_get(fd) -> prestat` (8바이트) -/
def fdPrestatGet : SysFn where
  params := [.I32, .I32]
  outs a := [(a1 a, 8)]
  op a _ _ := .prestat (a0 a)
  ret _ _ ds := let d := ds.getD 0 []; do pure (.prestat (← rd d 0 1) (← rd d 4 4))

/-- `fd_prestat_dir_name(fd, path, path_len)`: 앞에서부터 적은 만큼이 이름이다 -/
def fdPrestatDirName : SysFn where
  params := [.I32, .I32, .I32]
  outs a := [(a1 a, a2 a)]
  op a _ _ := .prestatName (a0 a) (a2 a)
  ret _ _ ds := .bytes <$> full ((ds.getD 0 []).takeWhile (·.isSome))

/-- `fd_pwrite(fd, iovs, iovs_len, offset) -> size` -/
def fdPwrite : SysFn where
  params := [.I32, .I32, .I32, .I64, .I32]
  bufs a := .gather (a1 a) (a2 a)
  outs a := [(a4 a, 4)]
  op a _ d := .pwrite (a0 a) d (a3 a)
  ret := retWrite fun | .pwrite _ d _ => d | _ => []

/-- `fd_read(fd, iovs, iovs_len) -> size` -/
def fdReadAny : SysFn where
  params := [.I32, .I32, .I32, .I32]
  bufs a := .scatter (a1 a) (a2 a)
  outs a := [(a3 a, 4)]
  op a _ d := .read (a0 a) d.length
  ret := retRead

/-- `fd_readdir(fd, buf, buf_len, cookie) -> size`: 적은 바이트들을 항목으로 읽는 법은 `dirents` -/
def fdReaddir : SysFn where
  params := [.I32, .I32, .I32, .I64, .I32]
  outs a := [(a1 a, a2 a), (a4 a, 4)]
  op a _ _ := .readdir (a0 a) (a2 a) (a3 a)
  ret := retBuf

def fdRenumber : SysFn where
  params := [.I32, .I32]
  op a _ _ := .renumber (a0 a) (a1 a)
  ret := retUnit

/-- `fd_seek(fd, offset, whence) -> filesize` -/
def fdSeek : SysFn where
  params := [.I32, .I64, .I32, .I32]
  outs a := [(a3 a, 8)]
  op a _ _ := .seek (a0 a) (a1 a) (a2 a)
  ret := retNum 8

def fdSync : SysFn where
  params := [.I32]
  op a _ _ := .sync (a0 a)
  ret := retUnit

def fdTell : SysFn where
  params := [.I32, .I32]
  outs a := [(a1 a, 8)]
  op a _ _ := .tell (a0 a)
  ret := retNum 8

/-- `fd_write(fd, iovs, iovs_len) -> size` -/
def fdWriteAny : SysFn where
  params := [.I32, .I32, .I32, .I32]
  bufs a := .gather (a1 a) (a2 a)
  outs a := [(a3 a, 4)]
  op a _ d := .write (a0 a) d
  ret := retWrite fun | .write _ d => d | _ => []

/-- 폴더 번호와 경로만 받는 함수 -/
def pathFn (op : Nat → List Nat → Op) : SysFn where
  params := [.I32, .I32, .I32]
  ins a := [(a1 a, a2 a)]
  op a b _ := op (a0 a) (b0 b)
  ret := retUnit

def pathCreateDirectory : SysFn := pathFn .createDir
def pathRemoveDirectory : SysFn := pathFn .removeDir
def pathUnlinkFile : SysFn := pathFn .unlink

/-- `path_filestat_get(fd, flags, path) -> filestat` -/
def pathFilestatGet : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32]
  ins a := [(a2 a, a3 a)]
  outs a := [(a4 a, 64)]
  op a b _ := .pathStat (a0 a) (a1 a) (b0 b)
  ret := retStat

/-- `path_filestat_set_times(fd, flags, path, atim, mtim, fst_flags)` -/
def pathFilestatSetTimes : SysFn where
  params := [.I32, .I32, .I32, .I32, .I64, .I64, .I32]
  ins a := [(a2 a, a3 a)]
  op a b _ := .pathSetTimes (a0 a) (a1 a) (b0 b) (a4 a) (a5 a) (a6 a)
  ret := retUnit

/-- `path_link(old_fd, old_flags, old_path, new_fd, new_path)` -/
def pathLink : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32, .I32, .I32]
  ins a := [(a2 a, a3 a), (a5 a, a6 a)]
  op a b _ := .link (a0 a) (a1 a) (b0 b) (a4 a) (b1 b)
  ret := retUnit

/-- `path_open(fd, dirflags, path, oflags, rights_base, rights_inheriting, fdflags) -> fd` -/
def pathOpen : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32, .I64, .I64, .I32, .I32]
  ins a := [(a2 a, a3 a)]
  outs a := [(a8 a, 4)]
  op a b _ := .open (a0 a) (a1 a) (b0 b) (a4 a) (a5 a) (a6 a) (a7 a)
  ret := retFd

/-- `path_readlink(fd, path, buf, buf_len) -> size` -/
def pathReadlink : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32, .I32]
  ins a := [(a1 a, a2 a)]
  outs a := [(a3 a, a4 a), (a5 a, 4)]
  op a b _ := .readlink (a0 a) (b0 b) (a4 a)
  ret := retBuf

/-- `path_rename(fd, old_path, new_fd, new_path)` -/
def pathRename : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32, .I32]
  ins a := [(a1 a, a2 a), (a4 a, a5 a)]
  op a b _ := .rename (a0 a) (b0 b) (a3 a) (b1 b)
  ret := retUnit

/-- `path_symlink(old_path, fd, new_path)` -/
def pathSymlink : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32]
  ins a := [(a0 a, a1 a), (a3 a, a4 a)]
  op a b _ := .symlink (b0 b) (a2 a) (b1 b)
  ret := retUnit

/-! ### poll_oneoff -/

/-- `o`부터 `k`바이트의 수 -/
def num (b : List Nat) (o k : Nat) : Nat := leNat ((b.drop o).take k)

/-- `subscription` (48바이트) -/
def subOf (b : List Nat) : Sub where
  userdata := num b 0 8
  wait := match num b 8 1 with
    | 0 => .clock (num b 16 4) (num b 24 8) (num b 32 8) (num b 40 2)
    | 1 => .read (num b 16 4)
    | 2 => .write (num b 16 4)
    | t => .other t

/-- `event` (32바이트). 읽기와 쓰기의 사건은 오류가 아니면 바이트 수와 깃발까지 적는다. -/
def eventOf (d : List (Option Nat)) : Option Event := do
  let u ← rd d 0 8
  let e ← rd d 8 2
  let t ← rd d 10 1
  let io := do pure (← rd d 16 8, ← rd d 24 2)
  if e = 0 ∧ t ≠ 0 ∧ io = none then none else pure ⟨u, e, t, io⟩

/-- `poll_oneoff(in, out, nsubscriptions) -> size` -/
def pollOneoff : SysFn where
  params := [.I32, .I32, .I32, .I32]
  ins a := [(a0 a, 48 * a2 a)]
  outs a := [(a1 a, 32 * a2 a), (a3 a, 4)]
  op a b _ := .poll ((List.range (a2 a)).map fun i => subOf ((b0 b).drop (48 * i)))
  ret _ op ds := do
    let k ← rd (ds.getD 1 []) 0 4
    let l ← (List.range k).mapM fun i => eventOf ((ds.getD 0 []).drop (32 * i))
    match op with
    | .poll subs => if k ≤ subs.length ∧ ∀ e ∈ l, ∃ s ∈ subs, s.userdata = e.userdata ∧ s.wait.tag = e.type then pure (.events l) else none
    | _ => none

/-- `proc_raise(sig)`: 돌아오지 않을 수도 있다 (바깥은 언제든 끝낼 수 있다) -/
def procRaise : SysFn where
  params := [.I32]
  op a _ _ := .raise (a0 a)
  ret := retUnit

def schedYield : SysFn where
  params := []
  op _ _ _ := .yield
  ret := retUnit

/-- `sock_accept(fd, flags) -> fd` -/
def sockAccept : SysFn where
  params := [.I32, .I32, .I32]
  outs a := [(a2 a, 4)]
  op a _ _ := .accept (a0 a) (a1 a)
  ret := retFd

/-- `sock_recv(fd, ri_data, ri_data_len, ri_flags) -> (size, roflags)` -/
def sockRecv : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32, .I32]
  bufs a := .scatter (a1 a) (a2 a)
  outs a := [(a4 a, 4), (a5 a, 2)]
  op a _ d := .recv (a0 a) d.length (a3 a)
  ret _ _ ds := do
    let d ← rdBytes ds.dropLast.dropLast.flatten (← rd (ds.dropLast.getLastD []) 0 4)
    pure (.msg d (← rd (ds.getLastD []) 0 2))

/-- `sock_send(fd, si_data, si_data_len, si_flags) -> size` -/
def sockSend : SysFn where
  params := [.I32, .I32, .I32, .I32, .I32]
  bufs a := .gather (a1 a) (a2 a)
  outs a := [(a4 a, 4)]
  op a _ d := .send (a0 a) d (a3 a)
  ret := retWrite fun | .send _ d _ => d | _ => []

def sockShutdown : SysFn where
  params := [.I32, .I32]
  op a _ _ := .shutdown (a0 a) (a1 a)
  ret := retUnit

/-! ## 표 -/

/-- 인자와 환경 말고 모두 -/
def sysFns : List (String × SysFn) := [
  ("wasi_snapshot_preview1.clock_res_get", clockResGet),
  ("wasi_snapshot_preview1.clock_time_get", clockTime),
  ("wasi_snapshot_preview1.random_get", random),
  ("wasi_snapshot_preview1.fd_advise", fdAdvise),
  ("wasi_snapshot_preview1.fd_allocate", fdAllocate),
  ("wasi_snapshot_preview1.fd_close", fdClose),
  ("wasi_snapshot_preview1.fd_datasync", fdDatasync),
  ("wasi_snapshot_preview1.fd_fdstat_get", fdFdstatGet),
  ("wasi_snapshot_preview1.fd_fdstat_set_flags", fdFdstatSetFlags),
  ("wasi_snapshot_preview1.fd_fdstat_set_rights", fdFdstatSetRights),
  ("wasi_snapshot_preview1.fd_filestat_get", fdFilestatGet),
  ("wasi_snapshot_preview1.fd_filestat_set_size", fdFilestatSetSize),
  ("wasi_snapshot_preview1.fd_filestat_set_times", fdFilestatSetTimes),
  ("wasi_snapshot_preview1.fd_pread", fdPread),
  ("wasi_snapshot_preview1.fd_prestat_get", fdPrestatGet),
  ("wasi_snapshot_preview1.fd_prestat_dir_name", fdPrestatDirName),
  ("wasi_snapshot_preview1.fd_pwrite", fdPwrite),
  ("wasi_snapshot_preview1.fd_read", fdReadAny),
  ("wasi_snapshot_preview1.fd_readdir", fdReaddir),
  ("wasi_snapshot_preview1.fd_renumber", fdRenumber),
  ("wasi_snapshot_preview1.fd_seek", fdSeek),
  ("wasi_snapshot_preview1.fd_sync", fdSync),
  ("wasi_snapshot_preview1.fd_tell", fdTell),
  ("wasi_snapshot_preview1.fd_write", fdWriteAny),
  ("wasi_snapshot_preview1.path_create_directory", pathCreateDirectory),
  ("wasi_snapshot_preview1.path_filestat_get", pathFilestatGet),
  ("wasi_snapshot_preview1.path_filestat_set_times", pathFilestatSetTimes),
  ("wasi_snapshot_preview1.path_link", pathLink),
  ("wasi_snapshot_preview1.path_open", pathOpen),
  ("wasi_snapshot_preview1.path_readlink", pathReadlink),
  ("wasi_snapshot_preview1.path_remove_directory", pathRemoveDirectory),
  ("wasi_snapshot_preview1.path_rename", pathRename),
  ("wasi_snapshot_preview1.path_symlink", pathSymlink),
  ("wasi_snapshot_preview1.path_unlink_file", pathUnlinkFile),
  ("wasi_snapshot_preview1.poll_oneoff", pollOneoff),
  ("wasi_snapshot_preview1.proc_raise", procRaise),
  ("wasi_snapshot_preview1.sched_yield", schedYield),
  ("wasi_snapshot_preview1.sock_accept", sockAccept),
  ("wasi_snapshot_preview1.sock_recv", sockRecv),
  ("wasi_snapshot_preview1.sock_send", sockSend),
  ("wasi_snapshot_preview1.sock_shutdown", sockShutdown)]

/-- 바깥이 내놓는 WASI 함수 모두. `allow`: 그 세상에서 시켜도 되는 일. `exit`: `proc_exit`로 끝내도 되는 때. -/
def sysTable (allow : World → Op → Prop) (exit : World → Nat → Prop := fun _ _ => False) : List (String × HostFn World) :=
  (sysFns.map fun (n, F) => (n, F.host allow)) ++ [
  ("wasi_snapshot_preview1.args_sizes_get", argsSizesGet.host),
  ("wasi_snapshot_preview1.args_get", argsGet.host),
  ("wasi_snapshot_preview1.environ_sizes_get", environSizesGet.host),
  ("wasi_snapshot_preview1.environ_get", environGet.host),
  ("wasi_snapshot_preview1.proc_exit", procExit exit)]

end Jeongbon.Wasm.Wasi
