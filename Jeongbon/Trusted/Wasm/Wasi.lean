import Jeongbon.Trusted.Wasm.Imp
import Jeongbon.Trusted.Wasm.WasiOp

/-!
# 표준 어휘: WASI preview1 (신뢰 대상)

원문: WebAssembly/WASI `legacy/preview1`(`wasi_snapshot_preview1`)와 `legacy/application-abi.md`.

바깥(WASI 구현)이 함수 하나를 해내는 동안 모듈의 메모리를 어떤 차례로 읽는지는 정해 두지 않는다. 바깥은 어디든 몇 번이든 읽을
수 있고, 읽어서 알게 된 것(`View`)만으로 일한다. 필요한 것을 다 읽기 전에는 돌아올 수 없다.
모듈의 의무는 "넘긴 포인터가 가리키는 자리가 메모리 안"이다. 바깥이 읽어서 확인할 수 있게 되는 순간 따진다(`okAcc`).
메모리는 모듈의 0번 메모리(`memory` export)다.

함수를 더하는 법: `HostFn World`를 하나 쓰고 표 `table`에 한 줄 더한다. "정해진 자리에 답을 적고 오류 번호를 돌려주는" 함수는
`FillFn` 하나면 된다(적을 자리와, 적은 내용이 세상을 어떻게 바꾸는가).
-/

set_option autoImplicit false

namespace Jeongbon.Wasm.Wasi

/-- 세상 -/
structure World where
  /-- 지금까지 표준 출력에 쓰인 바이트 -/
  out : List Nat := []
  /-- 지금까지 표준 오류에 쓰인 바이트 -/
  err : List Nat := []
  /-- 바깥이 일을 못 한 적이 있다 (오류 번호를 돌려줬거나, 쓸 것이 있는데 하나도 못 썼다) -/
  failed : Bool := false
  /-- 지금까지 표준 입력에서 읽은 바이트 -/
  inp : List Nat := []
  /-- 표준 입력의 끝을 본 적이 있다 (읽을 자리가 있는데 0바이트를 읽었다) -/
  eof : Bool := false
  /-- 명령줄 인자의 개수와 모두 적는 데 드는 바이트 수 (물어본 뒤에 안다) -/
  argSz : Option (Nat × Nat) := none
  /-- 명령줄 인자들 (받은 뒤에 안다) -/
  args : Option (List (List Nat)) := none
  /-- 환경 변수의 개수와 바이트 수 -/
  envSz : Option (Nat × Nat) := none
  /-- 환경 변수들, 저마다 `이름=값` -/
  env : Option (List (List Nat)) := none
  /-- 지금까지 받은 난수 바이트 -/
  rnd : List Nat := []
  /-- 지금까지 읽은 시계: 시계 번호와 나노초 (최근 것이 앞) -/
  times : List (Nat × Nat) := []
  /-- 지금까지 끝난 부름 모두, 차례대로. `sysTable`(`WasiSys.lean`)의 함수들만 여기에 적힌다. -/
  sys : List Sys := []
  /-- 아직 표준 입력(0), 출력(1), 오류(2)임이 확실한 파일 번호들: (번호, 무엇) -/
  std : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2)]
  /-- 모듈이 열어서 아직 열려 있음이 확실한 파일 번호들 -/
  fds : List Nat := []

/-! ## 바깥이 읽어서 아는 것 -/

structure View where
  /-- 메모리 길이 (바이트) -/
  size : Option Nat := none
  /-- 주소마다 읽은 바이트 -/
  known : Nat → Option Nat := fun _ => none

def View.next (v : View) : Access → View
  | .memSize _ n => { v with size := some n }
  | .memRead _ i bs _ => { v with known := fun a => if i ≤ a ∧ a < i + bs.length then (bs[a - i]?).map byteVal else v.known a }
  | _ => v

/-- `a`부터 `n`바이트 -/
def View.bytes (v : View) (a n : Nat) : Option (List Nat) := (List.range n).mapM fun j => v.known (a + j)

/-- 리틀 엔디언 -/
def leNat : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leNat bs

/-- `a`에 있는 32비트 수 -/
def View.u32 (v : View) (a : Nat) : Option Nat := (v.bytes a 4).map leNat

/-- `base`에 있는 `(포인터, 길이)` 쌍 `n`개 (`ciovec_array`) -/
def View.iovs (v : View) (base n : Nat) : Option (List (Nat × Nat)) :=
  (List.range n).mapM fun k => do pure (← v.u32 (base + 8 * k), ← v.u32 (base + 8 * k + 4))

/-- 쌍들이 가리키는 바이트를 이은 것 -/
def View.gather (v : View) (l : List (Nat × Nat)) : Option (List Nat) :=
  (l.mapM fun (p, n) => v.bytes p n).map List.flatten

/-- 쌍 `n`개의 배열과 그 쌍들이 가리키는 자리가 메모리 안이다 (아는 만큼) -/
def View.IovsIn (v : View) (base n : Nat) : Prop :=
  ∀ sz, v.size = some sz → base + 8 * n ≤ sz ∧
    ∀ k, k < n → ∀ p len, v.u32 (base + 8 * k) = some p → v.u32 (base + 8 * k + 4) = some len → p + len ≤ sz

/-! ## fd_write -/

/-- 진행 상태: 불린 때의 세상, 인자, 아는 것, 쓴 개수를 적었으면 그 개수 -/
structure FdWrite where
  w : World
  fd : Nat
  base : Nat
  n : Nat
  /-- 쓴 바이트 수를 적을 곳 -/
  res : Nat
  v : View := {}
  count : Option Nat := none

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

/-- 쓸 바이트 전부 (다 읽었으면) -/
def FdWrite.data (p : FdWrite) : Option (List Nat) := (p.v.iovs p.base p.n).bind p.v.gather

/-- 출력에 `d`를 더한 세상 -/
def World.write (w : World) (fd : Nat) (d : List Nat) : World :=
  if fd = 1 then { w with out := w.out ++ d } else { w with err := w.err ++ d }

/-- `fd_write(fd, iovs, iovs_len, nwritten) -> errno`: 버퍼들의 앞부분(전부일 수도)을 쓰고 쓴 바이트 수를 적는다. -/
def fdWrite : HostFn World where
  params := [.I32, .I32, .I32, .I32]
  results := [.I32]
  P := FdWrite
  okCall _ args := ∃ fd base n res, args = [i32v fd, i32v base, i32v n, i32v res] ∧ (fd = 1 ∨ fd = 2)
  start w args :=
    match args with
    | [.CONST .I32 (uN.«%» fd), .CONST .I32 (uN.«%» base), .CONST .I32 (uN.«%» n), .CONST .I32 (uN.«%» res)] => ⟨w, fd, base, n, res, {}, none⟩
    | _ => ⟨w, 0, 0, 0, 0, {}, none⟩
  reqAcc p x := p.count = none ∧
    match x with
    | .memSize a _ | .memRead a _ _ _ => a = 0
    | .memWrite a i bs _ => a = 0 ∧ i = p.res ∧ bs.length = 4
    | _ => False
  okAcc p x := (p.v.next x).IovsIn p.base p.n ∧ ∀ sz, (p.v.next x).size = some sz → p.res + 4 ≤ sz
  nextAcc p x :=
    match x with
    | .memWrite _ _ bs _ => { p with count := some (leNat (bs.map byteVal)) }
    | _ => { p with v := p.v.next x }
  -- 성공이면 다 읽었고 쓴 개수를 적었다. 실패라도 길이와 버퍼 목록은 확인했다(포인터가 나빠서 실패한 것은 모듈 탓이다).
  reqRet p vs := ∃ e, vs = [i32v e] ∧ p.v.size.isSome ∧ (p.v.iovs p.base p.n).isSome ∧
    (e = 0 → ∃ c d, p.count = some c ∧ p.data = some d ∧ c ≤ d.length)
  done p vs :=
    match vs with
    | [.CONST .I32 (uN.«%» 0)] =>
      let d := p.data.getD []
      let c := p.count.getD 0
      let w := p.w.write p.fd (d.take c)
      { w with failed := w.failed || (c == 0 && !d.isEmpty) }
    | _ => { p.w with failed := true }

/-! ## 답을 적어 주는 함수들

바깥은 필요한 것을 다 읽은 다음 정해진 자리에 답을 적고 오류 번호를 돌려준다. 적는 차례와 횟수는 정해 두지 않고, 성공이면 적은 것이
`next`에 맞아야 한다. 실패면 자리의 일부를 아무렇게나 적었을 수 있다. -/

/-- 진행 상태: 불린 때의 세상, 인자, 읽어서 아는 것, 주소마다 마지막으로 적은 바이트, 적기 시작했는가 -/
structure Fill where
  w : World
  args : List Nat
  v : View := {}
  wr : Nat → Option Nat := fun _ => none
  began : Bool := false

def natOf : val → Nat
  | .CONST .I32 (uN.«%» a) => a
  | .CONST .I64 (uN.«%» a) => a
  | _ => 0

structure FillFn where
  params : List valtype
  okCall : World → List Nat → Prop := fun _ _ => True
  /-- 읽을 자리 `(포인터, 길이)` -/
  reads : List Nat → List (Nat × Nat) := fun _ => []
  /-- 적을 자리들. 읽어야 알 수 있는데 아직 모르면 `none`. -/
  regs : World → List Nat → View → Option (List (Nat × Nat))
  /-- 자리마다 적은 내용(`none`은 안 적은 바이트)이 답으로 맞으면, 그때의 세상 -/
  next : World → List Nat → List (List (Option Nat)) → Option World

/-- 자리 하나에 적은 내용 -/
def written (wr : Nat → Option Nat) (r : Nat × Nat) : List (Option Nat) := (List.range r.2).map fun j => wr (r.1 + j)

/-- 자리들이 메모리 안이다 (아는 만큼) -/
def FillFn.In (F : FillFn) (p : Fill) (v : View) : Prop :=
  ∀ sz, v.size = some sz → (∀ r ∈ F.reads p.args, r.1 + r.2 ≤ sz) ∧ ∀ rs, F.regs p.w p.args v = some rs → ∀ r ∈ rs, r.1 + r.2 ≤ sz

def FillFn.host (F : FillFn) : HostFn World where
  params := F.params
  results := [.I32]
  P := Fill
  okCall w args := F.okCall w (args.map natOf)
  start w args := { w, args := args.map natOf }
  reqAcc p x :=
    match x with
    | .memSize a _ => a = 0
    | .memRead a _ _ _ => a = 0 ∧ p.began = false
    | .memWrite a i bs _ => a = 0 ∧ ∃ rs, F.regs p.w p.args p.v = some rs ∧ ∃ r ∈ rs, r.1 ≤ i ∧ i + bs.length ≤ r.1 + r.2
    | _ => False
  okAcc p x := F.In p (p.v.next x)
  nextAcc p x :=
    match x with
    | .memWrite _ i bs _ => { p with began := true, wr := fun a => if i ≤ a ∧ a < i + bs.length then (bs[a - i]?).map byteVal else p.wr a }
    | _ => { p with v := p.v.next x }
  -- 실패라도 길이와 자리는 확인했다 (포인터가 나빠서 실패한 것은 모듈 탓이다)
  reqRet p vs := ∃ e, vs = [i32v e] ∧ p.v.size.isSome ∧
    ∃ rs, F.regs p.w p.args p.v = some rs ∧ (e = 0 → (F.next p.w p.args (rs.map (written p.wr))).isSome)
  done p vs :=
    match vs with
    | [.CONST .I32 (uN.«%» 0)] => (F.next p.w p.args (((F.regs p.w p.args p.v).getD []).map (written p.wr))).getD p.w
    | _ => { p.w with failed := true }

/-- 다 적었으면 그 바이트들 -/
def full (l : List (Option Nat)) : Option (List Nat) := l.mapM id

/-- `fd_read(fd, iovs, iovs_len, nread) -> errno`: 표준 입력의 다음 바이트들을 버퍼들에 차례로 채우고 개수를 적는다. 0개면 끝이다. -/
def fdRead : FillFn where
  params := [.I32, .I32, .I32, .I32]
  okCall _ a := a[0]? = some 0
  reads a := [(a.getD 1 0, 8 * a.getD 2 0)]
  regs _ a v := (v.iovs (a.getD 1 0) (a.getD 2 0)).map (· ++ [(a.getD 3 0, 4)])
  next w _ ds := do
    let c := leNat (← full (ds.getLastD []))
    let buf := ds.dropLast.flatten
    if c ≤ buf.length then
      let d ← full (buf.take c)
      pure { w with inp := w.inp ++ d, eof := w.eof || (c == 0 && !buf.isEmpty) }
    else none

/-- `random_get(buf, len) -> errno` -/
def randomGet : FillFn where
  params := [.I32, .I32]
  regs _ a _ := some [(a.getD 0 0, a.getD 1 0)]
  next w _ ds := do pure { w with rnd := w.rnd ++ (← full ds.flatten) }

/-- `clock_time_get(id, precision, time) -> errno`: 단조 시계(1번)는 뒤로 가지 않는다. -/
def clockTimeGet : FillFn where
  params := [.I32, .I64, .I32]
  regs _ a _ := some [(a.getD 2 0, 8)]
  next w a ds := do
    let id := a.getD 0 0
    let t := leNat (← full ds.flatten)
    if id = 1 ∧ (w.times.any fun p => p.1 == 1 && decide (t < p.2)) then none
    else pure { w with times := (id, t) :: w.times }

/-- 개수와 바이트 수를 적는다. 다시 물어도 같은 답이다. -/
def sizesGet (get : World → Option (Nat × Nat)) (set : World → Nat × Nat → World) : FillFn where
  params := [.I32, .I32]
  regs _ a _ := some [(a.getD 0 0, 4), (a.getD 1 0, 4)]
  next w _ ds := do
    let r := (leNat (← full (ds.getD 0 [])), leNat (← full (ds.getD 1 [])))
    if (get w).all (· == r) then pure (set w r) else none

/-- 버퍼 `b`(주소 `p`부터)에서 `q`에 있는, 0으로 끝나는 글 -/
def cstr (p : Nat) (b : List Nat) (q : Nat) : Option (List Nat) :=
  if p ≤ q ∧ 0 ∈ b.drop (q - p) then some ((b.drop (q - p)).takeWhile (· != 0)) else none

/-- 포인터 배열과, 포인터가 가리키는 0으로 끝나는 글들을 적는다. 크기를 먼저 물어야 부를 수 있다. 다시 물어도 같은 답이다. -/
def listGet (size : World → Option (Nat × Nat)) (get : World → Option (List (List Nat))) (set : World → List (List Nat) → World) : FillFn where
  params := [.I32, .I32]
  okCall w _ := (size w).isSome
  regs w a _ := (size w).map fun (n, k) => [(a.getD 0 0, 4 * n), (a.getD 1 0, k)]
  next w a ds := do
    let (n, _) ← size w
    let ps ← full (ds.getD 0 [])
    let b ← full (ds.getD 1 [])
    let l ← (List.range n).mapM fun i => cstr (a.getD 1 0) b (leNat ((ps.drop (4 * i)).take 4))
    if (get w).all (· == l) then pure (set w l) else none

def argsSizesGet : FillFn := sizesGet (·.argSz) fun w r => { w with argSz := some r }
def argsGet : FillFn := listGet (·.argSz) (·.args) fun w l => { w with args := some l }
def environSizesGet : FillFn := sizesGet (·.envSz) fun w r => { w with envSz := some r }
def environGet : FillFn := listGet (·.envSz) (·.env) fun w l => { w with env := some l }

/-! ## proc_exit -/

/-- `proc_exit(code)`: 돌아오지 않는다. 어떤 세상에서 어떤 번호로 끝내도 되는지는 명세가 `ok`로 정한다. -/
def procExit (ok : World → Nat → Prop) : HostFn World where
  params := [.I32]
  results := []
  P := Unit
  okCall w args := ∃ c, args = [i32v c] ∧ ok w c
  start _ _ := ()
  reqRet _ _ := False
  done _ _ := {}

/-! ## 표 -/

/-- 바깥이 내놓는 WASI 함수들. 파일, 폴더, `poll_oneoff`, 소켓까지 쓰는 모듈은 `sysTable`(`WasiSys.lean`)을 쓴다. `exit`는 `proc_exit`로 끝내도 되는 때(적지 않으면 쓸 수 없다). -/
def table (exit : World → Nat → Prop := fun _ _ => False) : List (String × HostFn World) := [
  ("wasi_snapshot_preview1.fd_write", fdWrite),
  ("wasi_snapshot_preview1.fd_read", fdRead.host),
  ("wasi_snapshot_preview1.args_sizes_get", argsSizesGet.host),
  ("wasi_snapshot_preview1.args_get", argsGet.host),
  ("wasi_snapshot_preview1.environ_sizes_get", environSizesGet.host),
  ("wasi_snapshot_preview1.environ_get", environGet.host),
  ("wasi_snapshot_preview1.clock_time_get", clockTimeGet.host),
  ("wasi_snapshot_preview1.random_get", randomGet.host),
  ("wasi_snapshot_preview1.proc_exit", procExit exit)]

end Jeongbon.Wasm.Wasi
