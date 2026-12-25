import Jeongbon.Assemble.ReactI

/-!
# 성분의 표준 불변식 (무신뢰, design.md 8.12.1의 2)

증명하는 사람이 보는 것은 `CW`(명세의 상태, 호스트 그림, 기다리는 호출마다의 메모)와 자기 불변식 `I : CW → store → Prop`뿐이다.
스레드와 태스크의 자리는 `Base`가 지킨다.

- `Memo`: 자리를 내준 스레드의 메모. `wait g`: 사건을 기다린다. `turn φ`: 바깥 차례이고 그동안 `φ`가 선다. `call`: export를 부른 자리.
- `Moves φ`: 바깥이 import를 시작하고 끝내는 동안 `φ`가 지켜진다.
- `stdS I`: 이것들로 만든 `Sys`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

/-- 메모에서 읽는 것: 동기 export의 태스크이고 아직 결과를 돌려주지 않았을 수 있다 -/
class Sy (G : Type) where
  sy : G → Bool
  /-- 무엇을 기다리는가 (알 수 있을 때) -/
  on : G → Option Ready := fun _ => none

structure CW (C : RSpec) (G : Type) where
  w : C.W
  V : HV := {}
  /-- 기다리는 호출마다의 메모 (스레드 번호로) -/
  L : Nat → Option G := fun _ => none
  /-- 살아 있는 호출의 수 -/
  nt : Nat := 0
  /-- 배타 자리를 가진 스레드 -/
  ex : Option Nat := none
  /-- 스레드를 더 만든 태스크: 결과를 돌려주었는가, 취소를 받아 보았는가 -/
  sh : Nat → Option (Bool × Bool) := fun _ => none
  /-- 알고 있는 스레드 번호 (`thread.index`, `thread.new-indirect`가 준 것) -/
  tb : Nat → Option Nat := fun _ => none
  /-- 멈춰 선 스레드: `some true`는 깨워 줄 때까지 돌지 않고, `some false`는 곧 다시 돈다 -/
  pk : Nat → Option Bool := fun _ => none
  /-- `thread.new-indirect`로 만든 스레드들 -/
  sd : Nat → Bool := fun _ => false
  /-- 안에서만 쓴다: 바로 이어서 돌리려고 기다림을 막 거둔 스레드. 불변식을 세우는 때에는 늘 비어 있다. -/
  pm : Nat → Bool := fun _ => false

inductive Memo (C : RSpec) (G : Type) where
  | call (sync : Bool) (task : Nat)
  /-- `so`: 이 태스크의 하나뿐인 스레드이다 -/
  | wait (so : Bool) (g : G) (tk : TaskObj) (th : ThreadObj)
  | turn (so : Bool) (φ : CW C G → store → Prop) (tk : TaskObj) (th : ThreadObj)
  | dead

/-- `thread.new-indirect`로 만든 스레드인가 -/
def side (t : ThreadObj) : Bool := match t.body with | .indirect .. => true | _ => false

/-- 스레드 `i`와 그 태스크의 자리 -/
structure Slt (hs : HState) (i : Nat) (tk : TaskObj) (th : ThreadObj) : Prop where
  thr : hs.thread? i = some th
  tsk : ∃ k, hs.task? th.task = some { tk with numBorrows := k }
  num : (side th = false ∧ i = th.task + 2) ∨ (side th = true ∧ th.task + 2 < i)
  idx : ∀ j, th.index = some j → hs.threads.get j = some i
  /-- 부른 자리 -/
  cal : ∃ t, hs.thread? (th.task + 1) = some t ∧ t.status ≠ .blocked ∧ t.task = th.task ∧ side t = false

theorem Slt.le {hs i tk th} (h : Slt hs i tk th) : th.task + 2 ≤ i := by rcases h.num with h | h <;> omega

/-- 기다리는 동안 바깥이 태스크의 상태를 바꾸는 방식: 취소 요청 -/
def StCh (a b : TaskState) : Prop := b = a ∨ (b = .PENDING_CANCEL ∧ (a = .INITIAL ∨ a = .STARTED))

/-- 기다리는 동안 태스크가 바뀌는 방식. 하나뿐인 스레드가 기다리면 취소 요청만 오고, 여럿이면 다른 스레드가 결과를 돌려주거나 취소할 수 있다. -/
def TkCh (so : Bool) (a b : TaskObj) : Prop :=
  if so then ∃ st, StCh a.state st ∧ b = { a with state := st } else ∃ st res, b = { a with state := st, result := res }

theorem TkCh.ft {so : Bool} {a b : TaskObj} (h : TkCh so a b) : b.ft = a.ft := by
  unfold TkCh at h; split at h
  · obtain ⟨_, _, h⟩ := h; rw [h]
  · obtain ⟨_, _, h⟩ := h; rw [h]

/-- 기다리는 동안 스레드가 바뀌는 방식: 번호를 받고, 다른 스레드가 깨울 수 있게 해 준다 -/
structure ThCh (a b : ThreadObj) : Prop where
  eq : b = { a with index := b.index, ready := b.ready }
  idx : ∀ i, a.index = some i → b.index = some i
  idm : side a = false → b.index = a.index
  rdy : b.ready = a.ready ∨ b.ready = none ∨ (a.ready = none ∧ b.ready = some .always)
  unb : side b = true → b.index = none → b.ready = none

theorem ThCh.task {a b} (h : ThCh a b) : b.task = a.task := by rw [h.eq]
theorem ThCh.status {a b} (h : ThCh a b) : b.status = a.status := by rw [h.eq]
theorem ThCh.side {a b} (h : ThCh a b) : side b = side a := by rw [h.eq]; rfl
theorem ThCh.refl {a : ThreadObj} (h : React.side a = true → a.index = none → a.ready = none) : ThCh a a := ⟨rfl, fun _ h => h, fun _ => rfl, .inl rfl, h⟩

/-- 기다리는 스레드의 자리 -/
def SltW (so : Bool) (hs : HState) (i : Nat) (tk : TaskObj) (th : ThreadObj) : Prop := ∃ tk' th', TkCh so tk tk' ∧ ThCh th th' ∧ Slt hs i tk' th'

theorem SltW.num {so hs i tk th} (h : SltW so hs i tk th) : (side th = false ∧ i = th.task + 2) ∨ (side th = true ∧ th.task + 2 < i) := by
  obtain ⟨_, th', _, h1, h⟩ := h; have := h.num; rwa [h1.side, h1.task] at this
theorem SltW.le {so hs i tk th} (h : SltW so hs i tk th) : th.task + 2 ≤ i := by rcases h.num with h | h <;> omega
theorem SltW.thr {so hs i tk th} (h : SltW so hs i tk th) : ∃ t, hs.thread? i = some t ∧ ThCh th t := let ⟨_, _, _, h1, h⟩ := h; ⟨_, h.thr, h1⟩
theorem SltW.cal {so hs i tk th} (h : SltW so hs i tk th) : ∃ t, hs.thread? (th.task + 1) = some t ∧ t.status ≠ .blocked ∧ t.task = th.task ∧ side t = false := by
  obtain ⟨_, th', _, h1, h⟩ := h; have := h.cal; rwa [h1.task] at this
theorem SltW.tsk {so hs i tk th} (h : SltW so hs i tk th) : ∃ k tk', hs.task? th.task = some { tk' with numBorrows := k } ∧ TkCh so tk tk' := by
  obtain ⟨tk', th', h2, h1, h⟩ := h; obtain ⟨k, h3⟩ := h.tsk; rw [h1.task] at h3; exact ⟨k, tk', h3, h2⟩

/-- 비동기로 부른 import가 나아가면 사건을 남긴다 (`maybe_on_progress`) -/
def pend (x : SubtaskObj) : SubtaskObj := match x.progress with
  | some i => { x with w := { x.w with pending := some (.subtask i) } }
  | none => x

theorem HV.upd_id {V : HV} {o : Nat} {x : Obj} (h : V.ob o = some x) : { V with ob := upd V.ob o (some x) } = V := by
  have : upd V.ob o (some x) = V.ob := by
    funext j; simp only [upd]; split
    · rename_i e; rw [e, h]
    · rfl
  rw [this]

theorem upd_upd {α : Type} (f : Nat → α) (i : Nat) (x y : α) : upd (upd f i x) i y = upd f i y := by
  funext j; simp only [upd]; split <;> rfl

section
variable {C : RSpec} {G : Type} [Sy G]

/-- 바깥이 쓰기·읽기를 시작할 때의 버퍼와 사건 -/
def OutCopy (V : HV) (e : Nat) (x : End) (b : Buffer) (ev : CEvent) : Prop :=
  (x.readable = false ∧ ∃ vs, x.LenOk vs.length ∧ (match x.t with
      | some t => ∃ hs, Rel V hs ∧ Given hs (List.replicate vs.length t) vs
      | none => ∀ v ∈ vs, v = unitVal) ∧ b = .host vs 0 vs.length ∧ ev = .write e vs) ∨
  (x.readable = true ∧ ∃ k, x.LenOk k ∧ b = .host [] 0 k ∧ ev = .read e k)

/-- 바깥이 시작한 짧은 프로그램이 끝나면 `φ`가 선다 -/
def OutRun (E : Env0) (K : Contracts) (φ : CW E.C G → store → Prop) (w' : E.C.W) (p : Prog Unit) (W : CW E.C G) (s : store) : Prop :=
  (W.nt < TMAX ∨ E.C.ok w' .trap) ∧ UWP K defaultCanon (E.C.ok w' .trap) (fun _ => False) (fun _ V' s' => φ { W with w := w', V := V' } s') p W.V s

/-- 바깥이 자기 끝의 사건을 받는다 (사건을 내기 바로 앞까지) -/
def outTake (e : Nat) : Prog (Nat × Nat × List Val) :=
  (getEnd e).bind fun x => (modEnd e fun x => { x with got := [] }).bind fun _ => (getPendingEvent e).bind fun p => .ret (p.1, p.2.2, x.got)

theorem outTake_eq (e : Nat) : outsideTakeEvent e = (outTake e).bind fun r => Prog.emit (.copied e r.1 r.2.1 r.2.2) (.ret ()) := by
  unfold outsideTakeEvent outTake
  rw [prog_assoc]; show (getEnd e).bind _ = _; congr 1; funext x
  rw [prog_assoc]; show (modEnd e _).bind _ = _; congr 1; funext _
  rw [prog_assoc]; rfl

/-- 바깥이 스트림·퓨처의 끝으로 하는 일들이 `φ`를 지킨다 -/
structure EMoves (E : Env0) (K : Contracts) (φ : CW E.C G → store → Prop) : Prop where
  new : ∀ W s st t a, φ W s → E.C.req W.w (.newEnds st t a (a + 1)) → W.V.ob a = none → W.V.ob (a + 1) = none →
    φ { W with w := E.C.next W.w (.newEnds st t a (a + 1)), V := { W.V with ob := upd (upd W.V.ob a (some (.send { t := t, stream := st, readable := true, other := some (a + 1) }))) (a + 1) (some (.send { t := t, stream := st, readable := false, other := some a })) } } s
  copy : ∀ W s e x b ev, φ W s → W.V.ob e = some (.send x) → x.outside = true → (∀ u, e ∉ W.V.pr u) → x.state = .IDLE → OutCopy W.V e x b ev → E.C.req W.w ev → OutRun E K φ (E.C.next W.w ev) (endCopy e b) W s
  cancel : ∀ W s e x, φ W s → W.V.ob e = some (.send x) → x.outside = true → (∀ u, e ∉ W.V.pr u) → x.state = .COPYING → E.C.req W.w (.cancelCopy e) → OutRun E K φ (E.C.next W.w (.cancelCopy e)) (endCancel e) W s
  drop : ∀ W s e x, φ W s → W.V.ob e = some (.send x) → x.outside = true → (∀ u, e ∉ W.V.pr u) → x.state ≠ .COPYING → x.state ≠ .CANCELLING_COPY → E.C.req W.w (.dropEnd e) →
    OutRun E K φ (E.C.next W.w (.dropEnd e)) (do endDrop e; modEnd e fun x => { x with dropped := true }) W s
  take : ∀ W s e x, φ W s → W.V.ob e = some (.send x) → x.outside = true → (∀ u, e ∉ W.V.pr u) → x.w.pending.isSome = true →
    (W.nt < TMAX ∨ E.C.ok W.w .trap) ∧ UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied e r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake e) W.V s

/-- 바깥이 쓸 수 있는 스트림도 퓨처도 없다 -/
theorem EMoves.no {E : Env0} {K : Contracts} {φ : CW E.C G → store → Prop} (h : ∀ W s a b c d, φ W s → ¬ E.C.req W.w (.newEnds a b c d))
    (h1 : ∀ W s o e, φ W s → W.V.ob o = some (.send e) → e.outside = false) : EMoves E K φ where
  new W s _ _ _ h2 h3 := (h W s _ _ _ _ h2 h3).elim
  copy W s _ _ _ _ h2 h3 h4 := by rw [h1 W s _ _ h2 h3] at h4; cases h4
  cancel W s _ _ h2 h3 h4 := by rw [h1 W s _ _ h2 h3] at h4; cases h4
  drop W s _ _ h2 h3 h4 := by rw [h1 W s _ _ h2 h3] at h4; cases h4
  take W s _ _ h2 h3 h4 := by rw [h1 W s _ _ h2 h3] at h4; cases h4

/-- 바깥이 import를 시작하고 끝내고 새 오류 문맥을 만들고 스트림의 끝을 다루는 동안 `φ`가 지켜진다 -/
structure Moves (E : Env0) (K : Contracts) (φ : CW E.C G → store → Prop) : Prop where
  /-- `on_start`: 인자를 들어올려 명세에 알린다 -/
  start : ∀ W s sub x, φ W s → W.V.ob sub = some (.subtask x) → x.state = .STARTING →
    (W.nt < TMAX ∨ E.C.ok W.w .trap) ∧
    UWP K x.site.canon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => ∃ x', V'.ob sub = some (.subtask x') ∧ E.C.ok W.w (.importCall sub x.site.name r.1) ∧
        φ { W with w := E.C.next W.w (.importCall sub x.site.name r.1), V := { V' with ob := upd V'.ob sub (some (.subtask { x' with site := { x'.site with flatArgs := r.2 } })) } } s')
      (liftFlatValues (lowerCx x sub).reverseDirection x.site.maxParams x.site.ft.params x.site.flatArgs)
      { W.V with ob := upd W.V.ob sub (some (.subtask { pend x with state := .STARTED })) } s
  /-- `on_resolve`: 바깥이 준 결과를 내린다 -/
  ret : ∀ W s sub x rs, φ W s → W.V.ob sub = some (.subtask x) → x.state = .STARTED → E.C.req W.w (.importRet sub rs) → (∃ hs, Rel W.V hs ∧ Given hs x.site.ft.result rs) →
    let w' := E.C.next W.w (.importRet sub rs)
    (W.nt < TMAX ∨ E.C.ok w' .trap) ∧
    UWP K x.site.canon (E.C.ok w' .trap) (fun _ => False) (fun flat V' s' => ∃ x', V'.ob sub = some (.subtask x') ∧
        φ { W with w := w', V := { V' with ob := upd V'.ob sub (some (.subtask { x' with state := .RETURNED, flat := flat })) } } s')
      (lowerFlatValues (lowerCx x sub) x.site.maxResults rs x.site.ft.result (some x.site.flatArgs))
      { W.V with ob := upd W.V.ob sub (some (.subtask (pend x))) } s
  /-- 새 오류 문맥은 그림에 보이지 않는다 -/
  errctx : ∀ W s v o, φ W s → E.C.req W.w (.newErrorContext v o) → φ { W with w := E.C.next W.w (.newErrorContext v o) } s
  /-- `on_resolve`: 바깥이 취소를 받아들인다 -/
  cancelled : ∀ W s sub x, φ W s → W.V.ob sub = some (.subtask x) → x.cancelReq = true → x.state.resolved = false → E.C.req W.w (.importCancelled sub) →
    φ { W with w := E.C.next W.w (.importCancelled sub), V := { W.V with ob := upd W.V.ob sub (some (.subtask { pend x with state := if x.state = .STARTING then .CANCELLED_BEFORE_STARTED else .CANCELLED_BEFORE_RETURNED, flat := [] })) } } s
  ends : EMoves E K φ

/-- 여럿이 나눠 쓰는 태스크의 상태 -/
def ShOk (b c : Bool) (st : TaskState) : Prop := if b then st = .RESOLVED else if c then st = .CANCEL_DELIVERED else st = .STARTED ∨ st = .PENDING_CANCEL

/-- 기다려도 되는 태스크: 비동기이거나, 동기 export의 기다림을 명세가 맡았다 -/
def SyOk (K : Contracts) (so : Bool) (g : G) (tk : TaskObj) (th : ThreadObj) : Prop := (tk.ft.async_ = true ∨ (K.syn ∧ (Sy.sy g = true ∨ (so = true ∧ tk.state = .RESOLVED)))) ∧
  ∀ r, Sy.on g = some r → th.ready = some r ∧ th.index ≠ none

/-- 부른 자리는 비었거나, 이 태스크를 부른 스레드가 기다린다 -/
def CalOk (L : Nat → Option (Memo C G)) (task : Nat) : Prop := L (task + 1) = none ∨ ∃ b, L (task + 1) = some (.call b task)

def MemoOk (E : Env0) (K : Contracts) (sh : Nat → Option (Bool × Bool)) (hs : HState) (L : Nat → Option (Memo E.C G)) (act : Option Nat) (i : Nat) : Memo E.C G → Prop
  | .call b task => (i = task + 1 ∧ ∃ t, hs.thread? (task + 2) = some t ∧ side t = false) ∧ (∃ t, hs.thread? i = some t ∧ t.status ≠ .blocked ∧ t.task = task) ∧
      ∃ tk, hs.task? task = some tk ∧ (tk.ft.async_ = false → L (task + 2) = none → act ≠ some (task + 2) → tk.state = .RESOLVED ∨ (K.syn ∧ sh task ≠ none)) ∧ (b = true → tk.ft.async_ = false) ∧ tk.resolver ≠ .internal
  | .wait so g tk th => SltW so hs i tk th ∧ CalOk L th.task ∧ th.status = .blocked ∧ SyOk K so g tk th ∧ tk.thread = some (th.task + 2) ∧
      (sh th.task).isNone = so ∧ (side th = true → so = false)
  | .turn so φ tk th => Slt hs i tk th ∧ CalOk L th.task ∧ th.status ≠ .blocked ∧ Moves E K φ ∧
      (sh th.task).isNone = so ∧ (side th = true → so = false)
  | .dead => False

def gOf (l : Option (Memo C G)) : Option G := match l with | some (.wait _ g _ _) => some g | _ => none

def Memo.thr {C : RSpec} : Memo C G → Option ThreadObj
  | .wait _ _ _ th | .turn _ _ _ th => some th
  | _ => none

/-- 스레드를 여럿 쓰는 성분이 더 보는 것 -/
structure Ext {C : RSpec} (sh : Nat → Option (Bool × Bool)) (tb : Nat → Option Nat) (pk : Nat → Option Bool) (sd pm : Nat → Bool) (L : Nat → Option (Memo C G)) (hs : HState) (act : Option Nat) : Prop where
  shs : ∀ t b c, sh t = some (b, c) → (∃ tk, hs.task? t = some tk ∧ ShOk b c tk.state ∧ tk.thread = some (t + 2)) ∧
    (L (t + 2) = none → act ≠ some (t + 2) → ∃ x, hs.thread? (t + 2) = some x ∧ x.status ≠ .blocked)
  tbs : ∀ i j, tb i = some j → ∃ t, hs.thread? j = some t ∧ t.index = some i
  pks : ∀ i b, pk i = some b → ∃ so g tk th t, L i = some (.wait so g tk th) ∧ th.ready = none ∧ hs.thread? i = some t ∧ (t.ready = if b then none else some .always) ∧ (b = false → t.index ≠ none)
  /-- 부른 자리와 첫 스레드 -/
  shc : ∀ t, sh t ≠ none → (∃ c, hs.thread? (t + 1) = some c ∧ c.status ≠ .blocked ∧ c.task = t ∧ side c = false) ∧ ∃ x, hs.thread? (t + 2) = some x ∧ side x = false
  sds : ∀ i m th, L i = some m → m.thr = some th → side th = true → sd i = true
  prm : ∀ i so g tk th r, L i = some (.wait so g tk th) → th.ready = some r → pm i = true ∨ ∃ t, hs.thread? i = some t ∧ t.ready = some r

structure Base (E : Env0) (K : Contracts) (W : CW E.C G) (L : Nat → Option (Memo E.C G)) (hs : HState) (act : Option Nat) : Prop where
  rel : Rel W.V hs
  ex : hs.exclusive = W.ex
  gs : ∀ i, W.L i = gOf (L i)
  tab : ∃ g, TabOk hs.threads g W.nt
  mem : ∀ i m, L i = some m → MemoOk E K W.sh hs L act i m
  ext : Ext W.sh W.tb W.pk W.sd W.pm L hs act

variable (E : Env0) (K : Contracts) (I : CW E.C G → store → Prop)

variable {E} in
/-- 지금 서는 것: 바깥 차례인 스레드가 있으면 그 `φ`, 없으면 `I` -/
def Pick (L : Nat → Option (Memo E.C G)) (P : CW E.C G → store → Prop) : Prop :=
  (∃ a so tk th, L a = some (.turn so P tk th) ∧ ∀ i so φ tk th, L i = some (.turn so φ tk th) → i = a) ∨ ((∀ i so φ tk th, L i ≠ some (.turn so φ tk th)) ∧ P = I)

/-- 아무도 돌고 있지 않을 때 서는 것 -/
def stdJ (L : Nat → Option (Memo E.C G)) (q : RSpec.Ph E.C.W) (hs : HState) (s : store) : Prop := ∃ W P, q = .up W.w ∧ Base E K W L hs none ∧ Pick I L P ∧ P W s

/-- **표준 불변식** -/
def stdS : Sys E.C (Memo E.C G) where
  J := stdJ E K I
  Rs L i l q hs s := match l with
    | .wait _ _ tk th => (stdJ E K I L q hs s ∧ (hs.threadReady i = true ∨ (tk.state = .INITIAL ∧ side th = false ∧ hs.hasPendingCancel th.task = true))) ∨
        ∃ t, hs.thread? i = some t ∧ t.ready = none ∧ (side t = true → t.index ≠ none) ∧ (∀ r, th.ready = some r → r.holds hs = true) ∧
          -- 멈춰 선 스레드를 바로 깨운다: 깨울 때가 되었다고 불변식이 말한다
          ∃ W p b, q = .up W.w ∧ Base E K W L hs none ∧ p ≠ some true ∧ (th.ready ≠ none → p = none) ∧ I { W with pk := upd W.pk i p, pm := upd W.pm i b } s
    | _ => False
  Rq L := ∀ i so φ tk th, L i ≠ some (.turn so φ tk th)

theorem dead_std : DeadL (stdS E K I) .dead := by
  rintro L q hs s i ⟨W, P, -, h, -⟩ h1
  exact h.mem i _ h1

/-- 스레드 `a`가 돌고 있다 -/
structure Run (a : Nat) (W : CW E.C G) (wd : Wd E.C (Memo E.C G)) : Prop where
  q : wd.q = .up W.w
  fr : wd.fr = none
  base : Base E K W wd.L wd.hs (some a)
  la : wd.L a = none
  thr : ∃ t, wd.hs.thread? a = some t ∧ t.status ≠ .blocked

end

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {W : CW E.C G} {L : Nat → Option (Memo E.C G)} {hs hs' : HState} {act : Option Nat} {i : Nat}

theorem MemoOk.lt {sh} {m : Memo E.C G} (h : MemoOk E K sh hs L act i m) : ∃ t, hs.thread? i = some t := by
  cases m with
  | call => obtain ⟨-, ⟨t, h, -, -⟩, -⟩ := h; exact ⟨t, h⟩
  | wait => obtain ⟨t, h, -⟩ := h.1.thr; exact ⟨t, h⟩
  | turn => exact ⟨_, h.1.thr⟩
  | dead => exact h.elim

theorem Base.lok (h : Base E K W L hs act) : LOk L hs := fun i hi => by
  obtain ⟨m, h1⟩ := Option.ne_none_iff_exists'.mp hi; exact (h.mem i m h1).lt

/-- 스레드 표는 옛 자리를 지킨다 -/
def TabKeep (x : Nat → Prop) (hs hs' : HState) : Prop := ∀ j i, ¬ x i → hs.threads.get j = some i → hs'.threads.get j = some i

theorem Slt.sk {x : Nat → Prop} {tk : TaskObj} {th : ThreadObj} (h : Slt hs i tk th) (h1 : SK0 x hs hs') (h2 : TabKeep x hs hs') (hi : ¬ x i) (ht : ¬ x th.task)
    (hc : ¬ x (th.task + 1)) : Slt hs' i tk th := by
  obtain ⟨k, h3⟩ := h.tsk
  obtain ⟨k', h4⟩ := h1.tsk _ _ ht h3
  exact ⟨h1.thr _ _ hi h.thr, ⟨k', h4⟩, h.num, fun j hj => h2 _ _ hi (h.idx j hj), h.cal.imp fun t h5 => ⟨h1.thr _ _ hc h5.1, h5.2⟩⟩

theorem SltW.sk {so : Bool} {x : Nat → Prop} {tk : TaskObj} {th : ThreadObj} (h : SltW so hs i tk th) (h1 : SK0 x hs hs') (h2 : TabKeep x hs hs') (hi : ¬ x i) (ht : ¬ x th.task)
    (hc : ¬ x (th.task + 1)) : SltW so hs' i tk th := by
  obtain ⟨tk', th', h3, h5, h4⟩ := h
  exact ⟨tk', th', h3, h5, h4.sk h1 h2 hi (by rw [h5.task]; exact ht) (by rw [h5.task]; exact hc)⟩

/-- 일하는 메모가 맡은 태스크 -/
def Memo.on {C : RSpec} : Memo C G → Option Nat
  | .wait _ _ _ th | .turn _ _ _ th => some th.task
  | _ => none

/-- 도는 스레드가 자기 것(`x`)만 바꾸면 남의 자리는 그대로다 -/
theorem MemoOk.sk {sh} {x : Nat → Prop} {m : Memo E.C G} (h : MemoOk E K sh hs L act i m) (h1 : SK0 x hs hs') (h2 : TabKeep x hs hs') (hi : ¬ x i)
    (ht : ∀ task, m.on = some task → ¬ x task ∧ ¬ x (task + 1)) (hc : ∀ b task, m = .call b task → x task → ∀ tk, hs.task? task = some tk → ∃ tk', hs'.task? task = some tk' ∧ tk'.ft = tk.ft ∧ tk'.resolver = tk.resolver ∧ (act = some (task + 2) ∨ (tk.state = .RESOLVED → tk'.state = .RESOLVED)))
    (hsd : ∀ o t, x o → hs.thread? o = some t → ∃ t', hs'.thread? o = some t' ∧ side t' = side t) :
    MemoOk E K sh hs' L act i m := by
  cases m with
  | dead => exact h.elim
  | wait so g tk th => exact ⟨h.1.sk h1 h2 hi (ht _ rfl).1 (ht _ rfl).2, h.2⟩
  | turn so φ tk th => exact ⟨h.1.sk h1 h2 hi (ht _ rfl).1 (ht _ rfl).2, h.2⟩
  | call b task =>
    obtain ⟨h3, ⟨t, h4, h5⟩, tk, h6, h7, h7', hr⟩ := h
    have h3' : ∃ t, hs'.thread? (task + 2) = some t ∧ side t = false := by
      obtain ⟨-, u, h10, h11⟩ := h3
      by_cases hx : x (task + 2)
      · obtain ⟨u', h12, h13⟩ := hsd _ _ hx h10; exact ⟨u', h12, h13.trans h11⟩
      · exact ⟨u, h1.thr _ _ hx h10, h11⟩
    refine ⟨⟨h3.1, h3'⟩, ⟨t, h1.thr _ _ hi h4, h5⟩, ?_⟩
    by_cases hx : x task
    · obtain ⟨tk', h9, h8, h8', h10⟩ := hc b task rfl hx tk h6
      refine ⟨tk', h9, fun a1 a2 a3 => ?_, fun h => h8 ▸ h7' h, h8' ▸ hr⟩
      rcases h10 with h10 | h10
      · exact (a3 h10).elim
      · exact (h7 (by rw [← h8]; exact a1) a2 a3).imp_left h10
    · obtain ⟨k, h8⟩ := h1.tsk _ _ hx h6
      exact ⟨_, h8, h7, h7', hr⟩

/-- 자기 것(`x`)만 바꿀 때 -/
theorem Ext.sk {x : Nat → Prop} {sh sh' tb pk sd pm} (h : Ext sh tb pk sd pm L hs act) (h1 : SK0 x hs hs')
    (hsh : ∀ t b c, sh' t = some (b, c) → (¬ x t ∧ sh t = some (b, c)) ∨ ((∃ b' c', sh t = some (b', c')) ∧ ∃ tk, hs'.task? t = some tk ∧ ShOk b c tk.state ∧ tk.thread = some (t + 2)))
    (hx : ∀ o t, x o → hs.thread? o = some t → act = some o ∧ ∃ t', hs'.thread? o = some t' ∧ (∀ i, t.index = some i → t'.index = some i) ∧ side t' = side t ∧ t'.task = t.task ∧ (t'.status ≠ .blocked ∨ ∀ u, sh u ≠ none → o ≠ u + 1)) (ha : ∀ i, act = some i → L i = none) :
    Ext sh' tb pk sd pm L hs' act := by
  have thr : ∀ o t, act ≠ some o → hs.thread? o = some t → hs'.thread? o = some t := fun o t h2 h3 => h1.thr _ _ (fun h4 => h2 (hx _ _ h4 h3).1) h3
  constructor
  · intro t b c h2
    rcases hsh t b c h2 with ⟨h3, h4⟩ | ⟨⟨b', c', h4⟩, h3⟩
    · obtain ⟨⟨tk, h5, h6, h7⟩, h8⟩ := h.shs _ _ _ h4
      obtain ⟨k, h9⟩ := h1.tsk _ _ h3 h5
      exact ⟨⟨_, h9, h6, h7⟩, fun a1 a2 => (h8 a1 a2).imp fun _ h => ⟨thr _ _ a2 h.1, h.2⟩⟩
    · exact ⟨h3, fun a1 a2 => ((h.shs _ _ _ h4).2 a1 a2).imp fun _ h => ⟨thr _ _ a2 h.1, h.2⟩⟩
  · intro i j h2
    obtain ⟨t, h3, h4⟩ := h.tbs _ _ h2
    by_cases h5 : x j
    · obtain ⟨-, t', h6, h7, -⟩ := hx _ _ h5 h3; exact ⟨t', h6, h7 _ h4⟩
    · exact ⟨t, h1.thr _ _ h5 h3, h4⟩
  · intro i b h2
    obtain ⟨so, g, tk, th, t, h3, h4, h5, h6⟩ := h.pks _ _ h2
    exact ⟨so, g, tk, th, t, h3, h4, thr _ _ (fun e => by rw [ha _ e] at h3; cases h3) h5, h6⟩
  · intro t h2
    have h3 : sh t ≠ none := by
      obtain ⟨⟨b, c⟩, h2⟩ := Option.ne_none_iff_exists'.mp h2
      rcases hsh t b c h2 with ⟨-, h4⟩ | ⟨⟨b', c', h4⟩, -⟩ <;> rw [h4] <;> simp
    obtain ⟨⟨c, h4, h5, h6, h7⟩, y, h8, h9⟩ := h.shc t h3
    constructor
    · by_cases h10 : x (t + 1)
      · obtain ⟨-, c', h11, -, h12, h13, h14⟩ := hx _ _ h10 h4
        exact ⟨c', h11, h14.resolve_right (fun h => h t h3 rfl), h13.trans h6, h12.trans h7⟩
      · exact ⟨c, h1.thr _ _ h10 h4, h5, h6, h7⟩
    · by_cases h10 : x (t + 2)
      · obtain ⟨-, c', h11, -, h12, -⟩ := hx _ _ h10 h8
        exact ⟨c', h11, h12.trans h9⟩
      · exact ⟨y, h1.thr _ _ h10 h8, h9⟩
  · exact h.sds
  · intro i so g tk th r h2 h3
    exact (h.prm _ _ _ _ _ _ h2 h3).imp_right fun ⟨t, h4, h5⟩ => ⟨t, thr _ _ (fun e => by rw [ha _ e] at h2; cases h2) h4, h5⟩

theorem Ext.sk1 {sh tb pk sd pm} (h : Ext sh tb pk sd pm L hs act) (h1 : SK hs hs') : Ext sh tb pk sd pm L hs' act := by
  constructor
  · intro t b c h2
    obtain ⟨⟨tk, h5, h6, h7⟩, h8⟩ := h.shs _ _ _ h2
    obtain ⟨k, h9⟩ := h1.tsk _ _ id h5
    exact ⟨⟨_, h9, h6, h7⟩, fun a1 a2 => (h8 a1 a2).imp fun _ h => ⟨h1.thr _ _ id h.1, h.2⟩⟩
  · intro i j h2
    exact (h.tbs _ _ h2).imp fun _ h => ⟨h1.thr _ _ id h.1, h.2⟩
  · intro i b h2
    obtain ⟨so, g, tk, th, t, h3, h4, h5, h6⟩ := h.pks _ _ h2
    exact ⟨so, g, tk, th, t, h3, h4, h1.thr _ _ id h5, h6⟩
  · intro t h2
    exact ⟨(h.shc t h2).1.imp fun _ h => ⟨h1.thr _ _ id h.1, h.2⟩, (h.shc t h2).2.imp fun _ h => ⟨h1.thr _ _ id h.1, h.2⟩⟩
  · exact h.sds
  · intro i so g tk th r h2 h3
    exact (h.prm _ _ _ _ _ _ h2 h3).imp_right fun ⟨t, h4, h5⟩ => ⟨t, h1.thr _ _ id h4, h5⟩

/-- 메모 표와 도는 스레드만 바뀐다 -/
theorem Ext.map {L' : Nat → Option (Memo E.C G)} {act' : Option Nat} {sh tb pk sd pm} (h : Ext sh tb pk sd pm L hs act) (h1 : ∀ t, L' (t + 2) = none → act' ≠ some (t + 2) → sh t ≠ none → L (t + 2) = none ∧ act ≠ some (t + 2))
    (h2 : ∀ i b, pk i = some b → L i ≠ none → L' i = L i) (h3 : ∀ i m th, L' i = some m → m.thr = some th → side th = true → sd i = true)
    (h4 : ∀ i so g tk th r, L' i = some (.wait so g tk th) → th.ready = some r → L i = L' i ∨ ∃ t, hs.thread? i = some t ∧ t.ready = some r) : Ext sh tb pk sd pm L' hs act' := by
  refine ⟨fun t b c h4 => ⟨(h.shs t b c h4).1, fun h5 h6 => ?_⟩, h.tbs, fun i b h4 => ?_, h.shc, h3, fun i so g tk th r h5 h6 => (h4 i so g tk th r h5 h6).elim (fun e => h.prm i so g tk th r (e.trans h5) h6) .inr⟩
  · obtain ⟨h7, h8⟩ := h1 t h5 h6 (by rw [h4]; simp)
    exact (h.shs t b c h4).2 h7 h8
  · obtain ⟨so, g, tk, th, t, h5, h6⟩ := h.pks _ _ h4
    exact ⟨so, g, tk, th, t, by rw [h2 i b h4 (by rw [h5]; simp)]; exact h5, h6⟩

theorem TabKeep.of (h : SK hs hs') {g : Nat → Option Nat} {n : Nat} (hg : TabOk hs.threads g n) : TabKeep (fun _ => False) hs hs' :=
  fun j i _ h1 => by rw [(h.tab g n hg).get, ← hg.get]; exact h1

/-- 값 층의 일 뒤 -/
theorem Base.sk (h : Base E K W L hs act) {V' : HV} (h1 : Rel V' hs') (h2 : SK hs hs') : Base E K { W with V := V' } L hs' act := by
  obtain ⟨g, hg⟩ := h.tab
  exact ⟨h1, h2.ex.trans h.ex, h.gs, ⟨g, h2.tab _ _ hg⟩, fun i m hi => (h.mem i m hi).sk h2.toSK0 (.of h2 hg) id (fun _ _ => ⟨id, id⟩) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim), h.ext.sk1 h2⟩

theorem Run.sk {a : Nat} {q d} (h : Run E K a W ⟨q, hs, L, d, none⟩) {V' : HV} (h1 : Rel V' hs') (h2 : SK hs hs') : Run E K a { W with V := V' } ⟨q, hs', L, d, none⟩ := by
  obtain ⟨t, h3, h4⟩ := h.thr
  exact ⟨h.q, rfl, h.base.sk h1 h2, h.la, ⟨t, h2.thr _ _ id h3, h4⟩⟩

theorem Run.env {a : Nat} {q d} (h : Run E K a W ⟨q, hs, L, d, none⟩) {tk : Nat → Prop} (ht : ∀ o, tk o → ∃ t, hs.task? o = some t) : Env1 W.V a L tk W.nt hs := by
  obtain ⟨t, h3, h4⟩ := h.thr
  exact ⟨h.base.rel, ⟨t, h3⟩, h.base.lok, h.la, h.base.tab, ht⟩

end

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {I : CW E.C G → store → Prop} {W : CW E.C G} {L : Nat → Option (Memo E.C G)} {hs : HState} {a : Nat} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C G)} {Go : Body → SP E.C (Memo E.C G)} {cn : Canon} {α β : Type} {Q : β → SP E.C (Memo E.C G)} {q : RSpec.Ph E.C.W}
variable {X : Sem E.C (Memo E.C G)}

local notation "SS" => SX E (stdS E K I)

/-- 값 변환 -/
theorem r_uwp (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (h : Run E K a W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s) {tk : Nat → Prop} (ht : ∀ o, tk o → ∃ t, hs.task? o = some t)
    (hn : W.nt < TMAX ∨ E.C.ok W.w .trap) {p : Prog α} {R : α → HV → store → Prop} {f : α → Prog β} (h1 : UWP K cn (E.C.ok W.w .trap) tk R p W.V s)
    (h2 : ∀ r V' hs' s', R r V' s' → Run E K a { W with V := V' } ⟨q, hs', L, d, none⟩ → SK hs hs' → StOk E s' → TWP E (stdS E K I) X An Go cn a (f r) Q ⟨q, hs', L, d, none⟩ s') :
    TWP E (stdS E K I) X An Go cn a (p.bind f) Q ⟨q, hs, L, d, none⟩ s := by
  refine twp_bind _ (twp_mono hX (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (uwp_nc (T := E.C.ok W.w .trap) hK (dead_std E K I) (fun h3 => by have : q = _ := h.q; rw [this]; exact h3) hn h1 hs0 (h.env ht)))
  rintro r w s' ⟨V', hs', rfl, h3, h4, h5, h6⟩
  exact h2 r V' hs' s' h6 (h.sk h4.rel h5) h5 h3

/-- 그림에 있는 객체를 읽는다 -/
theorem r_get (f : HState → Prog β) (h1 : TWP E (stdS E K I) X An Go cn a (f hs) Q ⟨q, hs, L, d, none⟩ s) : TWP E (stdS E K I) X An Go cn a (getState.bind f) Q ⟨q, hs, L, d, none⟩ s := h1

theorem r_getSub (h : Run E K a W ⟨q, hs, L, d, none⟩) {o : Nat} {x : SubtaskObj} (ho : W.V.ob o = some (.subtask x)) {f : SubtaskObj → Prog β}
    (h1 : TWP E (stdS E K I) X An Go cn a (f x) Q ⟨q, hs, L, d, none⟩ s) : TWP E (stdS E K I) X An Go cn a ((getSubtask o).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have := (h.base.rel.ob _ _ ho).1
  unfold getSubtask
  show TWP E _ X An Go cn a (Prog.bind (Prog.bind (need (hs.obj o)) fun y => match y with | .subtask x => .ret x | _ => .trap) f) Q _ s
  rw [this]; exact h1

/-- 그림에 있는 객체를 고친다 -/
theorem r_set (h : Run E K a W ⟨q, hs, L, d, none⟩) {o : Nat} {x y : Obj} (ho : W.V.ob o = some x) (hy : ¬ IsTT y) {f : Unit → Prog β}
    (h1 : ∀ hs', Run E K a { W with V := { W.V with ob := upd W.V.ob o (some y) } } ⟨q, hs', L, d, none⟩ → SK hs hs' → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((setObj o y).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  obtain ⟨h2, h3⟩ := h.base.rel.ob _ _ ho
  have h4 := sk_set h2 h3 hy
  exact ⟨rfl, h4.keep _ _, h1 _ (h.sk (h.base.rel.set ho hy) h4) h4⟩

theorem r_modSub (h : Run E K a W ⟨q, hs, L, d, none⟩) {o : Nat} {x : SubtaskObj} (ho : W.V.ob o = some (.subtask x)) {g : SubtaskObj → SubtaskObj} {f : Unit → Prog β}
    (h1 : ∀ hs', Run E K a { W with V := { W.V with ob := upd W.V.ob o (some (.subtask (g x))) } } ⟨q, hs', L, d, none⟩ → SK hs hs' → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((modSubtask o g).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  unfold modSubtask
  show TWP E _ X An Go cn a (((getSubtask o).bind fun x => setObj o (.subtask (g x))).bind f) Q _ s
  rw [prog_assoc]
  exact r_getSub h ho (r_set h ho ntt_sub h1)


theorem r_pend (h : Run E K a W ⟨q, hs, L, d, none⟩) {o : Nat} {x : SubtaskObj} (ho : W.V.ob o = some (.subtask x)) {f : Unit → Prog β}
    (h1 : ∀ hs', Run E K a { W with V := { W.V with ob := upd W.V.ob o (some (.subtask (pend x))) } } ⟨q, hs', L, d, none⟩ → SK hs hs' →
      TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((maybeOnProgress o).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  unfold maybeOnProgress
  show TWP E _ X An Go cn a (((getSubtask o).bind fun x => match x.progress with | some i => setPendingEvent o (.subtask i) | none => pure ()).bind f) Q _ s
  rw [prog_assoc]
  refine r_getSub h ho ?_
  obtain ⟨h2, h3⟩ := h.base.rel.ob _ _ ho
  cases hp : x.progress with
  | none =>
    have e0 : pend x = x := by unfold pend; rw [hp]
    refine h1 hs ?_ (.refl _)
    rw [e0, HV.upd_id ho]; exact h
  | some i =>
    unfold setPendingEvent
    have e1 : hs.waitable? o = some x.w := by unfold HState.waitable?; rw [h2]
    show TWP E _ X An Go cn a (((need (hs.waitable? o)).bind fun w => putState (hs.setWaitable o { w with pending := some (.subtask i) })).bind f) Q _ s
    rw [e1]
    have e2 : hs.setWaitable o { x.w with pending := some (.subtask i) } = hs.setObj o (.subtask { x with w := { x.w with pending := some (.subtask i) } }) := by
      unfold HState.setWaitable; rw [h2]
    have h4 := sk_set h2 h3 (ntt_sub (x := { x with w := { x.w with pending := some (.subtask i) } }))
    have e0 : pend x = { x with w := { x.w with pending := some (.subtask i) } } := by unfold pend; rw [hp]
    rw [e0] at h1
    refine ⟨rfl, ?_, ?_⟩
    · rw [e2]; exact h4.keep _ _
    · rw [e2]; exact h1 _ (h.sk (h.base.rel.set ho ntt_sub) h4) h4

/-- 새 객체 (그림에 보인다) -/
theorem r_new (h : Run E K a W ⟨q, hs, L, d, none⟩) {x : Obj} (hx : ¬ IsTT x) {f : Nat → Prog β}
    (h1 : ∀ hs', W.V.ob hs.objs.length = none → Run E K a { W with V := { W.V with ob := upd W.V.ob hs.objs.length (some x) } } ⟨q, hs', L, d, none⟩ → SK hs hs' → TWP E (stdS E K I) X An Go cn a (f hs.objs.length) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((newObj x).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have h4 : SK hs (hs.newObj x).2 := sk_new x (by rintro t rfl; exact (hx trivial).elim)
  exact ⟨rfl, h4.keep _ _, h1 _ (h.base.rel.fresh (Nat.le_refl _)) (h.sk (h.base.rel.new hx) h4) h4⟩

theorem r_emit (h : Run E K a W ⟨q, hs, L, d, none⟩) {e : CEvent} (he : E.C.step (.up W.w) e = .up (E.C.next W.w e)) {f : Unit → Prog β}
    (h1 : Run E K a { W with w := E.C.next W.w e } ⟨.up (E.C.next W.w e), hs, L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨.up (E.C.next W.w e), hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((Prog.emit e (.ret ())).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have hq : q = _ := h.q
  show Up E.C (E.C.step q e) ∧ TWP E _ X An Go cn a (f ()) Q ⟨E.C.step q e, hs, L, d, none⟩ s
  rw [hq, he]
  exact ⟨⟨by simp, by simp, by simp⟩, h1 ⟨rfl, rfl, ⟨h.base.rel, h.base.ex, h.base.gs, h.base.tab, h.base.mem, h.base.ext⟩, h.la, h.thr⟩⟩

/-- 바깥이 시작한 짧은 프로그램의 스레드 -/
theorem Run.pseudo {n : Nat} (hq : q = .up W.w) (h : Base E K W L hs none) :
    Run E K hs.objs.length W ⟨q, (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2, L, d, none⟩ := by
  have h4 : SK hs (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2 := sk_new _ (by rintro t ⟨⟩; exact ⟨rfl, by simp⟩)
  have h5 := h.sk (h.rel.hid (x := .thread { task := 0, body := .lift 0, tid := n, status := .running }) trivial (by rintro t ⟨⟩)) h4
  refine ⟨hq, rfl, ⟨h5.rel, h5.ex, h5.gs, h5.tab, fun i m hi => ?_, h5.ext.map (fun _ h _ _ => ⟨h, by simp⟩) (fun _ _ _ _ => rfl) h5.ext.sds fun _ _ _ _ _ _ _ _ => .inl rfl⟩, h.lok.fresh (Nat.le_refl _), ⟨_, by rw [thr_new, if_pos rfl], by simp⟩⟩
  have := h5.mem i m hi
  cases m with
  | call b task => obtain ⟨h6, h7, tk, h8, h9, h9'⟩ := this; exact ⟨h6, h7, tk, h8, fun a1 a2 _ => h9 a1 a2 (by simp), h9'⟩
  | _ => exact this

/-- 스레드 `a`가 끝난다 -/
theorem Run.done (h : Run E K a W ⟨q, hs, L, d, none⟩) (hc : ∀ b task, L (task + 1) = some (.call b task) → a = task + 2 → ∀ tk, hs.task? task = some tk → tk.ft.async_ = false → tk.state = .RESOLVED ∨ (K.syn ∧ W.sh task ≠ none)) :
    Base E K W L (exitHs hs a) none := by
  obtain ⟨t, h1, h2⟩ := h.thr
  have e : exitHs hs a = hs.setObj a (.thread { t with status := .exited }) := by unfold exitHs modT; dsimp only at h1; rw [h1]
  have h3 := sk0_thr (x := fun o => o = a) (t' := { t with status := .exited }) h1 rfl
  have hb := h.base
  dsimp only at hb h1
  rw [e]
  have ext' : Ext W.sh W.tb W.pk W.sd W.pm L (hs.setObj a (.thread { t with status := .exited })) none := by
    have hx := hb.ext.sk (sh' := W.sh) h3 (fun o b c h4 => .inl ⟨(by rintro rfl; obtain ⟨⟨tk, h5, -⟩, -⟩ := hb.ext.shs _ _ _ h4; rw [tsk_obj, thr_obj.mp h1] at h5; cases h5), h4⟩)
      (fun o t' h4 h5 => by subst h4; rw [h1] at h5; cases h5; exact ⟨rfl, { t with status := .exited }, by rw [thr_set h1, if_pos rfl], fun _ h => h, rfl, rfl, .inl (by simp)⟩) (fun i e => by cases e; exact h.la)
    refine ⟨fun o b c h4 => ⟨(hx.shs o b c h4).1, fun h5 _ => ?_⟩, hx.tbs, hx.pks, hx.shc, hx.sds, hx.prm⟩
    by_cases e : a = o + 2
    · exact ⟨_, by rw [← e, thr_set h1, if_pos rfl], by simp⟩
    · exact (hx.shs o b c h4).2 h5 (by simpa using e)
  refine ⟨hb.rel.thr h1 _, hb.ex, hb.gs, hb.tab, fun i m hi => ?_, ext'⟩
  have hia : i ≠ a := by rintro rfl; have := h.la; dsimp only at this; rw [this] at hi; cases hi
  have h4 := hb.mem i m hi
  have nt : ∀ {o t'}, hs.task? o = some t' → o ≠ a := by rintro o t' h5 rfl; rw [tsk_obj, thr_obj.mp h1] at h5; cases h5
  have sl : ∀ {i tk th}, Slt hs i tk th → i ≠ a → Slt (hs.setObj a (.thread { t with status := .exited })) i tk th := by
    intro i tk th h5 h6
    obtain ⟨k, h7⟩ := h5.tsk
    obtain ⟨k', h8⟩ := h3.tsk _ _ (nt h7) h7
    refine ⟨h3.thr _ _ h6 h5.thr, ⟨k', h8⟩, h5.num, h5.idx, ?_⟩
    obtain ⟨t', h9, h10⟩ := h5.cal
    rw [thr_set h1]
    split
    · rename_i e; rw [e, h1] at h9; cases h9; exact ⟨_, rfl, by simp, h10.2⟩
    · exact ⟨t', h9, h10⟩
  cases m with
  | dead => exact h4.elim
  | wait so g tk th => obtain ⟨⟨tk', th', h5, h5', h6⟩, h4⟩ := h4; exact ⟨⟨tk', th', h5, h5', sl h6 hia⟩, h4⟩
  | turn so φ tk th => exact ⟨sl h4.1 hia, h4.2⟩
  | call b task =>
    obtain ⟨h5, ⟨t', h6, h7⟩, tk, h8, h9, h9'⟩ := h4
    obtain ⟨k, h10⟩ := h3.tsk _ _ (nt h8) h8
    have h5' : ∃ u, (hs.setObj a (.thread { t with status := .exited })).thread? (task + 2) = some u ∧ side u = false := by
      obtain ⟨-, u, h11, h12⟩ := h5
      rw [thr_set h1]
      split
      · rename_i e; rw [e, h1] at h11; cases h11; exact ⟨_, rfl, h12⟩
      · exact ⟨u, h11, h12⟩
    refine ⟨⟨h5.1, h5'⟩, ⟨t', h3.thr _ _ hia h6, h7⟩, _, h10, fun a1 a2 _ => ?_, h9'⟩
    by_cases h11 : a = task + 2
    · exact hc b task (h5.1 ▸ hi) h11 tk h8 a1
    · exact h9 a1 a2 (by simpa using h11)


/-! ## 바깥이 하는 일 -/

theorem step_ok {w : E.C.W} {e : CEvent} (h : e.outer = true ∨ E.C.ok w e) (h1 : e ≠ .trap) (h2 : e ≠ .terminate) (h3 : e ≠ .instantiated) : E.C.step (.up w) e = .up (E.C.next w e) := by
  cases e <;> simp_all [RSpec.step]

theorem Pick.moves {P : CW E.C G → store → Prop} (hI : Moves E K I) (h : Pick I L P) (hb : Base E K W L hs none) : Moves E K P := by
  rcases h with ⟨a, so, tk, th, h, -⟩ | ⟨-, rfl⟩
  · exact (hb.mem _ _ h).2.2.2.1
  · exact hI

theorem trap_if {b : Prop} [Decidable b] (h : ¬ b) {f : Unit → Prog β} (h1 : TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((trapIf b).bind f) Q ⟨q, hs, L, d, none⟩ s := by unfold trapIf; rw [if_neg h]; exact h1

theorem ob_of {V : HV} (h : Rel V hs) {o : Nat} {x : Obj} (h1 : hs.obj o = some x) (h2 : ¬ Dead x) : V.ob o = some x := (h.dead o x h1).resolve_right h2

/-- 바깥이 시작한 프로그램이 끝난다 -/
theorem std_exit {hs0 : HState} {W0 : CW E.C G} {P : CW E.C G → store → Prop} (hb : Base E K W0 L hs0 none) (hp : Pick I L P) (h : Run E K hs0.objs.length W ⟨q, hs, L, false, none⟩) (h1 : P W s) :
    Exit E (stdS E K I) hs0.objs.length NoP ⟨q, hs, L, false, none⟩ s := by
  refine ⟨rfl, ?_⟩
  rw [if_neg (by simp)]
  refine ⟨W, P, h.q, h.done ?_, hp, h1⟩
  intro _ task h2 h3
  obtain ⟨t, h4, -⟩ := (hb.mem _ _ h2).1.2
  have := thr_lt h4
  omega

/-- `on_start` -/
theorem onStart_ok (hI : Moves E K I) (hK : KOk.{0} E K) {P : CW E.C G → store → Prop} {n sub : Nat} {x : SubtaskObj} (hs0 : StOk E s) (hb : Base E K W L hs none) (hp : Pick I L P) (h1 : P W s)
    (hx : W.V.ob sub = some (.subtask x)) (hst : x.state = .STARTING) :
    TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never x.site.canon hs.objs.length (onStart sub) (fun _ => Exit E (stdS E K I) hs.objs.length NoP)
      ⟨.up W.w, (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2, L, false, none⟩ s := by
  obtain ⟨hn, h2⟩ := (hp.moves hI hb).start W s sub x h1 hx hst
  have r0 := Run.pseudo (n := n) (d := false) rfl hb
  have p1 : (pend x).state = x.state ∧ (pend x).site = x.site := by unfold pend; split <;> exact ⟨rfl, rfl⟩
  unfold onStart
  refine r_pend r0 hx fun hs1 r1 _ => ?_
  have e1 : (upd W.V.ob sub (some (.subtask (pend x)))) sub = some (.subtask (pend x)) := by simp [upd]
  refine r_getSub r1 e1 (trap_if (by simp [p1.1, hst]) ?_)
  refine r_modSub r1 e1 fun hs2 r2 _ => ?_
  simp only [upd_upd] at r2
  have e2 : (upd W.V.ob sub (some (.subtask { pend x with state := .STARTED }))) sub = some (.subtask { pend x with state := .STARTED }) := by simp [upd]
  refine r_getSub r2 e2 ?_
  have e3 : lowerCx { pend x with state := .STARTED } sub = lowerCx x sub := by unfold lowerCx; simp only [p1.2]
  rw [e3]; simp only [p1.2]
  refine r_uwp hK (Sem.Le.refl _) r2 hs0 (fun _ h => h.elim) hn h2 ?_
  rintro ⟨args, rest⟩ V' hs3 s' ⟨x', g1, g2, g3⟩ r3 _ hs1'
  refine r_modSub r3 g1 fun hs4 r4 _ => ?_
  rw [← bind_ret (Prog.emit _ _)]
  exact r_emit r4 (step_ok (.inr g2) (by simp) (by simp) (by simp)) fun r5 => std_exit hb hp r5 g3

/-- `on_resolve` -/
theorem onResolve_ok (hI : Moves E K I) (hK : KOk.{0} E K) {P : CW E.C G → store → Prop} {n sub : Nat} {x : SubtaskObj} {rs : List Val} (hs0 : StOk E s) (hb : Base E K W L hs none) (hp : Pick I L P) (h1 : P W s)
    (hx : W.V.ob sub = some (.subtask x)) (hst : x.state = .STARTED) (hr : E.C.req W.w (.importRet sub rs)) (hg : Given hs x.site.ft.result rs) :
    TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never x.site.canon hs.objs.length (onResolve sub (some rs)) (fun _ => Exit E (stdS E K I) hs.objs.length NoP)
      ⟨.up (E.C.next W.w (.importRet sub rs)), (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2, L, false, none⟩ s := by
  obtain ⟨hn, h2⟩ := (hp.moves hI hb).ret W s sub x rs h1 hx hst hr ⟨hs, hb.rel, hg⟩
  have hb' : Base E K { W with w := E.C.next W.w (.importRet sub rs) } L hs none := ⟨hb.rel, hb.ex, hb.gs, hb.tab, hb.mem, hb.ext⟩
  have r0 := Run.pseudo (n := n) (d := false) rfl hb'
  have p1 : (pend x).state = x.state ∧ (pend x).site = x.site := by unfold pend; split <;> exact ⟨rfl, rfl⟩
  unfold onResolve
  refine r_pend r0 hx fun hs1 r1 _ => ?_
  have e1 : (upd W.V.ob sub (some (.subtask (pend x)))) sub = some (.subtask (pend x)) := by simp [upd]
  refine r_getSub r1 e1 ?_
  dsimp only
  refine trap_if (by simp [p1.1, hst]) ?_
  have e3 : lowerCx (pend x) sub = lowerCx x sub := by unfold lowerCx; simp only [p1.2]
  rw [e3]; simp only [p1.2]
  refine r_uwp hK (Sem.Le.refl _) r1 hs0 (fun _ h => h.elim) hn h2 ?_
  rintro flat V' hs3 s' ⟨x', g1, g3⟩ r3 _ hs1'
  rw [← bind_ret (modSubtask _ _)]
  exact r_modSub r3 g1 fun hs4 r4 _ => std_exit hb hp r4 g3

theorem onCancelled_ok (hI : Moves E K I) {P : CW E.C G → store → Prop} {n sub : Nat} {x : SubtaskObj} (hb : Base E K W L hs none) (hp : Pick I L P) (h1 : P W s)
    (hx : W.V.ob sub = some (.subtask x)) (hc : x.cancelReq = true) (hst : x.state.resolved = false) (hr : E.C.req W.w (.importCancelled sub)) :
    TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never x.site.canon hs.objs.length (onResolve sub none) (fun _ => Exit E (stdS E K I) hs.objs.length NoP)
      ⟨.up (E.C.next W.w (.importCancelled sub)), (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2, L, false, none⟩ s := by
  have h2 := (hp.moves hI hb).cancelled W s sub x h1 hx hc hst hr
  have hb' : Base E K { W with w := E.C.next W.w (.importCancelled sub) } L hs none := ⟨hb.rel, hb.ex, hb.gs, hb.tab, hb.mem, hb.ext⟩
  have r0 := Run.pseudo (n := n) (d := false) rfl hb'
  have p1 : (pend x).state = x.state ∧ (pend x).cancelReq = x.cancelReq := by unfold pend; split <;> exact ⟨rfl, rfl⟩
  unfold onResolve
  refine r_pend r0 hx fun hs1 r1 _ => ?_
  have e1 : (upd W.V.ob sub (some (.subtask (pend x)))) sub = some (.subtask (pend x)) := by simp [upd]
  refine r_getSub r1 e1 ?_
  dsimp only
  refine trap_if (by simp [p1.2, hc]) ?_
  rw [← bind_ret (modSubtask _ _)]
  refine r_modSub r1 e1 fun hs4 r4 _ => std_exit hb hp r4 ?_
  simp only [upd_upd, p1.1]
  exact h2

theorem std_run (hI : Moves E K I) (hK : KOk.{0} E K) : ∀ L q hs s n oc c p cn hs', (stdS E K I).J L q hs s → StOk E s → Up E.C q → OMove hs n oc (some (c, p, cn)) hs' → ReqOk E.C q oc → L c = none → (∀ c', oc ≠ some (.cancel c')) →
    (∀ t, hs.thread? c = some t → t.status ≠ .blocked) ∧ (Btm hs' c → ∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) ∧
    TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never cn c p (fun _ => Exit E (stdS E K I) c NoP) ⟨stepO E.C q oc, hs', L, false, none⟩ s := by
  rintro L q hs s n oc c p cn hs' ⟨W, P, rfl, hb, hp, h1⟩ hs0 hu hm hr hl hnc
  have hM := hp.moves hI hb
  have req : ∀ e, oc = some e → e.outer = true → E.C.req W.w e := by
    intro e h2 h3; obtain ⟨w, h4, h5⟩ := hr e h2 h3; cases h4; exact h5
  have fr : ∀ t, hs.thread? hs.objs.length = some t → t.status ≠ .blocked := fun t h2 => absurd (thr_lt h2) (Nat.lt_irrefl _)
  have bt : Btm (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2 hs.objs.length → ∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked := by
    rintro ⟨t, h2, h3, -⟩ i t' h4 h5
    rw [thr_new, if_pos rfl] at h2; cases h2
    dsimp only at h3
    have h6 := thr_lt h5
    cases hL : L i with
    | none => exact (h4 hL).elim
    | some m =>
      have h7 := hb.mem _ _ hL
      cases m with
      | dead => exact h7.elim
      | call => have := h7.1.1; omega
      | wait => obtain ⟨⟨_, _, -, -, h7⟩, -⟩ := h7; have := h7.le; omega
      | turn => have := h7.1.le; omega
  have out : ∀ {ev : CEvent} {p : Prog Unit}, E.C.step (.up W.w) ev = .up (E.C.next W.w ev) → OutRun E K P (E.C.next W.w ev) p W s →
      TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never defaultCanon hs.objs.length p (fun _ => Exit E (stdS E K I) hs.objs.length NoP)
        ⟨E.C.step (.up W.w) ev, (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2, L, false, none⟩ s := by
    intro ev p h2 ⟨hn, h3⟩
    have hb' : Base E K { W with w := E.C.next W.w ev } L hs none := ⟨hb.rel, hb.ex, hb.gs, hb.tab, hb.mem, hb.ext⟩
    rw [h2, ← bind_ret p]
    exact r_uwp hK (Sem.Le.refl _) (Run.pseudo (n := n) (d := false) rfl hb') hs0 (fun _ h => h.elim) hn h3 fun _ V' hs3 s' h4 r3 _ hs1' => std_exit hb hp r3 h4
  cases hm with
  | cancel => exact (hnc _ rfl).elim
  | importStart h2 h3 =>
    refine ⟨fr, bt, ?_⟩
    exact onStart_ok hI hK hs0 hb hp h1 (ob_of hb.rel h2 (by simp [Dead, h3, SubtaskState.resolved])) h3
  | @importRet sub x rs h2 h3 h4 =>
    refine ⟨fr, bt, ?_⟩
    have := onResolve_ok (n := n) hI hK hs0 hb hp h1 (ob_of hb.rel h2 (by simp [Dead, h3, SubtaskState.resolved])) h3 (req _ rfl rfl) h4
    simp only [stepO]
    rw [step_ok (.inl rfl) (by simp) (by simp) (by simp)]
    exact this
  | importCancelled h2 h3 h4 =>
    refine ⟨fr, bt, ?_⟩
    have := onCancelled_ok (n := n) hI hb hp h1 (ob_of hb.rel h2 (by simp [Dead, h4])) h3 h4 (req _ rfl rfl)
    simp only [stepO]
    rw [step_ok (.inl rfl) (by simp) (by simp) (by simp)]
    exact this
  | @outsideCopy e x b ev h2 h3 hz h4 h5 =>
    have he : ev.outer = true := by rcases h5 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    have hne : ev ≠ .trap ∧ ev ≠ .terminate ∧ ev ≠ .instantiated := by rcases h5 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨by simp, by simp, by simp⟩
    refine ⟨fr, bt, out (step_ok (.inl he) hne.1 hne.2.1 hne.2.2) (hM.ends.copy _ _ _ _ _ _ h1 (ob_of hb.rel h2 id) h3 (hb.rel.free hz) h4 ?_ (req _ rfl he))⟩
    rcases h5 with ⟨a1, vs, a2, a3, a4, a5⟩ | h5
    · refine .inl ⟨a1, vs, a2, ?_, a4, a5⟩
      cases ht : x.t with
      | none => rw [ht] at a3; exact a3
      | some t => rw [ht] at a3; exact ⟨hs, hb.rel, a3⟩
    · exact .inr h5
  | outsideCancel h2 h3 hz h4 => exact ⟨fr, bt, out (step_ok (.inl rfl) (by simp) (by simp) (by simp)) (hM.ends.cancel _ _ _ _ h1 (ob_of hb.rel h2 id) h3 (hb.rel.free hz) h4 (req _ rfl rfl))⟩
  | outsideDrop h2 h3 hz h4 h5 => exact ⟨fr, bt, out (step_ok (.inl rfl) (by simp) (by simp) (by simp)) (hM.ends.drop _ _ _ _ h1 (ob_of hb.rel h2 id) h3 (hb.rel.free hz) h4 h5 (req _ rfl rfl))⟩
  | @outsideEvent e x h2 h3 hz h4 =>
    refine ⟨fr, bt, ?_⟩
    have h5 : x.w.pending.isSome = true := by simpa [HState.hasPendingEvent, HState.waitable?, h2] using h4
    obtain ⟨hn, h6⟩ := hM.ends.take _ _ _ _ h1 (ob_of hb.rel h2 id) h3 (hb.rel.free hz) h5
    rw [outTake_eq]
    refine r_uwp hK (Sem.Le.refl _) (Run.pseudo (n := n) (d := false) rfl hb) hs0 (fun _ h => h.elim) hn h6 fun ev V' hs3 s' h7 r3 _ hs1' => ?_
    rw [← bind_ret (Prog.emit _ _)]
    exact r_emit r3 (step_ok (.inr h7.1) (by simp) (by simp) (by simp)) fun r5 => std_exit hb hp r5 h7.2

theorem std_move (hI : Moves E K I) : ∀ L q hs s n oc hs', (stdS E K I).J L q hs s → StOk E s → Up E.C q → OMove hs n oc none hs' → ReqOk E.C q oc → (stdS E K I).J L (stepO E.C q oc) hs' s := by
  rintro L q hs s n oc hs' ⟨W, P, rfl, hb, hp, h1⟩ hs0 hu hm hr
  have hM := hp.moves hI hb
  have req : ∀ e, oc = some e → e.outer = true → E.C.req W.w e := by
    intro e h2 h3; obtain ⟨w, h4, h5⟩ := hr e h2 h3; cases h4; exact h5
  cases hm with
  | @newEnds st t =>
    simp only [stepO]
    rw [step_ok (.inl rfl) (by simp) (by simp) (by simp)]
    have r1 := hb.rel.new (x := .send { t := t, stream := st, readable := true, other := some (hs.objs.length + 1) }) ntt_send
    have r2 := r1.new (x := .send { t := t, stream := st, readable := false, other := some hs.objs.length }) ntt_send
    have e1 : (hs.newObj (.send { t := t, stream := st, readable := true, other := some (hs.objs.length + 1) })).2.objs.length = hs.objs.length + 1 := by simp [HState.newObj]
    rw [e1] at r2
    have h3 := hb.sk r2 ((sk_new _ (by rintro t ⟨⟩)).trans (sk_new _ (by rintro t ⟨⟩)))
    exact ⟨{ W with w := E.C.next W.w (.newEnds st t hs.objs.length (hs.objs.length + 1)), V := _ }, P, rfl, ⟨h3.rel, h3.ex, h3.gs, h3.tab, h3.mem, h3.ext⟩, hp,
      hM.ends.new _ _ _ _ _ h1 (req _ rfl rfl) (hb.rel.fresh (Nat.le_refl _)) (hb.rel.fresh (Nat.le_succ _))⟩
  | @newErrorContext v h2 =>
    simp only [stepO]
    rw [step_ok (.inl rfl) (by simp) (by simp) (by simp)]
    have h3 := hb.sk (hb.rel.hid (x := .errorContext v) trivial (by rintro t ⟨⟩)) (sk_new _ (by rintro t ⟨⟩))
    exact ⟨{ W with w := E.C.next W.w (.newErrorContext v hs.objs.length) }, P, rfl, ⟨h3.rel, h3.ex, h3.gs, h3.tab, h3.mem, h3.ext⟩, hp, hM.errctx _ _ _ _ h1 (req _ rfl rfl)⟩


/-- 막힌 채 기다리는 스레드는 export 호출이 들어온 자리가 아니다 -/
theorem Base.nb {act : Option Nat} {t : ThreadObj} {m : Memo E.C G} (hb : Base E K W L hs act) (h1 : L i = some m) (h2 : hs.thread? i = some t) (h3 : t.status = .blocked) : ¬ Btm hs i := by
  rintro ⟨t', h4, h5, -⟩
  rw [h2] at h4; cases h4
  have h6 := hb.mem _ _ h1
  cases m with
  | dead => exact h6
  | call => obtain ⟨-, ⟨u, h7, h8, -⟩, -⟩ := h6; rw [h2] at h7; cases h7; exact h8 h3
  | wait =>
    obtain ⟨⟨_, u, -, -, h7⟩, -⟩ := h6
    have h8 := h7.thr; rw [h2] at h8; cases h8
    have := h7.le; omega
  | turn =>
    have h8 := h6.1.thr; rw [h2] at h8; cases h8
    have := h6.1.le; omega

theorem std_nb : ∀ L i l q hs s t, L i = some l → hs.thread? i = some t → t.status = .blocked → (stdS E K I).J L q hs s ∨ (stdS E K I).Rs L i l q hs s → ¬ Btm hs i := by
  rintro L i l q hs s t h1 h2 h3 (⟨W, P, -, hb, -⟩ | h4)
  · exact hb.nb h1 h2 h3
  · cases l with
    | wait =>
      rcases h4 with ⟨⟨W, P, -, hb, -⟩, -⟩ | ⟨_, -, -, -, -, W, _, _, -, hb, -⟩ <;> exact hb.nb h1 h2 h3
    | _ => exact h4.elim

theorem std_blk : ∀ L q hs s, (stdS E K I).J L q hs s → (∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) → (stdS E K I).Rq L := by
  rintro L q hs s ⟨W, P, -, hb, -⟩ h i so φ tk th h1
  have := hb.mem _ _ h1
  exact this.2.2.1 (h i th (by rw [h1]; simp) this.1.thr)

end
end Jeongbon.Assemble.React
