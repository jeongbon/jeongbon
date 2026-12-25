import Jeongbon.Assemble.ReactVerify

/-!
# 성분 프로그램의 WP (무신뢰, design.md 8.12.1의 2)

스레드 하나의 프로그램(`canon lift`의 몸체, 내장 함수, 바깥이 부르는 짧은 프로그램)을 혼자 도는 것처럼 증명하는 규칙이다.
스레드가 자리를 내주는 때(기다림, 바깥 차례)에는 모두가 함께 지키는 불변식 `J`를 세우고, 돌아올 때 `J`를 돌려받는다.
자리를 내준 스레드 `a`는 자기가 무엇을 기다리는지를 `L a`에 적어 둔다.

- `Wd`: 세상 (명세의 단계, 호스트 상태, 기다리는 스레드들의 메모, 부른 스레드로 바로 돌아가는가)
- `TWP`: 프로그램의 WP
- `Bh`, `Cl`, `Rl`: 스레드 몸체, 코어 함수 호출, 안쪽 `realloc`의 뜻. 서로 물려 있어서 가장 큰 불변식으로 정의한다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

/-- 자리 하나만 바꾼 함수 (타입의 층을 가리지 않는 `upd`) -/
def updL {α : Type u} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

/-! ## 호스트 상태의 작은 바뀜 -/

/-- 스레드 `a`가 있으면 고친다 (`Mach.modThread`) -/
def modT (hs : HState) (a : Nat) (f : ThreadObj → ThreadObj) : HState :=
  match hs.thread? a with
  | some t => hs.setObj a (.thread (f t))
  | none => hs

def blockHs (hs : HState) (a : Nat) : HState := modT hs a fun t => { t with status := .blocked }
def exitHs (hs : HState) (a : Nat) : HState := modT hs a fun t => { t with status := .exited }
def wakeHs (hs : HState) (a : Nat) : HState := modT hs a fun t => { t with ready := none, status := .running }

/-- export 호출이 들어온 자리의 스레드 (바깥이 부른 태스크의 바로 다음 번호). 이 스레드가 돌고 있으면 그 밑에는 아무도 없다. -/
def Btm (hs : HState) (a : Nat) : Prop := ∃ t, hs.thread? a = some t ∧ a = t.task + 1 ∧ ∀ tk, hs.task? t.task = some tk → tk.resolver ≠ .internal

theorem Btm.back {hs hs' : HState} {a : Nat} {t t' : ThreadObj} (h : Btm hs' a) (h1 : hs.thread? a = some t) (h2 : hs'.thread? a = some t') (h3 : t'.task = t.task)
    (h4 : ∀ tk, hs.task? t.task = some tk → ∃ tk', hs'.task? t.task = some tk' ∧ tk'.resolver = tk.resolver) : Btm hs a := by
  obtain ⟨u, h5, h6, h7⟩ := h
  rw [h2] at h5; cases h5
  refine ⟨t, h1, h3 ▸ h6, fun tk h8 h9 => ?_⟩
  obtain ⟨tk', k1, k2⟩ := h4 tk h8
  exact h7 tk' (h3 ▸ k1) (k2.trans h9)

/-- 태스크들이 그대로다 -/
def TS (hs hs' : HState) : Prop := ∀ o tk, hs.task? o = some tk → hs'.task? o = some tk

/-- 스레드 `a`의 프로그램이 호스트 상태를 이렇게 바꾸어도 된다: 다른 스레드의 자리(번호, 상태)는 그대로이고,
기다리지 않는 스레드를 깨어날 수 있게 만들지 않는다. -/
structure Keep (a : Nat) (live : Nat → Prop) (hs hs' : HState) : Prop where
  len : hs.objs.length ≤ hs'.objs.length
  old : ∀ o t, hs.thread? o = some t → ∃ t', hs'.thread? o = some t' ∧ t'.tid = t.tid ∧ t'.status = t.status ∧
    (t'.ready.isSome → t.ready.isSome ∨ live o ∨ o = a)
  new : ∀ o t', hs'.thread? o = some t' → (∃ t, hs.thread? o = some t) ∨ (hs.objs.length ≤ o ∧ t'.ready = none)
  btm : ∀ o t, hs.thread? o = some t → Btm hs' o → Btm hs o

/-! ## 세상 -/

structure Wd (C : RSpec) (Λ : Type u) where
  q : RSpec.Ph C.W
  hs : HState
  /-- 자리를 내주고 기다리는 스레드들의 메모 -/
  L : Nat → Option Λ
  /-- 깨운 스레드에게서 바로 이어받아 아직 자리를 내준 적이 없다 -/
  dir : Bool
  /-- 만들었지만 아직 돌리지 않은 스레드 -/
  fr : Option Nat

abbrev SP (C : RSpec) (Λ : Type u) := Wd C Λ → store → Prop

/-- 함께 지키는 것 -/
structure Sys (C : RSpec) (Λ : Type u) where
  /-- 누구도 돌고 있지 않을 때의 불변식 -/
  J : (Nat → Option Λ) → RSpec.Ph C.W → HState → store → Prop
  /-- 조건(`ready`)이 서지 않아도 다른 스레드가 바로 깨울 수 있는 때. 깨어날 스레드가 알아야 할 것을 모두 담는다. -/
  Rs : (Nat → Option Λ) → Nat → Λ → RSpec.Ph C.W → HState → store → Prop := fun _ _ _ _ _ _ => False
  /-- 조건이 선 스레드가 깨어날 때 메모들에 대해 아는 것. 모두 막혀 있을 때(`SysOk.blk`)와 `waitResolved`에서 선다. -/
  Rq : (Nat → Option Λ) → Prop := fun _ => True

def TrapOk (C : RSpec) : RSpec.Ph C.W → Prop
  | .up w => C.ok w .trap
  | _ => False

/-- 고정된 함수 표에 맞는 저장소 -/
def StOk (E : Env0) (s : store) : Prop := store.wf s ∧ NoShared s ∧ s.FUNCS = E.F

def Resolved (hs : HState) (task : Nat) : Prop := ((hs.task? task).map (·.state)) = some .RESOLVED

/-- 바깥이 하는 일 하나: 호스트 상태에서, 낸 사건과, 돌릴 칸의 프로그램(있으면)과, 새 호스트 상태.
export를 새로 부르는 일(`start`)은 따로 다룬다(아무도 돌고 있지 않을 때뿐이다). -/
inductive OMove (hs : HState) (n : Nat) : Option CEvent → Option (Nat × Prog Unit × Canon) → HState → Prop
  | cancel {c : Nat} {t : ThreadObj} {task : TaskObj} : hs.thread? c = some t → hs.task? t.task = some task → task.resolver = .exported c →
      (task.state = .INITIAL ∨ task.state = .STARTED) → OMove hs n (some (.cancel c)) (some (c, requestCancellation t.task, defaultCanon)) hs
  | importStart {sub : Nat} {x : SubtaskObj} : hs.obj sub = some (.subtask x) → x.state = .STARTING →
      OMove hs n none (some (hs.objs.length, onStart sub, x.site.canon)) (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2
  | importRet {sub : Nat} {x : SubtaskObj} {rs : List Val} : hs.obj sub = some (.subtask x) → x.state = .STARTED → Given hs x.site.ft.result rs →
      OMove hs n (some (.importRet sub rs)) (some (hs.objs.length, onResolve sub (some rs), x.site.canon)) (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2
  | importCancelled {sub : Nat} {x : SubtaskObj} : hs.obj sub = some (.subtask x) → x.cancelReq = true → x.state.resolved = false →
      OMove hs n (some (.importCancelled sub)) (some (hs.objs.length, onResolve sub none, x.site.canon)) (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2
  | newEnds {stream : Bool} {t : Option ValType} : OMove hs n (some (.newEnds stream t hs.objs.length (hs.objs.length + 1))) none
      (let r : End := { t := t, stream := stream, readable := true, other := some (hs.objs.length + 1) }
       let w : End := { t := t, stream := stream, readable := false, other := some hs.objs.length }
       ((hs.newObj (.send r)).2.newObj (.send w)).2)
  | newErrorContext {v : Val} : Typed hs .string v → OMove hs n (some (.newErrorContext v hs.objs.length)) none (hs.newObj (.errorContext v)).2
  | outsideCopy {e : Nat} {x : End} {b : Buffer} {ev : CEvent} : hs.obj e = some (.send x) → x.outside = true → hs.promised e = false → x.state = .IDLE →
      ((x.readable = false ∧ ∃ vs, x.LenOk vs.length ∧ (match x.t with
            | some t => Given hs (List.replicate vs.length t) vs
            | none => ∀ v ∈ vs, v = unitVal) ∧
          b = .host vs 0 vs.length ∧ ev = .write e vs) ∨
       (x.readable = true ∧ ∃ k, x.LenOk k ∧ b = .host [] 0 k ∧ ev = .read e k)) →
      OMove hs n (some ev) (some (hs.objs.length, endCopy e b, defaultCanon)) (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2
  | outsideCancel {e : Nat} {x : End} : hs.obj e = some (.send x) → x.outside = true → hs.promised e = false → x.state = .COPYING →
      OMove hs n (some (.cancelCopy e)) (some (hs.objs.length, endCancel e, defaultCanon)) (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2
  | outsideDrop {e : Nat} {x : End} : hs.obj e = some (.send x) → x.outside = true → hs.promised e = false → x.state ≠ .COPYING → x.state ≠ .CANCELLING_COPY →
      OMove hs n (some (.dropEnd e)) (some (hs.objs.length, (do endDrop e; modEnd e fun x => { x with dropped := true }), defaultCanon))
        (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2
  | outsideEvent {e : Nat} {x : End} : hs.obj e = some (.send x) → x.outside = true → hs.promised e = false → hs.hasPendingEvent e = true →
      OMove hs n none (some (hs.objs.length, outsideTakeEvent e, defaultCanon)) (hs.newObj (.thread { task := 0, body := .lift 0, tid := n, status := .running })).2

/-- 단계 `q`에서 바깥이 그 사건을 내도 된다 -/
def ReqOk (C : RSpec) (q : RSpec.Ph C.W) (oc : Option CEvent) : Prop := ∀ e, oc = some e → e.outer = true → ∃ w, q = .up w ∧ C.req w e

noncomputable def stepO (C : RSpec) (q : RSpec.Ph C.W) : Option CEvent → RSpec.Ph C.W
  | some e => C.step q e
  | none => q

/-! ## 프로그램의 WP -/

section
variable (E : Env0) {Λ : Type u} (S : Sys E.C Λ)

/-- 스레드 몸체의 뜻: `Bh b a cn D w s`. `D`는 부른 스레드로 바로 돌아갈 때 줄 것이다. -/
abbrev BodyP (C : RSpec) (Λ : Type u) := Body → Nat → Canon → SP C Λ → SP C Λ
/-- 코어 함수(export 이름이나 함수 주소) 호출의 뜻 -/
abbrev CallP (C : RSpec) (Λ : Type u) := String ⊕ Nat → Nat → Canon → List val → (List val → SP C Λ) → SP C Λ
/-- 안쪽 `realloc`의 뜻 -/
abbrev ReP (C : RSpec) (Λ : Type u) := Nat → Canon → Canon × Nat × Nat × Nat × Nat → (Nat → SP C Λ) → SP C Λ

/-- 자리를 내준 스레드 `a`가 돌아온다: 모든 `J`인 상태에서 메모가 `l`이면 `P` -/
def Back (a : Nat) (l : Λ) (dir : Bool) (P : RSpec.Ph E.C.W → HState → store → Prop) (f : HState → HState) (Q : SP E.C Λ) : Prop :=
  ∀ L q hs s, S.J L q hs s → StOk E s → Up E.C q → L a = some l → P q hs s → Q ⟨q, f hs, updL L a none, dir, none⟩ s

/-- 막혔던 스레드 `a`가 깨어난다 -/
def BackW (a : Nat) (l : Λ) (Q : SP E.C Λ) : Prop :=
  ∀ L q hs s, StOk E s → Up E.C q → L a = some l → (((S.J L q hs s ∧ hs.threadReady a = true) ∨ S.Rs L a l q hs s) ∧ S.Rq L) → Q ⟨q, wakeHs hs a, updL L a none, false, none⟩ s

/-- `waitResolved`에서 더 할 일이 없으면 trap이고, 그동안 남이 깨어나도 된다 -/
def BackT (a : Nat) (l : Λ) (task : Nat) : Prop :=
  ∀ L q hs s, S.J L q hs s → StOk E s → Up E.C q → L a = some l → ¬ Resolved hs task → Btm hs a ∧
    -- 밑에 아무도 없으므로 남은 스레드는 모두 막혀 있다
    ((∀ i t, i ≠ a → L i ≠ none → hs.thread? i = some t → t.status = .blocked) →
      S.Rq L ∧ ((∀ th ∈ hs.threads.elems, hs.threadReady th = false) → TrapOk E.C q))

/-- `resume`한 스레드 `a`가 돌아온다: 돌렸던 `c`는 막혔거나 끝났다 (바깥 차례로 멈춰 있지 않다) -/
def BackR (a c : Nat) (l : Λ) (dir : Bool) (Q : SP E.C Λ) : Prop :=
  ∀ L q hs s, S.J L q hs s → StOk E s → Up E.C q → L a = some l → (∀ l', L c = some l' → ∃ t, hs.thread? c = some t ∧ t.status = .blocked) →
    Q ⟨q, hs, updL L a none, dir, none⟩ s

structure Sem (C : RSpec) (Λ : Type u) where
  B : BodyP C Λ
  Ca : CallP C Λ
  Re : ReP C Λ
  monoB : ∀ {b a cn D D' w s}, (∀ w s, D w s → D' w s) → B b a cn D w s → B b a cn D' w s
  monoCa : ∀ {t a cn vs Q Q' w s}, (∀ vs w s, Q vs w s → Q' vs w s) → Ca t a cn vs Q w s → Ca t a cn vs Q' w s
  monoRe : ∀ {a cn xs Q Q' w s}, (∀ r w s, Q r w s → Q' r w s) → Re a cn xs Q w s → Re a cn xs Q' w s

/-- 프로그램의 WP. `An`: import에 답할 때, `Go`: 몸체를 바꿀 때. -/
def TWP (X : Sem E.C Λ) (An : List (CoreValType × Nat) → SP E.C Λ) (Go : Body → SP E.C Λ) (cn : Canon) (a : Nat) {α : Type} :
    Prog α → (α → SP E.C Λ) → SP E.C Λ
  | .ret r, Q, w, s => Q r w s
  | .trap, _, w, _ => TrapOk E.C w.q
  | .read m p n k, Q, w, s => ∀ bs : List byte, bs.length = n → HostAccess s (.memRead m p bs false) s → TWP X An Go cn a (k (bs.map byteNat)) Q w s
  | .write m p bs k, Q, w, s => ∀ s', HostAccess s (.memWrite m p (bs.map byte.«%») false) s' → StOk E s' → TWP X An Go cn a k Q w s'
  | .size m k, Q, w, s => ∀ n, HostAccess s (.memSize m n) s → TWP X An Go cn a (k n) Q w s
  | .realloc o os al ns k, Q, w, s => X.Re a cn (cn, o, os, al, ns) (fun r => TWP X An Go cn a (k r) Q) w s
  | .reallocBy c o os al ns k, Q, w, s => X.Re a cn (c, o, os, al, ns) (fun r => TWP X An Go cn a (k r) Q) w s
  | .pick P k, Q, w, s => ∀ n, P n → TWP X An Go cn a (k n) Q w s
  | .get k, Q, w, s => TWP X An Go cn a (k w.hs) Q w s
  | .put hs' k, Q, w, s => w.fr = none ∧ Keep a (fun o => w.L o ≠ none) w.hs hs' ∧ TWP X An Go cn a k Q { w with hs := hs' } s
  | .self k, Q, w, s => TWP X An Go cn a (k a) Q w s
  | .spawn th k, Q, w, s => ∃ t task, w.hs.thread? th = some t ∧ w.hs.task? t.task = some task ∧ w.L th = none ∧ (th ≠ a ∧ ¬ Btm w.hs th) ∧ t.ready = none ∧ w.fr = none ∧
      ∀ n, (∀ o x, w.hs.thread? o = some x → x.tid ≠ n) →
        let hs1 := w.hs.setObj th (.thread { t with tid := n, status := .blocked })
        (TWP X An Go cn a k Q { w with hs := hs1, fr := some th } s) ∨
        (∃ l D, BackW E S th l (X.B t.body th task.canon D) ∧
          TWP X An Go cn a k Q { w with hs := hs1, L := updL w.L th (some l) } s)
  | .resume th k, Q, w, s => th ≠ a ∧ ∃ l t, w.hs.thread? th = some t ∧ BackR E S a th l w.dir (TWP X An Go cn a k Q) ∧
      ((w.fr = some th ∧ ∃ task, w.hs.task? t.task = some task ∧
          X.B t.body th task.canon (fun w' s' => TWP X An Go cn a k Q ⟨w'.q, w'.hs, updL w'.L a none, w.dir, none⟩ s') ⟨w.q, wakeHs w.hs th, updL w.L a (some l), true, none⟩ s) ∨
       (w.fr = none ∧ t.status = .blocked ∧ ∃ lt, w.L th = some lt ∧ S.J (updL w.L a (some l)) w.q w.hs s ∧ S.Rs (updL w.L a (some l)) th lt w.q w.hs s ∧ S.Rq (updL w.L a (some l))))
  | .block sw k, Q, w, s => w.fr = none ∧ ∃ l, (sw = none → S.J (updL w.L a (some l)) w.q (blockHs w.hs a) s) ∧
      BackW E S a l (TWP X An Go cn a k Q) ∧
      ∀ o, sw = some o → o ≠ a ∧ ∃ lo t, w.L o = some lo ∧ w.hs.thread? o = some t ∧ t.status = .blocked ∧ S.Rs (updL w.L a (some l)) o lo w.q (blockHs w.hs a) s ∧ S.Rq (updL w.L a (some l))
  | .goto b, _, w, s => Go b w s
  | .waitResolved task k, Q, w, s => (Resolved w.hs task ∧ TWP X An Go cn a k Q w s) ∨
      (w.fr = none ∧ ∃ l, S.J (updL w.L a (some l)) w.q w.hs s ∧ Back E S a l w.dir (fun _ hs _ => Resolved hs task) id (TWP X An Go cn a k Q) ∧
        BackT E S a l task)
  | .call nm args _ k, Q, w, s => w.fr = none ∧ k none = .trap ∧ ∀ vs, CarriesAll args vs →
      X.Ca (.inl nm) a cn vs (fun vs' w' s' => ∀ rs, coreResults vs' = some rs → TWP X An Go cn a (k (some rs)) Q w' s') w s
  | .callRef fa args k, Q, w, s => w.fr = none ∧ k none = .trap ∧ ∀ vs, CarriesAll args vs →
      X.Ca (.inr fa) a cn vs (fun vs' w' s' => ∀ rs, coreResults vs' = some rs → TWP X An Go cn a (k (some rs)) Q w' s') w s
  | .tableSize tb k, Q, w, s => ∀ n, HostAccess s (.tableSize tb n) s → TWP X An Go cn a (k n) Q w s
  | .tableGet tb i k, Q, w, s => ∀ r, HostAccess s (.tableGet tb i r) s → TWP X An Go cn a (k (refFunc r)) Q w s
  | .takes fa p k, Q, w, s => ∀ ts rs b, (b = true ↔ ts = [p.toVal] ∧ rs = []) → HostAccess s (.funcType fa ts rs) s → TWP X An Go cn a (k b) Q w s
  | .answer xs k, _, w, s => w.fr = none ∧ (∃ r, k = .ret r) ∧ An xs w s
  | .emit e k, Q, w, s => Up E.C (E.C.step w.q e) ∧ TWP X An Go cn a k Q { w with q := E.C.step w.q e } s
  | .recv P k, Q, w, s => ∀ e, P e → ReqOk E.C w.q (some e) → Up E.C (E.C.step w.q e) ∧ TWP X An Go cn a (k e) Q { w with q := E.C.step w.q e } s
  | .turn d k, Q, w, s => w.fr = none ∧
      (((∀ n oc po hs', OMove w.hs n oc po hs' → ReqOk E.C w.q oc → False) ∧ (d w.hs = true → TWP X An Go cn a k Q w s)) ∨
       ∃ l, S.J (updL w.L a (some l)) w.q w.hs s ∧ Back E S a l w.dir (fun _ hs _ => d hs = true) id (TWP X An Go cn a k Q))

/-! ## 늘어남 -/

def Sem.Le {C : RSpec} (X Y : Sem C Λ) : Prop :=
  (∀ b a cn D w s, X.B b a cn D w s → Y.B b a cn D w s) ∧ (∀ t a cn vs Q w s, X.Ca t a cn vs Q w s → Y.Ca t a cn vs Q w s) ∧
  (∀ a cn xs Q w s, X.Re a cn xs Q w s → Y.Re a cn xs Q w s)

end

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ}

theorem Back.mono {a : Nat} {l : Λ} {d : Bool} {P : RSpec.Ph E.C.W → HState → store → Prop} {f : HState → HState} {Q Q' : SP E.C Λ} (h : Back E S a l d P f Q) (h1 : ∀ w s, Q w s → Q' w s) :
    Back E S a l d P f Q' := fun L q hs s a1 a2 a3 a4 a5 => h1 _ _ (h L q hs s a1 a2 a3 a4 a5)

theorem BackW.mono {a : Nat} {l : Λ} {Q Q' : SP E.C Λ} (h : BackW E S a l Q) (h1 : ∀ w s, Q w s → Q' w s) :
    BackW E S a l Q' := fun L q hs s a1 a2 a3 a4 => h1 _ _ (h L q hs s a1 a2 a3 a4)

theorem BackR.mono {a c : Nat} {l : Λ} {d : Bool} {Q Q' : SP E.C Λ} (h : BackR E S a c l d Q) (h1 : ∀ w s, Q w s → Q' w s) :
    BackR E S a c l d Q' := fun L q hs s a1 a2 a3 a4 a5 => h1 _ _ (h L q hs s a1 a2 a3 a4 a5)

theorem twp_mono {X Y : Sem E.C Λ} (hle : X.Le Y) {An An' : List (CoreValType × Nat) → SP E.C Λ} {Go Go' : Body → SP E.C Λ} {cn : Canon} {a : Nat}
    (hA : ∀ xs w s, An xs w s → An' xs w s) (hG : ∀ b w s, Go b w s → Go' b w s) {α : Type} (p : Prog α) :
    ∀ {Q Q' : α → SP E.C Λ}, (∀ r w s, Q r w s → Q' r w s) → ∀ {w s}, TWP E S X An Go cn a p Q w s → TWP E S Y An' Go' cn a p Q' w s := by
  induction p with
  | ret r => exact fun hq _ _ h => hq _ _ _ h
  | trap => exact fun _ _ _ h => h
  | read m p n k ih => exact fun hq _ _ h bs h1 h2 => ih _ hq (h bs h1 h2)
  | write m p bs k ih => exact fun hq _ _ h s' h1 h2 => ih hq (h s' h1 h2)
  | size m k ih => exact fun hq _ _ h n h1 => ih _ hq (h n h1)
  | realloc _ _ _ _ k ih | reallocBy _ _ _ _ _ k ih => exact fun hq _ _ h => Y.monoRe (fun r w s h1 => ih r hq h1) (hle.2.2 _ _ _ _ _ _ h)
  | pick P k ih => exact fun hq _ _ h n h1 => ih _ hq (h n h1)
  | get k ih => exact fun hq _ _ h => ih _ hq h
  | put hs' k ih => exact fun hq _ _ h => ⟨h.1, h.2.1, ih hq h.2.2⟩
  | self k ih => exact fun hq _ _ h => ih _ hq h
  | spawn th k ih =>
    rintro Q Q' hq w s ⟨t, task, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨t, task, h1, h2, h3, h4, h5, h6, fun n hn => ?_⟩
    rcases h7 n hn with h | ⟨l, D, h8, h9⟩
    · exact .inl (ih hq h)
    · exact .inr ⟨l, D, h8.mono fun w s h => hle.1 _ _ _ _ _ _ h, ih hq h9⟩
  | resume th k ih =>
    rintro Q Q' hq w s ⟨h0, l, t, h1, h2, h3⟩
    refine ⟨h0, l, t, h1, h2.mono fun w s h => ih hq h, h3.imp ?_ id⟩
    rintro ⟨h4, task, h5, h6⟩
    exact ⟨h4, task, h5, Y.monoB (fun w s h => ih hq h) (hle.1 _ _ _ _ _ _ h6)⟩
  | block sw k ih =>
    rintro Q Q' hq w s ⟨h1, l, h2, h3, h4⟩
    exact ⟨h1, l, h2, h3.mono fun w s h => ih hq h, h4⟩
  | goto b => exact fun _ _ _ h => hG _ _ _ h
  | waitResolved task k ih =>
    rintro Q Q' hq w s (⟨h1, h2⟩ | ⟨h1, l, h2, h3, h4⟩)
    · exact .inl ⟨h1, ih hq h2⟩
    · exact .inr ⟨h1, l, h2, h3.mono fun w s h => ih hq h, h4⟩
  | call nm args ml k ih =>
    exact fun hq _ _ h => ⟨h.1, h.2.1, fun vs hv => Y.monoCa (fun vs' w s h1 rs h2 => ih _ hq (h1 rs h2)) (hle.2.1 _ _ _ _ _ _ _ (h.2.2 vs hv))⟩
  | callRef fa args k ih =>
    exact fun hq _ _ h => ⟨h.1, h.2.1, fun vs hv => Y.monoCa (fun vs' w s h1 rs h2 => ih _ hq (h1 rs h2)) (hle.2.1 _ _ _ _ _ _ _ (h.2.2 vs hv))⟩
  | tableSize tb k ih => exact fun hq _ _ h n h1 => ih _ hq (h n h1)
  | tableGet tb i k ih => exact fun hq _ _ h r h1 => ih _ hq (h r h1)
  | takes fa p k ih => exact fun hq _ _ h ts rs b h1 h2 => ih _ hq (h ts rs b h1 h2)
  | answer xs k ih => exact fun _ _ _ h => ⟨h.1, h.2.1, hA _ _ _ h.2.2⟩
  | emit e k ih => exact fun hq _ _ h => ⟨h.1, ih hq h.2⟩
  | recv P k ih => exact fun hq _ _ h e h1 h2 => ⟨(h e h1 h2).1, ih _ hq (h e h1 h2).2⟩
  | turn d k ih =>
    rintro Q Q' hq w s ⟨h1, ⟨h2, h3⟩ | ⟨l, h2, h3⟩⟩
    · exact ⟨h1, .inl ⟨h2, fun h => ih hq (h3 h)⟩⟩
    · exact ⟨h1, .inr ⟨l, h2, h3.mono fun w s h => ih hq h⟩⟩

theorem Sem.Le.refl (X : Sem E.C Λ) : X.Le X := ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩

/-- 앞 조각은 import에 답하지 않는다 -/
theorem twp_bind {X : Sem E.C Λ} {An : List (CoreValType × Nat) → SP E.C Λ} {Go : Body → SP E.C Λ} {cn : Canon} {a : Nat} {α β : Type} (p : Prog α)
    {f : α → Prog β} {Q : β → SP E.C Λ} : ∀ {w s}, TWP E S X (fun _ _ _ => False) Go cn a p (fun r => TWP E S X An Go cn a (f r) Q) w s →
      TWP E S X An Go cn a (p.bind f) Q w s := by
  induction p with
  | ret r => exact id
  | trap => exact id
  | read m p n k ih => exact fun h bs h1 h2 => ih _ (h bs h1 h2)
  | write m p bs k ih => exact fun h s' h1 h2 => ih (h s' h1 h2)
  | size m k ih => exact fun h n h1 => ih _ (h n h1)
  | realloc _ _ _ _ k ih | reallocBy _ _ _ _ _ k ih => exact fun h => X.monoRe (fun r w s h1 => ih r h1) h
  | pick P k ih => exact fun h n h1 => ih _ (h n h1)
  | get k ih => exact fun h => ih _ h
  | put hs' k ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩
  | self k ih => exact fun h => ih _ h
  | spawn th k ih =>
    rintro w s ⟨t, task, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨t, task, h1, h2, h3, h4, h5, h6, fun n hn => ?_⟩
    rcases h7 n hn with h | ⟨l, D, h8, h9⟩
    · exact .inl (ih h)
    · exact .inr ⟨l, D, h8, ih h9⟩
  | resume th k ih =>
    rintro w s ⟨h0, l, t, h1, h2, h3⟩
    refine ⟨h0, l, t, h1, h2.mono fun w s h => ih h, h3.imp ?_ id⟩
    rintro ⟨h4, task, h5, h6⟩
    exact ⟨h4, task, h5, X.monoB (fun w s h => ih h) h6⟩
  | block sw k ih =>
    rintro w s ⟨h1, l, h2, h3, h4⟩
    exact ⟨h1, l, h2, h3.mono fun w s h => ih h, h4⟩
  | goto b => exact id
  | waitResolved task k ih =>
    rintro w s (⟨h1, h2⟩ | ⟨h1, l, h2, h3, h4⟩)
    · exact .inl ⟨h1, ih h2⟩
    · exact .inr ⟨h1, l, h2, h3.mono fun w s h => ih h, h4⟩
  | call nm args ml k ih =>
    exact fun h => ⟨h.1, by simp only [h.2.1, Prog.bind], fun vs hv => X.monoCa (fun vs' w s h1 rs h2 => ih _ (h1 rs h2)) (h.2.2 vs hv)⟩
  | callRef fa args k ih =>
    exact fun h => ⟨h.1, by simp only [h.2.1, Prog.bind], fun vs hv => X.monoCa (fun vs' w s h1 rs h2 => ih _ (h1 rs h2)) (h.2.2 vs hv)⟩
  | tableSize tb k ih => exact fun h n h1 => ih _ (h n h1)
  | tableGet tb i k ih => exact fun h r h1 => ih _ (h r h1)
  | takes fa p k ih => exact fun h ts rs b h1 h2 => ih _ (h ts rs b h1 h2)
  | answer xs k ih => exact fun h => h.2.2.elim
  | emit e k ih => exact fun h => ⟨h.1, ih h.2⟩
  | recv P k ih => exact fun h e h1 h2 => ⟨(h e h1 h2).1, ih _ (h e h1 h2).2⟩
  | turn d k ih =>
    rintro w s ⟨h1, ⟨h2, h3⟩ | ⟨l, h2, h3⟩⟩
    · exact ⟨h1, .inl ⟨h2, fun h => ih (h3 h)⟩⟩
    · exact ⟨h1, .inr ⟨l, h2, h3.mono fun w s h => ih h⟩⟩

end

/-! ## 뜻의 매듭 -/

/-- 코어를 부르지 않는 프로그램(import의 몸체, 바깥이 시작한 짧은 프로그램)의 뜻 -/
def Sem.nc {C : RSpec} {Λ : Type u} (X : Sem C Λ) : Sem C Λ where
  B := X.B
  Ca := fun _ _ _ _ _ _ _ => False
  Re := X.Re
  monoB := X.monoB
  monoCa := fun _ h => h
  monoRe := X.monoRe

theorem Sem.nc_le {C : RSpec} {Λ : Type u} {X Y : Sem C Λ} (h : X.Le Y) : X.nc.Le Y.nc := ⟨h.1, fun _ _ _ _ _ _ _ h => h, h.2.2⟩

/-- import `im`의 프로그램 -/
def impProg (im : Import) (xs : List (CoreValType × Nat)) : Prog Unit :=
  match im with
  | .func n ft c => lowerCall n ft c xs
  | b => builtin b xs

/-- import `im`이 쓰는 메모리 문맥 (`cn`: 부른 쪽의 것) -/
def impCanon (im : Import) (cn : Canon) : Canon :=
  match im with
  | .func _ _ c => c
  | _ => cn

section
variable (E : Env0) {Λ : Type u} (S : Sys E.C Λ)

def Never {α : Sort _} {C : RSpec} : α → SP C Λ := fun _ _ _ => False

/-- 스레드가 끝날 때 -/
def Exit (a : Nat) (D : SP E.C Λ) : SP E.C Λ := fun w s =>
  w.fr = none ∧ (if w.dir then D { w with hs := exitHs w.hs a } s else S.J w.L w.q (exitHs w.hs a) s)

/-- 코어가 부르는 바깥 함수의 뜻: 그 import의 ABI 프로그램. `T`: 이 호출에서 코어가 trap해도 된다. -/
def hostOf (X : Sem E.C Λ) (a : Nat) (cn : Canon) (T : Prop) : HostT.{u} where
  W := Wd E.C Λ
  run nm _ t2 args w s P := StOk E s → ∃ im xs, E.C.iface.imports nm = some im ∧ args.mapM valNat = some xs ∧
    TWP E S X.nc (fun rs w' s' => (T → TrapOk E.C w'.q) ∧ ∀ vs, CarriesAll rs vs → WellTyped s' vs t2 → P w' s' vs) Never (impCanon im cn) a
      (impProg im xs) Never w s
  mono := fun h h1 hs => by
    obtain ⟨im, xs, h2, h3, h4⟩ := h1 hs
    exact ⟨im, xs, h2, h3, twp_mono (Sem.Le.refl _) (fun rs w s h5 => ⟨h5.1, fun vs h6 h7 => h _ _ _ (h5.2 vs h6 h7)⟩) (fun _ _ _ h => h) _ (fun _ _ _ h => h) h4⟩

/-- 코어 호출의 끝 -/
def CPost (Q : List val → SP E.C Λ) (w : Wd E.C Λ) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ ∃ s f vs, z = .«%;%» s f ∧ l = vs.map val.to_instr ∧ (coreResults vs).isSome ∧ (StOk E s → Q vs w s)

/-- 코어 함수 호출의 뜻 -/
def CallF (X : Sem E.C Λ) (t : String ⊕ Nat) (a : Nat) (cn : Canon) (vs : List val) (Q : List val → SP E.C Λ) : SP E.C Λ := fun w s =>
  ∃ fa fi t1 t2, ∃ T : Prop, (match t with | .inl nm => expB E.mi.EXPORTS nm fa = true | .inr f => f = fa) ∧ E.F[fa]? = some fi ∧
    E.tys[fa]? = some (t1, t2) ∧ (T → TrapOk E.C w.q) ∧
    (ArgsOk s vs t1 → HW E.I (hostOf E S X a cn T) E.names (Ft T E.C.depth) (CPost E Q) w (.«%;%» s ⟨[], emptyInst⟩)
      (vs.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF fi.TYPE.to_typeuse]))

end

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ}

theorem Exit.mono {a : Nat} {D D' : SP E.C Λ} (h : ∀ w s, D w s → D' w s) {w s} (h1 : Exit E S a D w s) : Exit E S a D' w s := by
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  split at h2
  · rename_i e; rw [if_pos e]; exact h _ _ h2
  · rename_i e; rw [if_neg e]; exact h2

theorem hostOf_le {X Y : Sem E.C Λ} (h : X.Le Y) {a cn T nm t1 t2 args w s} {P : Wd E.C Λ → store → List val → Prop}
    (h1 : (hostOf E S X a cn T).run nm t1 t2 args w s P) : (hostOf E S Y a cn T).run nm t1 t2 args w s P := fun hs => by
  obtain ⟨im, xs, h2, h3, h4⟩ := h1 hs
  exact ⟨im, xs, h2, h3, twp_mono (Sem.nc_le h) (fun _ _ _ h => h) (fun _ _ _ h => h) _ (fun _ _ _ h => h) h4⟩

theorem CPost.mono {Q Q' : List val → SP E.C Λ} (h : ∀ vs w s, Q vs w s → Q' vs w s) {w z l} (h1 : CPost E Q w z l) : CPost E Q' w z l := by
  obtain ⟨hz, s, f, vs, h2, h3, h4, h5⟩ := h1
  exact ⟨hz, s, f, vs, h2, h3, h4, fun h6 => h _ _ _ (h5 h6)⟩

theorem CallF.mono {X Y : Sem E.C Λ} (hle : X.Le Y) {t a cn vs} {Q Q' : List val → SP E.C Λ} (h : ∀ vs w s, Q vs w s → Q' vs w s) {w s}
    (h1 : CallF E S X t a cn vs Q w s) : CallF E S Y t a cn vs Q' w s := by
  obtain ⟨fa, fi, t1, t2, T, h2, h3, h4, h5, h6⟩ := h1
  refine ⟨fa, fi, t1, t2, T, h2, h3, h4, h5, fun ha => ?_⟩
  obtain ⟨Z, h7, h8⟩ := h6 ha
  refine ⟨Z, h7, fun w z l hz => wpa_mono ?_ (h8 w z l hz)⟩
  rintro z l (h9 | ⟨s, F, fa, fi, nm, t1, t2, args, K, e, a1, a2, a3, a4, a7⟩)
  · exact .inl (h9.mono h)
  · exact .inr ⟨s, F, fa, fi, nm, t1, t2, args, K, e, a1, a2, a3, a4, hostOf_le hle a7⟩

variable (E S) in
/-- 뜻 한 겹 -/
def SF (X : Sem E.C Λ) : Sem E.C Λ where
  B b a cn D w s := TWP E S X Never (fun b w s => X.B b a cn D w s) cn a (bodyOf b) (fun _ => Exit E S a D) w s
  Ca := CallF E S X
  Re a cn xs Q w s := TWP E S X.nc Never Never cn a (reallocInvoke xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2) Q w s
  monoB h h1 := twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h2 => X.monoB h h2) _ (fun _ _ _ h2 => h2.mono h) h1
  monoCa h h1 := h1.mono (Sem.Le.refl _) h
  monoRe h h1 := twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ h h1

theorem SF_le {X Y : Sem E.C Λ} (h : X.Le Y) : (SF E S X).Le (SF E S Y) :=
  ⟨fun _ _ _ _ _ _ h1 => twp_mono h (fun _ _ _ h => h) (fun _ _ _ h2 => h.1 _ _ _ _ _ _ h2) _ (fun _ _ _ h => h) h1,
   fun _ _ _ _ _ _ _ h1 => h1.mono h (fun _ _ _ h => h),
   fun _ _ _ _ _ _ h1 => twp_mono (Sem.nc_le h) (fun _ _ _ h => h) (fun _ _ _ h => h) _ (fun _ _ _ h => h) h1⟩

theorem Sem.Le.trans {X Y Z : Sem E.C Λ} (h : X.Le Y) (h1 : Y.Le Z) : X.Le Z :=
  ⟨fun _ _ _ _ _ _ h2 => h1.1 _ _ _ _ _ _ (h.1 _ _ _ _ _ _ h2), fun _ _ _ _ _ _ _ h2 => h1.2.1 _ _ _ _ _ _ _ (h.2.1 _ _ _ _ _ _ _ h2),
   fun _ _ _ _ _ _ h2 => h1.2.2 _ _ _ _ _ _ (h.2.2 _ _ _ _ _ _ h2)⟩

variable (E S) in
/-- 가장 큰 뜻: 콜백처럼 끝없이 도는 몸체도 담는다 -/
def SX : Sem E.C Λ where
  B b a cn D w s := ∃ X : Sem E.C Λ, X.Le (SF E S X) ∧ X.B b a cn D w s
  Ca t a cn vs Q w s := ∃ X : Sem E.C Λ, X.Le (SF E S X) ∧ X.Ca t a cn vs Q w s
  Re a cn xs Q w s := ∃ X : Sem E.C Λ, X.Le (SF E S X) ∧ X.Re a cn xs Q w s
  monoB h := fun ⟨X, h1, h2⟩ => ⟨X, h1, X.monoB h h2⟩
  monoCa h := fun ⟨X, h1, h2⟩ => ⟨X, h1, X.monoCa h h2⟩
  monoRe h := fun ⟨X, h1, h2⟩ => ⟨X, h1, X.monoRe h h2⟩

theorem le_SX {X : Sem E.C Λ} (h : X.Le (SF E S X)) : X.Le (SX E S) :=
  ⟨fun _ _ _ _ _ _ h1 => ⟨X, h, h1⟩, fun _ _ _ _ _ _ _ h1 => ⟨X, h, h1⟩, fun _ _ _ _ _ _ h1 => ⟨X, h, h1⟩⟩

theorem SX_unfold : (SX E S).Le (SF E S (SX E S)) :=
  ⟨fun _ _ _ _ _ _ ⟨_, h, h1⟩ => (SF_le (le_SX h)).1 _ _ _ _ _ _ (h.1 _ _ _ _ _ _ h1),
   fun _ _ _ _ _ _ _ ⟨_, h, h1⟩ => (SF_le (le_SX h)).2.1 _ _ _ _ _ _ _ (h.2.1 _ _ _ _ _ _ _ h1),
   fun _ _ _ _ _ _ ⟨_, h, h1⟩ => (SF_le (le_SX h)).2.2 _ _ _ _ _ _ (h.2.2 _ _ _ _ _ _ h1)⟩

theorem SX_fold : (SF E S (SX E S)).Le (SX E S) := le_SX (SF_le SX_unfold)

/-- 두 뜻의 합 -/
def Sem.or {C : RSpec} (X Y : Sem C Λ) : Sem C Λ where
  B b a cn D w s := X.B b a cn D w s ∨ Y.B b a cn D w s
  Ca t a cn vs Q w s := X.Ca t a cn vs Q w s ∨ Y.Ca t a cn vs Q w s
  Re a cn xs Q w s := X.Re a cn xs Q w s ∨ Y.Re a cn xs Q w s
  monoB h h1 := h1.imp (X.monoB h) (Y.monoB h)
  monoCa h h1 := h1.imp (X.monoCa h) (Y.monoCa h)
  monoRe h h1 := h1.imp (X.monoRe h) (Y.monoRe h)

/-- 여귀납: 몸체들(콜백 루프)이 서로를 부르며 돌 때 -/
theorem SX_coind {X : Sem E.C Λ} (h : X.Le (SF E S (X.or (SX E S)))) : X.Le (SX E S) := by
  refine Sem.Le.trans (Y := X.or (SX E S)) ⟨fun _ _ _ _ _ _ => .inl, fun _ _ _ _ _ _ _ => .inl, fun _ _ _ _ _ _ => .inl⟩ (le_SX ?_)
  have h2 : (SX E S).Le (SF E S (X.or (SX E S))) :=
    SX_unfold.trans (SF_le ⟨fun _ _ _ _ _ _ => .inr, fun _ _ _ _ _ _ _ => .inr, fun _ _ _ _ _ _ => .inr⟩)
  exact ⟨fun _ _ _ _ _ _ h1 => h1.elim (h.1 _ _ _ _ _ _) (h2.1 _ _ _ _ _ _), fun _ _ _ _ _ _ _ h1 => h1.elim (h.2.1 _ _ _ _ _ _ _) (h2.2.1 _ _ _ _ _ _ _),
    fun _ _ _ _ _ _ h1 => h1.elim (h.2.2 _ _ _ _ _ _) (h2.2.2 _ _ _ _ _ _)⟩

end

end Jeongbon.Assemble.React
