import Jeongbon.Assemble.ReactL

/-!
# 표준 불변식 위의 `canon lift` 2: export의 증명 의무와 건전성 (무신뢰, design.md 8.12.1의 2)

- `CS`: 돌고 있는 호출 하나의 상태 (부른 번호, export, 결과를 이미 돌려주었는가, `context.set`의 값)
- `WT`: 기다리는 호출 하나의 메모 (증명하는 사람의 것 `g`, 호출의 상태, 기다리는 자리)
- `CoreC`: 코어 함수 호출의 의무
- `ExpOk`, `CbOk`: export마다, 콜백마다의 의무. `lift_ok`가 `SysOk.start`로 옮긴다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

structure CS where
  /-- 태스크의 번호. 부른 번호는 `task + 1`, 도는 스레드는 `task + 2`이다. -/
  task : Nat
  ex : Export
  ret : Bool := false
  sto : Nat × Nat := (0, 0)
  /-- 취소 요청을 받아 보았는가 (`TASK_CANCELLED`) -/
  can : Bool := false

abbrev CS.c (r : CS) : Nat := r.task + 1
abbrev CS.a (r : CS) : Nat := r.task + 2

/-- 기다리는 자리: 콜백의 `YIELD`, 콜백의 `WAIT`(`waitable-set`의 객체), 코어가 부른 import 안 -/
inductive WK where
  | yield
  | set (ws : Nat)
  | core
  /-- 취소 요청이 막 전해져 콜백을 부르려고 한다 (배타 자리를 놓지 않는다) -/
  | cxl
  /-- 들어가려고 줄을 섰다 (export 이름과 인자) -/
  | enter (nm : String) (args : List Val)

structure WT (G : Type) where
  g : G
  r : CS
  k : WK

/-- 호출의 상태와 태스크의 상태 -/
def StR (r : CS) (st : TaskState) : Prop := if r.ret then st = .RESOLVED else if r.can then st = .CANCEL_DELIVERED else st = .STARTED ∨ st = .PENDING_CANCEL

theorem StR.wait {r : CS} {a b : TaskState} (h : StR r a) (h1 : StCh a b) : StR r b := by
  unfold StR at *
  rcases h1 with rfl | ⟨rfl, h1⟩
  · exact h
  · split at h
    · subst h; simp at h1
    · split at h
      · subst h; simp at h1
      · rename_i h2 h3; rw [if_neg h2, if_neg h3]; exact .inr rfl

/-- 전해질 취소 요청이 있다 -/
def Pend {C : RSpec} {G : Type} (r : CS) (W : CW C G) : Prop := r.ret = false ∧ r.can = false ∧ W.V.cq r.task = true

theorem StR.pend {C : RSpec} {G : Type} {W : CW C G} {r : CS} {st : TaskState} (h : StR r st) (h1 : CqOk st (W.V.cq r.task)) : st = .PENDING_CANCEL ↔ Pend r W := by
  unfold StR Pend at *
  constructor
  · rintro rfl
    refine ⟨?_, ?_, h1.1 rfl⟩
    · cases hr : r.ret with
      | false => rfl
      | true => rw [hr] at h; simp at h
    · cases hr : r.can with
      | false => rfl
      | true => rw [hr] at h; simp at h
  · rintro ⟨h2, h3, h4⟩
    rw [h2, h3] at h
    rcases (by simpa using h) with rfl | rfl
    · have := h1.2 (.inr rfl); rw [h4] at this; cases this
    · rfl

/-- 호출 `r`의 태스크와 스레드의 자리 -/
structure TkOk (r : CS) (tk : TaskObj) (th : ThreadObj) : Prop where
  callee : tk.callee = r.ex.core
  ft : tk.ft = r.ex.ft
  canon : tk.canon = r.ex.canon
  args : tk.args = []
  res : tk.resolver = .exported (r.task + 1)
  st : StR r tk.state
  thread : tk.thread = some (r.task + 2)
  task : th.task = r.task
  idx : ∃ i, th.index = some i
  sto : th.storage = r.sto
  run : th.status = .running
  ready : th.ready = none
  canc : th.cancellable = false

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

/-- 호출 `r`이 돌고 있다 -/
def On (r : CS) (W : CW E.C (WT G)) (d : Bool) (wd : Wd E.C (Memo E.C (WT G))) : Prop :=
  ∃ tk th hs L, wd = ⟨.up W.w, hs, L, d, none⟩ ∧ TkOk r tk th ∧ Wk (K := K) (r.task + 2) tk th W wd

/-- 코어 export `nm`을 인자 `vs`로 부른다. 돌아오면 `Post`이다. -/
def CoreC (nm : String) (vs : List val) (r : CS) (W : CW E.C (WT G)) (s : store) (Post : List val → CS → CW E.C (WT G) → store → Prop) : Prop :=
  ∀ d wd, On E K r W d wd → StOk E s → CallF E (stdS E K I) (SX E (stdS E K I)) (.inl nm) (r.task + 2) r.ex.canon vs
    (fun vs' wd' s' => ∃ r' W' d', (d' = true → d = true) ∧ On E K r' W' d' wd' ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ StOk E s' ∧ Post vs' r' W' s') wd s

/-- 바깥 차례: 바깥 일이 지키는 `P`를 세우고, 돌아올 때 `P`로 이어 간다 -/
def Trn (W : CW E.C (WT G)) (s : store) (Q : CW E.C (WT G) → store → Prop) : Prop :=
  ∃ P, Moves E K P ∧ P W s ∧ ∀ W' s', P W' s' → Q W' s'

/-- 배타 자리를 쓰는 호출인가 -/
def Exc (e : Export) : Bool := e.ft.async_ && (!e.canon.cx.async_ || e.canon.callback.isSome)

/-- 호출이 끝난 뒤의 세상 -/
def fin (e : Export) (W : CW E.C (WT G)) : CW E.C (WT G) := { W with nt := W.nt - 1, ex := if Exc e then none else W.ex }

def CanTrap (W : CW E.C (WT G)) : Prop := E.C.ok W.w .trap
def Room (W : CW E.C (WT G)) : Prop := W.nt < TMAX ∨ E.C.ok W.w .trap

/-- 결과를 돌려준다 -/
def RetOk (r : CS) (res : List Val) (W : CW E.C (WT G)) (s : store) (Q : CW E.C (WT G) → store → Prop) : Prop :=
  r.ret = false ∧ W.V.nb r.task = 0 ∧ E.C.ok W.w (.ret (r.task + 1) res) ∧ Trn E K { W with w := E.C.next W.w (.ret (r.task + 1) res) } s Q

/-- 콜백이 돌려준 값 `p`대로 끝나거나 기다린다 -/
def After (r : CS) (W : CW E.C (WT G)) (s : store) (p : Nat) : Prop :=
  match p % 16 with
  | 0 => r.ret = true ∧ I (fin E r.ex W) s
  | 1 => (Pend r W → ∃ g, I { W with L := upd W.L (r.task + 2) (some ⟨g, { r with can := true }, .cxl⟩) } s) ∧
    (¬ Pend r W → ∃ g, I { W with ex := none, L := upd W.L (r.task + 2) (some ⟨g, r, .yield⟩) } s)
  | 2 => (Pend r W → ∃ g, I { W with L := upd W.L (r.task + 2) (some ⟨g, { r with can := true }, .cxl⟩) } s) ∧
    (¬ Pend r W → ∃ g ws es n, W.V.hd (p / 16) = some ws ∧ W.V.ob ws = some (.wset es n) ∧
      I { W with ex := none, L := upd W.L (r.task + 2) (some ⟨g, r, .set ws⟩), V := { W.V with ob := upd W.V.ob ws (some (.wset es (n + 1))) } } s)
  | _ => False

/-- 코어의 인자: 평탄 값 -/
def Ev3 (ev : Nat × Nat × Nat) : List (CoreValType × Nat) := [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]

/-- 객체 `o`의 사건을 꺼낸다 (`get_pending_event`) -/
def TakeEv (V : HV) (T : Prop) (tk : Nat → Prop) (o : Nat) (Q : Nat × Nat × Nat → HV → Prop) : Prop :=
  match V.ob o with
  | some (.subtask x) => match x.w.pending with
    | none => True
    | some (.subtask i) =>
      let V1 : HV := { V with ob := upd V.ob o (some (.subtask { x with w := { x.w with pending := none } })) }
      if x.state.resolved then V1.op T tk (.endSubtask o) fun _ V2 => Q (EventCode.SUBTASK, i, x.state.toNat) V2
      else Q (EventCode.SUBTASK, i, x.state.toNat) V1
    | _ => False
  | some (.send x) => match x.w.pending with
    | none => True
    | some _ => match x.taken with
      | some (ev, y) => Q ev { V with ob := upd V.ob o (some (.send y)) }
      | none => False
  | none => False
  | _ => True

/-- 콜백의 의무: 기다리던 호출마다, 올 수 있는 사건마다 -/
def CbOk (cb : String) (e : Export) : Prop :=
  ∀ W s g r k, I W s → W.L (r.task + 2) = some ⟨g, r, k⟩ → r.ex = e →
    let W1 : CW E.C (WT G) := { W with L := upd W.L (r.task + 2) none, ex := some (r.task + 2) }
    let Go1 (r : CS) (W1 : CW E.C (WT G)) (ev : Nat × Nat × Nat) (V : HV) : Prop := ∀ vs, CarriesAll (Ev3 ev) vs →
      CoreC E K I cb vs r { W1 with V := V } s fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E I r' W' s' p
    let Go := Go1 r W1
    match k with
    | .core | .enter .. => True
    | .cxl => Go1 r { W with L := upd W.L (r.task + 2) none } (EventCode.TASK_CANCELLED, 0, 0) W.V
    | .yield => W.ex = none → (Pend r W → Go1 { r with can := true } W1 (EventCode.TASK_CANCELLED, 0, 0) W.V) ∧ (¬ Pend r W → Go (EventCode.NONE, 0, 0) W.V)
    | .set ws => W.ex = none → ∃ es n, W.V.ob ws = some (.wset es n) ∧
        let V : HV := { W.V with ob := upd W.V.ob ws (some (.wset es (n - 1))) }
        (Pend r W → Go1 { r with can := true } W1 (EventCode.TASK_CANCELLED, 0, 0) V) ∧
        (¬ Pend r W → ∀ o ∈ es, TakeEv V (CanTrap E W) (· = r.task) o Go)

/-- 들어온 뒤의 의무: 인자를 내리고, 코어를 부르고, 결과를 올린다 -/
def BodyOk (r : CS) (args : List Val) (W0 : CW E.C (WT G)) (s : store) : Prop :=
    let e := r.ex
    let cx : Opts := { e.canon.cx with direction := .lift, scope := r.task }
    let fl := flattenFunctype cx e.ft
    Trn E K W0 s fun W1 s1 => Room E W1 ∧
      UWP K e.canon (CanTrap E W1) (· = r.task) (fun flat V2 s2 => ∀ vs, CarriesAll (typedFlat fl.params flat) vs →
        CoreC E K I e.core vs r { W1 with V := V2.clr r.task (Val.endsList args) } s2 fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs →
          if e.canon.cx.async_ = false then
            Room E W' ∧ UWP K e.canon (CanTrap E W') (· = r.task) (fun res V3 s3 =>
              RetOk E K r' res.1 { W' with V := V3 } s3 fun W4 s4 =>
                match e.canon.postReturn with
                | none => I (fin E e W4) s4
                | some pr => pr ∈ K.names ∧ ∀ vs, CarriesAll (typedFlat fl.results rs) vs → K.pre pr (CanTrap E W4) s4 vs ∧
                    ∀ s5 vs' rs', K.post pr s4 vs s5 vs' → coreResults vs' = some rs' → I (fin E e W4) s5)
              (liftFlatValues cx MAX_FLAT_RESULTS e.ft.result (typedFlat fl.results rs)) W'.V s'
          else match e.canon.callback with
            | some _ => ∃ p, rs = [p] ∧ After E I r' W' s' p
            | none => r'.ret = true ∧ I (fin E e W') s')
        (lowerFlatValues cx.reverseDirection MAX_FLAT_PARAMS args e.ft.params) W1.V s1

def NeedEx (e : Export) : Bool := !e.canon.cx.async_ || e.canon.callback.isSome

/-- 새 호출이 줄을 서야 하는가 -/
def Blk (e : Export) (W : CW E.C (WT G)) : Prop := 0 < W.V.bp ∨ (NeedEx e = true ∧ W.ex ≠ none) ∨ 0 < W.V.nw

def EnterOk (r : CS) (args : List Val) (W : CW E.C (WT G)) (s : store) : Prop :=
  Room E W ∧ BodyOk E K I r args { W with nt := W.nt + 1, ex := if Exc r.ex then some (r.task + 2) else W.ex } s

/-- export의 의무 -/
def ExpOk (nm : String) (e : Export) : Prop :=
  (e.ft.async_ = false → e.canon.cx.async_ = false) ∧ (∀ W s task args, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm args) →
    (∃ hs, Rel W.V hs ∧ Given hs e.ft.params args) →
    let r : CS := { task := task, ex := e }
    let W0 : CW E.C (WT G) := { W with w := E.C.next W.w (.call (task + 1) nm args), V := W.V.prm task (Val.endsList args) }
    ((e.ft.async_ = true → ¬ Blk E e W0) → EnterOk E K I r args W0 s) ∧
    (e.ft.async_ = true → Blk E e W0 → ∃ g, I { W0 with V := { W0.V with nw := W0.V.nw + 1 }, L := upd W0.L (task + 2) (some ⟨g, r, .enter nm args⟩) } s))

/-- 줄을 섰던 호출이 들어오기 전에 취소된다 -/
def EntCxl (nm : String) (e : Export) : Prop :=
  ∀ W s g r args, I W s → W.L (r.task + 2) = some ⟨g, r, .enter nm args⟩ → r.ex = e → r.ret = false → W.V.cq r.task = true →
    CxlOk E K r.task { W with L := upd W.L (r.task + 2) none, V := { W.V with nw := W.V.nw - 1 } } s fun W s => I { W with V := W.V.clr r.task (Val.endsList args) } s

/-- 줄을 섰던 호출이 들어온다 -/
def EntOk (nm : String) (e : Export) : Prop :=
  ∀ W s g r args, I W s → W.L (r.task + 2) = some ⟨g, r, .enter nm args⟩ → r.ex = e → r.ret = false → W.V.cq r.task = false → W.V.bp ≤ 0 → (NeedEx e = true → W.ex = none) →
    EnterOk E K I r args { W with L := upd W.L (r.task + 2) none, V := { W.V with nw := W.V.nw - 1 } } s

end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))}

theorem o_core (hX : (SX E (stdS E K I)).Le X) (h : On E K r W d wd) (hs0 : StOk E s) {nm : String} {args : List (CoreValType × Nat)} {Post : List val → CS → CW E.C (WT G) → store → Prop} {f : List Nat → Prog β}
    (hc : ∀ vs, CarriesAll args vs → CoreC E K I nm vs r W s Post)
    (hk : ∀ vs' r' W' d' wd' s' rs, (d' = true → d = true) → On E K r' W' d' wd' → r'.task = r.task → r'.ex = r.ex → StOk E s' → Post vs' r' W' s' → coreResults vs' = some rs → TWP E (stdS E K I) X An Go r.ex.canon (r.task + 2) (f rs) Q wd' s') :
    TWP E (stdS E K I) X An Go r.ex.canon (r.task + 2) ((callCore nm args).bind f) Q wd s := by
  have hfr : wd.fr = none := by obtain ⟨_, _, _, _, rfl, -⟩ := h; rfl
  refine ⟨hfr, rfl, fun vs hv => X.monoCa ?_ (hX.2.1 _ _ _ _ _ _ _ (SX_fold.2.1 _ _ _ _ _ _ _ (hc vs hv d wd h hs0)))⟩
  rintro vs' wd' s' ⟨r', W', d', h0, h1, h2, h3, h4, h5⟩ rs hrs
  exact hk _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 hrs

/-- 결과를 돌려준다 (`Task.return_`) -/
theorem o_return {r : CS} {hs L} {tk th} (h : Wk (K := K) (r.task + 2) tk th W ⟨.up W.w, hs, L, d, none⟩) (ht : TkOk r tk th) {res : List Val} {Q' : CW E.C (WT G) → store → Prop}
    (h1 : RetOk E K r res W s Q') {f : Unit → Prog β}
    (hk : ∀ W' s' wd', Q' W' s' → StOk E s' → On E K { r with ret := true } W' d wd' → TWP E (stdS E K I) X An Go cn (r.task + 2) (f ()) Q wd' s') :
    TWP E (stdS E K I) X An Go cn (r.task + 2) ((taskReturn r.task res).bind f) Q ⟨.up W.w, hs, L, d, none⟩ s := by
  obtain ⟨h2, h3, h4, P, h5, h6, h7⟩ := h1
  have et := ht.task
  obtain ⟨task, ex, ret, sto, can⟩ := r
  dsimp only at *
  subst et
  unfold taskReturn
  refine twp_bind _ (w_getTask h fun k e1 e2 => ?_)
  have hst : tk.state ≠ .RESOLVED := by have := ht.st; unfold StR at this; rw [h2] at this; intro e; rw [e] at this; split at this <;> simp_all
  refine trap_if (by simp [hst]) (trap_if (by dsimp only; rw [e2, h3]; simp) ?_)
  unfold taskOnResolve
  refine twp_bind _ (w_getTask h fun k' e1' _ => ?_)
  refine w_tk (f := fun t => { t with result := some (some res) }) h (fun _ _ => rfl) fun hs1 h8 => ?_
  dsimp only
  rw [ht.res]
  dsimp only
  refine r_emit h8.run (step_ok (.inr h4) (by simp) (by simp) (by simp)) fun h9 => ?_
  rw [← bind_ret (outsideTurn _)]
  refine w_turn (tk := { tk with result := some (some res) }) (th := th) ⟨h9, h8.slt, h8.st, h8.nt, h8.cal⟩ h6 h5 fun W' L' hs' s' g1 g2 _ g3 => ?_
  show TWP E _ X _ _ _ _ (Abi.modTask th.task fun t => { t with state := .RESOLVED }) _ _ s'
  rw [← bind_ret (Abi.modTask _ _)]
  refine w_tk (f := fun t => { t with state := .RESOLVED }) g3 (fun _ _ => rfl) (fun hs2 h10 => ?_) (.inr (.inl rfl))
  exact hk W' s' _ (h7 _ _ g1) g2 ⟨{ tk with result := some (some res), state := .RESOLVED }, th, hs2, L', rfl, ⟨ht.callee, ht.ft, ht.canon, ht.args, ht.res, rfl, ht.thread, ht.task, ht.idx, ht.sto, ht.run, ht.ready, ht.canc⟩, h10⟩


/-! ## 도는 스레드의 짧은 걸음 -/

theorem Wk.sk {tk th} {W' : CW E.C (WT G)} {q hs hs' L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (h1 : Run E K a W' ⟨q, hs', L, d, none⟩) (h2 : SK hs hs') :
    Wk (K := K) a tk th W' ⟨q, hs', L, d, none⟩ := by
  obtain ⟨g, hg⟩ := h.run.base.tab
  exact ⟨h1, h.slt.sk h2.toSK0 (.of h2 hg) id id id, h.st, h.nt, h.cal⟩

theorem w_ex {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (e : Option Nat) {f : HState → HState} (hf : ∀ hs, f hs = { hs with exclusive := e }) {k : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a tk th { W with ex := e } ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((Abi.modify f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la
  dsimp only at hb hs1 hla
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨n, O⟩ := hs1.own hb.rel hg
  have O' := O.setEx e
  have := hb.own hla hs1.num hs1.cal ⟨_, hs1.thr⟩ ⟨_, O.tsk⟩ O' (fun _ _ _ h => h) rfl
  refine t_modify (fun _ => keep_same (by rw [hf])) ?_
  rw [hf]
  exact h1 _ ⟨⟨h.run.q, rfl, this.1, hla, ⟨th, O'.thr, h.st⟩⟩, (this.2 (fun j hj => by rw [← hg.get]; exact hs1.idx j hj)).nb, h.st, h.nt, h.cal⟩

theorem w_deliver {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (h2 : tk.state ≠ .PENDING_CANCEL) {f : Bool → Prog β}
    (h1 : TWP E (stdS E K I) X An Go cn a (f false) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((deliverPendingCancel th.task).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  unfold deliverPendingCancel
  refine twp_bind _ (w_getTask h fun k _ _ => ?_)
  dsimp only
  rw [if_neg (by simpa using h2)]
  exact h1

theorem op_end {V : HV} {T : Prop} {tk : Nat → Prop} {o : Nat} {x : SubtaskObj} (h0 : V.ob o = some (.subtask x)) {R : Nat → HV → Prop} (h : V.op T tk (.endSubtask o) R) :
    V.op T tk (.endSubtask o) fun r V' => R r V' ∧ ∃ x', V'.ob o = some (.subtask x') ∧ x'.state = x.state := by
  obtain ⟨x', ls, h1, h2, h3, h4⟩ := h
  rw [h0] at h1; cases h1
  exact ⟨x, ls, h0, h2, h3, h4, { x with lenders := none }, by simp [upd], rfl⟩

/-- 핸들 동작 하나 -/
theorem w_op {tk th hs L a} (h : Wk (K := K) a tk th W ⟨.up W.w, hs, L, d, none⟩) {o : HandleOp} {R : Nat → HV → Prop} (h1 : W.V.op (CanTrap E W) (· = th.task) o R) {f : Nat → Prog β}
    (hk : ∀ r V' hs', R r V' → Wk (K := K) a tk th { W with V := V' } ⟨.up W.w, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f r) Q ⟨.up W.w, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((handleOp o).bind f) Q ⟨.up W.w, hs, L, d, none⟩ s := by
  have hb := h.run.base.rel
  dsimp only at hb
  unfold handleOp
  show TWP E _ X An Go cn a (Prog.bind (match hs.apply o with | some (r, s') => .put s' (.ret r) | none => .trap) f) Q _ s
  rcases op_sound hb (T := CanTrap E W) (tk := (· = th.task)) (by rintro _ rfl; obtain ⟨k, h3⟩ := h.slt.tsk; exact ⟨_, h3⟩) h1 with ⟨h2, h3⟩ | ⟨r, hs', V', h2, h3, h4, h5⟩
  · rw [h3]; exact h2
  · rw [h2]
    exact ⟨rfl, h4.keep _ _, hk _ _ _ h5 (h.sk (h.run.sk h3 h4) h4)⟩

theorem w_modEnd {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {o : Nat} {x : End} (hx : W.V.ob o = some (.send x)) {g : End → End} {f : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a tk th { W with V := { W.V with ob := upd W.V.ob o (some (.send (g x))) } } ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((modEnd o g).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base.rel
  dsimp only at hb
  have ho := (hb.ob _ _ hx).1
  show TWP E _ X An Go cn a (Prog.bind (Prog.bind (Prog.bind (need (hs.obj o)) _) _) f) Q _ s
  rw [ho]
  have k1 := sk_set ho (fun h => h) (ntt_send (x := g x))
  exact ⟨rfl, k1.keep _ _, h1 _ (h.sk (h.run.sk (hb.set hx ntt_send) k1) k1)⟩

theorem w_getEnd {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {o : Nat} {x : End} (hx : W.V.ob o = some (.send x)) {f : End → Prog β}
    (h1 : TWP E (stdS E K I) X An Go cn a (f x) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((getEnd o).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have ho := (h.run.base.rel.ob _ _ hx).1
  dsimp only at ho
  show TWP E _ X An Go cn a (Prog.bind (Prog.bind (need (hs.obj o)) _) f) Q _ s
  rw [ho]; exact h1

theorem w_takeEnd {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {o : Nat} {x y : End} {ev : Nat × Nat × Nat} (hx : W.V.ob o = some (.send x)) (ht : x.taken = some (ev, y))
    {f : Nat × Nat × Nat → Prog β}
    (hk : ∀ hs', Wk (K := K) a tk th { W with V := { W.V with ob := upd W.V.ob o (some (.send y)) } } ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ev) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((getPendingEvent o).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base.rel
  dsimp only at hb
  have ho := (hb.ob _ _ hx).1
  have e1 := hs_wt hb hx
  rw [take_eq]
  show TWP E _ X An Go cn a (((need (hs.waitable? o)).bind _).bind f) Q _ s
  rw [e1]
  show TWP E _ X An Go cn a (((need x.w.pending).bind _).bind f) Q _ s
  unfold Abi.End.taken at ht
  cases hp : x.w.pending with
  | none => rw [hp] at ht; cases ht
  | some p =>
    rw [hp] at ht
    show TWP E _ X An Go cn a (Prog.bind (((need (hs.waitable? o)).bind fun w => putState (hs.setWaitable o { w with pending := none })).bind fun _ => takeRest o p) f) Q _ s
    rw [e1]
    have k1 := sk_set ho (fun h => h) (ntt_send (x := { x with w := { x.w with pending := none } }))
    have w1 := h.sk (h.run.sk (hb.set hx ntt_send) k1) k1
    have hu : ∀ z : End, (upd W.V.ob o (some (.send z))) o = some (.send z) := fun z => by simp [upd]
    refine ⟨rfl, by rw [hs_setW hb hx]; exact k1.keep _ _, ?_⟩
    rw [hs_setW hb hx]
    cases p with
    | subtask => cases ht
    | stream p =>
      cases ht
      show TWP E _ X An Go cn a (Prog.bind (Prog.bind (getEnd o) _) f) Q _ s
      rw [prog_assoc]
      refine w_getEnd w1 (hu _) ?_
      show TWP E _ X An Go cn a (Prog.bind (Prog.bind (modEnd o _) _) f) Q _ s
      rw [prog_assoc]
      refine w_modEnd w1 (hu _) fun hs' h2 => ?_
      simp only [upd_upd] at h2; exact hk _ h2
    | future p =>
      show TWP E _ X An Go cn a (Prog.bind (Prog.bind (getEnd o) _) f) Q _ s
      rw [prog_assoc]
      refine w_getEnd w1 (hu _) ?_
      dsimp only at ht ⊢
      split at ht
      · cases ht
        rw [if_pos ‹_›]; show TWP E _ X An Go cn a (Prog.bind (Prog.bind (modEnd o _) _) f) Q _ s
        rw [prog_assoc]; refine w_modEnd w1 (hu _) fun hs' h2 => ?_; simp only [upd_upd] at h2; exact hk _ h2
      · rw [if_neg ‹_›]
        split at ht
        · cases ht
          rw [if_pos ‹_›]; show TWP E _ X An Go cn a (Prog.bind (Prog.bind (modEnd o _) _) f) Q _ s
          rw [prog_assoc]; refine w_modEnd w1 (hu _) fun hs' h2 => ?_; simp only [upd_upd] at h2; exact hk _ h2
        · cases ht
          rw [if_neg ‹_›]; show TWP E _ X An Go cn a (Prog.bind (Prog.bind (modEnd o _) _) f) Q _ s
          rw [prog_assoc]; refine w_modEnd w1 (hu _) fun hs' h2 => ?_; simp only [upd_upd] at h2; exact hk _ h2

/-- 사건 하나를 꺼낸다 -/
theorem w_take {tk th hs L a} (h : Wk (K := K) a tk th W ⟨.up W.w, hs, L, d, none⟩) {o : Nat}
    {R : Nat × Nat × Nat → HV → Prop} (h1 : TakeEv W.V (CanTrap E W) (· = th.task) o R) (hp : hs.hasPendingEvent o = true) {f : Nat × Nat × Nat → Prog β}
    (hk : ∀ ev V' hs', R ev V' → Wk (K := K) a tk th { W with V := V' } ⟨.up W.w, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ev) Q ⟨.up W.w, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((getPendingEvent o).bind f) Q ⟨.up W.w, hs, L, d, none⟩ s := by
  have hb := h.run.base.rel
  dsimp only at hb
  cases hx : W.V.ob o with
  | none => unfold TakeEv at h1; rw [hx] at h1; exact h1.elim
  | some y =>
    have ho := (hb.ob _ _ hx).1
    cases y with
    | subtask x =>
      have e1 : hs.waitable? o = some x.w := by unfold HState.waitable?; rw [ho]
      cases hpp : x.w.pending with
      | none => unfold HState.hasPendingEvent at hp; rw [e1] at hp; simp [hpp] at hp
      | some pp =>
        unfold TakeEv at h1
        rw [hx] at h1
        dsimp only at h1
        rw [hpp] at h1
        cases pp with
        | subtask i =>
          dsimp only at h1
          unfold getPendingEvent
          have e2 : hs.setWaitable o { x.w with pending := none } = hs.setObj o (.subtask { x with w := { x.w with pending := none } }) := by unfold HState.setWaitable; rw [ho]
          have k1 := sk_set ho (fun h => h) (ntt_sub (x := { x with w := { x.w with pending := none } }))
          show TWP E _ X An Go cn a (Prog.bind ((need (hs.waitable? o)).bind fun w => _) f) Q _ s
          rw [e1]
          show TWP E _ X An Go cn a (Prog.bind ((need x.w.pending).bind fun p => _) f) Q _ s
          rw [hpp]
          show TWP E _ X An Go cn a (Prog.bind (((need (hs.waitable? o)).bind fun w => putState (hs.setWaitable o { w with pending := none })).bind fun _ => _) f) Q _ s
          rw [e1]
          refine ⟨rfl, by rw [e2]; exact k1.keep _ _, ?_⟩
          rw [e2]
          have r1 := h.run.sk (hb.set hx ntt_sub) k1
          have w1 := h.sk r1 k1
          have g1 : (upd W.V.ob o (some (.subtask { x with w := { x.w with pending := none } }))) o = some (.subtask { x with w := { x.w with pending := none } }) := by simp [upd]
          refine twp_bind _ (r_getSub r1 g1 ?_)
          dsimp only
          split
          · rename_i hr
            rw [if_pos hr] at h1
            show TWP E _ X _ _ _ _ (Prog.bind ((handleOp (.endSubtask o)).bind fun _ => .ret ()) _) _ _ s
            rw [prog_assoc]
            have h7 := op_end g1 h1
            refine w_op w1 h7 fun r V' hs' h2 h5 => ?_
            obtain ⟨h2, x', h3, h4⟩ := h2
            refine r_getSub h5.run h3 ?_
            show TWP E _ X _ _ _ _ (f (EventCode.SUBTASK, i, x'.state.toNat)) _ _ s
            rw [h4]; exact hk _ _ _ h2 h5
          · rename_i hr
            rw [if_neg hr] at h1
            exact r_getSub r1 g1 (hk _ _ _ h1 w1)
        | _ => exact h1.elim
    | send x =>
      have e1 := hs_wt hb hx
      unfold TakeEv at h1; rw [hx] at h1; dsimp only at h1
      cases hpp : x.w.pending with
      | none => unfold HState.hasPendingEvent at hp; rw [e1] at hp; simp [hpp] at hp
      | some pp =>
        rw [hpp] at h1; dsimp only at h1
        split at h1
        · rename_i ev y ht; exact w_takeEnd h hx ht fun hs' h2 => hk _ _ _ h1 h2
        · exact h1.elim
    | _ => unfold HState.hasPendingEvent HState.waitable? at hp; rw [ho] at hp; simp at hp


theorem w_hget {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {i o : Nat} (h1 : W.V.hd i = some o) {f : Nat → Prog β}
    (h2 : TWP E (stdS E K I) X An Go cn a (f o) Q ⟨q, hs, L, d, none⟩ s) : TWP E (stdS E K I) X An Go cn a ((handlesGet i).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have := h.run.base.rel.hd.get i
  dsimp only at this
  show TWP E _ X An Go cn a ((need (hs.handles.get i)).bind f) Q _ s
  rw [this, h1]; exact h2

theorem w_elems {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {ws : Nat} {es : List Nat} {n : Nat} (h1 : W.V.ob ws = some (.wset es n)) {f : List Nat × Nat → Prog β}
    (h2 : TWP E (stdS E K I) X An Go cn a (f (es, n)) Q ⟨q, hs, L, d, none⟩ s) : TWP E (stdS E K I) X An Go cn a ((wsetElems ws).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have := (h.run.base.rel.ob _ _ h1).1
  dsimp only at this
  unfold wsetElems
  show TWP E _ X An Go cn a (Prog.bind ((need (hs.obj ws)).bind fun y => match y with | .wset es n => pure (es, n) | _ => .trap) f) Q _ s
  rw [this]; exact h2

theorem w_numw {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {ws : Nat} {es : List Nat} {n n' : Nat} (h1 : W.V.ob ws = some (.wset es n)) {i : Int} (hi : ((n : Int) + i).toNat = n') {f : Unit → Prog β}
    (h2 : ∀ hs', Wk (K := K) a tk th { W with V := { W.V with ob := upd W.V.ob ws (some (.wset es n')) } } ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((modNumWaiting ws i).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  unfold modNumWaiting
  show TWP E _ X An Go cn a (((wsetElems ws).bind fun x => setObj ws (.wset x.1 (x.2 + i).toNat)).bind f) Q _ s
  rw [prog_assoc]
  refine w_elems h h1 ?_
  dsimp only
  rw [hi]
  exact r_set h.run h1 (y := .wset es n') id fun hs' h3 h4 => h2 hs' (h.sk h3 h4)

theorem w_wget {tk th hs L a} (h : Wk (K := K) a tk th W ⟨.up W.w, hs, L, d, none⟩) {ws : Nat} {es : List Nat} {n : Nat}
    (h0 : W.V.ob ws = some (.wset es n)) {R : Nat × Nat × Nat → HV → Prop} (h1 : ∀ o ∈ es, TakeEv W.V (CanTrap E W) (· = th.task) o R) {f : Nat × Nat × Nat → Prog β}
    (hk : ∀ ev V' hs', R ev V' → Wk (K := K) a tk th { W with V := V' } ⟨.up W.w, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ev) Q ⟨.up W.w, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((wsetGetPendingEvent ws).bind f) Q ⟨.up W.w, hs, L, d, none⟩ s := by
  unfold wsetGetPendingEvent
  show TWP E _ X An Go cn a (((wsetElems ws).bind fun x => getState.bind fun s => (Prog.pick (· < (x.1.filter s.hasPendingEvent).length) .ret).bind fun i => (need (x.1.filter s.hasPendingEvent)[i]?).bind getPendingEvent).bind f) Q _ s
  rw [prog_assoc]
  refine w_elems h h0 ?_
  show ∀ i, i < (es.filter hs.hasPendingEvent).length → TWP E _ X An Go cn a (((need (es.filter hs.hasPendingEvent)[i]?).bind getPendingEvent).bind f) Q _ s
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  have hm := List.getElem_mem hi
  rw [List.mem_filter] at hm
  exact w_take h (h1 _ hm.1) hm.2 hk

/-! ## 콜백 루프 -/

/-- 콜백 뒤의 다음 바퀴 -/
def Next (r : CS) (d : Bool) (Go : Body → SP E.C (Memo E.C (WT G))) : Prop :=
  ∀ r' W' d' wd' s' p, On E K r' W' d' wd' → r'.task = r.task → r'.ex = r.ex → (d' = true → d = true) → StOk E s' → After E I r' W' s' p → Go (.callbackLoop r.task p) wd' s'

theorem o_exit (h : On E K r W d wd) (hs0 : StOk E s) (hr : r.ret = true) {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D r.task) (h1 : I (fin E r.ex W) s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (exitImplicitThread r.task) (fun _ => Exit E (stdS E K I) (r.task + 2) D) wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  obtain ⟨i, hi⟩ := ht.idx
  have e := ht.task
  rw [← e] at hD ⊢
  refine w_exit (by rw [e]; exact hw) hs0 (by rw [ht.thread, e]) hi (fun _ => by have := ht.st; unfold StR at this; rw [hr] at this; simpa using this) hD ?_
  have : (tk.ft.async_ && HState.needsExclusive tk) = Exc r.ex := by unfold Exc HState.needsExclusive; rw [ht.ft, ht.canon]
  rw [this]; exact h1

/-- 사건을 받아 콜백을 부른다 -/
theorem cb_call (hX : (SX E (stdS E K I)).Le X) {cb : String} (hG : Next (I := I) (K := K) r d Go) {d' : Bool} (hd : d' = true → d = true) (h : On E K r W d' wd) (hs0 : StOk E s) {ev : Nat × Nat × Nat}
    (hc : ∀ vs, CarriesAll (Ev3 ev) vs → CoreC E K I cb vs r W s fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E I r' W' s' p) {Q : Unit → SP E.C (Memo E.C (WT G))} :
    TWP E (stdS E K I) X An Go r.ex.canon (r.task + 2) ((callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop r.task p) | _ => .trap) Q wd s := by
  refine o_core hX h hs0 hc ?_
  intro vs' r' W' d2 wd' s' rs h0 h1 h2 h3 h4 h5 h6
  obtain ⟨p, rfl, h7⟩ := h5 rs h6
  exact hG _ _ _ _ _ _ h1 h2 h3 (fun h => hd (h0 h)) h4 h7

theorem cb_body (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).Le X) {cb : String} (hcb : r.ex.canon.callback = some cb) (ha : r.ex.ft.async_ = true) (hC : CbOk E K I cb r.ex) (hG : Next (I := I) (K := K) r d Go)
    (h : On E K r W d wd) (hs0 : StOk E s) {p : Nat} (hA : After E I r W s p) {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D r.task) :
    TWP E (stdS E K I) X An Go r.ex.canon (r.task + 2) (callbackBody r.task p) (fun _ => Exit E (stdS E K I) (r.task + 2) D) wd s := by
  have hp : p % 16 ≤ 2 := by
    unfold After at hA
    split at hA <;> first | omega | exact hA.elim
  unfold callbackBody
  have hfr : ∃ q hs L, wd = ⟨q, hs, L, d, none⟩ := by obtain ⟨_, _, hs, L, rfl, -⟩ := h; exact ⟨_, hs, L, rfl⟩
  obtain ⟨q, hs, L, rfl⟩ := hfr
  refine trap_if (by omega) ?_
  dsimp only
  by_cases h0 : p % 16 = 0
  · rw [if_pos h0]
    unfold After at hA; rw [h0] at hA
    exact o_exit h hs0 hA.1 hD hA.2
  · rw [if_neg h0]
    obtain ⟨tk, th, hs', L', e, ht, hw⟩ := h
    cases e
    have et := ht.task
    have hrun := ht.run; have hrdy := ht.ready
    obtain ⟨task, ex, ret, sto, can⟩ := r
    dsimp only at *
    subst et
    -- 콜백을 부르는 데서부터
    have call : ∀ {W3 : CW E.C (WT G)} {hs3 L3 s3 d3} {ev : Nat × Nat × Nat} {st : TaskState} {can' : Bool}, StR ⟨th.task, ex, ret, sto, can'⟩ st → (d3 = true → d = true) → StOk E s3 →
        Wk (K := K) (th.task + 2) { tk with state := st } { th with cancellable := false } W3 ⟨.up W3.w, hs3, L3, d3, none⟩ →
        (∀ vs, CarriesAll (Ev3 ev) vs → CoreC E K I cb vs ⟨th.task, ex, ret, sto, can'⟩ W3 s3 fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E I r' W' s' p) →
        TWP E (stdS E K I) X An Go ex.canon (th.task + 2) (
          (need tk.canon.callback).bind fun cb => (callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop th.task p) | _ => .trap)
          (fun (_ : Unit) => Exit E (stdS E K I) (th.task + 2) D) ⟨.up W3.w, hs3, L3, d3, none⟩ s3 := by
      intro W3 hs3 L3 s3 d3 ev st can' hst hd3 hs03 h5 hgo
      rw [show tk.canon.callback = some cb by rw [ht.canon]; exact hcb]
      exact cb_call (r := ⟨th.task, ex, ret, sto, can'⟩) hX hG hd3 ⟨{ tk with state := st }, { th with cancellable := false }, _, _, rfl, ⟨ht.callee, ht.ft, ht.canon, ht.args, ht.res, hst, ht.thread, rfl, ht.idx, ht.sto, ht.run, ht.ready, rfl⟩, h5⟩ hs03 hgo
    have tail : ∀ {W3 : CW E.C (WT G)} {hs3 L3 s3 d3} {ev : Nat × Nat × Nat} {st : TaskState} {can' : Bool}, StR ⟨th.task, ex, ret, sto, can'⟩ st → (d3 = true → d = true) → StOk E s3 →
        Wk (K := K) (th.task + 2) { tk with state := st } { th with cancellable := true } W3 ⟨.up W3.w, hs3, L3, d3, none⟩ →
        (∀ vs, CarriesAll (Ev3 ev) vs → CoreC E K I cb vs ⟨th.task, ex, ret, sto, can'⟩ { W3 with ex := some (th.task + 2) } s3 fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E I r' W' s' p) →
        TWP E (stdS E K I) X An Go ex.canon (th.task + 2) ((Abi.modThread (th.task + 2) fun x => { x with cancellable := false }).bind fun _ => (Abi.modify fun s => { s with exclusive := some (th.task + 2) }).bind fun _ =>
          (need tk.canon.callback).bind fun cb => (callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop th.task p) | _ => .trap)
          (fun (_ : Unit) => Exit E (stdS E K I) (th.task + 2) D) ⟨.up W3.w, hs3, L3, d3, none⟩ s3 := by
      intro W3 hs3 L3 s3 d3 ev st can' hst hd3 hs03 h3 hgo
      exact w_th h3 rfl rfl rfl rfl fun hs4 h4 => w_ex h4 (some (th.task + 2)) (fun _ => rfl) fun hs5 h5 => call (W3 := { W3 with ex := some (th.task + 2) }) hst hd3 hs03 h5 hgo
    have hfa : tk.ft.async_ = true := by rw [ht.ft]; exact ha
    have htt := ht.thread
    have cq : ∀ {W' : CW E.C (WT G)} {hs' L' d'} {tk' : TaskObj} {th' : ThreadObj}, Wk (K := K) (th.task + 2) tk' th' W' ⟨.up W'.w, hs', L', d', none⟩ → th'.task = th.task → StR ⟨th.task, ex, ret, sto, can⟩ tk'.state →
        (tk'.state = .PENDING_CANCEL ↔ Pend ⟨th.task, ex, ret, sto, can⟩ W') := by
      intro W' hs' L' d' tk' th' h1 h2 h3
      obtain ⟨k, h4⟩ := h1.slt.tsk
      have := h1.run.base.rel.cq _ _ h4
      dsimp only at this
      rw [h2] at this
      exact h3.pend this
    have hq := cq hw rfl ht.st
    refine w_getTask hw fun k _ _ => t_self ?_
    -- 바로 전해지는 취소
    have now : tk.state = .PENDING_CANCEL → (∃ g, I { W with L := upd W.L (th.task + 2) (some ⟨g, ⟨th.task, ex, ret, sto, true⟩, .cxl⟩) } s) → ∀ {F : Bool → Prog Unit}, F true = ((need tk.canon.callback).bind fun cb => (callCore cb [(.i32, EventCode.TASK_CANCELLED), (.i32, 0), (.i32, 0)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop th.task p) | _ => .trap) →
        TWP E (stdS E K I) X An Go ex.canon (th.task + 2) ((deliverPendingCancel th.task).bind F)
          (fun (_ : Unit) => Exit E (stdS E K I) (th.task + 2) D) ⟨.up W.w, hs, L, d, none⟩ s := by
      rintro h1 ⟨g, h2⟩ F hF
      refine w_deliver1 hw h1 fun hs1 h3 => ?_
      rw [hF]
      have hla : W.L (th.task + 2) = none := by have := h3.run.base.gs (th.task + 2); rw [this, h3.run.la]; rfl
      have e : ({ ({ W with L := upd W.L (th.task + 2) (some ⟨g, ⟨th.task, ex, ret, sto, true⟩, .cxl⟩) } : CW E.C (WT G)) with L := upd (upd W.L (th.task + 2) (some ⟨g, ⟨th.task, ex, ret, sto, true⟩, .cxl⟩)) (th.task + 2) none } : CW E.C (WT G)) = W := by
        rw [upd_upd]; exact CW.updL_id hla
      have h4 := hC _ s g ⟨th.task, ex, ret, sto, true⟩ .cxl h2 (by simp [upd]) rfl
      dsimp only at h4
      rw [e] at h4
      have hrf := (hq.mp h1).1
      dsimp only at hrf
      have hcf : th.cancellable = false := ht.canc
      have et : ({ th with cancellable := false } : ThreadObj) = th := by cases th; simp only at hcf; subst hcf; rfl
      exact call (W3 := W) (st := .CANCEL_DELIVERED) (can' := true) (by unfold StR; simp [hrf]) id hs0 (by rw [et]; exact h3) h4
    by_cases hc : p % 16 = 1
    · unfold After at hA; rw [hc] at hA
      by_cases hpc : tk.state = .PENDING_CANCEL
      · exact now hpc (hA.1 (hq.mp hpc)) rfl
      refine w_deliver hw hpc ?_
      simp only [Bool.false_eq_true, if_false]
      refine w_ex hw none (fun _ => rfl) fun hs1 h1 => w_th h1 rfl rfl rfl rfl fun hs2 h2 => ?_
      rw [if_pos hc]
      obtain ⟨g, hA⟩ := hA.2 fun h => hpc (hq.mpr h)
      refine w_wait h2 hs0 hrdy hrun hfa htt hA fun W' L' hs' s' d' st hI hs0' hl hch hh hd h3 => ?_
      have hst := ht.st.wait hch
      have hq' := cq h3 rfl hst
      have hh := hh.resolve_right (by rintro ⟨h4, -⟩; have := ht.st; unfold StR at this; rw [h4] at this; split at this <;> (try split at this) <;> simp at this)
      have hex : W'.ex = none := by
        have := h3.run.base.ex; dsimp only at this
        simp only [Ready.holds, this] at hh; simpa using hh
      have hC := hC W' s' g ⟨th.task, ex, ret, sto, can⟩ .yield hI hl rfl hex
      by_cases hpc : st = .PENDING_CANCEL
      · refine w_deliver1 (th := { th with cancellable := true }) h3 hpc fun hs3 h4 => ?_
        simp only [if_true]
        have := hq'.mp hpc
        exact tail (W3 := { W' with L := upd W'.L (th.task + 2) none }) (can' := true) (by have h5 := this.1; dsimp only at h5; unfold StR; simp [h5]) hd hs0' h4 (hC.1 this)
      · refine w_deliver (th := { th with cancellable := true }) h3 hpc ?_
        simp only [Bool.false_eq_true, if_false]
        exact tail (W3 := { W' with L := upd W'.L (th.task + 2) none }) (ev := (EventCode.NONE, 0, 0)) hst hd hs0' h3 (hC.2 fun h => hpc (hq'.mpr h))
    · have hc' : p % 16 = 2 := by omega
      unfold After at hA; rw [hc'] at hA
      by_cases hpc : tk.state = .PENDING_CANCEL
      · exact now hpc (hA.1 (hq.mp hpc)) rfl
      refine w_deliver hw hpc ?_
      simp only [Bool.false_eq_true, if_false]
      refine w_ex hw none (fun _ => rfl) fun hs1 h1 => w_th h1 rfl rfl rfl rfl fun hs2 h2 => ?_
      rw [if_neg hc]
      obtain ⟨g, ws, es, n, hA1, hA2, hA⟩ := hA.2 fun h => hpc (hq.mpr h)
      refine w_hget h2 hA1 (w_elems h2 hA2 ?_)
      unfold wsetWaitFromCallback
      refine twp_bind _ (t_self (t_getThread h2.slt.thr ?_))
      refine w_numw h2 hA2 (n' := n + 1) (by omega) fun hs3 h3 => ?_
      refine w_wait h3 hs0 hrdy hrun hfa htt hA fun W' L' hs' s' d' st hI hs0' hl hch hh hd h4 => ?_
      have hst := ht.st.wait hch
      have hh := hh.resolve_right (by rintro ⟨h4, -⟩; have := ht.st; unfold StR at this; rw [h4] at this; split at this <;> (try split at this) <;> simp at this)
      have hex : W'.ex = none := by
        have := h4.run.base.ex; dsimp only at this
        simp only [Ready.holds, this, Bool.and_eq_true] at hh; simpa using hh.1
      obtain ⟨es', n', h5, h6, h6'⟩ := hC W' s' g ⟨th.task, ex, ret, sto, can⟩ (.set ws) hI hl rfl hex
      refine w_numw h4 h5 (n' := n' - 1) (by omega) fun hs5 h7 => ?_
      have hq' := cq h7 rfl hst
      by_cases hpc : st = .PENDING_CANCEL
      · refine w_deliver1 (th := { th with cancellable := true }) h7 hpc fun hs3 h8 => ?_
        simp only [if_true]
        have := hq'.mp hpc
        exact tail (W3 := { W' with L := upd W'.L (th.task + 2) none, V := { W'.V with ob := upd W'.V.ob ws (some (.wset es' (n' - 1))) } }) (can' := true) (by have h5 := this.1; dsimp only at h5; unfold StR; simp [h5]) hd hs0' h8 (h6 this)
      refine w_deliver (th := { th with cancellable := true }) h7 hpc ?_
      simp only [Bool.false_eq_true, if_false]
      rw [← bind_ret (wsetGetPendingEvent ws)]
      refine w_wget h7 (es := es') (n := n' - 1) (by simp [upd]) (h6' fun h => hpc (hq'.mpr h)) fun ev V' hs6 h8 h9 => ?_
      exact tail (W3 := { W' with L := upd W'.L (th.task + 2) none, V := V' }) hst hd hs0' h9 h8


theorem Dk.mono {D D' : SP E.C (Memo E.C (WT G))} (h : ∀ w s, D w s → D' w s) {task : Nat} (h1 : Dk E K I D task) : Dk E K I D' task :=
  fun L q hs s a1 a2 a3 a4 a5 => h _ _ (h1 L q hs s a1 a2 a3 a4 a5)

/-- 콜백이 있는 export가 지키는 것 -/
structure CbE (E : Env0) (K : Contracts) (I : CW E.C (WT G) → store → Prop) (e : Export) : Prop where
  ft : e.ft.async_ = true
  cb : ∃ cb, e.canon.callback = some cb ∧ CbOk E K I cb e

variable (E K I) in
/-- 콜백 루프들의 뜻 -/
def loopS : Sem E.C (Memo E.C (WT G)) where
  B b a cn D w s := ∃ (r : CS) (W : CW E.C (WT G)) (d : Bool) (p : Nat), b = .callbackLoop r.task p ∧ a = r.task + 2 ∧ cn = r.ex.canon ∧ CbE E K I r.ex ∧ On E K r W d w ∧ StOk E s ∧ After E I r W s p ∧
    (d = true → Dk E K I D r.task)
  Ca _ _ _ _ _ _ _ := False
  Re _ _ _ _ _ _ := False
  monoB := by
    rintro b a cn D D' w s h ⟨r, W, d, p, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨r, W, d, p, h1, h2, h3, h4, h5, h6, h7, fun h9 => (h8 h9).mono h⟩
  monoCa := fun _ h => h
  monoRe := fun _ h => h

theorem loop_ok (hK : KOk.{0} E K) : (loopS E K I).Le (SX E (stdS E K I)) := by
  refine SX_coind ⟨?_, fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  rintro b a cn D w s ⟨r, W, d, p, rfl, rfl, rfl, h4, h5, h6, h7, h8⟩
  obtain ⟨cb, h9, h10⟩ := h4.cb
  refine cb_body hK ⟨fun _ _ _ _ _ _ h => Or.inr h, fun _ _ _ _ _ _ _ h => Or.inr h, fun _ _ _ _ _ _ h => Or.inr h⟩ h9 h4.ft h10 ?_ h5 h6 h7 h8
  intro r' W' d' wd' s' p' a1 a2 a3 a4 a5 a6
  exact .inl ⟨r', W', d', p', by rw [a2], by rw [a2], by rw [a3], by rw [a3]; exact h4, a1, a5, a6, fun a7 => by rw [a2]; exact h8 (a4 a7)⟩

/-- 콜백 뒤: 루프로 간다 -/
theorem to_loop (hK : KOk.{0} E K) (hC : CbE E K I r.ex) (h : On E K r W d wd) (hs0 : StOk E s) {p : Nat} (hA : After E I r W s p) {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D r.task) :
    (SX E (stdS E K I)).B (.callbackLoop r.task p) (r.task + 2) r.ex.canon D wd s := (loop_ok hK).1 _ _ _ _ _ _ ⟨r, W, d, p, rfl, rfl, rfl, hC, h, hs0, hA, hD⟩

end
end Jeongbon.Assemble.React
