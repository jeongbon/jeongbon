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
  /-- `thread.new-indirect`로 만든 스레드이면 그 번호 -/
  me : Option Nat := none
  /-- 태스크의 하나뿐인 스레드인가. 아니면 `ret`과 `can` 대신 세상의 `sh`를 본다 (다른 스레드가 바꿀 수 있다). -/
  solo : Bool := true

abbrev CS.c (r : CS) : Nat := r.task + 1
/-- 도는 스레드 -/
def CS.a (r : CS) : Nat := match r.me with | none => r.task + 2 | some a => a

/-- 결과를 돌려준 뒤 -/
abbrev CS.returned (r : CS) : CS := { r with ret := true }

theorem CS.a_main {r : CS} (h : r.me = none) : r.a = r.task + 2 := by unfold CS.a; rw [h]

/-- 기다리는 자리: 콜백의 `YIELD`, 콜백의 `WAIT`(`waitable-set`의 객체), 코어가 부른 import 안 -/
inductive WK where
  | yield
  | set (ws : Nat)
  | core
  /-- 취소 요청이 막 전해져 콜백을 부르려고 한다 (배타 자리를 놓지 않는다) -/
  | cxl
  /-- 들어가려고 줄을 섰다 (export 이름과 인자) -/
  | enter (nm : String) (args : List Val)
  /-- 만들어 두고 아직 시작하지 않은 스레드 -/
  | thr
  /-- 코어가 부른 import 안에서 조건 `rdy`를 기다린다 (`core`는 누가 깨워 줄 때까지 멈춘 자리) -/
  | on (rdy : Ready)

structure WT (G : Type) where
  g : G
  r : CS
  k : WK

/-- 동기 export의 태스크이고, 혼자서 이미 결과를 돌려준 것은 아니다 -/
instance {G : Type} : Sy (WT G) where
  sy g := !g.r.ex.ft.async_ && !(g.r.solo && g.r.ret)
  on g := match g.k with
    | .yield => some .exclusiveFree
    | .set ws => some (.callback (g.r.task + 2) ws)
    | .on rdy => some rdy
    | _ => none

/-! ### 결과를 돌려주었는가, 취소를 받아 보았는가 -/

/-- 결과를 이미 돌려주었는가 -/
def CS.rt (r : CS) (sh : Nat → Option (Bool × Bool)) : Bool := match r.solo with | true => r.ret | false => ((sh r.task).map (·.1)).getD false
/-- 취소 요청을 이미 받아 보았는가 -/
def CS.cn (r : CS) (sh : Nat → Option (Bool × Bool)) : Bool := match r.solo with | true => r.can | false => ((sh r.task).map (·.2)).getD false

def rtSh (r : CS) (sh : Nat → Option (Bool × Bool)) : Nat → Option (Bool × Bool) := match r.solo with
  | true => sh
  | false => fun t => if t = r.task then (sh t).map (fun p => (true, p.2)) else sh t
def cxSh (r : CS) (sh : Nat → Option (Bool × Bool)) : Nat → Option (Bool × Bool) := match r.solo with
  | true => sh
  | false => fun t => if t = r.task then (sh t).map (fun _ => (false, true)) else sh t

/-- 결과를 돌려준 뒤의 세상 (스레드가 하나면 그대로이다) -/
def CW.rtS {C : RSpec} {G : Type} (W : CW C G) (r : CS) : CW C G := { W with sh := rtSh r W.sh }
/-- 취소 요청을 받은 뒤의 세상 -/
def CW.cxS {C : RSpec} {G : Type} (W : CW C G) (r : CS) : CW C G := { W with sh := cxSh r W.sh }

/-- 호출의 상태와 태스크의 상태 -/
def StR (r : CS) (sh : Nat → Option (Bool × Bool)) (st : TaskState) : Prop := if r.rt sh then st = .RESOLVED else if r.cn sh then st = .CANCEL_DELIVERED else st = .STARTED ∨ st = .PENDING_CANCEL

theorem StR.ne {r : CS} {sh} {st : TaskState} (h : StR r sh st) : st ≠ .INITIAL := by
  unfold StR at h; rintro rfl; split at h <;> (try split at h) <;> simp at h

/-- 전해질 취소 요청이 있다 -/
def Pend {C : RSpec} {G : Type} (r : CS) (W : CW C G) : Prop := r.rt W.sh = false ∧ r.cn W.sh = false ∧ W.V.cq r.task = true

theorem StR.pend {C : RSpec} {G : Type} {W : CW C G} {r : CS} {st : TaskState} (h : StR r W.sh st) (h1 : CqOk st (W.V.cq r.task)) : st = .PENDING_CANCEL ↔ Pend r W := by
  unfold StR Pend at *
  constructor
  · rintro rfl
    refine ⟨?_, ?_, h1.1 rfl⟩
    · cases hr : r.rt W.sh with
      | false => rfl
      | true => rw [hr] at h; simp at h
    · cases hr : r.cn W.sh with
      | false => rfl
      | true => rw [hr] at h; simp at h
  · rintro ⟨h2, h3, h4⟩
    rw [h2, h3] at h
    rcases (by simpa using h) with rfl | rfl
    · have := h1.2 (.inr rfl); rw [h4] at this; cases this
    · rfl

/-- 호출 `r`의 태스크와 스레드의 자리 -/
structure TkOk (r : CS) (sh : Nat → Option (Bool × Bool)) (tk : TaskObj) (th : ThreadObj) : Prop where
  callee : tk.callee = r.ex.core
  ft : tk.ft = r.ex.ft
  canon : tk.canon = r.ex.canon
  args : tk.args = []
  res : tk.resolver = .exported (r.task + 1)
  st : StR r sh tk.state
  thread : tk.thread = some (r.task + 2)
  task : th.task = r.task
  idx : ∃ i, th.index = some i
  sto : th.storage = r.sto
  run : th.status = .running
  ready : th.ready = none
  canc : th.cancellable = false
  so : r.solo = (sh r.task).isNone
  sd : side th = r.me.isSome

/-- 기다려도 되는 태스크의 메모 -/
theorem TkOk.sy {G : Type} {K : Contracts} {r : CS} {sh tk th} (h : TkOk r sh tk th) (h1 : r.ex.ft.async_ = true ∨ K.syn) (g : G) (k : WK) {th' : ThreadObj} (hi : th'.index = th.index)
    (hr : ∀ rdy, Sy.on (⟨g, r, k⟩ : WT G) = some rdy → th'.ready = some rdy) : SyOk K (sh r.task).isNone (⟨g, r, k⟩ : WT G) tk th' := by
  refine ⟨?_, fun rdy h2 => ⟨hr rdy h2, by obtain ⟨i, h3⟩ := h.idx; rw [hi, h3]; simp⟩⟩
  rw [h.ft, ← h.so]
  cases ha : r.ex.ft.async_ with
  | true => exact .inl rfl
  | false =>
    refine .inr ⟨h1.resolve_left (by rw [ha]; simp), ?_⟩
    show (!r.ex.ft.async_ && !(r.solo && r.ret)) = true ∨ _
    rw [ha]
    cases hs : r.solo with
    | false => exact .inl (by simp)
    | true =>
      cases hr : r.ret with
      | false => exact .inl (by simp)
      | true => refine .inr ⟨rfl, ?_⟩; have := h.st; unfold StR CS.rt at this; rw [hs] at this; simpa [hr] using this

theorem shS_rt {E : Env0} {G : Type} [Sy G] {W : CW E.C G} {r : CS} (h : r.solo = (W.sh r.task).isNone) : W.shS r.task (fun p => (true, p.2)) = W.rtS r := by
  unfold CW.rtS rtSh
  split
  · rename_i h1; rw [h1] at h; exact CW.shS_none (by simpa using h.symm) _
  · rfl
theorem shS_cx {E : Env0} {G : Type} [Sy G] {W : CW E.C G} {r : CS} (h : r.solo = (W.sh r.task).isNone) : W.shS r.task (fun _ => (false, true)) = W.cxS r := by
  unfold CW.cxS cxSh
  split
  · rename_i h1; rw [h1] at h; exact CW.shS_none (by simpa using h.symm) _
  · rfl

theorem rtS_rt {r : CS} {sh} (h : r.solo = (sh r.task).isNone) : ({ r with ret := true } : CS).rt (rtSh r sh) = true ∧ r.solo = (rtSh r sh r.task).isNone := by
  obtain ⟨task, ex, ret, sto, can, me, solo⟩ := r
  cases solo
  · dsimp only at h
    cases h1 : sh task with
    | none => rw [h1] at h; cases h
    | some p => simp [CS.rt, rtSh, h1]
  · exact ⟨rfl, h⟩
theorem cxS_cn {r : CS} {sh} (h : r.solo = (sh r.task).isNone) : ({ r with can := true } : CS).cn (cxSh r sh) = true ∧ (r.rt sh = false → ({ r with can := true } : CS).rt (cxSh r sh) = false) ∧ r.solo = (cxSh r sh r.task).isNone := by
  obtain ⟨task, ex, ret, sto, can, me, solo⟩ := r
  cases solo
  · dsimp only at h
    cases h1 : sh task with
    | none => rw [h1] at h; cases h
    | some p => simp [CS.cn, CS.rt, cxSh, h1]
  · exact ⟨rfl, id, h⟩

/-- 스레드가 하나뿐이면 세상이 그대로이다 -/
theorem CW.rtS_solo {C : RSpec} {G : Type} {W : CW C G} {r : CS} (h : r.solo = true) : W.rtS r = W := by unfold CW.rtS rtSh; rw [h]
theorem CW.cxS_solo {C : RSpec} {G : Type} {W : CW C G} {r : CS} (h : r.solo = true) : W.cxS r = W := by unfold CW.cxS cxSh; rw [h]
theorem CS.rt_solo {r : CS} {sh} (h : r.solo = true) : r.rt sh = r.ret := by unfold CS.rt; rw [h]
theorem CS.cn_solo {r : CS} {sh} (h : r.solo = true) : r.cn sh = r.can := by unfold CS.cn; rw [h]

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {W W' : CW E.C G} {r : CS} {tk tk' : TaskObj} {th th' : ThreadObj} {a : Nat} {wd : Wd E.C (Memo E.C G)}

/-- 나눠 쓰는 태스크의 상태는 세상의 `sh`가 말한다 -/
theorem StR.of (h : Wk (K := K) a tk th W wd) (h1 : r.solo = (W.sh r.task).isNone) (h2 : th.task = r.task) (h3 : r.solo = true → StR r W.sh tk.state) : StR r W.sh tk.state := by
  cases h4 : r.solo with
  | true => exact h3 h4
  | false =>
    cases h5 : W.sh r.task with
    | none => rw [h4, h5] at h1; cases h1
    | some p =>
      have := (h.shs (b := p.1) (c := p.2) (by rw [h2]; exact h5)).1
      unfold StR CS.rt CS.cn; rw [h4]; simp only [h5]
      exact this

/-- 기다리거나 바깥 차례인 동안 태스크가 바뀌었다 -/
theorem TkOk.wait (h : TkOk r W.sh tk th) (h1 : TkCh (W.sh r.task).isNone tk tk') (h2 : (W'.sh r.task).isNone = (W.sh r.task).isNone) (h3 : Wk (K := K) a tk' th' W' wd) (h4 : th'.task = th.task) : TkOk r W'.sh tk' th := by
  have hso : r.solo = (W'.sh r.task).isNone := h.so.trans h2.symm
  have h5 : StR r W'.sh tk'.state := StR.of h3 hso (h4.trans h.task) fun h6 => by
    rw [← h.so, h6] at h1
    obtain ⟨st, h7, rfl⟩ : ∃ st, StCh tk.state st ∧ tk' = _ := h1
    have h8 := h.st
    unfold StR CS.rt CS.cn at h8 ⊢
    rw [h6] at h8 ⊢
    dsimp only at h8 ⊢
    rcases h7 with rfl | ⟨rfl, h7⟩
    · exact h8
    · split at h8
      · rw [h8] at h7; simp at h7
      · split at h8
        · rw [h8] at h7; simp at h7
        · rename_i h9 h10; rw [if_neg h9, if_neg h10]; exact .inr rfl
  have h6 : ∃ st res, tk' = { tk with state := st, result := res } := by
    unfold TkCh at h1; split at h1
    · obtain ⟨st, -, h1⟩ := h1; exact ⟨st, tk.result, h1⟩
    · exact h1
  obtain ⟨st, res, rfl⟩ := h6
  exact ⟨h.callee, h.ft, h.canon, h.args, h.res, h5, h.thread, h.task, h.idx, h.sto, h.run, h.ready, h.canc, hso, h.sd⟩

theorem TkOk.turn (h : TkOk r W.sh tk th) (h2 : (W'.sh th.task).isNone = (W.sh th.task).isNone) (h3 : Wk (K := K) a tk th' W' wd) (h4 : th'.task = th.task) : TkOk r W'.sh tk th :=
  h.wait (.refl _ _) (by rw [← h.task]; exact h2) h3 h4

/-- 취소 요청이 전해졌다 -/
theorem TkOk.cxl (h : TkOk r W.sh tk th) (h1 : r.rt W.sh = false) : TkOk { r with can := true } (cxSh r W.sh) { tk with state := .CANCEL_DELIVERED } th := by
  obtain ⟨h2, h3, h4⟩ := cxS_cn h.so
  exact ⟨h.callee, h.ft, h.canon, h.args, h.res, by unfold StR; rw [h2, h3 h1]; simp, h.thread, h.task, h.idx, h.sto, h.run, h.ready, h.canc, h4, h.sd⟩

/-- 결과를 돌려주었다 -/
theorem TkOk.ret (h : TkOk r W.sh tk th) (h2 : (W'.sh th.task).isNone = (W.sh th.task).isNone) {res} : TkOk { r with ret := true } (rtSh r W'.sh) { tk with result := res, state := .RESOLVED } th := by
  obtain ⟨h3, h4⟩ := rtS_rt (r := r) (sh := W'.sh) (by rw [h.so, ← h.task, h2])
  exact ⟨h.callee, h.ft, h.canon, h.args, h.res, by unfold StR; rw [h3]; simp, h.thread, h.task, h.idx, h.sto, h.run, h.ready, h.canc, h4, h.sd⟩
end

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

/-- 호출 `r`이 돌고 있다 -/
def On (r : CS) (W : CW E.C (WT G)) (d : Bool) (wd : Wd E.C (Memo E.C (WT G))) : Prop :=
  ∃ tk th hs L, wd = ⟨.up W.w, hs, L, d, none⟩ ∧ TkOk r W.sh tk th ∧ Wk (K := K) r.a tk th W wd

/-- 코어 함수 `t`(export 이름이나 함수 주소)를 인자 `vs`로 부른다. 돌아오면 `Post`이다. -/
def CoreT (t : String ⊕ Nat) (vs : List val) (r : CS) (W : CW E.C (WT G)) (s : store) (Post : List val → CS → CW E.C (WT G) → store → Prop) : Prop :=
  ∀ d wd, On E K r W d wd → StOk E s → CallF E (stdS E K I) (SX E (stdS E K I)) t r.a r.ex.canon vs
    (fun vs' wd' s' => ∃ r' W' d', (d' = true → d = true) ∧ On E K r' W' d' wd' ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ StOk E s' ∧ Post vs' r' W' s') wd s

/-- 코어 export `nm`을 부른다 -/
abbrev CoreC (nm : String) (vs : List val) (r : CS) (W : CW E.C (WT G)) (s : store) (Post : List val → CS → CW E.C (WT G) → store → Prop) : Prop := CoreT E K I (.inl nm) vs r W s Post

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
  r.rt W.sh = false ∧ W.V.nb r.task = 0 ∧ E.C.ok W.w (.ret (r.task + 1) res) ∧ Trn E K { W with w := E.C.next W.w (.ret (r.task + 1) res) } s fun W' s' => Q (W'.rtS r) s'

/-- 스레드가 끝나도 된다: 결과를 돌려주었거나, 태스크의 다른 스레드가 남아 있다 -/
def Dn (r : CS) (W : CW E.C (WT G)) : Prop := match r.solo with
  | true => r.ret = true
  | false => r.rt W.sh = true ∨ ((r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ o g r' k, W.L o = some ⟨g, r', k⟩ ∧ r'.task = r.task)

/-- 콜백이 돌려준 값 `p`대로 끝나거나 기다린다 -/
def After (r : CS) (W : CW E.C (WT G)) (s : store) (p : Nat) : Prop :=
  match p % 16 with
  | 0 => Dn E K r W ∧ I (fin E r.ex W) s
  | 1 => (Pend r W → ∃ g, I { W.cxS r with L := upd W.L (r.task + 2) (some ⟨g, { r with can := true }, .cxl⟩) } s) ∧
    (¬ Pend r W → ∃ g, I { W with ex := none, L := upd W.L (r.task + 2) (some ⟨g, r, .yield⟩) } s)
  | 2 => (Pend r W → ∃ g, I { W.cxS r with L := upd W.L (r.task + 2) (some ⟨g, { r with can := true }, .cxl⟩) } s) ∧
    (¬ Pend r W → ∃ g ws es n, W.V.hd (p / 16) = some ws ∧ W.V.ob ws = some (.wset es n) ∧
      I { W with ex := none, L := upd W.L (r.task + 2) (some ⟨g, r, .set ws⟩), V := { W.V with ob := upd W.V.ob ws (some (.wset es (n + 1))) } } s)
  | _ => False

variable {E K} in
theorem Dn.one {r : CS} {W : CW E.C (WT G)} (h : r.ret = true) (hs : r.solo = true := by rfl) : Dn E K r W := by unfold Dn; rw [hs]; exact h

variable {E K} in
theorem Dn.of {r : CS} {W : CW E.C (WT G)} (h : r.rt W.sh = true) : Dn E K r W := by
  unfold Dn; split
  · rename_i h1; unfold CS.rt at h; rw [h1] at h; exact h
  · exact .inl h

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
  ∀ W s g r k, I W s → W.L (r.task + 2) = some ⟨g, r, k⟩ → r.ex = e → r.me = none →
    let W1 : CW E.C (WT G) := { W with L := upd W.L (r.task + 2) none, ex := some (r.task + 2) }
    let Go1 (r : CS) (W1 : CW E.C (WT G)) (ev : Nat × Nat × Nat) (V : HV) : Prop := ∀ vs, CarriesAll (Ev3 ev) vs →
      CoreC E K I cb vs r { W1 with V := V } s fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E K I r' W' s' p
    let Go := Go1 r W1
    match k with
    | .core | .enter .. | .thr | .on _ => True
    | .cxl => Go1 r { W with L := upd W.L (r.task + 2) none } (EventCode.TASK_CANCELLED, 0, 0) W.V
    | .yield => W.ex = none → (Pend r W → Go1 { r with can := true } (W1.cxS r) (EventCode.TASK_CANCELLED, 0, 0) W.V) ∧ (¬ Pend r W → Go (EventCode.NONE, 0, 0) W.V)
    | .set ws => W.ex = none → ∃ es n, W.V.ob ws = some (.wset es n) ∧
        let V : HV := { W.V with ob := upd W.V.ob ws (some (.wset es (n - 1))) }
        (Pend r W → Go1 { r with can := true } (W1.cxS r) (EventCode.TASK_CANCELLED, 0, 0) V) ∧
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
            | some _ => ∃ p, rs = [p] ∧ After E K I r' W' s' p
            | none => Dn E K r' W' ∧ I (fin E e W') s')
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
  ∀ W s g r args, I W s → W.L (r.task + 2) = some ⟨g, r, .enter nm args⟩ → r.ex = e → r.me = none → r.solo = true → r.ret = false → W.V.cq r.task = true →
    CxlOk E K r.task { W with L := upd W.L (r.task + 2) none, V := { W.V with nw := W.V.nw - 1 } } s fun W s => I { W with V := W.V.clr r.task (Val.endsList args) } s

/-- 줄을 섰던 호출이 들어온다 -/
def EntOk (nm : String) (e : Export) : Prop :=
  ∀ W s g r args, I W s → W.L (r.task + 2) = some ⟨g, r, .enter nm args⟩ → r.ex = e → r.me = none → r.solo = true → r.ret = false → W.V.cq r.task = false → W.V.bp ≤ 0 → (NeedEx e = true → W.ex = none) →
    EnterOk E K I r args { W with L := upd W.L (r.task + 2) none, V := { W.V with nw := W.V.nw - 1 } } s

end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))}

theorem o_core (hX : (SX E (stdS E K I)).Le X) (h : On E K r W d wd) (hs0 : StOk E s) {nm : String} {args : List (CoreValType × Nat)} {Post : List val → CS → CW E.C (WT G) → store → Prop} {f : List Nat → Prog β}
    (hc : ∀ vs, CarriesAll args vs → CoreC E K I nm vs r W s Post)
    (hk : ∀ vs' r' W' d' wd' s' rs, (d' = true → d = true) → On E K r' W' d' wd' → r'.task = r.task → r'.ex = r.ex → r'.me = r.me → StOk E s' → Post vs' r' W' s' → coreResults vs' = some rs → TWP E (stdS E K I) X An Go r.ex.canon r.a (f rs) Q wd' s') :
    TWP E (stdS E K I) X An Go r.ex.canon r.a ((callCore nm args).bind f) Q wd s := by
  have hfr : wd.fr = none := by obtain ⟨_, _, _, _, rfl, -⟩ := h; rfl
  refine ⟨hfr, rfl, fun vs hv => X.monoCa ?_ (hX.2.1 _ _ _ _ _ _ _ (SX_fold.2.1 _ _ _ _ _ _ _ (hc vs hv d wd h hs0)))⟩
  rintro vs' wd' s' ⟨r', W', d', h0, h1, h2, h3, h3', h4, h5⟩ rs hrs
  exact hk _ _ _ _ _ _ _ h0 h1 h2 h3 h3' h4 h5 hrs

/-- 결과를 돌려준다 (`Task.return_`) -/
theorem o_return {r : CS} {hs L} {tk th} (h : Wk (K := K) r.a tk th W ⟨.up W.w, hs, L, d, none⟩) (ht : TkOk r W.sh tk th) {res : List Val} {Q' : CW E.C (WT G) → store → Prop}
    (h1 : RetOk E K r res W s Q') {f : Unit → Prog β}
    (hk : ∀ W' s' wd', Q' W' s' → StOk E s' → On E K { r with ret := true } W' d wd' → ({ r with ret := true } : CS).rt W'.sh = true → TWP E (stdS E K I) X An Go cn r.a (f ()) Q wd' s') :
    TWP E (stdS E K I) X An Go cn r.a ((taskReturn r.task res).bind f) Q ⟨.up W.w, hs, L, d, none⟩ s := by
  obtain ⟨h2, h3, h4, P, h5, h6, h7⟩ := h1
  have et := ht.task
  rw [← et] at h3 ⊢
  unfold taskReturn
  refine twp_bind _ (w_getTask h fun k e1 e2 => ?_)
  have hst : tk.state ≠ .RESOLVED := by have := ht.st; unfold StR at this; rw [h2] at this; intro e; rw [e] at this; split at this <;> (try split at this) <;> simp_all
  refine trap_if (by simp [hst]) (trap_if (by dsimp only; rw [e2, h3]; simp) ?_)
  unfold taskOnResolve
  refine twp_bind _ (w_getTask h fun k' e1' _ => ?_)
  refine w_tk (f := fun t => { t with result := some (some res) }) h (fun _ _ => rfl) fun hs1 h8 => ?_
  dsimp only
  rw [ht.res]
  dsimp only
  refine r_emit h8.run (step_ok (.inr h4) (by simp) (by simp) (by simp)) fun h9 => ?_
  rw [← bind_ret (outsideTurn _)]
  refine w_turn (tk := { tk with result := some (some res) }) (th := th) ⟨h9, h8.slt, h8.st, h8.nt, h8.cal, h8.sd, h8.sn⟩ h6 h5 fun W' L' hs' s' g1 g2 _ gs g3 => ?_
  show TWP E _ X _ _ _ _ (Abi.modTask th.task fun t => { t with state := .RESOLVED }) _ _ s'
  rw [← bind_ret (Abi.modTask _ _)]
  refine w_tkS (f := fun t => { t with state := .RESOLVED }) g3 (fun _ _ => rfl) (fun p => (true, p.2)) (.inr ⟨rfl, fun _ => rfl, fun _ _ _ => by simp [ShOk]⟩) (fun hs2 h10 => ?_) (.inr (.inl rfl))
  rw [et, shS_rt (by rw [ht.so, ← et]; exact gs.symm)] at h10
  exact hk (W'.rtS r) s' _ (h7 _ _ g1) g2 ⟨{ tk with result := some (some res), state := .RESOLVED }, th, hs2, L', rfl, ht.ret gs, h10⟩ (rtS_rt (by rw [ht.so, ← et]; exact gs.symm)).1


/-! ## 도는 스레드의 짧은 걸음 -/

theorem Wk.sk {tk th} {W' : CW E.C (WT G)} {q hs hs' L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (h1 : Run E K a W' ⟨q, hs', L, d, none⟩) (h2 : SK hs hs') (hsh : W'.sh = W.sh := by rfl) (hsd : W'.sd = W.sd := by rfl) :
    Wk (K := K) a tk th W' ⟨q, hs', L, d, none⟩ := by
  obtain ⟨g, hg⟩ := h.run.base.tab
  exact ⟨h1, h.slt.sk h2.toSK0 (.of h2 hg) id id id, h.st, h.nt, h.cal, by rw [hsh]; exact h.sd, by rw [hsd]; exact h.sn⟩

theorem w_ex {tk th q hs L a} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (e : Option Nat) {f : HState → HState} (hf : ∀ hs, f hs = { hs with exclusive := e }) {k : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a tk th { W with ex := e } ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((Abi.modify f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la
  dsimp only at hb hs1 hla
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨n, O⟩ := hs1.own hb.rel hg
  have O' := O.setEx e
  have := hb.own hla hs1 h.nt h.sd O' (fun _ _ _ h => h) rfl rfl rfl (fun _ h => h) (f := id) .same
  rw [CW.shS_id] at this
  refine t_modify (fun _ => keep_same (by rw [hf])) ?_
  rw [hf]
  exact h1 _ ⟨⟨h.run.q, rfl, this.1, hla, ⟨th, O'.thr, h.st⟩⟩, (this.2 (fun j hj => by rw [← hg.get]; exact hs1.idx j hj)).nb, h.st, h.nt, h.cal, h.sd, h.sn⟩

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
  ∀ r' W' d' wd' s' p, On E K r' W' d' wd' → r'.task = r.task → r'.ex = r.ex → r'.me = none → (d' = true → d = true) → StOk E s' → After E K I r' W' s' p → Go (.callbackLoop r.task p) wd' s'

theorem o_exit (hm : r.me = none) (h : On E K r W d wd) (hs0 : StOk E s) (hr : Dn E K r W) {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D r.task) (h1 : I (fin E r.ex W) s) :
    TWP E (stdS E K I) X An Go cn (r.task + 2) (exitImplicitThread r.task) (fun _ => Exit E (stdS E K I) (r.task + 2) D) wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  rw [CS.a_main hm] at hw
  obtain ⟨i, hi⟩ := ht.idx
  have e := ht.task
  rw [← e] at hD ⊢
  refine w_exit (by rw [e]; exact hw) hs0 (by rw [ht.thread, e]) hi (by rw [ht.res]; simp) (fun ha => ?_) hD ?_
  · have h2 := ht.st
    have h3 : r.rt W.sh = true ∨ (K.syn ∧ W.sh th.task ≠ none) := by
      unfold Dn at hr
      split at hr
      · rename_i h4; unfold CS.rt; rw [h4]; exact .inl hr
      · rename_i h5
        rcases hr with h4 | ⟨h4, -⟩
        · exact .inl h4
        · refine .inr ⟨h4.resolve_left (by rw [← ht.ft, ha]; simp), fun h6 => ?_⟩
          have := ht.so; rw [h5, ← e, h6] at this; cases this
    refine h3.imp_left fun h3 => ?_
    unfold StR at h2; rw [h3] at h2; simpa using h2
  have : (tk.ft.async_ && HState.needsExclusive tk) = Exc r.ex := by unfold Exc HState.needsExclusive; rw [ht.ft, ht.canon]
  rw [this]; exact h1

/-- 사건을 받아 콜백을 부른다 -/
theorem cb_call (hm : r.me = none) (hX : (SX E (stdS E K I)).Le X) {cb : String} (hG : Next (I := I) (K := K) r d Go) {d' : Bool} (hd : d' = true → d = true) (h : On E K r W d' wd) (hs0 : StOk E s) {ev : Nat × Nat × Nat}
    (hc : ∀ vs, CarriesAll (Ev3 ev) vs → CoreC E K I cb vs r W s fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E K I r' W' s' p) {Q : Unit → SP E.C (Memo E.C (WT G))} :
    TWP E (stdS E K I) X An Go r.ex.canon (r.task + 2) ((callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop r.task p) | _ => .trap) Q wd s := by
  rw [← CS.a_main hm]
  refine o_core hX h hs0 hc ?_
  intro vs' r' W' d2 wd' s' rs h0 h1 h2 h3 h3' h4 h5 h6
  obtain ⟨p, rfl, h7⟩ := h5 rs h6
  exact hG _ _ _ _ _ _ h1 h2 h3 (h3'.trans hm) (fun h => hd (h0 h)) h4 h7

theorem cb_body (hm : r.me = none) (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).Le X) {cb : String} (hcb : r.ex.canon.callback = some cb) (ha : r.ex.ft.async_ = true) (hC : CbOk E K I cb r.ex) (hG : Next (I := I) (K := K) r d Go)
    (h : On E K r W d wd) (hs0 : StOk E s) {p : Nat} (hA : After E K I r W s p) {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D r.task) :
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
    exact o_exit hm h hs0 hA.1 hD hA.2
  · rw [if_neg h0]
    obtain ⟨tk, th, hs', L', e, ht, hw⟩ := h
    cases e
    rw [CS.a_main hm] at hw
    have et := ht.task
    have hrun := ht.run; have hrdy := ht.ready
    have hcf : th.cancellable = false := ht.canc
    have ec : ({ th with cancellable := false } : ThreadObj) = th := by cases th; simp only at hcf; subst hcf; rfl
    have hidx : side th = true → th.index ≠ none := fun _ => by obtain ⟨i, hi⟩ := ht.idx; rw [hi]; simp
    obtain ⟨task, ex, ret, sto, can, me, solo⟩ := r
    dsimp only at *
    subst et hm
    -- 콜백을 부르는 데서부터
    have call : ∀ {W3 : CW E.C (WT G)} {hs3 L3 s3 d3} {ev : Nat × Nat × Nat} {tk3 : TaskObj} {can' : Bool}, TkOk ⟨th.task, ex, ret, sto, can', none, solo⟩ W3.sh tk3 th → (d3 = true → d = true) → StOk E s3 →
        Wk (K := K) (th.task + 2) tk3 th W3 ⟨.up W3.w, hs3, L3, d3, none⟩ →
        (∀ vs, CarriesAll (Ev3 ev) vs → CoreC E K I cb vs ⟨th.task, ex, ret, sto, can', none, solo⟩ W3 s3 fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E K I r' W' s' p) →
        TWP E (stdS E K I) X An Go ex.canon (th.task + 2) (
          (need tk.canon.callback).bind fun cb => (callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop th.task p) | _ => .trap)
          (fun (_ : Unit) => Exit E (stdS E K I) (th.task + 2) D) ⟨.up W3.w, hs3, L3, d3, none⟩ s3 := by
      intro W3 hs3 L3 s3 d3 ev tk3 can' ht3 hd3 hs03 h5 hgo
      rw [show tk.canon.callback = some cb by rw [ht.canon]; exact hcb]
      exact cb_call (r := ⟨th.task, ex, ret, sto, can', none, solo⟩) rfl hX hG hd3 ⟨tk3, th, _, _, rfl, ht3, h5⟩ hs03 hgo
    have tail : ∀ {W3 : CW E.C (WT G)} {hs3 L3 s3 d3} {ev : Nat × Nat × Nat} {tk3 : TaskObj} {can' : Bool}, TkOk ⟨th.task, ex, ret, sto, can', none, solo⟩ W3.sh tk3 th → (d3 = true → d = true) → StOk E s3 →
        Wk (K := K) (th.task + 2) tk3 { th with cancellable := true } W3 ⟨.up W3.w, hs3, L3, d3, none⟩ →
        (∀ vs, CarriesAll (Ev3 ev) vs → CoreC E K I cb vs ⟨th.task, ex, ret, sto, can', none, solo⟩ { W3 with ex := some (th.task + 2) } s3 fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E K I r' W' s' p) →
        TWP E (stdS E K I) X An Go ex.canon (th.task + 2) ((Abi.modThread (th.task + 2) fun x => { x with cancellable := false }).bind fun _ => (Abi.modify fun s => { s with exclusive := some (th.task + 2) }).bind fun _ =>
          (need tk.canon.callback).bind fun cb => (callCore cb [(.i32, ev.1), (.i32, ev.2.1), (.i32, ev.2.2)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop th.task p) | _ => .trap)
          (fun (_ : Unit) => Exit E (stdS E K I) (th.task + 2) D) ⟨.up W3.w, hs3, L3, d3, none⟩ s3 := by
      intro W3 hs3 L3 s3 d3 ev tk3 can' ht3 hd3 hs03 h3 hgo
      refine w_th h3 rfl rfl rfl rfl fun hs4 h4 => w_ex h4 (some (th.task + 2)) (fun _ => rfl) fun hs5 h5 => call (W3 := { W3 with ex := some (th.task + 2) }) ht3 hd3 hs03 ?_ hgo
      have h5 : Wk (K := K) (th.task + 2) tk3 { th with cancellable := false } { W3 with ex := some (th.task + 2) } ⟨.up W3.w, hs5, L3, d3, none⟩ := h5
      rw [ec] at h5; exact h5
    have hfa : tk.ft.async_ = true := by rw [ht.ft]; exact ha
    have htt := ht.thread
    have ofa : ex.ft.async_ = true ∨ K.syn := .inl ha
    have cq : ∀ {W' : CW E.C (WT G)} {hs' L' d'} {tk' : TaskObj} {th' : ThreadObj}, Wk (K := K) (th.task + 2) tk' th' W' ⟨.up W'.w, hs', L', d', none⟩ → th'.task = th.task → StR ⟨th.task, ex, ret, sto, can, none, solo⟩ W'.sh tk'.state →
        (tk'.state = .PENDING_CANCEL ↔ Pend ⟨th.task, ex, ret, sto, can, none, solo⟩ W') := by
      intro W' hs' L' d' tk' th' h1 h2 h3
      obtain ⟨k, h4⟩ := h1.slt.tsk
      have := h1.run.base.rel.cq _ _ h4
      dsimp only at this
      rw [h2] at this
      exact h3.pend this
    have hq := cq hw rfl ht.st
    refine w_getTask hw fun k _ _ => t_self ?_
    -- 바로 전해지는 취소
    have now : tk.state = .PENDING_CANCEL → (∃ g, I { W.cxS ⟨th.task, ex, ret, sto, can, none, solo⟩ with L := upd W.L (th.task + 2) (some ⟨g, ⟨th.task, ex, ret, sto, true, none, solo⟩, .cxl⟩) } s) → ∀ {F : Bool → Prog Unit}, F true = ((need tk.canon.callback).bind fun cb => (callCore cb [(.i32, EventCode.TASK_CANCELLED), (.i32, 0), (.i32, 0)]).bind fun rs => match rs with | [p] => .goto (.callbackLoop th.task p) | _ => .trap) →
        TWP E (stdS E K I) X An Go ex.canon (th.task + 2) ((deliverPendingCancel th.task).bind F)
          (fun (_ : Unit) => Exit E (stdS E K I) (th.task + 2) D) ⟨.up W.w, hs, L, d, none⟩ s := by
      rintro h1 ⟨g, h2⟩ F hF
      refine w_deliver1 hw h1 fun hs1 h3 => ?_
      rw [hF]
      have h3 : Wk (K := K) (th.task + 2) { tk with state := .CANCEL_DELIVERED } th (W.shS (⟨th.task, ex, ret, sto, can, none, solo⟩ : CS).task fun _ => (false, true)) ⟨.up W.w, hs1, L, d, none⟩ := h3
      rw [shS_cx ht.so] at h3
      have hla : W.L (th.task + 2) = none := by have := h3.run.base.gs (th.task + 2); rw [h3.run.la] at this; exact this
      have h4 := hC _ s g ⟨th.task, ex, ret, sto, true, none, solo⟩ .cxl h2 (by simp [upd]) rfl rfl
      dsimp only at h4
      rw [upd_upd, show upd W.L (th.task + 2) none = W.L by funext j; simp only [upd]; split <;> simp_all] at h4
      exact call (W3 := W.cxS ⟨th.task, ex, ret, sto, can, none, solo⟩) (can' := true) (ht.cxl (hq.mp h1).1) id hs0 h3 h4
    -- 기다린 뒤에 전해진 취소
    have late : ∀ {W3 : CW E.C (WT G)} {hs3 L3 s3 d3} {tk3 : TaskObj} {γ : Type} {F : Bool → Prog γ} {An' : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Qx : γ → SP E.C (Memo E.C (WT G))}, TkOk ⟨th.task, ex, ret, sto, can, none, solo⟩ W3.sh tk3 th → tk3.state = .PENDING_CANCEL → (d3 = true → d = true) → StOk E s3 →
        Wk (K := K) (th.task + 2) tk3 { th with cancellable := true } W3 ⟨.up W3.w, hs3, L3, d3, none⟩ →
        (∀ hs4, Wk (K := K) (th.task + 2) { tk3 with state := .CANCEL_DELIVERED } { th with cancellable := true } (W3.cxS ⟨th.task, ex, ret, sto, can, none, solo⟩) ⟨.up W3.w, hs4, L3, d3, none⟩ →
          TkOk ⟨th.task, ex, ret, sto, true, none, solo⟩ (W3.cxS ⟨th.task, ex, ret, sto, can, none, solo⟩).sh { tk3 with state := .CANCEL_DELIVERED } th →
          TWP E (stdS E K I) X An' Go ex.canon (th.task + 2) (F true) Qx ⟨.up W3.w, hs4, L3, d3, none⟩ s3) →
        TWP E (stdS E K I) X An' Go ex.canon (th.task + 2) ((deliverPendingCancel th.task).bind F) Qx ⟨.up W3.w, hs3, L3, d3, none⟩ s3 := by
      intro W3 hs3 L3 s3 d3 tk3 γ F An' Qx ht3 h1 hd3 hs03 h3 hk
      refine w_deliver1 (th := { th with cancellable := true }) h3 h1 fun hs4 h4 => hk hs4 ?_ (ht3.cxl ((cq h3 rfl ht3.st).mp h1).1)
      have h4 : Wk (K := K) (th.task + 2) { tk3 with state := .CANCEL_DELIVERED } { th with cancellable := true } (W3.shS (⟨th.task, ex, ret, sto, can, none, solo⟩ : CS).task fun _ => (false, true)) ⟨.up W3.w, hs4, L3, d3, none⟩ := h4
      rw [shS_cx ht3.so] at h4; exact h4
    by_cases hc : p % 16 = 1
    · unfold After at hA; rw [hc] at hA
      by_cases hpc : tk.state = .PENDING_CANCEL
      · exact now hpc (hA.1 (hq.mp hpc)) rfl
      refine w_deliver hw hpc ?_
      simp only [Bool.false_eq_true, if_false]
      refine w_ex hw none (fun _ => rfl) fun hs1 h1 => w_th h1 rfl rfl rfl rfl fun hs2 h2 => ?_
      rw [if_pos hc]
      obtain ⟨g, hA⟩ := hA.2 fun h => hpc (hq.mpr h)
      refine w_wait h2 hs0 hrdy hrun htt hidx (g := ⟨g, ⟨th.task, ex, ret, sto, can, none, solo⟩, .yield⟩) (ht.sy ofa g .yield rfl fun _ h => h) hA fun W' L' hs' s' d' tk' hI hs0' hl hso hch hh hd h3 => ?_
      have ht' := ht.wait (W' := { W' with L := upd W'.L (th.task + 2) none }) (th' := { th with cancellable := true }) hch hso h3 rfl
      have hq' := cq h3 rfl ht'.st
      have hh := hh.resolve_right (fun h4 => ht.st.ne h4.1)
      have hex : W'.ex = none := by
        have := h3.run.base.ex; dsimp only at this
        simp only [Ready.holds, this] at hh; simpa using hh
      have hC := hC W' s' g ⟨th.task, ex, ret, sto, can, none, solo⟩ .yield hI hl rfl rfl hex
      by_cases hpc : tk'.state = .PENDING_CANCEL
      · refine late (W3 := { W' with L := upd W'.L (th.task + 2) none }) ht' hpc hd hs0' h3 fun hs3 h4 ht4 => ?_
        simp only [if_true]
        exact tail (W3 := ({ W' with L := upd W'.L (th.task + 2) none } : CW E.C (WT G)).cxS ⟨th.task, ex, ret, sto, can, none, solo⟩) (can' := true) ht4 hd hs0' h4 (hC.1 (hq'.mp hpc))
      · refine w_deliver (th := { th with cancellable := true }) h3 hpc ?_
        simp only [Bool.false_eq_true, if_false]
        exact tail (W3 := { W' with L := upd W'.L (th.task + 2) none }) (ev := (EventCode.NONE, 0, 0)) ht' hd hs0' h3 (hC.2 fun h => hpc (hq'.mpr h))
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
      refine w_wait h3 hs0 hrdy hrun htt hidx (g := ⟨g, ⟨th.task, ex, ret, sto, can, none, solo⟩, .set ws⟩) (ht.sy ofa g (.set ws) rfl fun _ h => h) hA fun W' L' hs' s' d' tk' hI hs0' hl hso hch hh hd h4 => ?_
      have ht' := ht.wait (W' := { W' with L := upd W'.L (th.task + 2) none }) (th' := { th with cancellable := true }) hch hso h4 rfl
      have hh := hh.resolve_right (fun h4 => ht.st.ne h4.1)
      have hex : W'.ex = none := by
        have := h4.run.base.ex; dsimp only at this
        simp only [Ready.holds, this, Bool.and_eq_true] at hh; simpa using hh.1
      obtain ⟨es', n', h5, h6, h6'⟩ := hC W' s' g ⟨th.task, ex, ret, sto, can, none, solo⟩ (.set ws) hI hl rfl rfl hex
      refine w_numw h4 h5 (n' := n' - 1) (by omega) fun hs5 h7 => ?_
      have hq' := cq h7 rfl ht'.st
      by_cases hpc : tk'.state = .PENDING_CANCEL
      · refine late (W3 := { W' with L := upd W'.L (th.task + 2) none, V := { W'.V with ob := upd W'.V.ob ws (some (.wset es' (n' - 1))) } }) ht' hpc hd hs0' h7 fun hs3 h8 ht4 => ?_
        simp only [if_true]
        exact tail (W3 := ({ W' with L := upd W'.L (th.task + 2) none, V := { W'.V with ob := upd W'.V.ob ws (some (.wset es' (n' - 1))) } } : CW E.C (WT G)).cxS ⟨th.task, ex, ret, sto, can, none, solo⟩) (can' := true) ht4 hd hs0' h8 (h6 (hq'.mp hpc))
      refine w_deliver (th := { th with cancellable := true }) h7 hpc ?_
      simp only [Bool.false_eq_true, if_false]
      rw [← bind_ret (wsetGetPendingEvent ws)]
      refine w_wget h7 (es := es') (n := n' - 1) (by simp [upd]) (h6' fun h => hpc (hq'.mpr h)) fun ev V' hs6 h8 h9 => ?_
      exact tail (W3 := { W' with L := upd W'.L (th.task + 2) none, V := V' }) ht' hd hs0' h9 h8


theorem Dk.mono {D D' : SP E.C (Memo E.C (WT G))} (h : ∀ w s, D w s → D' w s) {task : Nat} (h1 : Dk E K I D task) : Dk E K I D' task :=
  fun L W P hs s a1 a2 a3 a4 a5 a6 a7 a8 => h _ _ (h1 L W P hs s a1 a2 a3 a4 a5 a6 a7 a8)

/-- 콜백이 있는 export가 지키는 것 -/
structure CbE (E : Env0) (K : Contracts) (I : CW E.C (WT G) → store → Prop) (e : Export) : Prop where
  ft : e.ft.async_ = true
  cb : ∃ cb, e.canon.callback = some cb ∧ CbOk E K I cb e

variable (E K I) in
/-- 콜백 루프들의 뜻 -/
def loopS : Sem E.C (Memo E.C (WT G)) where
  B b a cn D w s := ∃ (r : CS) (W : CW E.C (WT G)) (d : Bool) (p : Nat), b = .callbackLoop r.task p ∧ a = r.task + 2 ∧ cn = r.ex.canon ∧ r.me = none ∧ CbE E K I r.ex ∧ On E K r W d w ∧ StOk E s ∧ After E K I r W s p ∧
    (d = true → Dk E K I D r.task)
  Ca _ _ _ _ _ _ _ := False
  Re _ _ _ _ _ _ := False
  monoB := by
    rintro b a cn D D' w s h ⟨r, W, d, p, h1, h2, h3, h3', h4, h5, h6, h7, h8⟩
    exact ⟨r, W, d, p, h1, h2, h3, h3', h4, h5, h6, h7, fun h9 => (h8 h9).mono h⟩
  monoCa := fun _ h => h
  monoRe := fun _ h => h

theorem loop_ok (hK : KOk.{0} E K) : (loopS E K I).Le (SX E (stdS E K I)) := by
  refine SX_coind ⟨?_, fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  rintro b a cn D w s ⟨r, W, d, p, rfl, rfl, rfl, h4', h4, h5, h6, h7, h8⟩
  obtain ⟨cb, h9, h10⟩ := h4.cb
  refine cb_body h4' hK ⟨fun _ _ _ _ _ _ h => Or.inr h, fun _ _ _ _ _ _ _ h => Or.inr h, fun _ _ _ _ _ _ h => Or.inr h⟩ h9 h4.ft h10 ?_ h5 h6 h7 h8
  intro r' W' d' wd' s' p' a1 a2 a3 a3' a4 a5 a6
  exact .inl ⟨r', W', d', p', by rw [a2], by rw [a2], by rw [a3], a3', by rw [a3]; exact h4, a1, a5, a6, fun a7 => by rw [a2]; exact h8 (a4 a7)⟩

/-- 콜백 뒤: 루프로 간다 -/
theorem to_loop (hm : r.me = none) (hK : KOk.{0} E K) (hC : CbE E K I r.ex) (h : On E K r W d wd) (hs0 : StOk E s) {p : Nat} (hA : After E K I r W s p) {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D r.task) :
    (SX E (stdS E K I)).B (.callbackLoop r.task p) (r.task + 2) r.ex.canon D wd s := (loop_ok hK).1 _ _ _ _ _ _ ⟨r, W, d, p, rfl, rfl, rfl, hm, hC, h, hs0, hA, hD⟩

end
end Jeongbon.Assemble.React
