import Jeongbon.Assemble.CompVerify

/-!
# ABI 기계의 프로그램 돌리기 (무신뢰, design.md 8.12의 3)

`HWP p Q q hs s`: 호스트 상태 `hs`, 저장소 `s`에서 ABI 프로그램 `p`를 돌리면 명세를 어기지 않고 `Q`에 닿는다.
프로그램의 모양대로 줄어드는 정의라서 `simp`로 계산한다. `hwp_sound`가 기계의 읽기 WP(`MW`)로 옮긴다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Abi

/-! ## 호스트 상태 -/

/-- 안쪽 호출을 하고 돌아온 호스트 상태: 있던 객체는 그대로이고 스레드 표의 쓰는 칸도 그대로이다 -/
structure Ext (used : List (Nat × Nat)) (hs hs' : HState) : Prop where
  len : hs.objs.length ≤ hs'.objs.length
  old : ∀ o, o < hs.objs.length → hs'.obj o = hs.obj o
  calm : Calm hs → Calm hs'
  tab : TOk hs.threads used → TOk hs'.threads used

theorem obj_new (hs : HState) (x : Obj) (o : Nat) : (hs.newObj x).2.obj o = if o = hs.objs.length then some x else hs.obj o := by
  simp only [HState.newObj, HState.obj, List.getElem?_append]
  by_cases h : o < hs.objs.length
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h]
    by_cases h1 : o = hs.objs.length
    · simp [h1]
    · rw [if_neg h1, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem obj_set (hs : HState) (k : Nat) (x : Obj) (o : Nat) (hk : k < hs.objs.length) :
    (hs.setObj k x).obj o = if o = k then some x else hs.obj o := by
  simp only [HState.setObj, HState.obj, List.getElem?_set]
  by_cases h : k = o
  · subst h; simp [hk]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem obj_lt {hs : HState} {o : Nat} {x : Obj} (h : hs.obj o = some x) : o < hs.objs.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-! ## 프로그램의 WP -/

section
variable (C : CompSpec) (K : Contracts)

def QOk (q : Ph C.A) : Prop := q ≠ .bad ∧ q ≠ .fresh ∧ q ≠ .boot

/-- `re`: `realloc`이 허락되는가. `cn`: 이 칸의 선택 사항. `me`: 지금 스레드 객체. -/
def HWP (re : Bool) (cn : Canon) (me : Nat) {α : Type} : Prog α → (α → Ph C.A → HState → store → Prop) → Ph C.A → HState → store → Prop
  | .ret a, Q, q, hs, s => Q a q hs s
  | .trap, _, q, _, _ => trapOk C q
  | .read a p n k, Q, q, hs, s => ∀ bs : List byte, bs.length = n → HostAccess s (.memRead a p bs false) s → HWP re cn me (k (bs.map byteNat)) Q q hs s
  | .write a p bs k, Q, q, hs, s => ∀ s', HostAccess s (.memWrite a p (bs.map byte.«%») false) s' → HWP re cn me k Q q hs s'
  | .size a k, Q, q, hs, s => ∀ n, HostAccess s (.memSize a n) s → HWP re cn me (k n) Q q hs s
  | .realloc o os al ns k, Q, q, hs, s => re = true ∧ Calm hs ∧ ∃ used : List (Nat × Nat), (used.length < 10 ∧ TOk hs.threads used) ∧
      ∃ f, cn.realloc = some f ∧ f ∈ K.names ∧
      let pt : CoreValType := if cn.cx.mem64 then .i64 else .i32
      ∀ vs, CarriesAll [(pt, o), (pt, os), (pt, al), (pt, ns)] vs → K.pre f (trapOk C q) s vs ∧
        ∀ s' vs', K.post f s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if cn.cx.mem64 then 64 else 32) ∧
          ∀ hs', Ext used hs hs' → HWP re cn me (k r) Q q hs' s'
  | .pick P k, Q, q, hs, s => ∀ n, P n → HWP re cn me (k n) Q q hs s
  | .get k, Q, q, hs, s => HWP re cn me (k hs) Q q hs s
  | .put hs' k, Q, q, hs, s => hs.objs.length ≤ hs'.objs.length ∧ HWP re cn me k Q q hs' s
  | .self k, Q, q, hs, s => HWP re cn me (k me) Q q hs s
  | .emit e k, Q, q, hs, s => C.step q e ≠ .bad ∧ HWP re cn me k Q (C.step q e) hs s
  | .turn _ k, Q, q, hs, s => Calm hs ∧ HWP re cn me k Q q hs s
  | .call nm args _ k, Q, q, hs, s => nm ∈ K.names ∧ k none = .trap ∧ ∀ vs, CarriesAll args vs → K.pre nm (trapOk C q) s vs ∧
      ∀ s' vs' rs, K.post nm s vs s' vs' → coreResults vs' = some rs → HWP re cn me (k (some rs)) Q q hs s'
  | _, _, _, _, _ => False
end

section
variable {C : CompSpec} {K : Contracts} {re : Bool} {cn : Canon} {me : Nat}

theorem hwp_mono {α : Type} {p : Prog α} {Q Q' : α → Ph C.A → HState → store → Prop} (h : ∀ a q hs s, Q a q hs s → Q' a q hs s) :
    ∀ {q hs s}, HWP C K re cn me p Q q hs s → HWP C K re cn me p Q' q hs s := by
  induction p with
  | ret a => exact h _ _ _ _
  | trap => exact id
  | read a p n k ih => exact fun h1 bs h2 h3 => ih _ (h1 bs h2 h3)
  | write a p bs k ih => exact fun h1 s' h2 => ih (h1 s' h2)
  | size a k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | realloc o os al ns k ih =>
    rintro q hs s ⟨h1, h2, used, h3, f, h4, h5, h6⟩
    refine ⟨h1, h2, used, h3, f, h4, h5, fun vs hv => ⟨(h6 vs hv).1, fun s' vs' hp => ?_⟩⟩
    obtain ⟨r, h7, h8, h9⟩ := (h6 vs hv).2 s' vs' hp
    exact ⟨r, h7, h8, fun hs' he => ih _ (h9 hs' he)⟩
  | pick P k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | get k ih => exact fun h1 => ih _ h1
  | put s k ih => exact fun h1 => ⟨h1.1, ih h1.2⟩
  | self k ih => exact fun h1 => ih _ h1
  | emit e k ih => exact fun h1 => ⟨h1.1, ih h1.2⟩
  | turn d k ih => exact fun h1 => ⟨h1.1, ih h1.2⟩
  | call nm args ml k ih => exact fun h1 => ⟨h1.1, h1.2.1, fun vs hv => ⟨(h1.2.2 vs hv).1, fun s' vs' rs h2 h3 => ih _ ((h1.2.2 vs hv).2 s' vs' rs h2 h3)⟩⟩
  | _ => exact fun h1 => h1.elim

theorem hwp_bind {α β : Type} {p : Prog α} {f : α → Prog β} {Q : β → Ph C.A → HState → store → Prop} :
    ∀ {q hs s}, HWP C K re cn me p (fun a => HWP C K re cn me (f a) Q) q hs s → HWP C K re cn me (p.bind f) Q q hs s := by
  induction p with
  | ret a => exact id
  | trap => exact id
  | read a p n k ih => exact fun h1 bs h2 h3 => ih _ (h1 bs h2 h3)
  | write a p bs k ih => exact fun h1 s' h2 => ih (h1 s' h2)
  | size a k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | realloc o os al ns k ih =>
    rintro q hs s ⟨h1, h2, used, h3, f, h4, h5, h6⟩
    refine ⟨h1, h2, used, h3, f, h4, h5, fun vs hv => ⟨(h6 vs hv).1, fun s' vs' hp => ?_⟩⟩
    obtain ⟨r, h7, h8, h9⟩ := (h6 vs hv).2 s' vs' hp
    exact ⟨r, h7, h8, fun hs' he => ih _ (h9 hs' he)⟩
  | pick P k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | get k ih => exact fun h1 => ih _ h1
  | put s k ih => exact fun h1 => ⟨h1.1, ih h1.2⟩
  | self k ih => exact fun h1 => ih _ h1
  | emit e k ih => exact fun h1 => ⟨h1.1, ih h1.2⟩
  | turn d k ih => exact fun h1 => ⟨h1.1, ih h1.2⟩
  | call nm args ml k ih => exact fun h1 => ⟨h1.1, by simp only [h1.2.1, Prog.bind], fun vs hv => ⟨(h1.2.2 vs hv).1, fun s' vs' rs h2 h3 => ih _ ((h1.2.2 vs hv).2 s' vs' rs h2 h3)⟩⟩
  | _ => exact fun h1 => h1.elim

end

/-! ## 기계의 한 걸음 -/

/-- 도는 칸의 프로그램이 낼 수 있는 걸음 (`MStep`에서 프로그램의 걸음만) -/
inductive Head (m : Mach) (a : Nat) (cn : Canon) : Prog Unit → Option Ev → Option CEvent → Mach → Prop
  | read {mem p n k} {bs : List byte} : bs.length = n → Head m a cn (.read mem p n k) (some (.access (m.tid a) (.memRead mem p bs false))) none (m.run a (k (bs.map byteNat)) cn)
  | write {mem p bs k} : Head m a cn (.write mem p bs k) (some (.access (m.tid a) (.memWrite mem p (bs.map byte.«%») false))) none (m.run a k cn)
  | size {mem k} {n : Nat} : Head m a cn (.size mem k) (some (.access (m.tid a) (.memSize mem n))) none (m.run a (k n) cn)
  | realloc {o os al ns k} : Head m a cn (.realloc o os al ns k) none none (m.run a ((reallocInvoke cn o os al ns).bind k) cn)
  | call {f xs ml k} {vs : List val} : CarriesAll xs vs → Head m a cn (.call f xs ml k) (some (.call (m.tid a) 0 f vs)) none
        (m.setSlot a { prog := none, stack := ⟨k, cn⟩ :: (m.slot a).stack })
  | pick {P k} {n : Nat} : P n → Head m a cn (.pick P k) none none (m.run a (k n) cn)
  | get {k} : Head m a cn (.get k) none none (m.run a (k m.hs) cn)
  | put {s k} : Head m a cn (.put s k) none none ({ m with hs := s }.run a k cn)
  | emit {e k} : Head m a cn (.emit e k) none (some e) (m.run a k cn)
  | self {k} : Head m a cn (.self k) none none (m.run a (k a) cn)
  | spawn {th k} {t : ThreadObj} {task : TaskObj} {n : Nat} : m.hs.thread? th = some t → m.hs.task? t.task = some task →
      Head m a cn (.spawn th k) none none
        (({ m with hs := m.hs.setObj th (.thread { t with tid := n, status := .blocked }) }.setSlot th
          { prog := some (bodyOf t.body, task.canon), stack := [] }).run a k cn)
  | resume {th k} : Head m a cn (.resume th k) none none { (m.run a k cn).wake th with active := some th, chain := a :: m.chain }
  | waitDone {task k} : Head m a cn (.waitResolved task k) none none (m.run a k cn)
  | waitOther {task k oc m'} : ((m.hs.task? task).map (·.state)) ≠ some .RESOLVED → Head m a cn (.waitResolved task k) none oc m'
  | done : Head m a cn (.ret ()) none none
        (if (m.slot a).stack = [] then
          ((m.setProg a none).modThread a fun t => { t with status := .exited }).popChain
         else m.setProg a none)
  | turnDone {d k} : Head m a cn (.turn d k) none none (m.run a k cn)
  | trap : Head m a cn .trap none (some .trap) { m with dead := true }
  | tableSize {tb k oe oc m'} : Head m a cn (.tableSize tb k) oe oc m'
  | tableGet {tb i k oe oc m'} : Head m a cn (.tableGet tb i k) oe oc m'
  | takes {tb i k oe oc m'} : Head m a cn (.takes tb i k) oe oc m'
  | callRef {tb i k oe oc m'} : Head m a cn (.callRef tb i k) oe oc m'
  | answer {i k oe oc m'} : Head m a cn (.answer i k) oe oc m'
  | recv {i k oe oc m'} : Head m a cn (.recv i k) oe oc m'
  | block {i k oe oc m'} : Head m a cn (.block i k) oe oc m'
  | goto {b oe oc m'} : Head m a cn (.goto b) oe oc m'
  | reallocBy {c o os al ns k oe oc m'} : Head m a cn (.reallocBy c o os al ns k) oe oc m'

section
variable {C : CompSpec} {K : Contracts} {J0 : C.A → store → Prop}

/-- 성분 사건에 따른 단계 -/
noncomputable def oq (q : Ph C.A) : Option CEvent → Ph C.A
  | some e => C.step q e
  | none => q

theorem run_inv {q : Ph C.A} {m : Mach} {a : Nat} {p : Prog Unit} {cn : Canon} (hq : QOk C q) (h1 : m.dead = false) (h2 : m.active = some a)
    (h3 : (m.slot a).prog = some (p, cn)) (h4 : (∃ d k, p = .turn d k) → Calm m.hs) {oe : Option Ev} {y : C.Rd} (hs : C.CStep ⟨q, m⟩ oe y) :
    (∃ oc m', Head m a cn p oe oc m' ∧ y = ⟨oq q oc, m'⟩) ∨ (oe = some .terminate ∨ oe = some .instantiated ∨ ∃ k, oe = some (.instantiateFailed k)) := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq'⟩ := hs
  have ey : y = ⟨oq q oc, y.m⟩ := by cases y; simp only at hq'; rw [hq']; rfl
  have ho : ∀ ch, m.outside = some ch → Calm m.hs := by
    intro ch h
    refine h4 ?_
    simp only [Mach.outside, h2, h3] at h
    cases p <;> simp at h
    exact ⟨_, _, rfl⟩
  have hcalm : ∀ {ch o x}, m.outside = some ch → m.hs.obj o = some x → (∃ t, x = .task t) ∨ ∃ t, x = .thread t := by
    intro ch o x h h'
    have := ho ch h o x h'
    cases x <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | exact this.elim
  generalize hmy : y.m = m' at *
  cases hm
  all_goals first
    | exact ha.elim
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr ⟨_, rfl⟩))
    | (exfalso; have e := ‹m.active = none›; rw [h2] at e; cases e; done)
    | (have e := ‹(m.slot _).prog = none›; have e' := ‹m.active = some _›; rw [h2] at e'; cases e'; rw [h3] at e; cases e; done)
    | skip
  case start => obtain ⟨h, -⟩ := ha; rw [h2] at h; cases h
  case instantiate => cases q <;> simp [QOk] at hq ha
  case importStart ho' hh _ _ => rcases hcalm ho' hh with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case outsideCopy ho' hh _ _ _ _ _ => rcases hcalm ho' hh with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case outsideEvent ho' hh _ _ _ _ => rcases hcalm ho' hh with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  all_goals
    left
    have e' := ‹m.active = some _›; rw [h2] at e'; cases e'
    have e := ‹(m.slot a).prog = some _›; rw [h3] at e; cases e
    refine ⟨_, _, ?_, ey⟩
    first
      | exact .realloc | exact .write | exact .size | exact .get | exact .put | exact .emit | exact .self | exact .resume
      | exact .waitDone | exact .done | exact .turnDone | exact .trap | exact .tableSize | exact .tableGet | exact .takes | exact .callRef
      | exact .answer | exact .recv | exact .block | exact .goto | exact .reallocBy
      | exact .waitOther ‹_›
      | exact .read ‹_› | exact .call ‹_› | exact .pick ‹_› | exact .spawn ‹_› ‹_›

/-- 걸음 하나 뒤의 의무 -/
def HeadOk (C : CompSpec) (K : Contracts) (J0 : C.A → store → Prop) (q : Ph C.A) (m : Mach) (a : Nat) (s : store) : Option Ev → Option CEvent → Mach → Prop
  | none, oc, m' => MW C K J0 ⟨oq q oc, m'⟩ s
  | some (.access _ acc), oc, m' => ∀ s', HostAccess s acc s' → MW C K J0 ⟨oq q oc, m'⟩ s'
  | some (.call _ _ nm args), oc, m' => oc = none ∧ nm ∈ K.names ∧ K.pre nm (trapOk C q) s args ∧
      ∃ k cn, m' = m.setSlot a { prog := none, stack := ⟨k, cn⟩ :: (m.slot a).stack } ∧ k none = .trap ∧
        ∀ vs s' rs, K.post nm s args s' vs → coreResults vs = some rs →
          MW C K J0 ⟨q, m.setSlot a { prog := some (k (some rs), cn), stack := (m.slot a).stack }⟩ s'
  | _, _, _ => False

theorem setSlot_twice (m : Mach) (a : Nat) (x y : Slot) : (m.setSlot a x).setSlot a y = m.setSlot a y := by
  simp only [Mach.setSlot]; congr 1; funext u; by_cases h : u = a <;> simp [h]

theorem mw_run {q : Ph C.A} {m : Mach} {a : Nat} {p : Prog Unit} {cn : Canon} {s : store} (hq : QOk C q) (h1 : m.dead = false) (h2 : m.active = some a)
    (h3 : (m.slot a).prog = some (p, cn)) (h4 : (∃ d k, p = .turn d k) → Calm m.hs)
    (h : ∀ oe oc m', Head m a cn p oe oc m' → HeadOk C K J0 q m a s oe oc m') : MW C K J0 ⟨q, m⟩ s := by
  have key := fun {oe y} (hs : C.CStep ⟨q, m⟩ oe y) => run_inv hq h1 h2 h3 h4 hs
  refine .go h1 (by simp [h2]) hq.1 hq.2.1 hq.2.2 ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hs
    rcases key hs with ⟨oc, m', h5, rfl⟩ | h5 | h5 | ⟨_, h5⟩
    · exact h _ _ _ h5
    all_goals cases h5
  · intro e y hs
    rcases key hs with ⟨oc, m', h5, rfl⟩ | h5 | h5 | ⟨_, h5⟩
    · have := h _ _ _ h5
      cases e <;> simp only [HeadOk] at this <;> simp
    all_goals cases h5; simp
  · intro t acc y s' hs ha
    rcases key hs with ⟨oc, m', h5, rfl⟩ | h5 | h5 | ⟨_, h5⟩
    · exact h _ _ _ h5 s' ha
    all_goals cases h5
  · intro t i nm args y hs
    refine ⟨?_, ?_, (call_out hs).2.1⟩ <;>
    · rcases key hs with ⟨oc, m', h5, rfl⟩ | h5 | h5 | ⟨_, h5⟩
      · first | exact (h _ _ _ h5).2.1 | exact (h _ _ _ h5).2.2.1
      all_goals cases h5
  · intro t i nm args y t' k z hs hz
    rcases key hs with ⟨oc, m', h5, rfl⟩ | h5 | h5 | ⟨_, h5⟩
    · obtain ⟨-, -, -, f, cn', rfl, h6, -⟩ := h _ _ _ h5
      obtain ⟨oc', hm, -, -⟩ := hz
      generalize he : some (Event.trap t' k) = oe at hm
      generalize hz' : z.m = zm at hm
      cases hm <;> first | (cases he; done) | skip
      case coreFail b e fr rest h7 h8 h9 h10 h11 =>
        have : b = a := by have : m.active = some b := h8; rw [h2] at this; cases this; rfl
        subst this
        simp [Mach.setSlot] at h10
        obtain ⟨rfl, rfl⟩ := h10
        refine ⟨?_, b, cn', ?_, ?_⟩
        · exact h1
        · exact h2
        · simp [Mach.setSlot, h6]
    all_goals cases h5
  · intro t i nm args y t' vs z s' hs hp hz
    rcases key hs with ⟨oc, m', h5, rfl⟩ | h5 | h5 | ⟨_, h5⟩
    · obtain ⟨rfl, -, -, f, cn', rfl, h6, h12⟩ := h _ _ _ h5
      obtain ⟨oc', hm, -, hqz⟩ := hz
      generalize he : some (Event.ret t' vs) = oe at hm
      generalize hz' : z.m = zm at hm
      cases hm <;> first | (cases he; done) | skip
      case coreRet b vs' rs fr rest h7 h8 h9 h10 h11 =>
        have : b = a := by have : m.active = some b := h8; rw [h2] at this; cases this; rfl
        subst this
        cases he
        simp [Mach.setSlot] at h10
        obtain ⟨rfl, rfl⟩ := h10
        have := h12 vs s' rs hp h11
        rw [setSlot_twice] at hz'
        have ez : z = ⟨q, m.setSlot b { prog := some (f (some rs), cn'), stack := (m.slot b).stack }⟩ := by
          cases z; simp only at hqz hz'; rw [hz', hqz]; rfl
        rw [ez]; exact this
      case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    all_goals cases h5

/-! ## 프로그램 돌리기 -/

/-- 칸 `a`에서 프로그램 `p`가 돌고 있다 -/
structure Runs (m : Mach) (a : Nat) (p : Prog Unit) (cn : Canon) (st : List Frame) : Prop where
  dead : m.dead = false
  active : m.active = some a
  slot : m.slot a = ⟨some (p, cn), st⟩
  lt : a < m.hs.objs.length

/-- `m`의 칸 `a`가 프로그램을 돌려 `m'`에서 `p`를 앞두고 있다 -/
structure After (m m' : Mach) (a : Nat) (p : Prog Unit) (cn : Canon) (st : List Frame) : Prop where
  runs : Runs m' a p cn st
  chain : m'.chain = m.chain
  slots : ∀ o, o ≠ a → o < m.hs.objs.length → m'.slot o = m.slot o
  len : m.hs.objs.length ≤ m'.hs.objs.length
  fr : (∀ o, m.hs.objs.length ≤ o → m.slot o = {}) → ∀ o, m'.hs.objs.length ≤ o → m'.slot o = {}

theorem After.trans {m m1 m2 : Mach} {a : Nat} {p p' : Prog Unit} {cn : Canon} {st : List Frame} (h1 : After m m1 a p cn st)
    (h2 : After m1 m2 a p' cn st) : After m m2 a p' cn st :=
  ⟨h2.runs, h2.chain.trans h1.chain, fun o h3 h4 => (h2.slots o h3 (Nat.lt_of_lt_of_le h4 h1.len)).trans (h1.slots o h3 h4), Nat.le_trans h1.len h2.len, fun h => h2.fr (h1.fr h)⟩

theorem Runs.run {m : Mach} {a : Nat} {p : Prog Unit} {cn : Canon} {st : List Frame} (h : Runs m a p cn st) (p' : Prog Unit) :
    After m (m.run a p' cn) a p' cn st :=
  ⟨⟨h.dead, h.active, by simp [Mach.run, Mach.setProg, Mach.setSlot, h.slot], h.lt⟩, rfl,
    fun o ho _ => by simp [Mach.run, Mach.setProg, Mach.setSlot, ho], Nat.le_refl _,
    fun hf o ho => by
      have h1 : m.hs.objs.length ≤ o := ho
      have h2 : o ≠ a := by have := h.lt; omega
      simp only [Mach.run, Mach.setProg, Mach.setSlot, if_neg h2]; exact hf o h1⟩

theorem Runs.put {m : Mach} {a : Nat} {p : Prog Unit} {cn : Canon} {st : List Frame} (h : Runs m a p cn st) (p' : Prog Unit) {hs' : HState}
    (hl : m.hs.objs.length ≤ hs'.objs.length) : After m ({ m with hs := hs' }.run a p' cn) a p' cn st :=
  ⟨⟨h.dead, h.active, by simp [Mach.run, Mach.setProg, Mach.setSlot, h.slot], Nat.lt_of_lt_of_le h.lt hl⟩, rfl,
    fun o ho _ => by simp [Mach.run, Mach.setProg, Mach.setSlot, ho], hl,
    fun hf o ho => by
      have h1 : hs'.objs.length ≤ o := ho
      have h2 : o ≠ a := by have := h.lt; omega
      simp only [Mach.run, Mach.setProg, Mach.setSlot, if_neg h2]; exact hf o (by omega)⟩

theorem Runs.prog {m : Mach} {a : Nat} {p : Prog Unit} {cn : Canon} {st : List Frame} (h : Runs m a p cn st) : (m.slot a).prog = some (p, cn) := by
  rw [h.slot]

/-- 안쪽 `realloc` 호출 하나를 계약으로 넘는다 -/
def ReSound (C : CompSpec) (K : Contracts) (J0 : C.A → store → Prop) : Prop :=
  ∀ (q : Ph C.A) (m : Mach) (a : Nat) (cn : Canon) (st : List Frame) (s : store) (o os al ns : Nat) (k : Nat → Prog Unit) (f : String) (used : List (Nat × Nat)),
    QOk C q → Runs m a (.realloc o os al ns k) cn st → Calm m.hs → used.length < 10 → TOk m.hs.threads used → cn.realloc = some f → f ∈ K.names →
    (let pt : CoreValType := if cn.cx.mem64 then .i64 else .i32
     ∀ vs, CarriesAll [(pt, o), (pt, os), (pt, al), (pt, ns)] vs → K.pre f (trapOk C q) s vs ∧
        ∀ s' vs', K.post f s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if cn.cx.mem64 then 64 else 32) ∧
          ∀ m', Ext used m.hs m'.hs → After m m' a (k r) cn st → MW C K J0 ⟨q, m'⟩ s') →
    MW C K J0 ⟨q, m⟩ s

theorem oq_ok {q : Ph C.A} {e : CEvent} (h : QOk C q) (h1 : C.step q e ≠ .bad) : QOk C (C.step q e) :=
  ⟨h1, step_ne_fresh h.2.1 e, by
    obtain ⟨-, h2, h3⟩ := h
    cases q <;> cases e <;> simp_all [CompSpec.step] <;> split <;> simp⟩

theorem hwp_sound {re : Bool} (hR : re = true → ReSound C K J0) {α : Type} (p : Prog α) (Q : α → Ph C.A → HState → store → Prop)
    (f : α → Prog Unit) (a : Nat) (cn : Canon) (st : List Frame) :
    ∀ (m : Mach) (q : Ph C.A) (s : store), QOk C q → Runs m a (p.bind f) cn st → HWP C K re cn a p Q q m.hs s →
      (∀ r q' m' s', Q r q' m'.hs s' → QOk C q' → After m m' a (f r) cn st → MW C K J0 ⟨q', m'⟩ s') → MW C K J0 ⟨q, m⟩ s := by
  induction p with
  | ret r =>
    intro m q s hq hr hw hk
    exact hk r q m s hw hq ⟨hr, rfl, fun _ _ _ => rfl, Nat.le_refl _, id⟩
  | trap =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    obtain ⟨c, nm, args, a0, rfl, ht⟩ := trapOk_busy hw
    show MW C K J0 ⟨C.step (.busy c nm args a0) .trap, { m with dead := true }⟩ s
    simp only [CompSpec.step, ht, ite_true]
    exact .over rfl
  | read mem p n k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    intro s' ha
    obtain rfl := ha.1
    have h1 := hr.run ((k (List.map byteNat ‹_›)).bind f)
    exact ih _ _ _ _ hq h1.runs (hw _ ‹_› ha) fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | write mem p bs k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    intro s' ha
    have h1 := hr.run (k.bind f)
    exact ih _ _ _ hq h1.runs (hw _ ha) fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | size mem k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    intro s' ha
    obtain rfl := ha.1
    have h1 := hr.run ((k ‹_›).bind f)
    exact ih _ _ _ _ hq h1.runs (hw _ ha) fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | realloc o os al ns k ih =>
    rintro m q s hq hr ⟨h1, h2, used, ⟨h3, h4⟩, g, h5, h6, h7⟩ hk
    refine hR h1 q m a cn st s o os al ns (fun r => (k r).bind f) g used hq hr h2 h3 h4 h5 h6 fun vs hv => ⟨(h7 vs hv).1, fun s' vs' hp => ?_⟩
    obtain ⟨r, h8, h9, h10⟩ := (h7 vs hv).2 s' vs' hp
    refine ⟨r, h8, h9, fun m' he h1 => ?_⟩
    exact ih _ _ _ _ hq h1.runs (h10 _ he) fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | pick P k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    have h1 := hr.run ((k ‹_›).bind f)
    exact ih _ _ _ _ hq h1.runs (hw _ ‹_›) fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | get k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    have h1 := hr.run ((k m.hs).bind f)
    exact ih _ _ _ _ hq h1.runs hw fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | self k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    have h1 := hr.run ((k a).bind f)
    exact ih _ _ _ _ hq h1.runs hw fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | put hs' k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    have h1 := hr.put (k.bind f) hw.1
    exact ih _ _ _ hq h1.runs hw.2 fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | emit e k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    have h1 := hr.run (k.bind f)
    exact ih _ _ _ (oq_ok hq hw.1) h1.runs hw.2 fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | turn d k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (fun _ => hw.1) ?_
    intro oe oc m' hh
    cases hh
    have h1 := hr.run (k.bind f)
    exact ih _ _ _ hq h1.runs hw.2 fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | call nm args ml k ih =>
    intro m q s hq hr hw hk
    refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
    intro oe oc m' hh
    cases hh
    rename_i vs hv
    obtain ⟨h5, h6, h7⟩ := hw
    refine ⟨rfl, h5, (h7 vs hv).1, _, cn, rfl, by simp only [h6, Prog.bind], fun vs' s' rs hp hrs => ?_⟩
    have h1 := hr.run ((k (some rs)).bind f)
    have e : m.setSlot a { prog := some ((k (some rs)).bind f, cn), stack := (m.slot a).stack } = m.run a ((k (some rs)).bind f) cn := rfl
    rw [e]
    exact ih _ _ _ _ hq h1.runs ((h7 vs hv).2 _ _ _ hp hrs) fun r q' m' s' h2 h3 h4 => hk r q' m' s' h2 h3 (h1.trans h4)
  | _ => intro m q s hq hr hw hk; exact hw.elim

end
end Jeongbon.Assemble
