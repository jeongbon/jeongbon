import Jeongbon.Assemble.SchedMove

/-!
# 성분 프로그램 WP의 엔진 3: 기계의 걸음 (무신뢰, design.md 8.12.1의 2)

`Inv`: 프로그램이 돌거나(`PM`), 바깥 차례거나 쉬거나(`JM`), 코어가 돌거나(`CM`), trap으로 죽은(`DM`) 읽기.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

section
variable (E : Env0) {Λ : Type u} (S : Sys E.C Λ)

/-- 시작한 export 호출의 호스트 상태 -/
def startHs (hs : HState) (ex : Export) (args : List Val) (n : Nat) : HState :=
  ((hs.newObj (.task { callee := ex.core, ft := ex.ft, canon := ex.canon, args := args, resolver := .exported (hs.objs.length + 1) })).2.newObj
    (.thread { task := hs.objs.length, body := .lift hs.objs.length, tid := n, status := .running })).2

/-- 함께 지키는 불변식이 지켜야 할 것: 바깥이 하는 일마다 -/
structure SysOk : Prop where
  blk : ∀ L q hs s, S.J L q hs s → (∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) → S.Rq L
  /-- 막힌 채 기다리는 스레드는 export 호출이 들어온 자리가 아니다 -/
  nb : ∀ L i l q hs s t, L i = some l → hs.thread? i = some t → t.status = .blocked → S.J L q hs s ∨ S.Rs L i l q hs s → ¬ Btm hs i
  start : ∀ L w hs s nm ex args n, S.J L (.up w) hs s → StOk E s → E.C.iface.exports nm = some ex → Given hs ex.ft.params args →
    E.C.req w (.call (hs.objs.length + 1) nm args) → (∀ o x, hs.thread? o = some x → x.tid ≠ n) →
    (∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) →
    TWP E S (SX E S).nc Never Never ex.canon (hs.objs.length + 1) (invoke hs.objs.length) (fun _ => Exit E S (hs.objs.length + 1) NoP)
      ⟨E.C.step (.up w) (.call (hs.objs.length + 1) nm args), startHs hs ex args n, L, false, none⟩ s
  move : ∀ L q hs s n oc hs', S.J L q hs s → StOk E s → Up E.C q → OMove hs n oc none hs' → ReqOk E.C q oc → S.J L (stepO E.C q oc) hs' s
  run : ∀ L q hs s n oc c p cn hs', S.J L q hs s → StOk E s → Up E.C q → OMove hs n oc (some (c, p, cn)) hs' → ReqOk E.C q oc → L c = none →
    (∀ c', oc = some (.cancel c') → ∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) →
    (∀ t, hs.thread? c = some t → t.status ≠ .blocked) ∧ (Btm hs' c → ∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) ∧
    TWP E S (SX E S).nc Never Never cn c p (fun _ => Exit E S c NoP) ⟨stepO E.C q oc, hs', L, false, none⟩ s

/-- 만들었지만 아직 돌리지 않은 스레드 -/
def FrOk (hs : HState) (slot : Nat → Slot) (st : Nat → List Activation) (L : Nat → Option Λ) (ct : Nat → Ct E.C Λ) (act : Option Nat) (fr : Option Nat) : Prop :=
  ∀ th, fr = some th → L th = none ∧ (act ≠ some th ∧ ¬ Btm hs th) ∧ ∃ t task, hs.thread? th = some t ∧ hs.task? t.task = some task ∧
    slot th = ⟨some (bodyOf t.body, task.canon), []⟩ ∧ (∀ i, Live L act i → (ct i).own → tidOf hs i ≠ t.tid) ∧ st t.tid = []

/-- 칸 `a`의 프로그램이 돌고 있다 -/
structure PC (m : Mach) (st : Nat → List Activation) (L : Nat → Option Λ) (ct : Nat → Ct E.C Λ) (dr : Nat → Bool × Option Nat) (a : Nat) (d : Bool) (fr : Option Nat) : Prop where
  dead : m.dead = false
  act : m.active = some a
  stk : (m.slot a).stack = (ct a).stack
  prog : (ct a).prog
  com : Com E S m.hs m.slot m.chain st L ct dr (some a)
  fr : FrOk E m.hs m.slot st L ct (some a) fr
  link : Link E S m.slot ct dr d (ct a).D m.chain
  rn : Rn L m.hs m.chain

def PM (x : E.C.Rd) (s : store) (st : Nat → List Activation) : Prop :=
  ∃ L ct dr a d fr p cn, PC E S x.m st L ct dr a d fr ∧ (x.m.slot a).prog = some (p, cn) ∧ PW E S (ct a) a cn p ⟨x.q, x.m.hs, L, d, fr⟩ s

/-- 사슬의 꼭대기: 아무도 없거나, 바깥 차례거나 태스크를 기다리는 칸 -/
def JTop (m : Mach) (L : Nat → Option Λ) (ct : Nat → Ct E.C Λ) (dr : Nat → Bool × Option Nat) : Prop :=
  (m.active = none ∧ m.chain = [] ∧ Rn L m.hs []) ∨
  ∃ a l p cn t, m.active = some a ∧ L a = some l ∧ (a ∉ m.chain ∧ (Btm m.hs a → m.chain = [])) ∧ m.slot a = ⟨some (p, cn), (ct a).stack⟩ ∧ (ct a).prog ∧ m.hs.thread? a = some t ∧ t.status ≠ .blocked ∧
    Link E S m.slot ct dr (dr a).1 (ct a).D m.chain ∧ (∀ c, (dr a).2 = some c → c ≠ a ∧ c ∉ m.chain) ∧ Rn L m.hs (a :: m.chain) ∧
    ((∃ g k, p = .turn g k ∧ Back E S a l (dr a).1 (fun _ hs _ => g hs = true) id (PW E S (ct a) a cn k)) ∨
     (∃ task k, p = .waitResolved task k ∧ Back E S a l (dr a).1 (fun _ hs _ => Resolved hs task) id (PW E S (ct a) a cn k) ∧
        BackT E S a l task))

def JM (x : E.C.Rd) (s : store) (st : Nat → List Activation) : Prop :=
  ∃ L ct dr, x.m.dead = false ∧ S.J L x.q x.m.hs s ∧ Com E S x.m.hs x.m.slot x.m.chain st L ct dr none ∧ JTop E S x.m L ct dr

/-- 코어가 돌고 있다 -/
def CM (x : E.C.Rd) (s : store) (st : Nat → List Activation) : Prop :=
  ∃ L ct dr a d fr act D, x.m.dead = false ∧ x.m.active = some a ∧ ct a = .core fr act D ∧ (x.m.slot a).stack = [fr] ∧
    ((x.m.slot a).prog = none ∨ ∃ c, (x.m.slot a).prog = some (.ret (), c)) ∧
    Com E S x.m.hs x.m.slot x.m.chain st L ct dr (some a) ∧ Link E S x.m.slot ct dr d D x.m.chain ∧ Rn L x.m.hs x.m.chain ∧
    ∃ T : Prop, (T → TrapOk E.C x.q) ∧ (T ∨ sdepth act.instrs ≤ E.C.depth) ∧ HWc E S a fr D T ⟨x.q, x.m.hs, L, d, none⟩ s act.frame act.instrs

def DM (x : E.C.Rd) (st : Nat → List Activation) : Prop :=
  x.m.dead = true ∧ Resting st ∧ ∀ t, ∀ a ∈ st t, a.waitx = none ∧ a.boot = none

def Inv (x : E.C.Rd) (s : store) (st : Nat → List Activation) : Prop :=
  StOk E s ∧ Up E.C x.q ∧ (PM E S x s st ∨ JM E S x s st ∨ CM E S x s st ∨ DM E x st)

end

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ}
variable {m : Mach} {st : Nat → List Activation} {L : Nat → Option Λ} {ct : Nat → Ct E.C Λ} {dr : Nat → Bool × Option Nat} {a : Nat} {d : Bool} {fr : Option Nat}

theorem slot_eq {s : Slot} {p : Option (Prog Unit × Canon)} {l : List Frame} (h1 : s.prog = p) (h2 : s.stack = l) : s = ⟨p, l⟩ := by cases s; simp_all

theorem run_slot (m : Mach) (a : Nat) (p : Prog Unit) (c : Canon) (i : Nat) :
    (m.run a p c).slot i = if i = a then ⟨some (p, c), (m.slot a).stack⟩ else m.slot i := rfl

theorem Link.slot {slot slot' : Nat → Slot} {chain : List Nat} {D : SP E.C Λ} (h : Link E S slot ct dr d D chain)
    (hn : ∀ i ∈ chain, slot' i = slot i) : Link E S slot' ct dr d D chain := h.congr fun i hi => ⟨hn i hi, rfl, rfl⟩

theorem PC.nc (h : PC E S m st L ct dr a d fr) : ∀ i ∈ m.chain, i ≠ a := fun i hi e => (h.com.chain i hi).1 (e ▸ (h.com.act_ok a rfl).1)

/-- 도는 칸의 프로그램이 바뀐다 -/
theorem PC.run (h : PC E S m st L ct dr a d fr) (p : Prog Unit) (c : Canon) : PC E S (m.run a p c) st L ct dr a d fr where
  dead := h.dead
  act := h.act
  stk := by rw [run_slot, if_pos rfl]; exact h.stk
  prog := h.prog
  com := h.com.setSlot fun i hi => by rw [run_slot, if_neg hi]
  fr := fun th e => by
    obtain ⟨h1, h2, t, task, h3, h4, h5, h6⟩ := h.fr th e
    have : th ≠ a := fun e => h2.1 (e ▸ rfl)
    exact ⟨h1, h2, t, task, h3, h4, by rw [run_slot, if_neg this]; exact h5, h6⟩
  link := h.link.slot fun i hi => by rw [run_slot, if_neg (h.nc i hi)]
  rn := h.rn

theorem PC.pm (h : PC E S m st L ct dr a d fr) {p : Prog Unit} {c : Canon} {q : RSpec.Ph E.C.W} {s : store}
    (h1 : PW E S (ct a) a c p ⟨q, m.hs, L, d, fr⟩ s) : PM E S ⟨q, m.run a p c⟩ s st :=
  ⟨L, ct, dr, a, d, fr, p, c, h.run p c, by show ((m.run a p c).slot a).prog = _; rw [run_slot, if_pos rfl], h1⟩

theorem PC.put (h : PC E S m st L ct dr a d none) {hs' : HState} (hk : Keep a (fun o => L o ≠ none) m.hs hs') : PC E S { m with hs := hs' } st L ct dr a d none where
  dead := h.dead
  act := h.act
  stk := h.stk
  prog := h.prog
  com := h.com.keep hk
  fr := fun th e => by cases e
  link := h.link
  rn := fun i t h1 h2 h3 => by
    obtain ⟨t0, h4⟩ := h.com.thr (.inl h1)
    obtain ⟨t', h5, -, h6, -⟩ := hk.old i t0 h4
    rw [h2] at h5; cases h5
    exact h.rn i t0 h1 h4 (h6 ▸ h3)

theorem Rn.pop {hs : HState} {f : Nat} {rest : List Nat} (h : Rn L hs (f :: rest)) : Rn (updL L f none) hs rest := by
  intro i t h1 h2 h3
  by_cases e : i = f
  · subst e; simp at h1
  · rw [updL_ne _ _ e] at h1
    exact (List.mem_cons.mp (h i t h1 h2 h3)).resolve_left e

theorem popChain_mk (hs : HState) (slot : Nat → Slot) (act : Option Nat) (chain : List Nat) (dead : Bool) :
    (Mach.mk hs slot act chain dead).popChain = ⟨hs, slot, chain.head?, chain.tail, dead⟩ := by cases chain <;> rfl

/-- 불변식이 선 채 사슬의 꼭대기로 돌아간다 -/
theorem pop_J {q : RSpec.Ph E.C.W} {hs : HState} {slot : Nat → Slot} {chain : List Nat} {s : store} (hc : Com E S hs slot chain st L ct dr none)
    (hJ : S.J L q hs s) (hs0 : StOk E s) (hu : Up E.C q) {D : SP E.C Λ} (hl : Link E S slot ct dr false D chain) (hr : Rn L hs chain) :
    Inv E S ⟨q, ⟨hs, slot, chain.head?, chain.tail, false⟩⟩ s st := by
  refine ⟨hs0, hu, ?_⟩
  cases chain with
  | nil => exact .inr (.inl ⟨L, ct, dr, rfl, hJ, hc, .inl ⟨rfl, rfl, hr⟩⟩)
  | cons f rest =>
    obtain ⟨h1, t, h2, h3⟩ := hc.chain f (List.mem_cons_self ..)
    obtain ⟨hc', hn⟩ := hc.tail
    obtain ⟨l, hl0⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨t', p, cn, k1, k2, k3, k4⟩ := hc.sus f l hl0
    rw [h2] at k1; cases k1
    rcases k4 with ⟨k4, -⟩ | ⟨-, k4 | k4 | k4⟩
    · exact (h3 k4).elim
    · exact .inr (.inl ⟨L, ct, dr, rfl, hJ, hc', .inr ⟨f, l, p, cn, t, rfl, hl0, ⟨hn, hc.low.1⟩, k2, k3, h2, h3, hl.2.2, hl.2.1, hr, .inl k4⟩⟩)
    · exact .inr (.inl ⟨L, ct, dr, rfl, hJ, hc', .inr ⟨f, l, p, cn, t, rfl, hl0, ⟨hn, hc.low.1⟩, k2, k3, h2, h3, hl.2.2, hl.2.1, hr, .inr k4⟩⟩)
    · obtain ⟨c, hc1, k4⟩ := k4
      refine .inl ⟨updL L f none, ct, dr, f, (dr f).1, none, p, cn, ⟨rfl, rfl, by simp [k2], k3, hc'.wake (fun _ _ => rfl) rfl h1 ⟨t, h2, h3⟩ hn hc.low.1, fun th e => (by cases e), hl.2.2, hr.pop⟩,
        by simp [k2], k4 L q hs s hJ hs0 hu hl0 fun l' h4 => ?_⟩
      obtain ⟨t', _, _, h5, -⟩ := hc.sus c l' h4
      refine ⟨t', h5, Classical.byContradiction fun h6 => ?_⟩
      rcases List.mem_cons.mp (hr c t' (by rw [h4]; simp) h5 h6) with h7 | h7
      · exact (hl.2.1 c hc1).1 h7
      · exact (hl.2.1 c hc1).2 h7

theorem wake_thr {hs : HState} {th : Nat} {t : ThreadObj} (h : hs.thread? th = some t) (o : Nat) :
    (wakeHs hs th).thread? o = if o = th then some { t with ready := none, status := .running } else hs.thread? o := thr_modT h _ o

/-- 불변식이 선 채 기다리던 스레드 `th`를 깨운다 -/
theorem wake_J (hS : SysOk E S) {q : RSpec.Ph E.C.W} {hs : HState} {slot : Nat → Slot} {chain : List Nat} {s : store} (hc : Com E S hs slot chain st L ct dr none)
    (hs0 : StOk E s) (hu : Up E.C q) {D : SP E.C Λ} (hl : Link E S slot ct dr false D chain) (hr : Rn L hs chain) {th : Nat} {l : Λ} {t : ThreadObj}
    (h1 : L th = some l) (h2 : hs.thread? th = some t) (h3 : t.status = .blocked) (h4 : ((S.J L q hs s ∧ hs.threadReady th = true) ∨ S.Rs L th l q hs s) ∧ S.Rq L) :
    Inv E S ⟨q, ⟨wakeHs hs th, slot, some th, chain, false⟩⟩ s st := by
  refine ⟨hs0, hu, .inl ?_⟩
  obtain ⟨t', p, cn, k1, k2, k3, k4⟩ := hc.sus th l h1
  rw [h2] at k1; cases k1
  obtain ⟨-, k4⟩ := k4.resolve_right fun h => h.1 h3
  have hn : th ∉ chain := fun hi => by
    obtain ⟨-, t', g1, g2⟩ := hc.chain th hi
    rw [h2] at g1; cases g1; exact g2 h3
  have ht : tidOf (wakeHs hs th) th = tidOf hs th := by rw [tidOf_of h2, tidOf_of (by rw [wake_thr h2, if_pos rfl])]
  have hnb : Btm (wakeHs hs th) th → chain = [] := by
    intro g1
    exact (hS.nb L th l q hs s t h1 h2 h3 (h4.1.imp_left (·.1)) (g1.back h2 ((wake_thr h2 th).trans (if_pos rfl)) rfl fun tk h => ⟨tk, TS.mod _ _ _ _ _ h, rfl⟩)).elim
  refine ⟨updL L th none, ct, dr, th, false, none, p, cn, ⟨rfl, rfl, by simp [k2], k3,
      hc.wake (fun o e => by rw [wake_thr h2, if_neg e]) ht (by rw [h1]; simp) ⟨_, by rw [wake_thr h2, if_pos rfl], by simp⟩ hn hnb, fun th e => (by cases e), hl.off, fun i t' g1 g2 g3 => ?_⟩,
    by simp [k2], k4 L q hs s hs0 hu h1 h4⟩
  by_cases e : i = th
  · subst e; simp at g1
  · rw [updL_ne _ _ e] at g1; rw [wake_thr h2, if_neg e] at g2; exact hr i t' g1 g2 g3

theorem ready_of {hs : HState} {slot : Nat → Slot} {chain : List Nat} {act : Option Nat} (hc : Com E S hs slot chain st L ct dr act) {th : Nat} (h : hs.threadReady th = true) :
    ∃ l t, L th = some l ∧ hs.thread? th = some t ∧ t.status = .blocked := by
  unfold HState.threadReady at h
  split at h
  · rename_i t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have h2 : t.ready.isSome := by cases hr : t.ready <;> simp_all
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (hc.rdy th t ht h.1 h2)
    exact ⟨l, t, hl, ht, h.1⟩
  · cases h

/-! ## 바깥이 하는 일 -/

theorem outsideTid_thr {o : Nat} {x : ThreadObj} (hs : HState) (n : Nat) (t : Nat) (b : Body) (hr : ∀ o t, hs.thread? o = some t → t.status = .blocked → t.ready.isSome → L o ≠ none)
    (h : (hs.newObj (.thread { task := t, body := b, tid := n, status := .running })).2.thread? o = some x) (h1 : x.status = .blocked) (h2 : x.ready.isSome) : L o ≠ none := by
  rw [thr_new] at h
  split at h
  · cases h; cases h1
  · exact hr o x h h1 h2

/-- `m`의 바깥 걸음이 고르는 것 -/
theorem omove_run {n : Nat} {oc : Option CEvent} {c : Nat} {p : Prog Unit} {cn : Canon} {hs hs' : HState} (h : OMove hs n oc (some (c, p, cn)) hs') :
    (hs' = hs ∧ ∃ t, hs.thread? c = some t) ∨ (c = hs.objs.length ∧ ∃ b, hs' = (hs.newObj (.thread { task := 0, body := b, tid := n, status := .running })).2) := by
  cases h
  case cancel => exact .inl ⟨rfl, _, ‹hs.thread? c = some _›⟩
  all_goals exact .inr ⟨rfl, _, rfl⟩

/-- 바깥이 칸 `c`를 시작한다 -/
theorem run_J (hS : SysOk E S) {q : RSpec.Ph E.C.W} {hs : HState} {slot : Nat → Slot} {chain : List Nat} {s : store} (hc : Com E S hs slot chain st L ct dr none)
    (hJ : S.J L q hs s) (hs0 : StOk E s) (hu : Up E.C q) {D : SP E.C Λ} (hl : Link E S slot ct dr false D chain) (hrn : Rn L hs chain)
    {n : Nat} {oc : Option CEvent} {c : Nat} {p : Prog Unit} {cn : Canon} {hs' : HState} (hm : OMove hs n oc (some (c, p, cn)) hs') (hr : ReqOk E.C q oc) (hu' : Up E.C (stepO E.C q oc))
    (hcn : (slot c).prog = none ∨ c = hs.objs.length)
    (hbl : ∀ c', oc = some (.cancel c') → ∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) :
    Inv E S ⟨stepO E.C q oc, ⟨hs', fun u => if u = c then ⟨some (p, cn), (slot c).stack⟩ else slot u, some c, chain, false⟩⟩ s st := by
  have lt : ∀ i, Live L none i → i < hs.objs.length := fun i hi => by obtain ⟨t, h⟩ := hc.thr hi; exact thr_lt h
  have hlc : L c = none := by
    rcases hcn with h | rfl
    · cases h1 : L c with
      | none => rfl
      | some l => obtain ⟨_, _, _, _, h2, _⟩ := hc.sus c l h1; rw [h2] at h; cases h
    · cases h1 : L hs.objs.length with
      | none => rfl
      | some l => exact absurd (lt _ (.inl (by rw [h1]; simp))) (Nat.lt_irrefl _)
  obtain ⟨hb, hbt, hw⟩ := hS.run L q hs s n oc c p cn hs' hJ hs0 hu hm hr hlc hbl
  have hsl : ∀ i, i ≠ c → (fun u => if u = c then (⟨some (p, cn), (slot c).stack⟩ : Slot) else slot u) i = slot i := fun i e => if_neg e
  have hbc : Btm hs' c → chain = [] := fun h => List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
    obtain ⟨h1, t, h2, h3⟩ := hc.chain i hi
    exact h3 (hbt h i t h1 h2)
  have hC : Com E S hs' (fun u => if u = c then ⟨some (p, cn), (slot c).stack⟩ else slot u) chain st L (updL ct c .out) dr (some c) := by
    rcases omove_run hm with ⟨rfl, t, h1⟩ | ⟨rfl, b, rfl⟩
    · exact hc.enter (fun _ _ => rfl) hc.rdy hlc ⟨t, h1, hb t h1⟩ hsl hbc
    · refine hc.enter (fun i hi => ?_) (fun o t h1 h2 h3 => outsideTid_thr hs n _ _ hc.rdy h1 h2 h3) hlc ⟨_, by rw [thr_new, if_pos rfl], by simp⟩ hsl hbc
      rw [thr_new, if_neg (Nat.ne_of_lt (lt i hi))]
  have hne : ∀ i ∈ chain, i ≠ c := fun i hi e => (hc.chain i hi).1 (e ▸ hlc)
  refine ⟨hs0, hu', .inl ⟨L, updL ct c .out, dr, c, false, none, p, cn, ⟨rfl, rfl, ?_, by rw [updL_self]; trivial, hC, fun th e => (by cases e), ?_, ?_⟩, by simp, ?_⟩⟩
  · rw [updL_self]; show (if c = c then (⟨some (p, cn), (slot c).stack⟩ : Slot) else slot c).stack = []
    rw [if_pos rfl]; exact hc.idle c hlc (by simp)
  · exact hl.off.congr fun i hi => ⟨hsl i (hne i hi), updL_ne _ _ (hne i hi), rfl⟩
  · intro i t h1 h2 h3
    refine hrn i t h1 ?_ h3
    rcases omove_run hm with ⟨rfl, -⟩ | ⟨rfl, b, rfl⟩
    · exact h2
    · rw [thr_new, if_neg (Nat.ne_of_lt (lt i (.inl h1)))] at h2; exact h2
  · rw [updL_self]; exact hw

theorem upStep {q : RSpec.Ph E.C.W} {oc : Option CEvent} (hu : Up E.C q) (hr : ReqOk E.C q oc) (ho : ∀ e, oc = some e → e.outer = true ∧ e ≠ .terminate ∧ e ≠ .instantiate ∧ e ≠ .instantiated ∧ e ≠ .trap) : Up E.C (stepO E.C q oc) := by
  cases oc with
  | none => exact hu
  | some e =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ho e rfl
    obtain ⟨w, rfl, -⟩ := hr e rfl h1
    have : E.C.step (.up w) e = .up (E.C.next w e) := by
      cases e <;> first | (exact (h2 rfl).elim) | (exact (h3 rfl).elim) | (exact (h4 rfl).elim) | (exact (h5 rfl).elim) | (simp only [RSpec.step, h1, true_or, if_true])
    simp only [stepO, this]; exact ⟨by simp, by simp, by simp⟩

theorem omove_outer {hs hs' : HState} {n : Nat} {oc : Option CEvent} {po} (h : OMove hs n oc po hs') :
    ∀ e, oc = some e → e.outer = true ∧ e ≠ .terminate ∧ e ≠ .instantiate ∧ e ≠ .instantiated ∧ e ≠ .trap := by
  intro e he
  cases h <;> first | (cases he; done) | skip
  case outsideCopy h =>
    cases he
    rcases h with ⟨-, _, -, -, -, rfl⟩ | ⟨-, _, -, -, rfl⟩ <;> simp [CEvent.outer]
  all_goals (cases he; simp [CEvent.outer])

/-- 바깥 걸음의 갈래 -/
inductive OutStep (m : Mach) (ch : List Nat) (I : Iface) : Option CEvent → Mach → Prop
  | start {nm ex args n} : m.active = none ∨ True → I.exports nm = some ex → Given m.hs ex.ft.params args → m.OutsideTid n →
      OutStep m ch I (some (.call (m.hs.objs.length + 1) nm args))
        ⟨startHs m.hs ex args n, fun u => if u = m.hs.objs.length + 1 then ⟨some (invoke m.hs.objs.length, ex.canon), (m.slot (m.hs.objs.length + 1)).stack⟩ else m.slot u,
          some (m.hs.objs.length + 1), ch, m.dead⟩
  | move {n oc hs'} : OMove m.hs n oc none hs' → OutStep m ch I oc { m with hs := hs' }
  | run {n oc c p cn hs'} : OMove m.hs n oc (some (c, p, cn)) hs' → ((m.slot c).prog = none ∨ c = m.hs.objs.length) →
      OutStep m ch I oc ⟨hs', fun u => if u = c then ⟨some (p, cn), (m.slot c).stack⟩ else m.slot u, some c, ch, m.dead⟩

/-- 도는 칸이 스스로 하는 일이 아니면 바깥 걸음이다 -/
theorem out_of {I : Iface} {m m' : Mach} {oc : Option CEvent} (h : MStep I m none oc m') (ho : ∀ a, m.active = some a → ∃ g k c, (m.slot a).prog = some (.turn g k, c)) :
    (∃ a g k c, m.active = some a ∧ (m.slot a).prog = some (.turn g k, c) ∧ g m.hs = true ∧ m' = m.run a k c ∧ oc = none) ∨
    (∃ th, m.active = none ∧ m.hs.threadReady th = true ∧ oc = none ∧ m' = { m.wake th with active := some th, chain := [] }) ∨
    ∃ ch, m.outside = some ch ∧ OutStep m ch I oc m' := by
  generalize hoe : (none : Option Ev) = oe at h
  cases h <;> first | (cases hoe; done) | skip
  case turnDone a d k c h1 h2 h3 h4 => exact .inl ⟨a, d, k, c, h2, h3, h4, rfl, rfl⟩
  case tick th h1 h2 h3 => exact .inr (.inl ⟨th, h2, h3, rfl, rfl⟩)
  case start ch nm ex args n h1 h2 h3 h4 h5 =>
    refine .inr (.inr ⟨ch, h2, ?_⟩)
    have := OutStep.start (m := m) (ch := ch) (I := I) (nm := nm) (n := n) (.inr trivial) h3 h4 h5
    simpa [startHs, HState.newObj, Mach.newSlot, Mach.run, Mach.setProg, Mach.setSlot] using this
  case cancel ch c t task h1 h2 h3 h4 h5 h6 h7 => exact .inr (.inr ⟨ch, h2, .run (n := 0) (.cancel h4 h5 h6 h7) (.inl h3)⟩)
  case importStart ch sub x n h1 h2 h3 h4 h5 => exact .inr (.inr ⟨ch, h2, .run (.importStart h3 h4) (.inr rfl)⟩)
  case importRet ch sub x rs n h1 h2 h3 h4 h5 h6 => exact .inr (.inr ⟨ch, h2, .run (.importRet h3 h4 h5) (.inr rfl)⟩)
  case importCancelled ch sub x n h1 h2 h3 h4 h5 h6 => exact .inr (.inr ⟨ch, h2, .run (.importCancelled h3 h4 h5) (.inr rfl)⟩)
  case newEnds ch stream t h1 h2 => exact .inr (.inr ⟨ch, h2, .move (n := 0) .newEnds⟩)
  case newErrorContext ch v h1 h2 h3 => exact .inr (.inr ⟨ch, h2, .move (n := 0) (.newErrorContext h3)⟩)
  case outsideCopy ch e x b ev n h1 h2 h3 h4 h5 h6 h7 h8 => exact .inr (.inr ⟨ch, h2, .run (.outsideCopy h3 h4 h5 h6 h7) (.inr rfl)⟩)
  case outsideCancel ch e x n h1 h2 h3 h4 h5 h6 h7 => exact .inr (.inr ⟨ch, h2, .run (.outsideCancel h3 h4 h5 h6) (.inr rfl)⟩)
  case outsideDrop ch e x n h1 h2 h3 h4 h5 h6 h7 h8 => exact .inr (.inr ⟨ch, h2, .run (.outsideDrop h3 h4 h5 h6 h7) (.inr rfl)⟩)
  case outsideEvent ch e x n h1 h2 h3 h4 h5 h6 h7 => exact .inr (.inr ⟨ch, h2, .run (.outsideEvent h3 h4 h5 h6) (.inr rfl)⟩)
  all_goals
    obtain ⟨g, k, c, h⟩ := ho _ ‹m.active = some _›
    simp_all

end

end Jeongbon.Assemble.React
