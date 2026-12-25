import Jeongbon.Assemble.Sched
import Jeongbon.Assemble.CompVerify

/-!
# 성분 프로그램 WP의 엔진 1: 불변식과 그 작은 바뀜 (무신뢰, design.md 8.12.1의 2)

`Com`: 돌고 있거나 자리를 내준 칸들에 대해 기계(호스트 상태, 칸, 사슬, 코어 스택)가 지키는 것.
칸마다 문맥(`Ct`)을 유령으로 들고 다닌다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

@[simp] theorem updL_self {α : Type u} (f : Nat → α) (i : Nat) (x : α) : updL f i x i = x := if_pos rfl
theorem updL_ne {α : Type u} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : updL f i x j = f j := if_neg h

/-! ## 호스트 상태 -/

def tidOf (hs : HState) (a : Nat) : Nat := ((hs.thread? a).map (·.tid)).getD 0

theorem thr_set {hs : HState} {a : Nat} {t : ThreadObj} (h : hs.thread? a = some t) (t' : ThreadObj) (o : Nat) :
    (hs.setObj a (.thread t')).thread? o = if o = a then some t' else hs.thread? o := by
  have hlt : a < hs.objs.length := by
    unfold HState.thread? HState.obj at h
    by_cases hl : a < hs.objs.length
    · exact hl
    · rw [List.getElem?_eq_none (by omega)] at h; cases h
  unfold HState.thread? HState.obj HState.setObj
  dsimp only
  by_cases e : o = a
  · subst e; rw [if_pos rfl, List.getElem?_set_self hlt]
  · rw [if_neg e, List.getElem?_set_ne (fun h => e h.symm)]

theorem thr_lt {hs : HState} {a : Nat} {t : ThreadObj} (h : hs.thread? a = some t) : a < hs.objs.length := by
  unfold HState.thread? HState.obj at h
  by_cases hl : a < hs.objs.length
  · exact hl
  · rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem thr_modT {hs : HState} {a : Nat} {t : ThreadObj} (h : hs.thread? a = some t) (f : ThreadObj → ThreadObj) (o : Nat) :
    (modT hs a f).thread? o = if o = a then some (f t) else hs.thread? o := by
  unfold modT; rw [h]; exact thr_set h _ _

theorem thr_new {hs : HState} (x : Obj) (o : Nat) : (hs.newObj x).2.thread? o =
    if o = hs.objs.length then (match x with | .thread t => some t | _ => none) else hs.thread? o := by
  unfold HState.thread? HState.obj HState.newObj
  dsimp only
  by_cases e : o = hs.objs.length
  · subst e; rw [if_pos rfl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; cases x <;> rfl
  · rw [if_neg e]
    by_cases hl : o < hs.objs.length
    · rw [List.getElem?_append_left hl]
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := hs.objs) (by omega),
        List.getElem?_eq_none (by simp; omega)]

theorem TS.refl (hs : HState) : TS hs hs := fun _ _ h => h
theorem TS.trans {a b c : HState} (h : TS a b) (h' : TS b c) : TS a c := fun o tk h1 => h' o tk (h o tk h1)
theorem TS.set {hs : HState} {a : Nat} {t : ThreadObj} (h : hs.thread? a = some t) (t' : ThreadObj) : TS hs (hs.setObj a (.thread t')) := fun o tk h1 => by
  have e : a ≠ o := by
    rintro rfl
    unfold HState.thread? at h; unfold HState.task? at h1
    split at h <;> simp_all
  unfold HState.task? HState.obj HState.setObj at *
  dsimp only; rw [List.getElem?_set_ne e]; exact h1
theorem TS.mod (hs : HState) (a : Nat) (f : ThreadObj → ThreadObj) : TS hs (modT hs a f) := by
  unfold modT; split
  · rename_i t h; exact TS.set h _
  · exact TS.refl _
theorem TS.new (hs : HState) (x : Obj) : TS hs (hs.newObj x).2 := fun o tk h1 => by
  unfold HState.task? HState.obj HState.newObj at *
  dsimp only
  by_cases hl : o < hs.objs.length
  · rw [List.getElem?_append_left hl]; exact h1
  · rw [List.getElem?_eq_none (by omega)] at h1; cases h1

/-- 태스크가 그대로인 까닭 -/
macro "ts_same" : tactic => `(tactic| first
  | exact TS.refl _ | exact TS.mod _ _ _ | exact TS.new _ _ | exact (TS.new _ _).trans (TS.new _ _)
  | exact TS.set (by assumption) _ | fail "태스크가 그대로임을 보이지 못했다")

theorem modThread_eq (m : Mach) (a : Nat) (f : ThreadObj → ThreadObj) : m.modThread a f = { m with hs := modT m.hs a f } := by
  unfold Mach.modThread modT; split <;> simp_all

theorem tid_eq (m : Mach) (a : Nat) : m.tid a = tidOf m.hs a := rfl

theorem tidOf_of {hs : HState} {a : Nat} {t : ThreadObj} (h : hs.thread? a = some t) : tidOf hs a = t.tid := by
  unfold tidOf; rw [h]; rfl

/-! ## 칸의 문맥 -/

/-- 아무 데서도 서지 않는 조건 -/
def NoP {C : RSpec} {Λ : Type u} : SP C Λ := fun _ _ => False

/-- 칸이 무엇을 하고 있는가 (유령) -/
inductive Ct (C : RSpec) (Λ : Type u) : Type u where
  /-- 스레드의 몸체를 돌고 있다. `D`: 바로 이어받은 채 끝나면 줄 것 -/
  | base (D : SP C Λ)
  /-- 코어가 부른 import의 프로그램을 돌고 있다 -/
  | imp (fr : Frame) (act : Activation) (An : List (CoreValType × Nat) → SP C Λ) (D : SP C Λ)
  /-- 코어가 돌고 있다 -/
  | core (fr : Frame) (act : Activation) (D : SP C Λ)
  /-- 바깥이 시작한 칸 -/
  | out

namespace Ct
variable {C : RSpec} {Λ : Type u}

def stack : Ct C Λ → List Frame
  | .imp fr _ _ _ | .core fr _ _ => [fr]
  | _ => []

def acts : Ct C Λ → List Activation
  | .imp _ a _ _ | .core _ a _ => [a]
  | _ => []

def own : Ct C Λ → Prop
  | .out => False
  | _ => True

def prog : Ct C Λ → Prop
  | .core _ _ _ => False
  | _ => True

def D : Ct C Λ → SP C Λ
  | .base D | .imp _ _ _ D | .core _ _ D => D
  | .out => NoP

def An : Ct C Λ → List (CoreValType × Nat) → SP C Λ
  | .imp _ _ An _ => An
  | _ => Never
end Ct

section
variable (E : Env0) {Λ : Type u} (S : Sys E.C Λ)

def Ct.sem : Ct E.C Λ → Sem E.C Λ
  | .base _ => SX E S
  | _ => (SX E S).nc

def Ct.Go (a : Nat) (cn : Canon) : Ct E.C Λ → Body → SP E.C Λ
  | .base D => fun b w s => (SX E S).B b a cn D w s
  | _ => Never

def Ct.Q (a : Nat) : Ct E.C Λ → SP E.C Λ
  | .base D => Exit E S a D
  | .out => Exit E S a NoP
  | _ => NoP

/-- 문맥 `ct`인 칸 `a`에 프로그램 `p`가 남았다 -/
def PW (ct : Ct E.C Λ) (a : Nat) (cn : Canon) (p : Prog Unit) : SP E.C Λ :=
  TWP E S (ct.sem E S) ct.An (ct.Go E S a cn) cn a p (fun _ => ct.Q E S a)

/-- 코어 호출이 돌아온 뒤 -/
def RetQ (a : Nat) (fr : Frame) (D : SP E.C Λ) : List val → SP E.C Λ := fun vs w s =>
  ∀ rs, coreResults vs = some rs → PW E S (.base D) a fr.canon (fr.k (some rs)) w s

/-- 코어가 도는 동안 -/
def HWc (a : Nat) (fr : Frame) (D : SP E.C Λ) (T : Prop) (w : Wd E.C Λ) (s : store) (f : frame) (l : List instr) : Prop :=
  HW E.I (hostOf E S (SX E S) a fr.canon T) E.names (Ft T E.C.depth) (CPost E (RetQ E S a fr D)) w (.«%;%» s f) l

def CtOk (a : Nat) : Ct E.C Λ → Prop
  | .imp fr act An D => fr.k none = .trap ∧ act.boot = none ∧ act.waitx = none ∧ ∃ (T : Prop) (fa : Nat) (args : List val) (fi : funcinst) (t1 t2 : List valtype) (K : List instr → List instr),
      act.wait = some (fa, args) ∧ AtHost act.frame act.instrs fa fi t1 t2 args K ∧ E.F[fa]? = some fi ∧ (T ∨ sdepth act.instrs ≤ E.C.depth) ∧
      ∀ rs w s, An rs w s → w.fr = none → (T → TrapOk E.C w.q) ∧ ∀ vs, CarriesAll rs vs → WellTyped s vs t2 → HWc E S a fr D T w s act.frame (K (vs.map val.to_instr))
  | .core fr act _ => fr.k none = .trap ∧ act.boot = none ∧ act.waitx = none ∧ act.wait = none
  | _ => True

/-! ## 자리를 내준 칸 -/

/-- 사슬에 든(또는 바깥 차례인) 칸 -/
def ChF (i : Nat) (l : Λ) (d : Bool × Option Nat) (ct : Ct E.C Λ) (cn : Canon) (p : Prog Unit) : Prop :=
  (∃ g k, p = .turn g k ∧ Back E S i l d.1 (fun _ hs _ => g hs = true) id (PW E S ct i cn k)) ∨
  (∃ task k, p = .waitResolved task k ∧ Back E S i l d.1 (fun _ hs _ => Resolved hs task) id (PW E S ct i cn k) ∧
    BackT E S i l task) ∨
  ∃ c, d.2 = some c ∧ BackR E S i c l d.1 (PW E S ct i cn p)

def Sus (hs : HState) (slot : Nat → Slot) (i : Nat) (l : Λ) (ct : Ct E.C Λ) (d : Bool × Option Nat) : Prop :=
  ∃ t p cn, hs.thread? i = some t ∧ slot i = ⟨some (p, cn), ct.stack⟩ ∧ ct.prog ∧
    ((t.status = .blocked ∧ BackW E S i l (PW E S ct i cn p)) ∨
     (t.status ≠ .blocked ∧ ChF E S i l d ct cn p))

/-- 사슬: 바로 이어받은 칸은 부른 칸이 원하는 것을 준다 -/
def Link (slot : Nat → Slot) (ct : Nat → Ct E.C Λ) (dr : Nat → Bool × Option Nat) : Bool → SP E.C Λ → List Nat → Prop
  | d, _, [] => d = false
  | d, D, f :: rest => (d = true → ∀ w s, D w s → ∃ p cn, slot f = ⟨some (p, cn), (ct f).stack⟩ ∧
      PW E S (ct f) f cn p { w with L := updL w.L f none, dir := (dr f).1, fr := none } s) ∧ (∀ c, (dr f).2 = some c → c ≠ f ∧ c ∉ rest) ∧ Link slot ct dr (dr f).1 (ct f).D rest

/-- 자리를 내줬는데 막히지 않은 스레드는 모두 사슬에 있다 -/
def Rn (L : Nat → Option Λ) (hs : HState) (chain : List Nat) : Prop := ∀ i t, L i ≠ none → hs.thread? i = some t → t.status ≠ .blocked → i ∈ chain

/-- 돌고 있거나 자리를 내준 칸 -/
def Live (L : Nat → Option Λ) (act : Option Nat) (i : Nat) : Prop := L i ≠ none ∨ act = some i

/-- 도는 스레드와 사슬에서, export 호출이 들어온 자리는 맨 밑이다 -/
def Low (hs : HState) : List Nat → Prop
  | [] => True
  | f :: rest => (Btm hs f → rest = []) ∧ Low hs rest

theorem Low.congr {hs hs' : HState} : ∀ {l : List Nat}, Low hs l → (∀ i ∈ l, Btm hs' i → Btm hs i) → Low hs' l
  | [], _, _ => trivial
  | _ :: _, h, h1 => ⟨fun h2 => h.1 (h1 _ (List.mem_cons_self ..) h2), h.2.congr fun i hi => h1 i (.tail _ hi)⟩

theorem Low.same {hs hs' : HState} {l : List Nat} (h : Low hs l) (h1 : ∀ i ∈ l, hs'.thread? i = hs.thread? i) (hk : TS hs hs') : Low hs' l :=
  h.congr fun i hi h2 => by
    obtain ⟨t, h3, -⟩ := id h2
    exact h2.back ((h1 i hi).symm.trans h3) h3 rfl fun tk h4 => ⟨tk, hk _ _ h4, rfl⟩

structure Com (hs : HState) (slot : Nat → Slot) (chain : List Nat) (st : Nat → List Activation) (L : Nat → Option Λ)
    (ct : Nat → Ct E.C Λ) (dr : Nat → Bool × Option Nat) (act : Option Nat) : Prop where
  sus : ∀ i l, L i = some l → Sus E S hs slot i l (ct i) (dr i)
  rdy : ∀ o t, hs.thread? o = some t → t.status = .blocked → t.ready.isSome → L o ≠ none
  idle : ∀ i, L i = none → act ≠ some i → (slot i).stack = []
  act_ok : ∀ a, act = some a → L a = none ∧ ∃ t, hs.thread? a = some t ∧ t.status ≠ .blocked
  oks : ∀ i, Live L act i → CtOk E S i (ct i)
  own : ∀ i, Live L act i → (ct i).own → st (tidOf hs i) = (ct i).acts
  sts : ∀ t, st t ≠ [] → ∃ i, Live L act i ∧ (ct i).own ∧ tidOf hs i = t
  inj : ∀ i j, Live L act i → (ct i).own → Live L act j → (ct j).own → tidOf hs i = tidOf hs j → i = j
  low : Low hs (act.toList ++ chain)
  nodup : chain.Nodup
  chain : ∀ i ∈ chain, L i ≠ none ∧ ∃ t, hs.thread? i = some t ∧ t.status ≠ .blocked

end

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ}
variable {hs hs' : HState} {slot slot' : Nat → Slot} {chain chain' : List Nat} {st st' : Nat → List Activation} {L L' : Nat → Option Λ}
  {ct ct' : Nat → Ct E.C Λ} {dr dr' : Nat → Bool × Option Nat} {act act' : Option Nat}

theorem Com.thr (h : Com E S hs slot chain st L ct dr act) {i : Nat} (hi : Live L act i) : ∃ t, hs.thread? i = some t := by
  rcases hi with hi | hi
  · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨t, _, _, h1, -⟩ := h.sus i l hl; exact ⟨t, h1⟩
  · obtain ⟨-, t, h1, -⟩ := h.act_ok i hi; exact ⟨t, h1⟩

/-- 칸 `a` 하나만 바뀌는 걸음 -/
theorem Com.at (h : Com E S hs slot chain st L ct dr act) (a : Nat)
    (hT : ∀ i t, i ≠ a → Live L act i → hs.thread? i = some t → ∃ t', hs'.thread? i = some t' ∧ t'.tid = t.tid ∧ t'.status = t.status)
    (hS : ∀ i, i ≠ a → slot' i = slot i) (hL : ∀ i, i ≠ a → L' i = L i) (hct : ∀ i, i ≠ a → ct' i = ct i) (hdr : ∀ i, i ≠ a → dr' i = dr i)
    (hact : ∀ i, i ≠ a → (act' = some i ↔ act = some i))
    (hR : ∀ o t, hs'.thread? o = some t → t.status = .blocked → t.ready.isSome → L' o ≠ none)
    (a1 : ∀ l, L' a = some l → Sus E S hs' slot' a l (ct' a) (dr' a)) (a2 : L' a = none → act' ≠ some a → (slot' a).stack = [])
    (a3 : act' = some a → L' a = none ∧ ∃ t, hs'.thread? a = some t ∧ t.status ≠ .blocked) (a4 : Live L' act' a → CtOk E S a (ct' a))
    (a5 : Live L' act' a → (ct' a).own → st' (tidOf hs' a) = (ct' a).acts ∧ ∀ i, i ≠ a → Live L act i → (ct i).own → tidOf hs i ≠ tidOf hs' a)
    (b1 : ∀ i, i ≠ a → Live L act i → (ct i).own → st' (tidOf hs i) = st (tidOf hs i))
    (b2 : ∀ t, st' t ≠ [] → (Live L' act' a ∧ (ct' a).own ∧ tidOf hs' a = t) ∨ ∃ i, i ≠ a ∧ Live L act i ∧ (ct i).own ∧ tidOf hs i = t)
    (c1 : chain'.Nodup) (c2 : ∀ i ∈ chain', L' i ≠ none ∧ ∃ t, hs'.thread? i = some t ∧ t.status ≠ .blocked) (c3 : Low hs' (act'.toList ++ chain')) :
    Com E S hs' slot' chain' st' L' ct' dr' act' := by
  have live : ∀ i, i ≠ a → (Live L' act' i ↔ Live L act i) := fun i hi => by unfold Live; rw [hL i hi, hact i hi]
  have tid : ∀ i, i ≠ a → Live L act i → tidOf hs' i = tidOf hs i := fun i hi hl => by
    obtain ⟨t, h1⟩ := h.thr hl
    obtain ⟨t', h2, h3, -⟩ := hT i t hi hl h1
    rw [tidOf_of h1, tidOf_of h2, h3]
  refine ⟨?_, hR, ?_, ?_, ?_, ?_, ?_, ?_, c3, c1, c2⟩
  · intro i l hl
    by_cases e : i = a
    · subst e; exact a1 l hl
    · rw [hL i e] at hl
      obtain ⟨t, p, cn, h1, h2, h3, h4⟩ := h.sus i l hl
      obtain ⟨t', k1, k2, k3⟩ := hT i t e (.inl (by rw [hl]; simp)) h1
      refine ⟨t', p, cn, k1, by rw [hS i e, hct i e]; exact h2, by rw [hct i e]; exact h3, ?_⟩
      rw [k3, hct i e, hdr i e]; exact h4
  · intro i hl hac
    by_cases e : i = a
    · subst e; exact a2 hl hac
    · rw [hS i e]; exact h.idle i (hL i e ▸ hl) fun h1 => hac ((hact i e).mpr h1)
  · intro i hac
    by_cases e : i = a
    · subst e; exact a3 hac
    · have hac' := (hact i e).mp hac
      obtain ⟨h1, t, h2, h3⟩ := h.act_ok i hac'
      obtain ⟨t', k1, k2, k3⟩ := hT i t e (.inr hac') h2
      exact ⟨hL i e ▸ h1, t', k1, k3 ▸ h3⟩
  · intro i hl
    by_cases e : i = a
    · subst e; exact a4 hl
    · rw [hct i e]; exact h.oks i ((live i e).mp hl)
  · intro i hl ho
    by_cases e : i = a
    · subst e; exact (a5 hl ho).1
    · have hl' := (live i e).mp hl
      rw [hct i e] at ho ⊢
      rw [tid i e hl', b1 i e hl' ho]; exact h.own i hl' ho
  · intro t ht
    rcases b2 t ht with ⟨h1, h2, h3⟩ | ⟨i, h1, h2, h3, h4⟩
    · exact ⟨a, h1, h2, h3⟩
    · exact ⟨i, (live i h1).mpr h2, by rw [hct i h1]; exact h3, by rw [tid i h1 h2]; exact h4⟩
  · intro i j hi hio hj hjo e
    by_cases e1 : i = a
    · by_cases e2 : j = a
      · rw [e1, e2]
      · subst e1
        have hl' := (live j e2).mp hj
        rw [hct j e2] at hjo
        exact ((a5 hi hio).2 j e2 hl' hjo ((tid j e2 hl').symm.trans e.symm)).elim
    · have hl' := (live i e1).mp hi
      rw [hct i e1] at hio
      by_cases e2 : j = a
      · subst e2
        exact ((a5 hj hjo).2 i e1 hl' hio ((tid i e1 hl').symm.trans e)).elim
      · have hl2 := (live j e2).mp hj
        rw [hct j e2] at hjo
        rw [tid i e1 hl', tid j e2 hl2] at e
        exact h.inj i j hl' hio hl2 hjo e

theorem live_iff {act : Option Nat} {i : Nat} (h : L' i = L i) : Live L' act i ↔ Live L act i := by unfold Live; rw [h]

/-- 도는 칸의 프로그램만 바뀐다 -/
theorem Com.setSlot (h : Com E S hs slot chain st L ct dr (some a)) (hS : ∀ i, i ≠ a → slot' i = slot i) :
    Com E S hs slot' chain st L ct dr (some a) := by
  have ha := h.act_ok a rfl
  refine h.at a (fun i t _ _ h1 => ⟨t, h1, rfl, rfl⟩) hS (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) h.rdy
    (fun l hl => by rw [ha.1] at hl; cases hl) (fun _ h1 => (h1 rfl).elim) (fun _ => ha) (h.oks a) (fun h1 h2 => ⟨h.own a h1 h2, fun i h3 h4 h5 h6 => h3 (h.inj i a h4 h5 h1 h2 h6)⟩)
    (fun _ _ _ _ => rfl) (fun t ht => ?_) h.nodup h.chain h.low
  obtain ⟨i, h1, h2, h3⟩ := h.sts t ht
  by_cases e : i = a
  · subst e; exact .inl ⟨h1, h2, h3⟩
  · exact .inr ⟨i, e, h1, h2, h3⟩

/-- 프로그램이 호스트 상태를 바꾼다 -/
theorem Com.keep (h : Com E S hs slot chain st L ct dr (some a)) (hk : Keep a (fun o => L o ≠ none) hs hs') :
    Com E S hs' slot chain st L ct dr (some a) := by
  obtain ⟨h1, t, h2, h3⟩ := h.act_ok a rfl
  have tid : ∀ i, Live L (some a) i → tidOf hs' i = tidOf hs i := fun i hl => by
    obtain ⟨t, h1⟩ := h.thr hl
    obtain ⟨t', h2, h3, -⟩ := hk.old i t h1
    rw [tidOf_of h1, tidOf_of h2, h3]
  have la : Live L (some a) a := .inr rfl
  refine h.at a (fun i t _ _ h1 => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) ?_
    (fun l hl => by rw [h1] at hl; cases hl) (fun _ h1 => (h1 rfl).elim) (fun _ => ?_) (h.oks a) (fun h1 h2 => ?_)
    (fun _ _ _ _ => rfl) (fun t ht => ?_) h.nodup (fun i hi => ?_) (h.low.congr fun i hi => ?_)
  · obtain ⟨t', h2, h3, h4, -⟩ := hk.old i t h1; exact ⟨t', h2, h3, h4⟩
  · intro o t' h4 h5 h6
    rcases hk.new o t' h4 with ⟨t0, h7⟩ | ⟨-, h7⟩
    · obtain ⟨t1, h8, -, h9, h10⟩ := hk.old o t0 h7
      rw [h4] at h8; cases h8
      rcases h10 h6 with h8 | h8 | h8
      · exact h.rdy o t0 h7 (h9 ▸ h5) h8
      · exact h8
      · subst h8; rw [h2] at h7; cases h7; exact (h3 (h9 ▸ h5)).elim
    · rw [h7] at h6; cases h6
  · obtain ⟨t', h4, -, h5, -⟩ := hk.old a t h2; exact ⟨h1, t', h4, h5 ▸ h3⟩
  · rw [tid a la]; exact ⟨h.own a h1 h2, fun i h3 h4 h5 h6 => h3 (h.inj i a h4 h5 h1 h2 h6)⟩
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht
    by_cases e : i = a
    · subst e; exact .inl ⟨g1, g2, (tid _ la).trans g3⟩
    · exact .inr ⟨i, e, g1, g2, g3⟩
  · obtain ⟨h4, t, h5, h6⟩ := h.chain i hi
    obtain ⟨t', h7, -, h8, -⟩ := hk.old i t h5
    exact ⟨h4, t', h7, h8 ▸ h6⟩
  · intro k1
    obtain ⟨t0, k3⟩ : ∃ t, hs.thread? i = some t := by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨t, h2⟩
      · exact (h.chain i hi).2.imp fun _ h => h.1
    exact hk.btm i t0 k3 k1

end

end Jeongbon.Assemble.React
