import Jeongbon.Assemble.ReactS

/-!
# 표준 불변식 위의 `canon lift` 1: 자리를 내주고 돌려받기 (무신뢰, design.md 8.12.1의 2)
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {W : CW E.C G} {L L' : Nat → Option (Memo E.C G)} {hs hs' : HState} {act act' : Option Nat} {i a : Nat}

theorem MemoOk.congr {sh} {m : Memo E.C G} (h : MemoOk E K sh hs L act i m) (h1 : ∀ task, i = task + 1 → L' (task + 2) = none → act' ≠ some (task + 2) → L (task + 2) = none ∧ act ≠ some (task + 2))
    (h2 : ∀ task, m.on = some task → L' (task + 1) = L (task + 1) ∨ L' (task + 1) = none) : MemoOk E K sh hs L' act' i m := by
  cases m with
  | dead => exact h.elim
  | call b task =>
    obtain ⟨h3, h4, tk, h5, h6, h6'⟩ := h
    exact ⟨h3, h4, tk, h5, fun a1 a2 a3 => h6 a1 (h1 _ h3.1 a2 a3).1 (h1 _ h3.1 a2 a3).2, h6'⟩
  | wait so g tk th =>
    refine ⟨h.1, ?_, h.2.2⟩
    unfold CalOk
    rcases h2 _ rfl with e | e <;> rw [e]
    · exact h.2.1
    · exact .inl rfl
  | turn so g tk th =>
    refine ⟨h.1, ?_, h.2.2⟩
    unfold CalOk
    rcases h2 _ rfl with e | e <;> rw [e]
    · exact h.2.1
    · exact .inl rfl

/-- 맡은 태스크의 부른 자리 -/
theorem MemoOk.cal {sh} {m : Memo E.C G} (h : MemoOk E K sh hs L act i m) {task : Nat} (h1 : m.on = some task) :
    (∃ t, hs.task? task = some t) ∧ (∃ t, hs.thread? (task + 1) = some t ∧ side t = false) ∧ task + 2 ≤ i := by
  cases m with
  | dead => exact h.elim
  | call => cases h1
  | wait so g tk th =>
    cases h1
    obtain ⟨k, tk', h2, -⟩ := h.1.tsk
    obtain ⟨t, h3, -, -, h4⟩ := h.1.cal
    exact ⟨⟨_, h2⟩, ⟨t, h3, h4⟩, h.1.le⟩
  | turn so φ tk th =>
    cases h1
    obtain ⟨k, h2⟩ := h.1.tsk
    obtain ⟨t, h3, -, -, h4⟩ := h.1.cal
    exact ⟨⟨_, h2⟩, ⟨t, h3, h4⟩, h.1.le⟩

theorem updL_eq' {Λ : Type u} (L : Nat → Option Λ) (i : Nat) (x : Option Λ) : updL L i x i = x := by unfold updL; rw [if_pos rfl]
theorem updL_ne' {Λ : Type u} (L : Nat → Option Λ) {i j : Nat} (h : j ≠ i) (x : Option Λ) : updL L i x j = L j := by unfold updL; rw [if_neg h]

/-- 일하는 스레드의 번호는 남의 부른 자리가 아니다 -/
theorem Slt.not_cal {tk th} (h : Slt hs a tk th) {task : Nat} (h1 : ∃ t, hs.task? task = some t) (h2 : ∃ t, hs.thread? (task + 1) = some t ∧ side t = false) : a ≠ task + 1 := by
  rintro rfl
  obtain ⟨t, h3, h4⟩ := h2
  rw [h.thr] at h3; cases h3
  rcases h.num with ⟨-, h5⟩ | ⟨h5, -⟩
  · obtain ⟨t, h2, -⟩ := h.cal
    obtain ⟨t', h3⟩ := h1
    have e : th.task + 1 = task := by omega
    rw [e, thr_obj] at h2; rw [tsk_obj, h2] at h3; cases h3
  · rw [h4] at h5; cases h5

/-- 도는 스레드는 멈춰 선 스레드가 아니다 -/
theorem Base.pk_act (h : Base E K W L hs act) (ha : L a = none) : W.pk a = none := by
  cases hp : W.pk a with
  | none => rfl
  | some b => obtain ⟨_, _, _, _, _, h1, -⟩ := h.ext.pks _ _ hp; rw [ha] at h1; cases h1

theorem Ext.park {sh tb pk sd pm} (h : Ext sh tb pk sd pm L hs (some a)) (ha : L a = none) (m : Memo E.C G) (hm : ∀ th, m.thr = some th → side th = true → sd a = true) (hrd : ∀ so g tk th r, m = .wait so g tk th → th.ready = some r → ∃ t, hs.thread? a = some t ∧ t.ready = some r) : Ext sh tb pk sd pm (updL L a (some m)) hs none := by
  refine h.map (fun t h2 _ _ => ?_) (fun i b _ h2 => ?_) (fun i m' th h2 h3 h4 => ?_) fun i so g tk th r h2 h3 => ?_
  · by_cases e : t + 2 = a
    · rw [e, updL_eq'] at h2; cases h2
    · rw [updL_ne' _ e] at h2; exact ⟨h2, by simpa using Ne.symm e⟩
  · exact updL_ne' _ (by rintro rfl; exact h2 ha) _
  · by_cases e : i = a
    · rw [e, updL_eq'] at h2; cases h2; rw [e]; exact hm _ h3 h4
    · rw [updL_ne' _ e] at h2; exact h.sds _ _ _ h2 h3 h4
  · by_cases e : i = a
    · rw [e, updL_eq'] at h2; cases h2; rw [e]; exact .inr (hrd _ _ _ _ _ rfl h3)
    · exact .inl (updL_ne' _ e _).symm

theorem Base.park (h : Base E K W L hs (some a)) (ha : L a = none) {tk th} (hs1 : Slt hs a tk th) {m : Memo E.C G} (hm : MemoOk E K W.sh hs (updL L a (some m)) none a m) (hsn : ∀ th, m.thr = some th → side th = true → W.sd a = true)
    (hrd : ∀ so g tk th r, m = .wait so g tk th → th.ready = some r → ∃ t, hs.thread? a = some t ∧ t.ready = some r := by rintro _ _ _ _ _ ⟨⟩) :
    Base E K { W with L := upd W.L a (gOf (some m)) } (updL L a (some m)) hs none := by
  refine ⟨h.rel, h.ex, fun i => ?_, h.tab, fun i m' hi => ?_, h.ext.park ha m hsn hrd⟩
  · unfold updL; simp only [upd]; split <;> first | rfl | exact h.gs i
  · by_cases e : i = a
    · subst e; rw [updL_eq'] at hi; cases hi; exact hm
    · rw [updL_ne' _ e] at hi
      have h1 := h.mem i m' hi
      refine h1.congr (fun task e1 h2 _ => ?_) fun task h3 => .inl ?_
      · by_cases e2 : task + 2 = a
        · rw [e2, updL_eq'] at h2; cases h2
        · rw [updL_ne' _ e2] at h2; exact ⟨h2, by simpa using Ne.symm e2⟩
      · obtain ⟨h4, h5, -⟩ := h1.cal h3
        exact updL_ne' _ (Ne.symm (hs1.not_cal h4 h5)) _

theorem upd_same {α : Type} {f : Nat → α} {i : Nat} {x : α} (h : f i = x) : upd f i x = f := by
  funext j; unfold upd; split
  · rename_i e; rw [e, h]
  · rfl

theorem Ext.unpark {sh tb pk sd pm} (h : Ext sh tb pk sd pm L hs none) (b : Bool) : Ext sh tb (upd pk a none) sd (upd pm a b) (updL L a none) hs (some a) := by
  refine ⟨fun t b' c h1 => ⟨(h.shs t b' c h1).1, fun h2 h3 => (h.shs t b' c h1).2 ?_ (by simp)⟩, h.tbs, fun i b' h1 => ?_, h.shc, fun i m' th h2 h3 h4 => ?_, fun i so g tk th r h1 h2 => ?_⟩
  · rwa [updL_ne' _ (by rintro rfl; exact h3 rfl)] at h2
  · simp only [upd] at h1
    split at h1
    · cases h1
    · rename_i e
      obtain ⟨so, g, tk, th, t, h2, h3⟩ := h.pks _ _ h1
      exact ⟨so, g, tk, th, t, by rw [updL_ne' _ e]; exact h2, h3⟩
  · by_cases e : i = a
    · rw [e, updL_eq'] at h2; cases h2
    · rw [updL_ne' _ e] at h2; exact h.sds _ _ _ h2 h3 h4
  · by_cases e : i = a
    · rw [e, updL_eq'] at h1; cases h1
    · rw [updL_ne' _ e] at h1; simp only [upd]; rw [if_neg e]; exact h.prm _ _ _ _ _ _ h1 h2

theorem Base.unpark1 (h : Base E K W L hs none) {m : Memo E.C G} (ha : L a = some m) (b : Bool) :
    Base E K { W with L := upd W.L a none, pk := upd W.pk a none, pm := upd W.pm a b } (updL L a none) hs (some a) := by
  refine ⟨h.rel, h.ex, fun i => ?_, h.tab, fun i m' hi => ?_, h.ext.unpark b⟩
  · unfold updL; simp only [upd]; split <;> first | rfl | exact h.gs i
  · by_cases e : i = a
    · subst e; rw [updL_eq'] at hi; cases hi
    · rw [updL_ne' _ e] at hi
      refine (h.mem i m' hi).congr (fun task e1 h2 h3 => ?_) fun task _ => ?_
      · rw [updL_ne' _ (by rintro rfl; exact h3 rfl)] at h2; exact ⟨h2, by simp⟩
      · by_cases e2 : task + 1 = a
        · exact .inr (by rw [e2, updL_eq'])
        · exact .inl (updL_ne' _ e2 _)

theorem Base.unpark (h : Base E K W L hs none) {m : Memo E.C G} (ha : L a = some m) (hp : ∀ so g tk th, m ≠ .wait so g tk th) :
    Base E K { W with L := upd W.L a none } (updL L a none) hs (some a) := by
  have h0 : W.pk a = none := by
    cases h1 : W.pk a with
    | none => rfl
    | some b => obtain ⟨_, _, _, _, _, h2, -⟩ := h.ext.pks _ _ h1; rw [ha] at h2; cases h2; exact (hp _ _ _ _ rfl).elim
  have := h.unpark1 ha (W.pm a)
  rw [show upd W.pk a none = W.pk by funext j; unfold upd; split <;> simp_all, show upd W.pm a (W.pm a) = W.pm by funext j; unfold upd; split <;> simp_all] at this
  exact this

/-- 멈춰 선 표시를 단다 -/
theorem Base.setPk (h : Base E K W L hs act) {o so g tk th t b} (h1 : L o = some (.wait so g tk th)) (h2 : th.ready = none) (h3 : hs.thread? o = some t) (h4 : t.ready = if b then none else some .always) (h5 : b = false → t.index ≠ none) :
    Base E K { W with pk := upd W.pk o (some b) } L hs act :=
  ⟨h.rel, h.ex, h.gs, h.tab, h.mem, ⟨h.ext.shs, h.ext.tbs, fun i b' hi => by
    simp only [upd] at hi; split at hi
    · rename_i e; subst e; cases hi; exact ⟨so, g, tk, th, t, h1, h2, h3, h4, h5⟩
    · exact h.ext.pks i b' hi, h.ext.shc, h.ext.sds, h.ext.prm⟩⟩

/-- 번호를 안다 -/
theorem Base.setTb (h : Base E K W L hs act) {i o t} (h1 : hs.thread? o = some t) (h2 : t.index = some i) : Base E K { W with tb := upd W.tb i (some o) } L hs act :=
  ⟨h.rel, h.ex, h.gs, h.tab, h.mem, ⟨h.ext.shs, fun j o' hj => by
    simp only [upd] at hj; split at hj
    · rename_i e; subst e; cases hj; exact ⟨t, h1, h2⟩
    · exact h.ext.tbs j o' hj, h.ext.pks, h.ext.shc, h.ext.sds, h.ext.prm⟩⟩

theorem CW.updL_id {W : CW E.C G} (h : W.L a = none) : { W with L := upd W.L a none } = W := by
  have : upd W.L a none = W.L := by funext j; simp only [upd]; split <;> simp_all
  rw [this]

end

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {I : CW E.C G → store → Prop} {W : CW E.C G} {L : Nat → Option (Memo E.C G)} {hs : HState} {a : Nat} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C G)} {Go : Body → SP E.C (Memo E.C G)} {cn : Canon} {α β : Type} {Q : β → SP E.C (Memo E.C G)} {q : RSpec.Ph E.C.W}
variable {X : Sem E.C (Memo E.C G)}

def NoTurn (L : Nat → Option (Memo E.C G)) : Prop := ∀ i so φ tk th, L i ≠ some (.turn so φ tk th)

/-- 태스크를 맡아 돌고 있는 스레드 -/
structure Wk (a : Nat) (tk : TaskObj) (th : ThreadObj) (W : CW E.C G) (wd : Wd E.C (Memo E.C G)) : Prop where
  run : Run E K a W wd
  slt : Slt wd.hs a tk th
  st : th.status ≠ .blocked
  nt : NoTurn wd.L
  cal : CalOk wd.L th.task
  sd : side th = true → W.sh th.task ≠ none
  sn : side th = true → W.sd a = true

/-- 여럿이 나눠 쓰는 태스크의 지금 -/
theorem Wk.shs {tk th wd} (h : Wk (K := K) a tk th W wd) {b c : Bool} (h1 : W.sh th.task = some (b, c)) : ShOk b c tk.state ∧ tk.thread = some (th.task + 2) := by
  obtain ⟨⟨tk', h2, h3⟩, -⟩ := h.run.base.ext.shs _ _ _ h1
  obtain ⟨k, h4⟩ := h.slt.tsk
  rw [h2] at h4; cases h4; exact h3

theorem ShOk.ne {b c : Bool} {st : TaskState} (h : ShOk b c st) : st ≠ .INITIAL := by
  unfold ShOk at h; rintro rfl; revert h; cases b <;> cases c <;> simp

/-- 아직 들어오지 않은 태스크는 스레드가 하나다 -/
theorem Wk.solo {tk th wd} (h : Wk (K := K) a tk th W wd) (h1 : tk.state = .INITIAL) : W.sh th.task = none := by
  cases h2 : W.sh th.task with
  | none => rfl
  | some p => exact ((h.shs (b := p.1) (c := p.2) h2).1.ne h1).elim

/-- 태스크의 첫 스레드이다 -/
theorem Wk.main {tk th wd} (h : Wk (K := K) a tk th W wd) (h1 : W.sh th.task = none ∨ tk.thread = some a) : side th = false ∧ a = th.task + 2 := by
  rcases h.slt.num with h2 | ⟨h2, h3⟩
  · exact h2
  · exfalso
    rcases h1 with h1 | h1
    · exact h.sd h2 h1
    · cases h4 : W.sh th.task with
      | none => exact h.sd h2 h4
      | some p => have := (h.shs (b := p.1) (c := p.2) h4).2; rw [h1] at this; injection this; omega

/-- **바깥 차례**: 바깥 일이 지키는 `P`를 세우고, 끝나면 `P`를 돌려받는다 -/
theorem w_turn {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {P : CW E.C G → store → Prop} (hP : P W s) (hM : Moves E K P) {dn : HState → Bool} {f : Unit → Prog β}
    (h1 : ∀ W' L' hs' s', P W' s' → StOk E s' → dn hs' = true → (W'.sh th.task).isNone = (W.sh th.task).isNone → Wk (K := K) a tk th W' ⟨.up W'.w, hs', L', d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨.up W'.w, hs', L', d, none⟩ s') :
    TWP E (stdS E K I) X An Go cn a ((outsideTurn dn).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have hla := h.run.la; have hb := h.run.base
  dsimp only at hla hb
  have hwa : W.L a = none := by rw [hb.gs, hla]; rfl
  refine ⟨rfl, .inr ⟨.turn (W.sh th.task).isNone P tk th, ⟨W, P, h.run.q, ?_, .inl ⟨a, _, tk, th, updL_eq' _ _ _, fun i so φ tk' th' h2 => ?_⟩, hP⟩, ?_⟩⟩
  · have := hb.park hla h.slt (m := .turn (W.sh th.task).isNone P tk th) ⟨h.slt, ?_, h.st, hM, rfl, fun h2 => by cases h3 : W.sh th.task with | none => exact (h.sd h2 h3).elim | some => rfl⟩ (by rintro _ ⟨⟩; exact h.sn)
    · have e : ({ W with L := upd W.L a (gOf (some (.turn (W.sh th.task).isNone P tk th))) } : CW E.C G) = W := CW.updL_id hwa
      rw [e] at this; exact this
    · have := h.slt.le
      unfold CalOk; rw [updL_ne' _ (by omega)]; exact h.cal
  · by_cases e : i = a
    · exact e
    · rw [updL_ne' _ e] at h2; exact (h.nt _ _ _ _ _ h2).elim
  · rintro L' q' hs' s' ⟨W', P', rfl, hb', hp', h3⟩ hs0 hu hl hd
    have hu' : ∀ i so φ tk th, L' i = some (.turn so φ tk th) → i = a := by
      rcases hp' with ⟨a', _, _, _, h4, h5⟩ | ⟨h4, -⟩
      · obtain rfl := h5 _ _ _ _ _ hl; exact h5
      · exact (h4 _ _ _ _ _ hl).elim
    have : P' = P := by
      rcases hp' with ⟨a', _, _, _, h4, h5⟩ | ⟨h4, -⟩
      · obtain rfl := h5 _ _ _ _ _ hl; rw [hl] at h4; cases h4; rfl
      · exact (h4 _ _ _ _ _ hl).elim
    subst this
    have hm := hb'.mem _ _ hl
    have hwa' : W'.L a = none := by rw [hb'.gs, hl]; rfl
    have hb2 := hb'.unpark hl (by simp)
    rw [CW.updL_id hwa'] at hb2
    refine h1 W' _ hs' s' h3 hs0 hd hm.2.2.2.2.1 ⟨⟨rfl, rfl, hb2, updL_eq' _ _ _, ⟨th, hm.1.thr, hm.2.2.1⟩⟩, hm.1, hm.2.2.1, fun i so φ tk' th' h4 => ?_, ?_, fun h5 h6 => (by have := hm.2.2.2.2; rw [h6] at this; have := this.1.trans (this.2 h5); cases this), fun h5 => hb'.ext.sds _ _ _ hl rfl h5⟩
    · by_cases e : i = a
      · subst e; dsimp only at h4; rw [updL_eq'] at h4; cases h4
      · dsimp only at h4; rw [updL_ne' _ e] at h4; exact e (hu' _ _ _ _ _ h4)
    · have := hm.1.le
      unfold CalOk; dsimp only
      rw [updL_ne' _ (by omega)]; exact hm.2.1


/-! ## 자기 스레드와 태스크를 고친다 -/

theorem Wk.la {tk th wd} (h : Wk (K := K) a tk th W wd) : wd.L a = none := h.run.la

/-- 태스크의 상태가 바뀌면 나눠 쓰는 표시도 바뀐다 -/
def CW.shS (W : CW E.C G) (task : Nat) (f : Bool × Bool → Bool × Bool) : CW E.C G := { W with sh := fun t => if t = task then (W.sh t).map f else W.sh t }

theorem CW.shS_none {W : CW E.C G} {task : Nat} (h : W.sh task = none) (f) : W.shS task f = W := by
  have : (fun t => if t = task then (W.sh t).map f else W.sh t) = W.sh := by funext t; split <;> simp_all
  unfold CW.shS; rw [this]

theorem CW.shS_id {W : CW E.C G} {task : Nat} : W.shS task id = W := by
  have : (fun t => if t = task then (W.sh t).map id else W.sh t) = W.sh := by funext t; split <;> simp
  unfold CW.shS; rw [this]

/-- 태스크를 고치는 방식: 스레드가 하나면 마음대로, 여럿이면 상태와 결과만 -/
def TkSet (sh : Option (Bool × Bool)) (f : Bool × Bool → Bool × Bool) (a b : TaskObj) : Prop :=
  sh = none ∨ (b = { a with state := b.state, result := b.result, numBorrows := b.numBorrows } ∧ (a.state = .RESOLVED → b.state = .RESOLVED) ∧ ∀ p, sh = some p → ShOk p.1 p.2 a.state → ShOk (f p).1 (f p).2 b.state)

theorem TkSet.same {sh a} {k : Nat} : TkSet sh id a { a with numBorrows := k } := .inr ⟨rfl, id, fun _ _ h => h⟩

/-- 한 태스크를 맡은 스레드가 자기 것만 바꾸었다 -/
theorem Base.own {b : HState} {V : HV} {task : Nat} {tk0 tk : TaskObj} {th0 th : ThreadObj} {g : Nat → Option Nat} {n : Nat} {e : Option Nat} (hb : Base E K W L b (some a)) (hla : L a = none)
    (hs1 : Slt b a tk0 th0) (hnt : NoTurn L) (hsd : side th0 = true → W.sh task ≠ none) (O : Own b V task a tk th g n true e hs) (hk : TabKeep (fun o => o = task ∨ o = a) b hs) (hth : th.task = task) (hth0 : th0.task = task)
    (hsi : side th = side th0) (hix : ∀ i, th0.index = some i → th.index = some i) {f : Bool × Bool → Bool × Bool} (hf : TkSet (W.sh task) f tk0 tk)
    (hfr : tk.ft = tk0.ft ∧ tk.resolver = tk0.resolver := by exact ⟨rfl, rfl⟩) :
    Base E K { W.shS task f with V := V, nt := n, ex := e } L hs (some a) ∧ ((∀ j, th.index = some j → g j = some a) → Slt hs a tk th) := by
  subst hth0
  have hc := hs1.cal; have ht0 := hs1.thr; have hle := hs1.le
  obtain ⟨k0, htk⟩ := hs1.tsk
  have hc' : ∃ t, hs.thread? (th0.task + 1) = some t ∧ t.status ≠ .blocked ∧ t.task = th0.task ∧ side t = false := by
    obtain ⟨t, h1, h2⟩ := hc
    exact ⟨t, O.sk.thr _ _ (by omega) h1, h2⟩
  have dis : ∀ {o}, (∃ t, b.thread? o = some t) → (∃ t, b.task? o = some t) → False := by
    rintro o ⟨t, h1⟩ ⟨t', h2⟩
    rw [thr_obj] at h1; rw [tsk_obj, h1] at h2; cases h2
  have hsh : ∀ t, ((W.shS th0.task f).sh t).isNone = (W.sh t).isNone := by
    intro t; unfold CW.shS; dsimp only; split <;> simp
  have hxt : ∀ o t, (o = th0.task ∨ o = a) → b.thread? o = some t → t = th0 ∧ o = a := by
    rintro o t (rfl | rfl) h
    · exact (dis ⟨_, h⟩ ⟨_, htk⟩).elim
    · rw [ht0] at h; cases h; exact ⟨rfl, rfl⟩
  refine ⟨⟨O.rel', O.ex, hb.gs, ⟨g, O.tab⟩, fun i m hi => ?_, ?_⟩, fun hidx => ⟨O.thr, ⟨tk.numBorrows, by rw [hth]; exact O.tsk⟩, by rw [hth, hsi]; exact hs1.num, fun j hj => by rw [O.tab.get]; exact hidx j hj, by rw [hth]; exact hc'⟩⟩
  · have h1 := hb.mem i m hi
    have h2 := h1.lt
    have hia : i ≠ a := by rintro rfl; rw [hla] at hi; cases hi
    have hix' : ¬ (i = th0.task ∨ i = a) := by
      rintro (rfl | rfl)
      · exact dis h2 ⟨_, htk⟩
      · exact hia rfl
    have h1' : MemoOk E K (W.shS th0.task f).sh b L (some a) i m := by
      cases m with
      | dead => exact h1
      | call => exact ⟨h1.1, h1.2.1, h1.2.2.imp fun _ h => ⟨h.1, fun a b c => (h.2.1 a b c).imp_right fun h => ⟨h.1, fun h5 => h.2 (by rw [← Option.isNone_iff_eq_none, ← hsh, h5]; rfl)⟩, h.2.2⟩⟩
      | wait so g tk th => exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, by rw [hsh]; exact h1.2.2.2.2.2⟩
      | turn => exact (hnt _ _ _ _ _ hi).elim
    by_cases hon : m.on = some th0.task
    · -- 같은 태스크의 다른 스레드
      cases m with
      | dead => exact h1.elim
      | call => cases hon
      | turn => exact (hnt _ _ _ _ _ hi).elim
      | wait so g tk' th' =>
        have hon' : th'.task = th0.task := by injection hon
        have hns : W.sh th0.task ≠ none := by
          intro h3
          have h4 := h1.2.2.2.2.2
          rw [hon', h3] at h4
          have h5 : side th0 = false := by cases h : side th0 with | false => rfl | true => exact (hsd h h3).elim
          have h6 : side th' = false := by cases h : side th' with | false => rfl | true => have := h4.2 h; rw [← h4.1] at this; cases this
          have h7 := hs1.num; have h8 := h1.1.num
          rw [h5] at h7; rw [h6] at h8; simp at h7 h8; omega
        rcases hf with hf | ⟨hf, hf2, hf3⟩
        · exact (hns hf).elim
        have hso : so = false := by
          rw [← h1.2.2.2.2.2.1, hon']; cases h : W.sh th0.task with | none => exact (hns h).elim | some => rfl
        subst hso
        obtain ⟨⟨tk1, th1, h3, h4, h5⟩, h6⟩ := h1'
        have e1 : th1.task = th0.task := (ThCh.task h4).trans hon'
        refine ⟨⟨{ tk1 with state := tk.state, result := tk.result }, th1, ?_, h4, ?_⟩, h6⟩
        · obtain ⟨st, res, rfl⟩ := h3; exact ⟨_, _, rfl⟩
        · refine ⟨O.sk.thr _ _ hix' h5.thr, ⟨tk.numBorrows, ?_⟩, h5.num, fun j hj => hk _ _ hix' (h5.idx j hj), by rw [e1]; exact hc'⟩
          obtain ⟨k, h7⟩ := h5.tsk
          rw [e1, htk] at h7
          rw [e1, O.tsk]
          injection h7 with h7
          cases tk0; cases tk1; cases tk; simp only [TaskObj.mk.injEq] at h7 hf ⊢; simp only [Option.some.injEq, TaskObj.mk.injEq]
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h7; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hf
          subst_vars; simp
    · refine h1'.sk O.sk hk hix' (fun t' h3 => ⟨?_, ?_⟩) (fun _ t' e1 h3 => ?_) fun o t h3 h4 => ?_
      · obtain ⟨⟨t, h5⟩, -, -⟩ := h1.cal h3
        rintro (rfl | rfl)
        · exact hon h3
        · exact dis ⟨_, ht0⟩ ⟨_, h5⟩
      · obtain ⟨⟨t, h5⟩, ⟨u, h6, h7⟩, -⟩ := h1.cal h3
        rintro (h8 | h8)
        · rw [h8] at h6; exact dis ⟨_, h6⟩ ⟨_, htk⟩
        · exact hs1.not_cal ⟨_, h5⟩ ⟨_, h6, h7⟩ h8.symm
      · subst e1
        obtain ⟨⟨-, u, h7, h8⟩, -, tk', h6, h9⟩ := h1
        rcases h3 with rfl | rfl
        · refine fun tk1 h10 => ⟨tk, O.tsk, ?_⟩
          rw [htk] at h10; cases h10
          refine ⟨hfr.1, hfr.2, ?_⟩
          rcases hs1.num with ⟨-, h11⟩ | ⟨h11, -⟩
          · exact .inl (by rw [h11])
          · rcases hf with hf | ⟨hf, hf2, -⟩
            · exact (hsd h11 hf).elim
            · exact .inr hf2
        · exact (dis ⟨_, ht0⟩ ⟨_, h6⟩).elim
      · obtain ⟨rfl, rfl⟩ := hxt _ _ h3 h4
        exact ⟨th, O.thr, hsi⟩
  · refine hb.ext.sk O.sk (fun t b' c h1 => ?_) (fun o t h1 h2 => ?_) (by rintro _ ⟨⟩; exact hla)
    · unfold CW.shS at h1; dsimp only at h1
      split at h1
      · subst t
        cases h2 : W.sh th0.task with
        | none => rw [h2] at h1; cases h1
        | some p =>
          have h2 : W.sh th0.task = some (p.1, p.2) := h2
          rw [h2] at h1; simp only [Option.map_some, Option.some.injEq] at h1
          obtain ⟨⟨tk', h3, h4, h5⟩, -⟩ := hb.ext.shs _ _ _ h2
          rw [htk] at h3; cases h3
          rcases hf with hf | ⟨hf, hf2, hf3⟩
          · rw [h2] at hf; cases hf
          · have := hf3 p h2 h4
            rw [h1] at this
            exact .inr ⟨⟨p.1, p.2, rfl⟩, tk, O.tsk, this, by rw [hf]; exact h5⟩
      · rename_i h2
        refine .inl ⟨?_, h1⟩
        rintro (h3 | rfl)
        · exact h2 h3
        · obtain ⟨⟨tk', h3, -⟩, -⟩ := hb.ext.shs _ _ _ h1
          exact dis ⟨_, ht0⟩ ⟨_, h3⟩
    · obtain ⟨rfl, rfl⟩ := hxt _ _ h1 h2
      exact ⟨rfl, th, O.thr, hix, hsi, hth, .inr fun u hu e => by
        have hu' : ∃ t, b.task? u = some t := by
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hu
          obtain ⟨⟨tk', h3, -⟩, -⟩ := hb.ext.shs u p.1 p.2 hp; exact ⟨_, h3⟩
        obtain ⟨⟨c, h4, -, -, h5⟩, -⟩ := hb.ext.shc u hu
        exact hs1.not_cal hu' ⟨c, h4, h5⟩ e⟩


theorem Slt.own {b : HState} {tk : TaskObj} {th : ThreadObj} {g : Nat → Option Nat} {n : Nat} {V : HV} (h : Slt b a tk th) (hr : Rel V b) (hg : TabOk b.threads g n) :
    ∃ k, Own b V th.task a { tk with numBorrows := k } th g n true b.exclusive b := by
  obtain ⟨k, h1⟩ := h.tsk
  exact ⟨k, hr.same rfl rfl rfl hr.bp hr.nw, hr.ml, rfl, .refl _, h1, h.thr, hg⟩

theorem Slt.nb {tk : TaskObj} {th : ThreadObj} {k : Nat} (h : Slt hs a { tk with numBorrows := k } th) : Slt hs a tk th := ⟨h.thr, h.tsk, h.num, h.idx, h.cal⟩

/-- 자기 스레드를 고친다 -/
theorem Base.setTh {tk th} (hb : Base E K W L hs (some a)) (hla : L a = none) (hs1 : Slt hs a tk th) (hnt : NoTurn L) (hsd : side th = true → W.sh th.task ≠ none) (t' : ThreadObj) (h1 : t'.task = th.task) (h2 : t'.index = th.index)
    (h3 : side t' = side th := by rfl) : Base E K W L (hs.setObj a (.thread t')) (some a) ∧ Slt (hs.setObj a (.thread t')) a tk t' := by
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨k, O⟩ := hs1.own hb.rel hg
  have O' := O.setTh t'
  have := hb.own hla hs1 hnt hsd O' (fun _ _ _ h => h) h1 rfl h3 (fun i h => h2.trans h) (f := id) .same
  refine ⟨?_, (this.2 (fun j hj => by rw [← hg.get]; exact hs1.idx j (h2 ▸ hj))).nb⟩
  have h3 := this.1; rw [hb.ex, CW.shS_id] at h3; exact h3

theorem Wk.setTh {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (t' : ThreadObj) (h1 : t'.task = th.task) (h2 : t'.index = th.index) (h3 : side t' = side th := by rfl) :
    Base E K W L (hs.setObj a (.thread t')) (some a) ∧ Slt (hs.setObj a (.thread t')) a tk t' := h.run.base.setTh h.run.la h.slt h.nt h.sd t' h1 h2 h3

/-- 그림만 바꾼다 -/
theorem Wk.view {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {V : HV} (h1 : Rel V hs) : Wk (K := K) a tk th { W with V := V } ⟨q, hs, L, d, none⟩ :=
  ⟨⟨h.run.q, rfl, ⟨h1, h.run.base.ex, h.run.base.gs, h.run.base.tab, h.run.base.mem, h.run.base.ext⟩, h.run.la, h.run.thr⟩, h.slt, h.st, h.nt, h.cal, h.sd, h.sn⟩

/-- 인자를 다 내렸다 -/
theorem Wk.clr {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) :
    Wk (K := K) a tk th { W with V := W.V.clr th.task (Val.endsList tk.args) } ⟨q, hs, L, d, none⟩ ∧ (W.V.clr th.task (Val.endsList tk.args)).pr th.task = [] := by
  obtain ⟨k, h1⟩ := h.slt.tsk
  have hr := h.run.base.rel
  exact ⟨h.view (hr.clr _ _), hr.clr_pr (t := { tk with numBorrows := k }) h1⟩

/-- 자기 태스크를 고친다 -/
theorem Wk.setTk {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {f : TaskObj → TaskObj} (hf : ∀ t k, f { t with numBorrows := k } = { f t with numBorrows := k }) {φ : Bool × Bool → Bool × Bool} (hφ : TkSet (W.sh th.task) φ tk (f tk))
    (hc : StGo tk.state (f tk).state := by exact .inl rfl) (ha : (f tk).args = tk.args ∨ W.V.pr th.task = [] := by exact .inl rfl) (hfr : (f tk).ft = tk.ft ∧ (f tk).resolver = tk.resolver := by exact ⟨rfl, rfl⟩) :
    ∃ k, hs.task? th.task = some { tk with numBorrows := k } ∧ Wk (K := K) a (f tk) th (W.shS th.task φ) ⟨q, hs.setObj th.task (.task { f tk with numBorrows := k }), L, d, none⟩ := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la
  dsimp only at hb hs1 hla
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨k, O⟩ := hs1.own hb.rel hg
  have O' := O.setTk { f tk with numBorrows := k } rfl hc ha
  have := hb.own hla hs1 h.nt h.sd O' (fun _ _ _ h => h) rfl rfl rfl (fun _ h => h) (f := φ) (hφ.imp_right fun ⟨h1, h2, h3⟩ => ⟨by rw [h1], h2, h3⟩) hfr
  have h3 := this.1; rw [hb.ex] at h3
  refine ⟨k, O.tsk, ⟨h.run.q, rfl, h3, hla, ⟨th, O'.thr, h.st⟩⟩, (this.2 (fun j hj => by rw [← hg.get]; exact hs1.idx j hj)).nb, h.st, h.nt, h.cal, fun h5 => ?_, h.sn⟩
  have := h.sd h5
  unfold CW.shS; dsimp only; rw [if_pos rfl]
  cases h6 : W.sh th.task with
  | none => exact (this h6).elim
  | some => simp

/-- 태스크를 고치고, 여럿이 나눠 쓰면 그 표시도 고친다 -/
theorem w_tkS {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {f : TaskObj → TaskObj} (hf : ∀ t k, f { t with numBorrows := k } = { f t with numBorrows := k }) (φ : Bool × Bool → Bool × Bool) (hφ : TkSet (W.sh th.task) φ tk (f tk)) {k : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a (f tk) th (W.shS th.task φ) ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) (hc : StGo tk.state (f tk).state := by exact .inl rfl) (ha : (f tk).args = tk.args ∨ W.V.pr th.task = [] := by exact .inl rfl) (hfr : (f tk).ft = tk.ft ∧ (f tk).resolver = tk.resolver := by exact ⟨rfl, rfl⟩) :
    TWP E (stdS E K I) X An Go cn a ((Abi.modTask th.task f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  obtain ⟨n, h2, h3⟩ := h.setTk hf hφ hc ha hfr
  have e : hs.modTask th.task f = hs.setObj th.task (.task { f tk with numBorrows := n }) := by unfold HState.modTask; rw [tsk_obj.mp h2]; dsimp only; rw [hf]
  refine ⟨rfl, ?_, ?_⟩
  · show Keep a _ hs (hs.modTask th.task f); rw [e]; exact keep_tk h2 _ hfr.2
  · show TWP E _ X An Go cn a (k ()) Q ⟨q, hs.modTask th.task f, L, d, none⟩ s; rw [e]; exact h1 _ h3

/-- 하나뿐인 스레드이거나, 상태는 그대로다 -/
theorem w_tk {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {f : TaskObj → TaskObj} (hf : ∀ t k, f { t with numBorrows := k } = { f t with numBorrows := k }) {k : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a (f tk) th W ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) (hc : StGo tk.state (f tk).state := by exact .inl rfl) (ha : (f tk).args = tk.args ∨ W.V.pr th.task = [] := by exact .inl rfl)
    (hφ : W.sh th.task = none ∨ (f tk).state = tk.state ∧ f tk = { tk with result := (f tk).result } := by exact .inr ⟨rfl, rfl⟩) (hfr : (f tk).ft = tk.ft ∧ (f tk).resolver = tk.resolver := by exact ⟨rfl, rfl⟩) :
    TWP E (stdS E K I) X An Go cn a ((Abi.modTask th.task f).bind k) Q ⟨q, hs, L, d, none⟩ s :=
  w_tkS h hf id (hφ.imp_right fun ⟨h2, h3⟩ => ⟨by rw [h2]; rw [h3], fun h => h2.trans h, fun p _ h => by rw [h2]; exact h⟩) (fun hs' h2 => h1 hs' (by rw [CW.shS_id] at h2; exact h2)) hc ha hfr

theorem w_th {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {f : ThreadObj → ThreadObj} (e1 : (f th).task = th.task) (e2 : (f th).index = th.index) (e3 : (f th).tid = th.tid) (e4 : (f th).status = th.status) {k : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a tk (f th) W ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s)
    (e5 : side (f th) = side th := by rfl) :
    TWP E (stdS E K I) X An Go cn a ((Abi.modThread a f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  show TWP E _ X An Go cn a (((getThread a).bind fun t => setObj a (.thread (f t))).bind k) Q _ s
  rw [prog_assoc]
  obtain ⟨h2, h3⟩ := h.setTh (f th) e1 e2 e5
  have h4 : (f th).status ≠ .blocked := by rw [e4]; exact h.st
  refine t_getThread h.slt.thr ⟨rfl, keep_th h.slt.thr e3 e4 e1, h1 _ ⟨⟨h.run.q, rfl, h2, h.run.la, ⟨_, h3.thr, h4⟩⟩, h3, h4, h.nt, by unfold CalOk; rw [e1]; exact h.cal, by rw [e1, e5]; exact h.sd, by rw [e5]; exact h.sn⟩⟩

theorem w_getTask {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {f : TaskObj → Prog β}
    (h1 : ∀ k, hs.task? th.task = some { tk with numBorrows := k } → k = W.V.nb th.task → TWP E (stdS E K I) X An Go cn a (f { tk with numBorrows := k }) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((getTask th.task).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  obtain ⟨k, h2⟩ := h.slt.tsk
  exact t_getTask h2 (h1 k h2 (h.run.base.rel.nb _ _ h2))

/-- 값 변환 -/
theorem w_uwp (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s)
    (hn : W.nt < TMAX ∨ E.C.ok W.w .trap) {p : Prog α} {R : α → HV → store → Prop} {f : α → Prog β} (h1 : UWP K cn (E.C.ok W.w .trap) (· = th.task) R p W.V s)
    (h2 : ∀ r V' hs' s', R r V' s' → Wk (K := K) a tk th { W with V := V' } ⟨q, hs', L, d, none⟩ → StOk E s' → TWP E (stdS E K I) X An Go cn a (f r) Q ⟨q, hs', L, d, none⟩ s') :
    TWP E (stdS E K I) X An Go cn a (p.bind f) Q ⟨q, hs, L, d, none⟩ s := by
  refine r_uwp hK hX h.run hs0 (tk := (· = th.task)) (by rintro _ rfl; obtain ⟨k, h3⟩ := h.slt.tsk; exact ⟨_, h3⟩) hn h1 ?_
  intro r V' hs' s' h3 h4 h5 h6
  refine h2 r V' hs' s' h3 ⟨h4, ?_, h.st, h.nt, h.cal, h.sd, h.sn⟩ h6
  obtain ⟨g, hg⟩ := h.run.base.tab
  exact h.slt.sk h5.toSK0 (.of h5 hg) id id id


/-! ## 스레드 자리의 시작과 끝 -/

theorem w_enter {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hst : tk.state = .INITIAL) (hi : th.index = none) (hw : tk.ft.async_ = false ∨ (W.V.bp ≤ 0 ∧ (HState.needsExclusive tk = true → W.ex = none) ∧ W.V.nw = 0)) (hn : W.nt < TMAX ∨ E.C.ok W.w .trap) {k : Bool → Prog β}
    (h1 : ∀ i hs', Wk (K := K) a { tk with thread := some a } { th with index := some i } { W with nt := W.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W.ex } ⟨q, hs', L, d, none⟩ →
      TWP E (stdS E K I) X An Go cn a (k true) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((enterImplicitThread th.task).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la; have hq := h.run.q
  dsimp only at hb hs1 hla hq
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨k0, O⟩ := hs1.own hb.rel hg
  refine t_enter O (hw.imp id fun h2 => ⟨h2.1, fun h3 => hb.ex.trans (h2.2.1 h3), h2.2.2⟩) (hn.imp id fun h2 => by rw [hq]; exact h2) fun i hs' h2 h3 O' => h1 i hs' ?_
  have hk : TabKeep (fun o => o = th.task ∨ o = a) hs hs' := by
    intro j i' _ h4
    rw [hg.get] at h4; rw [O'.tab.get]; simp only [upd]
    rw [if_neg (by rintro rfl; rw [h3] at h4; cases h4)]; exact h4
  have h5 := hb.own hla hs1 h.nt h.sd O' hk rfl rfl rfl (fun i h => by rw [hi] at h; cases h) (f := id) (.inl (h.solo hst))
  have h6 := h5.2 (by rintro j ⟨⟩; simp [upd])
  have h7 := h5.1
  rw [hb.ex, CW.shS_id] at h7
  exact ⟨⟨hq, rfl, h7, hla, ⟨_, h6.thr, h.st⟩⟩, h6.nb, h.st, h.nt, h.cal, h.sd, h.sn⟩

theorem w_go {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hst : tk.state = .INITIAL) (hi : th.index = none) (hn : W.nt < TMAX ∨ E.C.ok W.w .trap) {t : TaskObj} (ht : t.ft = tk.ft) (ht' : t.canon = tk.canon) {k : Bool → Prog β}
    (h1 : ∀ i hs', Wk (K := K) a tk { th with index := some i } { W with nt := W.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W.ex } ⟨q, hs', L, d, none⟩ →
      TWP E (stdS E K I) X An Go cn a (k true) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((goEnter t a).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la; have hq := h.run.q
  dsimp only at hb hs1 hla hq
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨k0, O⟩ := hs1.own hb.rel hg
  refine t_go O (hn.imp id fun h2 => by rw [hq]; exact h2) ht ht' fun i hs' h2 h3 O' => h1 i hs' ?_
  have hk : TabKeep (fun o => o = th.task ∨ o = a) hs hs' := by
    intro j i' _ h4
    rw [hg.get] at h4; rw [O'.tab.get]; simp only [upd]
    rw [if_neg (by rintro rfl; rw [h3] at h4; cases h4)]; exact h4
  have h5 := hb.own hla hs1 h.nt h.sd O' hk rfl rfl rfl (fun i h => by rw [hi] at h; cases h) (f := id) (.inl (h.solo hst))
  have h6 := h5.2 (by rintro j ⟨⟩; simp [upd])
  have h7 := h5.1
  rw [hb.ex, CW.shS_id] at h7
  exact ⟨⟨hq, rfl, h7, hla, ⟨_, h6.thr, h.st⟩⟩, h6.nb, h.st, h.nt, h.cal, h.sd, h.sn⟩

/-- 세는 칸(`backpressure`, 기다리는 수)을 바꾼다 -/
theorem w_cnt {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {f : HState → HState} {b : Int} {n : Nat} (hf : f hs = { hs with backpressure := b, numWaitingToEnter := n }) {k : Unit → Prog β}
    (h1 : ∀ hs', Wk (K := K) a tk th { W with V := { W.V with bp := b, nw := n } } ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((Abi.modify f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  have hr := h.run.base.rel
  dsimp only at hr
  have s1 : SK hs (f hs) := by rw [hf]; exact ⟨sk0_same rfl rfl, fun _ _ h => h, rfl⟩
  have r1 : Rel { W.V with bp := b, nw := n } (f hs) := by rw [hf]; exact ⟨hr.hd, hr.ob, hr.dead, hr.nb, hr.nbf, hr.ml, rfl, rfl, hr.cq, hr.cqf, hr.pr⟩
  refine ⟨rfl, s1.keep _ _, h1 _ ⟨h.run.sk r1 s1, ?_, h.st, h.nt, h.cal, h.sd, h.sn⟩⟩
  obtain ⟨g, hg⟩ := h.run.base.tab
  exact h.slt.sk s1.toSK0 (.of s1 hg) id id id

/-- 돌던 호출이 끝났을 때 부른 자리가 받는 것 -/
def Dk (E : Env0) (K : Contracts) {G : Type} [Sy G] (I : CW E.C G → store → Prop) (D : SP E.C (Memo E.C G)) (task : Nat) : Prop :=
  ∀ L (W : CW E.C G) P hs s, Base E K W L hs none → Pick I L P → P W s → StOk E s → CalOk L task → (∃ t, hs.thread? (task + 1) = some t ∧ t.status ≠ .blocked ∧ t.task = task) →
    (∃ t, hs.thread? (task + 2) = some t ∧ side t = false) → (∃ tk, hs.task? task = some tk ∧ tk.resolver ≠ .internal ∧ (tk.ft.async_ = false → tk.state = .RESOLVED ∨ (K.syn ∧ W.sh task ≠ none))) →
    D ⟨.up W.w, hs, L, true, none⟩ s

/-- `exit_implicit_thread`와 스레드의 끝 -/
theorem w_exit {tk th} {i : Nat} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s) (h0 : tk.thread = some a) (h2 : th.index = some i) (hni : tk.resolver ≠ .internal) (hr : tk.ft.async_ = false → tk.state = .RESOLVED ∨ (K.syn ∧ W.sh th.task ≠ none))
    {D : SP E.C (Memo E.C G)} (hD : d = true → Dk E K I D th.task)
    (h1 : I { W with nt := W.nt - 1, ex := if tk.ft.async_ && HState.needsExclusive tk then none else W.ex } s) :
    TWP E (stdS E K I) X An Go cn a (exitImplicitThread th.task) (fun _ => Exit E (stdS E K I) a D) ⟨q, hs, L, d, none⟩ s := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la; have hq := h.run.q
  dsimp only at hb hs1 hla hq
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨k0, O⟩ := hs1.own hb.rel hg
  rw [← bind_ret (exitImplicitThread _)]
  have gi : g i = some a := by rw [← hg.get]; exact hs1.idx i h2
  refine t_exit O h0 h2 gi fun hs' O' => ?_
  have hk : TabKeep (fun o => o = th.task ∨ o = a) hs hs' := by
    intro j i' h3 h4
    rw [hg.get] at h4; rw [O'.tab.get]; simp only [upd]
    rw [if_neg]; exact h4
    rintro rfl; rw [gi] at h4; cases h4; exact h3 (.inr rfl)
  have h5 := (hb.own hla hs1 h.nt h.sd O' hk rfl rfl rfl (fun _ h => h) (f := id) .same).1
  rw [hb.ex, CW.shS_id] at h5
  have hmn := (h.main (.inr h0)).2
  have r1 : Run E K a { W with nt := W.nt - 1, ex := if tk.ft.async_ && HState.needsExclusive tk then none else W.ex } ⟨q, hs', L, d, none⟩ := ⟨hq, rfl, h5, hla, ⟨_, O'.thr, h.st⟩⟩
  have h6 := r1.done fun _ task h7 h8 tk' h9 h10 => by
    have : task = th.task := by omega
    subst this
    rw [O'.tsk] at h9; cases h9; exact hr h10
  have hJ : (stdS E K I).J L q (exitHs hs' a) s := ⟨{ W with nt := W.nt - 1, ex := if tk.ft.async_ && HState.needsExclusive tk then none else W.ex }, I, hq, h6, .inr ⟨h.nt, rfl⟩, h1⟩
  refine ⟨rfl, ?_⟩
  cases d with
  | false => exact hJ
  | true =>
    have e : exitHs hs' a = hs'.setObj a (.thread { th with status := .exited }) := by unfold exitHs modT; rw [O'.thr]
    have s1 := sk0_thr (x := (· = a)) (t' := { th with status := .exited }) O'.thr rfl
    have hn := hs1.le
    subst hq
    refine hD rfl _ { W with nt := W.nt - 1, ex := if tk.ft.async_ && HState.needsExclusive tk then none else W.ex } _ _ _ h6 (.inr ⟨h.nt, rfl⟩) h1 hs0 h.cal ?_ ⟨{ th with status := .exited }, by show (exitHs hs' a).thread? _ = _; rw [e, thr_set O'.thr, if_pos hmn.symm], (h.main (.inr h0)).1⟩ ?_
    · obtain ⟨t, h7, h8⟩ := hs1.cal
      show ∃ t, (exitHs hs' a).thread? _ = _ ∧ _
      rw [e]
      exact ⟨t, s1.thr _ _ (by omega) (O'.sk.thr _ _ (by omega) h7), h8.1, h8.2.1⟩
    · obtain ⟨k, h7⟩ := s1.tsk _ _ (by omega) O'.tsk
      refine ⟨{ tk with numBorrows := k }, by show (exitHs hs' a).task? _ = _; rw [e]; exact h7, hni, hr⟩

/-- 스레드 자리를 얻지 못하고 끝난다 (줄을 서 있다가 취소되었다) -/
theorem w_exit0 {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s) (hso : W.sh th.task = none) (hni : tk.resolver ≠ .internal) (hr : tk.state = .RESOLVED) {D : SP E.C (Memo E.C G)} (hD : d = true → Dk E K I D th.task) (h1 : I W s) :
    Exit E (stdS E K I) a D ⟨q, hs, L, d, none⟩ s := by
  have hs1 := h.slt; have hn := hs1.le
  obtain ⟨k, h2⟩ := hs1.tsk
  dsimp only at h2 hn hs1
  have h6 := h.run.done fun _ task h7 h8 tk' h9 h10 => by
    have : task = th.task := by
      obtain ⟨⟨-, u, h11, h12⟩, -⟩ := h.run.base.mem _ _ h7
      have h13 := hs1.thr; dsimp only at h8 h11; rw [← h8, h13] at h11; cases h11
      rcases hs1.num with ⟨-, h14⟩ | ⟨h14, -⟩
      · omega
      · rw [h12] at h14; cases h14
    subst this
    rw [h2] at h9; cases h9; exact .inl hr
  have hJ : (stdS E K I).J L q (exitHs hs a) s := ⟨W, I, h.run.q, h6, .inr ⟨h.nt, rfl⟩, h1⟩
  refine ⟨rfl, ?_⟩
  cases d with
  | false => exact hJ
  | true =>
    have e : exitHs hs a = hs.setObj a (.thread { th with status := .exited }) := by unfold exitHs modT; rw [hs1.thr]
    have s1 := sk0_thr (x := (· = a)) (t' := { th with status := .exited }) hs1.thr rfl
    have hq : q = _ := h.run.q
    subst hq
    obtain ⟨hm1, hm2⟩ := h.main (.inl hso)
    refine hD rfl _ W _ _ _ h6 (.inr ⟨h.nt, rfl⟩) h1 hs0 h.cal ?_ ⟨{ th with status := .exited }, by show (exitHs hs a).thread? _ = _; rw [e, thr_set hs1.thr, if_pos hm2.symm], hm1⟩ ?_
    · obtain ⟨t, h7, h8⟩ := hs1.cal
      show ∃ t, (exitHs hs a).thread? _ = _ ∧ _
      rw [e]
      exact ⟨t, s1.thr _ _ (by omega) h7, h8.1, h8.2.1⟩
    · obtain ⟨k, h7⟩ := s1.tsk _ _ (by omega) h2
      exact ⟨{ tk with numBorrows := k }, by show (exitHs hs a).task? _ = _; rw [e]; exact h7, hni, fun _ => .inl hr⟩

/-- 부른 자리의 스레드가 끝난다 -/
theorem call_exit {task : Nat} (hJ : (stdS E K I).J L q hs s) (hc : CalOk L task) (h1 : ∃ t, hs.thread? (task + 1) = some t ∧ t.status ≠ .blocked)
    (h2 : ∃ tk, hs.task? task = some tk) : Exit E (stdS E K I) (task + 1) NoP ⟨q, hs, updL L (task + 1) none, false, none⟩ s := by
  obtain ⟨W, P, rfl, hb, hp, h3⟩ := hJ
  obtain ⟨tk, h2⟩ := h2
  have r1 : ∃ W', W'.w = W.w ∧ P W' s ∧ Run E K (task + 1) W' ⟨.up W'.w, hs, updL L (task + 1) none, false, none⟩ := by
    refine ⟨W, rfl, h3, ?_⟩
    have hw : W.L (task + 1) = none := by rw [hb.gs]; rcases hc with h | ⟨_, h⟩ <;> rw [h] <;> rfl
    refine ⟨rfl, rfl, ?_, updL_eq' _ _ _, h1⟩
    rcases hc with h | ⟨_, h⟩
    · dsimp only
      rw [show updL L (task + 1) none = L by funext j; unfold updL; split <;> simp_all]
      exact ⟨hb.rel, hb.ex, hb.gs, hb.tab, fun i m hi => (hb.mem i m hi).congr (fun _ _ h5 _ => ⟨h5, by simp⟩) fun _ _ => .inl rfl,
        hb.ext.map (fun _ h _ _ => ⟨h, by simp⟩) (fun _ _ _ _ => rfl) hb.ext.sds fun _ _ _ _ _ _ _ _ => .inl rfl⟩
    · have := hb.unpark h (by simp)
      rw [CW.updL_id hw] at this; exact this
  obtain ⟨W', e, h3, r1⟩ := r1
  refine ⟨rfl, ?_⟩
  rw [if_neg (by simp)]
  refine ⟨W', P, by rw [e], r1.done fun _ t h5 h6 => ?_, ?_, h3⟩
  · exfalso
    have e2 : t + 1 = task := by omega
    rw [e2, updL_ne' _ (by omega)] at h5
    obtain ⟨t', h7⟩ := (hb.mem _ _ h5).lt
    rw [thr_obj] at h7; rw [tsk_obj, h7] at h2; cases h2
  · have nc : ∀ so φ tk th, L (task + 1) ≠ some (.turn so φ tk th) := by rcases hc with h | ⟨_, h⟩ <;> simp [h]
    rcases hp with ⟨b, so, tk, th, h5, h6⟩ | ⟨h5, h6⟩
    · refine .inl ⟨b, so, tk, th, ?_, fun i so φ tk th h7 => ?_⟩
      · dsimp only; rw [updL_ne' _ (by rintro rfl; exact nc _ _ _ _ h5)]; exact h5
      · dsimp only at h7
        by_cases e : i = task + 1
        · rw [e, updL_eq'] at h7; cases h7
        · rw [updL_ne' _ e] at h7; exact h6 _ _ _ _ _ h7
    · refine .inr ⟨fun i so φ tk th h7 => ?_, h6⟩
      dsimp only at h7
      by_cases e : i = task + 1
      · rw [e, updL_eq'] at h7; cases h7
      · rw [updL_ne' _ e] at h7; exact h5 _ _ _ _ _ h7

/-! ## 기다림 -/

theorem obj_wake (hs : HState) (a u : Nat) : (wakeHs hs a).obj u = hs.obj u ∨ ∃ t, hs.obj u = some (.thread t) ∧ (wakeHs hs a).obj u = some (.thread { t with ready := none, status := .running }) := by
  unfold wakeHs modT
  cases h : hs.thread? a with
  | none => exact .inl rfl
  | some t =>
    dsimp only
    rw [obj_set _ _ _ _ (obj_lt (thr_obj.mp h))]
    split
    · rename_i e; subst e; exact .inr ⟨t, thr_obj.mp h, rfl⟩
    · exact .inl rfl

theorem pend_wake (hs : HState) (a u : Nat) : (wakeHs hs a).hasPendingEvent u = hs.hasPendingEvent u := by
  unfold HState.hasPendingEvent HState.waitable?
  rcases obj_wake hs a u with h | ⟨t, h, h1⟩
  · rw [h]
  · rw [h, h1]

theorem wset_wake (hs : HState) (a u : Nat) : (wakeHs hs a).wsetHasPending u = hs.wsetHasPending u := by
  unfold HState.wsetHasPending
  have : (wakeHs hs a).hasPendingEvent = hs.hasPendingEvent := funext (pend_wake hs a)
  rcases obj_wake hs a u with h | ⟨t, h, h1⟩
  · rw [h, this]
  · rw [h, h1]

theorem task_wake (hs : HState) (a u : Nat) : (wakeHs hs a).task? u = hs.task? u := by
  unfold HState.task?
  rcases obj_wake hs a u with h | ⟨t, h, h1⟩
  · rw [h]
  · rw [h, h1]

theorem ex_wake (hs : HState) (a : Nat) : (wakeHs hs a).exclusive = hs.exclusive := by
  unfold wakeHs modT; split <;> rfl

theorem holds_wake (hs : HState) (a : Nat) (r : Ready) (h : r.holds hs = true) : r.holds (wakeHs hs a) = true := by
  cases r with
  | always => rfl
  | noBackpressure t => 
    simp only [Ready.holds, HState.hasBackpressure, task_wake, ex_wake] at h ⊢
    have : (wakeHs hs a).backpressure = hs.backpressure := by unfold wakeHs modT; split <;> rfl
    rw [this]; exact h
  | waitable w => simpa only [Ready.holds, pend_wake] using h
  | wset w => simpa only [Ready.holds, wset_wake] using h
  | callback t w =>
    simp only [Ready.holds, ex_wake, wset_wake] at h ⊢
    have h1 : (wakeHs hs a).hasPendingCancel = hs.hasPendingCancel := funext fun u => by unfold HState.hasPendingCancel; rw [task_wake]
    rw [h1]
    have h2 : ((wakeHs hs a).thread? t).map (·.task) = (hs.thread? t).map (·.task) := by
      unfold HState.thread?
      rcases obj_wake hs a t with h | ⟨t, h, h1⟩
      · rw [h]
      · rw [h, h1]; rfl
    rw [h2]; exact h
  | exclusiveFree => simpa only [Ready.holds, ex_wake] using h
  | resolved o =>
    simp only [Ready.holds, HState.subtaskResolved] at h ⊢
    rcases obj_wake hs a o with h1 | ⟨t, h1, h2⟩
    · rw [h1]; exact h
    · rw [h1] at h; cases h

theorem TkCh.refl (so : Bool) (a : TaskObj) : TkCh so a a := by
  unfold TkCh; split
  · exact ⟨a.state, .inl rfl, rfl⟩
  · exact ⟨a.state, a.result, rfl⟩

/-- 멈춰 선 스레드가 깨어난다 -/
theorem wake {L' : Nat → Option (Memo E.C G)} {q' s'} {so : Bool} {g : G} {tk th} (hl : L' a = some (.wait so g tk th))
    (hr : (((stdS E K I).J L' q' hs' s' ∧ hs'.threadReady a = true) ∨ (stdS E K I).Rs L' a (.wait so g tk th) q' hs' s') ∧ (stdS E K I).Rq L') :
    ∃ W' tk' th', q' = .up W'.w ∧ I W' s' ∧ W'.L a = some g ∧ TkCh so tk tk' ∧ (W'.sh th.task).isNone = so ∧ th'.task = th.task ∧
      (∀ i, th.index = some i → th'.index = some i) ∧ (side th = false → th'.index = th.index) ∧ (side th = true → th'.index ≠ none) ∧
      th' = { th with index := th'.index, ready := none, status := .running } ∧
      ((∀ r, th.ready = some r → r.holds (wakeHs hs' a) = true) ∨ (tk.state = .INITIAL ∧ tk'.state = .PENDING_CANCEL)) ∧ (W'.pk a ≠ some true ∨ tk.state = .INITIAL) ∧ (th.ready ≠ none → W'.pk a = none) ∧
      Wk (K := K) a tk' th' { W' with L := upd W'.L a none, pk := upd W'.pk a none } ⟨q', wakeHs hs' a, updL L' a none, false, none⟩ := by
  obtain ⟨W0, p, b0, eq, hb', hI', hpk, hpn⟩ : ∃ W0 p b, q' = .up W0.w ∧ Base E K W0 L' hs' none ∧ I { W0 with pk := upd W0.pk a p, pm := upd W0.pm a b } s' ∧ (p ≠ some true ∨ tk.state = .INITIAL) ∧ (th.ready ≠ none → p = none) := by
    have fromJ : stdJ E K I L' q' hs' s' → ∃ W' : CW E.C G, q' = .up W'.w ∧ Base E K W' L' hs' none ∧ I W' s' ∧ (th.ready ≠ none → W'.pk a = none) := by
      rintro ⟨W', P', rfl, hb', hp', h4⟩
      have hn : th.ready ≠ none → W'.pk a = none := fun h => by
        cases h7 : W'.pk a with
        | none => rfl
        | some b => obtain ⟨_, _, _, _, _, h8, h9, -⟩ := hb'.ext.pks _ _ h7; rw [hl] at h8; cases h8; exact (h h9).elim
      rcases hp' with ⟨_, _, _, _, h6, -⟩ | ⟨-, rfl⟩
      · exact (hr.2 _ _ _ _ _ h6).elim
      · exact ⟨W', rfl, hb', h4, hn⟩
    have e : ∀ W' : CW E.C G, { W' with pk := upd W'.pk a (W'.pk a), pm := upd W'.pm a (W'.pm a) } = W' := by
      intro W'
      have h1 : upd W'.pk a (W'.pk a) = W'.pk := by funext j; unfold upd; split <;> simp_all
      have h2 : upd W'.pm a (W'.pm a) = W'.pm := by funext j; unfold upd; split <;> simp_all
      rw [h1, h2]
    have nr : ∀ {W' : CW E.C G}, Base E K W' L' hs' none → hs'.threadReady a = true → W'.pk a ≠ some true := by
      intro W' hb' h6 h7
      obtain ⟨_, _, _, _, t, -, -, h8, h9, -⟩ := hb'.ext.pks _ _ h7
      unfold HState.threadReady at h6; rw [h8] at h6; simp [h9] at h6
    rcases hr.1 with ⟨hJ, h6⟩ | ⟨hJ, h6 | ⟨h6, -⟩⟩ | ⟨_, -, -, -, -, W1, p, b, h7, h8, h9, h10, h11⟩
    · obtain ⟨W', rfl, hb', hI', hn⟩ := fromJ hJ; exact ⟨W', _, _, rfl, hb', by rw [e]; exact hI', .inl (nr hb' h6), hn⟩
    · obtain ⟨W', rfl, hb', hI', hn⟩ := fromJ hJ; exact ⟨W', _, _, rfl, hb', by rw [e]; exact hI', .inl (nr hb' h6), hn⟩
    · obtain ⟨W', rfl, hb', hI', hn⟩ := fromJ hJ; exact ⟨W', _, _, rfl, hb', by rw [e]; exact hI', .inr h6, hn⟩
    · exact ⟨W1, p, b, h7, h8, h11, .inl h9, h10⟩
  subst eq
  obtain ⟨⟨tk', th1, hch, htc, hsl⟩, hm1, hbl, -, -, hso, hsi⟩ := hb'.mem _ _ hl
  have et : th1.task = th.task := htc.task
  have hidx : side th = true → th1.index ≠ none := by
    intro hs2 hi
    have hs1 : side th1 = true := htc.side.trans hs2
    rcases hr.1 with ⟨-, h6⟩ | ⟨-, h6 | ⟨-, h6, -⟩⟩ | ⟨t, h6, -, h7, -, -⟩
    · unfold HState.threadReady at h6; rw [hsl.thr] at h6; simp [htc.unb hs1 hi] at h6
    · unfold HState.threadReady at h6; rw [hsl.thr] at h6; simp [htc.unb hs1 hi] at h6
    · rw [h6] at hs2; cases hs2
    · rw [hsl.thr] at h6; cases h6; exact h7 hs1 hi
  let th' : ThreadObj := { th with index := th1.index, ready := none, status := .running }
  have e2 : wakeHs hs' a = hs'.setObj a (.thread th') := by
    unfold wakeHs modT; rw [hsl.thr]; dsimp only [th']
    congr 2; rw [htc.eq]
  have hh : (∀ r, th.ready = some r → r.holds hs' = true) ∨ (tk.state = .INITIAL ∧ tk'.state = .PENDING_CANCEL) := by
    have hr' : hs'.threadReady a = true → ∀ r, th.ready = some r → r.holds hs' = true := by
      intro this r hrr
      unfold HState.threadReady at this; rw [hsl.thr] at this
      rcases htc.rdy with h6 | h6 | ⟨h6, -⟩
      · rw [hrr] at h6; exact (by simpa [h6] using this : th1.status = .blocked ∧ _).2
      · simp [h6] at this
      · rw [h6] at hrr; cases hrr
    rcases hr.1 with ⟨-, h6⟩ | ⟨-, h6 | ⟨h6, h7, h8⟩⟩ | ⟨t, h6, -, -, h7, -⟩
    · exact .inl (hr' h6)
    · exact .inl (hr' h6)
    · refine .inr ⟨h6, ?_⟩
      obtain ⟨k, h9⟩ := hsl.tsk
      rw [et] at h9
      unfold HState.hasPendingCancel at h8; rw [h9] at h8; simpa using h8
    · exact .inl h7
  have hb2 := hb'.unpark1 hl b0
  have hn := hsl.le
  have hc' : CalOk (updL L' a none) th.task := by unfold CalOk; rw [updL_ne' _ (by omega)]; exact hm1
  have nt' : NoTurn (updL L' a none) := by
    intro i so φ tk th h6
    by_cases e : i = a
    · rw [e, updL_eq'] at h6; cases h6
    · rw [updL_ne' _ e] at h6; exact hr.2 _ _ _ _ _ h6
  have hsd : side th = true → W0.sh th.task ≠ none := by
    intro h6 h7
    have h8 := hsi h6
    rw [← hso, h7] at h8; cases h8
  obtain ⟨k4, k5⟩ := hb2.setTh (updL_eq' _ _ _) hsl nt' (by rw [et, htc.side]; exact hsd) th' et.symm rfl (by rw [htc.side]; rfl)
  refine ⟨{ W0 with pk := upd W0.pk a p, pm := upd W0.pm a b0 }, tk', th', rfl, hI', by dsimp only; rw [hb'.gs, hl]; rfl, hch, hso, rfl, htc.idx, htc.idm, hidx, rfl, hh.imp_left fun h r hr => holds_wake _ _ _ (h r hr), hpk.imp_left fun h => by simpa [upd] using h, fun h => by simpa [upd] using hpn h, ?_⟩
  dsimp only
  rw [e2, upd_upd]
  exact ⟨⟨rfl, rfl, k4, updL_eq' _ _ _, ⟨_, k5.thr, by simp [th']⟩⟩, k5, by simp [th'], nt', hc', hsd, fun h6 => hb'.ext.sds _ _ _ hl rfl h6⟩

/-- **기다림**: 불변식 `I`를 세우고 기다린다. 깨어나면 `I`와 메모 `g`를 돌려받는다. -/
theorem w_wait {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s) (h1 : th.ready = none) (h2 : th.status = .running) (h4 : tk.thread = some (th.task + 2)) (h5 : side th = true → th.index ≠ none) {g : G} {rdy : Ready} (h3 : SyOk K (W.sh th.task).isNone g tk { ({ th with ready := some rdy } : ThreadObj) with status := .blocked })
    (hI : I { W with L := upd W.L a (some g) } s) {f : Unit → Prog β}
    (hk : ∀ W' L' hs' s' d' tk', I W' s' → StOk E s' → W'.L a = some g → (W'.sh th.task).isNone = (W.sh th.task).isNone → TkCh (W.sh th.task).isNone tk tk' → (rdy.holds hs' = true ∨ (tk.state = .INITIAL ∧ tk'.state = .PENDING_CANCEL)) → (d' = true → d = true) →
      Wk (K := K) a tk' th { W' with L := upd W'.L a none } ⟨.up W'.w, hs', L', d', none⟩ → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨.up W'.w, hs', L', d', none⟩ s') :
    TWP E (stdS E K I) X An Go cn a ((waitUntil rdy).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have hq : q = .up W.w := h.run.q
  have hwa : W.L a = none := by have := h.run.base.gs a; rw [this, h.run.la]; rfl
  have skip : rdy.holds hs = true → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨q, hs, L, d, none⟩ s := by
    intro hr
    have e : ({ ({ W with L := upd W.L a (some g) } : CW E.C G) with L := upd (upd W.L a (some g)) a none } : CW E.C G) = W := by
      rw [upd_upd]; exact CW.updL_id hwa
    have := hk { W with L := upd W.L a (some g) } L hs s d tk hI hs0 (by simp [upd]) rfl (.refl _ _) (.inl hr) id (by dsimp only; rw [e]; subst hq; exact h)
    rw [hq]; exact this
  have wait : TWP E (stdS E K I) X An Go cn a ((startWaiting a rdy).bind fun _ => (Prog.block none (.ret ())).bind f) Q ⟨q, hs, L, d, none⟩ s := by
    unfold startWaiting
    refine w_th h rfl rfl rfl rfl fun hs1 k1 => ?_
    obtain ⟨g0, hg0⟩ := k1.run.base.tab
    obtain ⟨k2, k3⟩ := k1.setTh { ({ th with ready := some rdy } : ThreadObj) with status := .blocked } rfl rfl
    have e1 : blockHs hs1 a = hs1.setObj a (.thread { ({ th with ready := some rdy } : ThreadObj) with status := .blocked }) := by
      have := k1.slt.thr; dsimp only at this; unfold blockHs modT; rw [this]
    rw [← e1] at k2 k3
    refine ⟨rfl, .wait (W.sh th.task).isNone g tk { ({ th with ready := some rdy } : ThreadObj) with status := .blocked }, fun _ => ?_, ?_, fun o e => (by cases e)⟩
    · refine ⟨{ W with L := upd W.L a (some g) }, I, hq, ?_, .inr ⟨fun i so φ tk th h4 => ?_, rfl⟩, hI⟩
      · refine k2.park h.run.la k3 (m := .wait (W.sh th.task).isNone g tk _) ⟨⟨_, _, .refl _ _, .refl fun a1 a2 => (h5 a1 a2).elim, k3⟩, ?_, rfl, h3, h4, rfl,
        fun h2 => by cases h3 : W.sh th.task with | none => exact (h.sd h2 h3).elim | some => rfl⟩ (by rintro _ ⟨⟩; exact h.sn) (by rintro _ _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨_, k3.thr, rfl⟩)
        have := h.slt.le
        dsimp only
        unfold CalOk; rw [updL_ne' _ (by omega)]; exact h.cal
      · dsimp only at h4
        by_cases e : i = a
        · rw [e, updL_eq'] at h4; cases h4
        · rw [updL_ne' _ e] at h4; exact h.nt _ _ _ _ _ h4
    · rintro L' q' hs' s' hs0' hu hl hr
      obtain ⟨W', tk', th', rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, -, b12, b11⟩ := wake hl hr
      have ei : th'.index = th.index := by
        cases hx : side th with
        | false => exact b7 hx
        | true =>
          obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (h5 hx)
          rw [hi]; exact b6 i hi
      have et : th' = th := by rw [b9, ei]; cases th; simp only at h1 h2; subst h1 h2; rfl
      subst et
      have e0 : upd W'.pk a none = W'.pk := upd_same (b12 fun h => by cases h)
      rw [e0] at b11
      exact hk W' _ _ s' false tk' b1 hs0' b2 b4 b3 (b10.imp_left fun h => h _ rfl) (by simp) b11
  unfold waitUntil
  show TWP E _ X An Go cn a ((if (rdy.holds hs && !hs.deterministic) = true then (Prog.pick (· < 2) .ret).bind (fun skip => if skip = 1 then pure () else currentThread.bind fun me => (startWaiting me rdy).bind fun _ => .block none (.ret ()))
    else (Prog.ret 0).bind (fun skip => if skip = 1 then pure () else currentThread.bind fun me => (startWaiting me rdy).bind fun _ => .block none (.ret ()))).bind f) Q _ s
  have wait' : TWP E (stdS E K I) X An Go cn a ((currentThread.bind fun me => (startWaiting me rdy).bind fun _ => .block none (.ret ())).bind f) Q ⟨q, hs, L, d, none⟩ s := by
    rw [prog_assoc]; show TWP E _ X An Go cn a (((startWaiting a rdy).bind fun _ => .block none (.ret ())).bind f) Q _ s
    rw [prog_assoc]; exact wait
  split
  · rename_i h4
    intro n hn
    show TWP E _ X An Go cn a ((if n = 1 then (pure () : Prog Unit) else currentThread.bind fun me => (startWaiting me rdy).bind fun _ => .block none (.ret ())).bind f) Q _ s
    by_cases h5 : n = 1
    · rw [if_pos h5]; exact skip (by simp only [Bool.and_eq_true] at h4; exact h4.1)
    · rw [if_neg h5]; exact wait'
  · exact wait'


theorem w_deliver' {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (h2 : tk.state ≠ .PENDING_CANCEL) {f : Bool → Prog β}
    (h1 : TWP E (stdS E K I) X An Go cn a (f false) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((deliverPendingCancel th.task).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  unfold deliverPendingCancel
  refine twp_bind _ (w_getTask h fun k _ _ => ?_)
  dsimp only
  rw [if_neg (by simpa using h2)]
  exact h1

/-- 취소 요청이 전해진다 -/
theorem w_deliver1 {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (h2 : tk.state = .PENDING_CANCEL) {f : Bool → Prog β}
    (h1 : ∀ hs', Wk (K := K) a { tk with state := .CANCEL_DELIVERED } th (W.shS th.task fun _ => (false, true)) ⟨q, hs', L, d, none⟩ → TWP E (stdS E K I) X An Go cn a (f true) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((deliverPendingCancel th.task).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  unfold deliverPendingCancel
  refine twp_bind _ (w_getTask h fun k _ _ => ?_)
  dsimp only
  rw [if_pos (by simp [h2])]
  exact w_tkS (f := fun t => { t with state := .CANCEL_DELIVERED }) h (fun _ _ => rfl) _ (.inr ⟨rfl, by simp [h2], fun _ _ _ => by simp [ShOk]⟩) h1 (.inr (.inr (.inl rfl)))

/-- `Task.cancel`의 의무: 빌린 것이 없고, 명세가 취소를 허락하고, 그 뒤가 선다 -/
def CxlOk (E : Env0) (K : Contracts) {G : Type} [Sy G] (task : Nat) (W : CW E.C G) (s : store) (Q : CW E.C G → store → Prop) : Prop :=
  W.V.nb task = 0 ∧ E.C.ok W.w (.cancelled (task + 1)) ∧ ∃ P, Moves E K P ∧ P { W with w := E.C.next W.w (.cancelled (task + 1)) } s ∧ ∀ W' s', P W' s' → Q W' s'

/-- `Task.cancel` -/
theorem w_cancel {tk th} (h : Wk (K := K) a tk th W ⟨.up W.w, hs, L, d, none⟩) (h1 : tk.state = .CANCEL_DELIVERED) (h2 : tk.resolver = .exported (th.task + 1)) {R : CW E.C G → store → Prop}
    (h3 : CxlOk E K th.task W s R) {f : Unit → Prog β}
    (hk : ∀ W' L' hs' s', R W' s' → StOk E s' → (W'.sh th.task).isNone = (W.sh th.task).isNone → Wk (K := K) a { tk with result := some none, state := .RESOLVED } th (W'.shS th.task fun p => (true, p.2)) ⟨.up W'.w, hs', L', d, none⟩ → TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨.up W'.w, hs', L', d, none⟩ s') :
    TWP E (stdS E K I) X An Go cn a ((Abi.taskCancel th.task).bind f) Q ⟨.up W.w, hs, L, d, none⟩ s := by
  obtain ⟨h4, h5, P, h6, h7, h8⟩ := h3
  unfold Abi.taskCancel
  refine twp_bind _ (w_getTask h fun k e1 e2 => ?_)
  refine trap_if (by simp [h1]) (trap_if (by dsimp only; rw [e2, h4]; simp) ?_)
  unfold taskOnResolve
  refine twp_bind _ (w_getTask h fun k' e1' _ => ?_)
  refine w_tk (f := fun t => { t with result := some none }) h (fun _ _ => rfl) fun hs1 g1 => ?_
  dsimp only
  rw [h2]
  dsimp only
  refine r_emit g1.run (step_ok (.inr h5) (by simp) (by simp) (by simp)) fun h9 => ?_
  rw [← bind_ret (outsideTurn _)]
  refine w_turn (tk := { tk with result := some none }) (th := th) ⟨h9, g1.slt, g1.st, g1.nt, g1.cal, g1.sd, g1.sn⟩ h7 h6 fun W' L' hs' s' g1 g2 _ gs g3 => ?_
  show TWP E _ X _ _ _ _ (Abi.modTask th.task fun t => { t with state := .RESOLVED }) _ _ s'
  rw [← bind_ret (Abi.modTask _ _)]
  exact w_tkS (f := fun t => { t with state := .RESOLVED }) g3 (fun _ _ => rfl) _ (.inr ⟨rfl, fun _ => rfl, fun _ _ _ => by simp [ShOk]⟩) (fun hs2 h10 => hk W' _ _ s' (h8 _ _ g1) g2 gs h10) (.inr (.inl rfl))

/-- `enter_implicit_thread`: 줄을 서서 기다린다 -/
theorem w_enterW {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s) (hix : th.index = none) (h1 : th.ready = none) (h2 : th.status = .running) (h3 : tk.ft.async_ = true) {g : G} (hon : Sy.on g = none) (hst : tk.state = .INITIAL) (hre : tk.resolver = .exported (th.task + 1))
    (hb : 0 < W.V.bp ∨ (HState.needsExclusive tk = true ∧ W.ex ≠ none) ∨ 0 < W.V.nw) (hI : I { W with V := { W.V with nw := W.V.nw + 1 }, L := upd W.L a (some g) } s) {R R' : CW E.C G → store → Prop}
    (hX : ∀ W' s', I W' s' → W'.L a = some g → W'.V.cq th.task = true → CxlOk E K th.task { W' with L := upd W'.L a none, V := { W'.V with nw := W'.V.nw - 1 } } s' R')
    (hG : ∀ W' s', I W' s' → W'.L a = some g → W'.V.cq th.task = false → W'.V.bp ≤ 0 → (HState.needsExclusive tk = true → W'.ex = none) → (W'.nt < TMAX ∨ E.C.ok W'.w .trap) ∧
      R { W' with L := upd W'.L a none, V := { W'.V with nw := W'.V.nw - 1 }, nt := W'.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W'.ex } s') {k : Bool → Prog β}
    (hk : ∀ i W' hs' L' d' s', R W' s' → StOk E s' → (d' = true → d = true) → Wk (K := K) a { tk with thread := some a } { th with index := some i } W' ⟨.up W'.w, hs', L', d', none⟩ →
      TWP E (stdS E K I) X An Go cn a (k true) Q ⟨.up W'.w, hs', L', d', none⟩ s')
    (hk' : ∀ W' hs' L' d' s', R' W' s' → StOk E s' → (d' = true → d = true) → W'.sh th.task = none → Wk (K := K) a { tk with thread := some a, result := some none, state := .RESOLVED } th W' ⟨.up W'.w, hs', L', d', none⟩ →
      TWP E (stdS E K I) X An Go cn a (k false) Q ⟨.up W'.w, hs', L', d', none⟩ s') :
    TWP E (stdS E K I) X An Go cn a ((enterImplicitThread th.task).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  unfold enterImplicitThread
  refine twp_bind _ ?_
  have hsl := h.solo hst
  have hmn := h.main (.inl hsl)
  refine t_self (w_tk (f := fun t => { t with thread := some a }) h (fun _ _ => rfl) (fun hs1 a1 => w_getTask a1 fun k1 a2 _ => ?_) (.inl rfl) (.inl rfl) (.inl hsl))
  dsimp only
  rw [if_pos h3]
  refine t_get ?_
  have hr := a1.run.base.rel; have hx := a1.run.base.ex
  dsimp only at hr hx
  rw [if_pos]
  · refine w_cnt a1 (b := W.V.bp) (n := W.V.nw + 1) (by rw [← hr.bp, ← hr.nw]) fun hs2 a3 => ?_
    refine w_wait (tk := { tk with thread := some a }) a3 hs0 h1 h2 (by rw [← hmn.2]) (by rw [hmn.1]; simp) ⟨.inl h3, fun r h => by rw [hon] at h; cases h⟩ hI fun W' L' hs' s' d' tk' b1 b2 b3 bs bc b4 b5 b6 => ?_
    dsimp only at bs bc
    rw [hsl] at bs bc
    have bs : W'.sh th.task = none := by cases h : W'.sh th.task with | none => rfl | some => rw [h] at bs; cases bs
    obtain ⟨st, bc, rfl⟩ : ∃ st, StCh tk.state st ∧ tk' = _ := bc
    have hr' := b6.run.base.rel; have hx' := b6.run.base.ex
    dsimp only at hr' hx' bc b4
    rw [hst] at bc
    obtain ⟨k2, c1⟩ := b6.slt.tsk
    dsimp only at c1
    have hq' := hr'.cq _ _ c1
    dsimp only at hq'
    refine w_cnt b6 (b := W'.V.bp) (n := W'.V.nw - 1) (by rw [← hr'.bp, ← hr'.nw]) fun hs3 a4 => ?_
    rcases bc with rfl | ⟨rfl, -⟩
    · refine w_deliver' a4 (by simp) ?_
      have b4 := b4.resolve_right (by rintro ⟨-, h⟩; cases h)
      simp only [Ready.holds, HState.hasBackpressure, c1, hr'.bp, hx'] at b4
      simp only [gt_iff_lt, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at b4
      have e0 : ({ ({ tk with thread := some a } : TaskObj) with state := .INITIAL } : TaskObj) = { tk with thread := some a } := by rw [← hst]
      rw [e0] at a4
      obtain ⟨c2, c3⟩ := hG W' s' b1 b3 (hq'.2 (.inl rfl)) (by omega) (fun h => by
        have h' : HState.needsExclusive { ({ ({ tk with thread := some a } : TaskObj) with state := .INITIAL } : TaskObj) with numBorrows := k2 } = true := h
        have := b4.2; rw [h'] at this; simpa using this)
      show TWP E _ X _ Go cn a (goEnter { ({ tk with thread := some a } : TaskObj) with numBorrows := k1 } a) _ _ s'
      rw [← bind_ret (goEnter _ _)]
      refine w_go (tk := { tk with thread := some a }) (t := { ({ tk with thread := some a } : TaskObj) with numBorrows := k1 }) a4 hst hix c2 rfl rfl fun i hs4 a5 => ?_
      exact hk i { W' with L := upd W'.L a none, V := { W'.V with nw := W'.V.nw - 1 }, nt := W'.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W'.ex } hs4 L' d' s' c3 b2 b5 a5
    · refine w_deliver1 a4 rfl fun hs4 a5 => ?_
      rw [CW.shS_none (by exact bs)] at a5
      simp only [if_true]
      refine w_cancel (W := { W' with L := upd W'.L a none, V := { W'.V with nw := W'.V.nw - 1 } }) a5 rfl hre (hX W' s' b1 b3 (hq'.1 rfl)) fun W2 L2 hs5 s2 d1 d2 d4 d3 => ?_
      dsimp only at d4
      rw [bs] at d4
      have d4 : W2.sh th.task = none := by cases h : W2.sh th.task with | none => rfl | some => rw [h] at d4; cases d4
      rw [CW.shS_none d4] at d3
      exact hk' W2 hs5 L2 d' s2 d1 d2 b5 d4 d3
  · have h' : HState.needsExclusive { ({ tk with thread := some a } : TaskObj) with numBorrows := k1 } = HState.needsExclusive tk := rfl
    simp only [HState.hasBackpressure, a2, hr.bp, hr.nw, hx, h']
    rcases hb with h | ⟨h, h9⟩ | h
    · simp [h]
    · cases h8 : W.ex with
      | none => exact (h9 h8).elim
      | some e => simp [h]
    · simp [h]


/-- `enter_implicit_thread`: 바로 들어가거나 줄을 선다 -/
theorem w_enterA {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (hs0 : StOk E s) (hix : th.index = none) (h1 : th.ready = none) (h2 : th.status = .running) (hst : tk.state = .INITIAL) (hre : tk.resolver = .exported (th.task + 1)) {R R' : CW E.C G → store → Prop}
    (hf : (tk.ft.async_ = true → ¬ (0 < W.V.bp ∨ (HState.needsExclusive tk = true ∧ W.ex ≠ none) ∨ 0 < W.V.nw)) → (W.nt < TMAX ∨ E.C.ok W.w .trap) ∧
      R { W with nt := W.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W.ex } s)
    (hb : tk.ft.async_ = true → (0 < W.V.bp ∨ (HState.needsExclusive tk = true ∧ W.ex ≠ none) ∨ 0 < W.V.nw) → ∃ g : G, Sy.on g = none ∧ I { W with V := { W.V with nw := W.V.nw + 1 }, L := upd W.L a (some g) } s ∧
      (∀ W' s', I W' s' → W'.L a = some g → W'.V.cq th.task = true → CxlOk E K th.task { W' with L := upd W'.L a none, V := { W'.V with nw := W'.V.nw - 1 } } s' R') ∧
      ∀ W' s', I W' s' → W'.L a = some g → W'.V.cq th.task = false → W'.V.bp ≤ 0 → (HState.needsExclusive tk = true → W'.ex = none) → (W'.nt < TMAX ∨ E.C.ok W'.w .trap) ∧
        R { W' with L := upd W'.L a none, V := { W'.V with nw := W'.V.nw - 1 }, nt := W'.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W'.ex } s') {k : Bool → Prog β}
    (hk : ∀ i W' hs' L' d' s', R W' s' → StOk E s' → (d' = true → d = true) → Wk (K := K) a { tk with thread := some a } { th with index := some i } W' ⟨.up W'.w, hs', L', d', none⟩ →
      TWP E (stdS E K I) X An Go cn a (k true) Q ⟨.up W'.w, hs', L', d', none⟩ s')
    (hk' : ∀ W' hs' L' d' s', R' W' s' → StOk E s' → (d' = true → d = true) → W'.sh th.task = none → Wk (K := K) a { tk with thread := some a, result := some none, state := .RESOLVED } th W' ⟨.up W'.w, hs', L', d', none⟩ →
      TWP E (stdS E K I) X An Go cn a (k false) Q ⟨.up W'.w, hs', L', d', none⟩ s') :
    TWP E (stdS E K I) X An Go cn a ((enterImplicitThread th.task).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  by_cases hc : tk.ft.async_ = true ∧ (0 < W.V.bp ∨ (HState.needsExclusive tk = true ∧ W.ex ≠ none) ∨ 0 < W.V.nw)
  · obtain ⟨g, hon, a1, a0, a2⟩ := hb hc.1 hc.2
    exact w_enterW h hs0 hix h1 h2 hc.1 hon hst hre hc.2 a1 a0 a2 hk hk'
  · obtain ⟨a1, a2⟩ := hf fun h3 h4 => hc ⟨h3, h4⟩
    refine w_enter h hst hix ?_ a1 fun i hs' a3 => ?_
    · cases ha : tk.ft.async_ with
      | false => exact .inl rfl
      | true =>
        have h5 := fun h => hc ⟨ha, h⟩
        refine .inr ⟨Int.not_lt.mp fun h => h5 (.inl h), fun h6 => ?_, (Nat.eq_zero_or_pos W.V.nw).resolve_right fun h => h5 (.inr (.inr h))⟩
        cases h7 : W.ex with
        | none => rfl
        | some e => exact (h5 (.inr (.inl ⟨h6, by rw [h7]; simp⟩))).elim
    · have hq : q = _ := h.run.q
      subst hq
      exact hk i { W with nt := W.nt + 1, ex := if tk.ft.async_ && HState.needsExclusive tk then some a else W.ex } hs' L d s a2 hs0 id a3

end
end Jeongbon.Assemble.React
