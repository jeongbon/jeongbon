import Jeongbon.Assemble.SchedRun

/-!
# 성분 프로그램 WP의 엔진 4: 건전성 (무신뢰, design.md 8.12.1의 2)

`inv_gw`: 불변식 `Inv`이면 앞으로 무슨 일이 있어도 명세를 어기지 않는다(`GW`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

section
variable (E : Env0) {Λ : Type u} (S : Sys E.C Λ)

/-- 쉬는 스택에서 걸음 하나가 지켜야 할 것 -/
def Res (x : E.C.Rd) (s : store) (st : Nat → List Activation) (oe : Option Ev) (y : E.C.Rd) : Prop :=
  match oe with
  | none => Inv E S y s st
  | some (.access _ acc) => ∀ s', HostAccess s acc s' → Inv E S y s' st
  | some (.call t _ nm args) => ∃ fa fi t1 t2, expB E.mi.EXPORTS nm fa = true ∧ E.F[fa]? = some fi ∧ E.tys[fa]? = some (t1, t2) ∧
      (ArgsOk s args t1 → Inv E S y s (upd st t (entry args fa fi :: st t)))
  | some (.callRef t fa args) => ∃ fi t1 t2, E.F[fa]? = some fi ∧ E.tys[fa]? = some (t1, t2) ∧
      (ArgsOk s args t1 → Inv E S y s (upd st t (entry args fa fi :: st t)))
  | some (.importRet t vs) => ∀ a l, st t = a :: l → ∃ fa fi t1 t2 args K, a.wait = some (fa, args) ∧
      AtHost a.frame a.instrs fa fi t1 t2 args K ∧ E.F[fa]? = some fi ∧
      (WellTyped s vs t2 → Inv E S y s (upd st t (⟨none, a.frame, K (vs.map val.to_instr), none, none⟩ :: l)))
  | _ => True

end

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ}
variable {m : Mach} {st : Nat → List Activation} {L : Nat → Option Λ} {ct : Nat → Ct E.C Λ} {dr : Nat → Bool × Option Nat} {a : Nat} {d : Bool} {fr : Option Nat}

theorem mk_eq (m : Mach) (h : m.dead = false) : m = ⟨m.hs, m.slot, m.active, m.chain, false⟩ := by cases m; simp_all

theorem wake_eq (m : Mach) (th : Nat) : m.wake th = { m with hs := wakeHs m.hs th } := modThread_eq _ _ _

theorem trap_step {q : RSpec.Ph E.C.W} (h : TrapOk E.C q) : Up E.C (E.C.step q .trap) := by
  cases q with
  | up w =>
    have h : E.C.ok w .trap := h
    simp only [RSpec.step, if_pos h]; exact ⟨by simp, by simp, by simp⟩
  | _ => exact h.elim

theorem out_ok {ch : List Nat} {oc : Option CEvent} {x y : E.C.Rd} {s : store} (hS : SysOk E S) (hd : x.m.dead = false) (hc : Com E S x.m.hs x.m.slot ch st L ct dr none) (hJ : S.J L x.q x.m.hs s)
    (hs0 : StOk E s) (hu : Up E.C x.q) {D : SP E.C Λ} (hl : Link E S x.m.slot ct dr false D ch) (hrn : Rn L x.m.hs ch) (hc0 : x.m.active = none → ch = []) (ho : OutStep x.m ch E.C.iface oc y.m)
    (hal : E.C.allow x.q x.m none oc) (hy : y.q = stepO E.C x.q oc)
    (hmv : ∀ {n oc hs'}, OMove x.m.hs n oc none hs' → ReqOk E.C x.q oc → y.m = { x.m with hs := hs' } → Up E.C (stepO E.C x.q oc) → S.J L (stepO E.C x.q oc) hs' s →
      Com E S hs' x.m.slot ch st L ct dr none → Rn L hs' ch → Inv E S ⟨stepO E.C x.q oc, { x.m with hs := hs' }⟩ s st) :
    Inv E S y s st := by
  have hr : ReqOk E.C x.q oc := by
    intro e he ho1
    subst he
    have := hal.2.2.2 ho1
    split at this
    · rename_i w hw; exact ⟨w, hw, this⟩
    · exact this.elim
  have ey : y = ⟨stepO E.C x.q oc, y.m⟩ := by cases y; simp_all
  have lt : ∀ i, Live L none i → i < x.m.hs.objs.length := fun i hi => by obtain ⟨t, h⟩ := hc.thr hi; exact thr_lt h
  generalize hym : y.m = m' at *
  rw [ey]
  cases ho with
  | @move n oc hs' h =>
    have hu' := upStep hu hr (omove_outer h)
    have hT : ∀ o t, hs'.thread? o = some t → x.m.hs.thread? o = some t := by
      intro o t ht
      cases h
      case newEnds => 
        rw [thr_new] at ht; split at ht
        · cases ht
        · rw [thr_new] at ht; split at ht
          · cases ht
          · exact ht
      case newErrorContext => 
        rw [thr_new] at ht; split at ht
        · cases ht
        · exact ht
    refine hmv h hr rfl hu' (hS.move L _ _ s n oc hs' hJ hs0 hu h hr) ?_ fun i t h1 h2 h3 => hrn i t h1 (hT i t h2) h3
    have hT' : ∀ o, Live L none o → hs'.thread? o = x.m.hs.thread? o := by
      intro o hl
      have := lt o hl
      cases h
      case newEnds => rw [thr_new, if_neg (by simp [HState.newObj]; omega), thr_new, if_neg (by omega)]
      case newErrorContext => rw [thr_new, if_neg (by omega)]
    have tid : ∀ o, Live L none o → tidOf hs' o = tidOf x.m.hs o := fun o hl => by unfold tidOf; rw [hT' o hl]
    refine ⟨fun i l hi => ?_, fun o t h1 => hc.rdy o t (hT o t h1), hc.idle, (by intro a h; cases h), hc.oks, fun i h1 h2 => by rw [tid i h1]; exact hc.own i h1 h2, fun t ht => ?_,
      fun i j h1 h2 h3 h4 e => hc.inj i j h1 h2 h3 h4 (by rw [tid i h1, tid j h3] at e; exact e), hc.low.same (fun i hi => hT' i (.inl (hc.chain i hi).1)) (by cases h <;> ts_same), hc.nodup, fun i hi => ?_⟩
    · obtain ⟨t, p, cn, h1, h2⟩ := hc.sus i l hi
      exact ⟨t, p, cn, by rw [hT' i (.inl (by rw [hi]; simp))]; exact h1, h2⟩
    · obtain ⟨i, h1, h2, h3⟩ := hc.sts t ht; exact ⟨i, h1, h2, by rw [tid i h1]; exact h3⟩
    · obtain ⟨h1, t, h2⟩ := hc.chain i hi; exact ⟨h1, t, by rw [hT' i (.inl h1)]; exact h2⟩
  | @run n oc c p cn hs' h hcn =>
    have := run_J hS hc hJ hs0 hu hl hrn h hr (upStep hu hr (omove_outer h)) hcn (fun c' e i t h4 h5 => by
      subst e
      rw [hc0 (hal.2.2.1 (.inr ⟨_, rfl⟩))] at hrn
      by_cases h6 : t.status = .blocked
      · exact h6
      · have := hrn i t h4 h5 h6; simp at this)
    rw [hd]; exact this
  | @start nm ex args n _ h1 h2 h3 =>
    have hact : x.m.active = none := hal.2.2.1 (.inl ⟨_, _, _, rfl⟩)
    obtain ⟨w, hw, hreq⟩ := hr _ rfl rfl
    have hfree : ∀ o t, x.m.hs.thread? o = some t → t.tid ≠ n := by
      have : x.m.OutsideTid n := h3
      unfold Mach.OutsideTid at this; rw [hact] at this; exact this
    have hp := hS.start L w x.m.hs s nm ex args n (hw ▸ hJ) hs0 h1 h2 hreq hfree (fun i t h4 h5 => by
      rw [hc0 hact] at hrn
      by_cases h6 : t.status = .blocked
      · exact h6
      · have := hrn i t h4 h5 h6; simp at this)
    have hlc : L (x.m.hs.objs.length + 1) = none := by
      cases h1 : L (x.m.hs.objs.length + 1) with
      | none => rfl
      | some l => exact absurd (lt _ (.inl (by rw [h1]; simp))) (by omega)
    have thr : ∀ o, (startHs x.m.hs ex args n).thread? o = if o = x.m.hs.objs.length + 1 then
        some { task := x.m.hs.objs.length, body := .lift x.m.hs.objs.length, tid := n, status := .running } else if o = x.m.hs.objs.length then none else x.m.hs.thread? o := by
      intro o; unfold startHs; rw [thr_new, thr_new]
      have : (x.m.hs.newObj (Obj.task { callee := ex.core, ft := ex.ft, canon := ex.canon, args := args, resolver := Resolver.exported (x.m.hs.objs.length + 1) })).2.objs.length = x.m.hs.objs.length + 1 := by
        simp [HState.newObj]
      rw [this]
    have hsl : ∀ i, i ≠ x.m.hs.objs.length + 1 → (fun u => if u = x.m.hs.objs.length + 1 then (⟨some (invoke x.m.hs.objs.length, ex.canon), (x.m.slot (x.m.hs.objs.length + 1)).stack⟩ : Slot) else x.m.slot u) i = x.m.slot i := fun i e => if_neg e
    have hC := hc.enter (hs' := startHs x.m.hs ex args n) (slot' := fun u => if u = x.m.hs.objs.length + 1 then ⟨some (invoke x.m.hs.objs.length, ex.canon), (x.m.slot (x.m.hs.objs.length + 1)).stack⟩ else x.m.slot u)
      (a := x.m.hs.objs.length + 1) (fun i hi => by have := lt i hi; rw [thr, if_neg (by omega), if_neg (by omega)]) (fun o t h1 h2 h3 => by
        rw [thr] at h1; split at h1
        · cases h1; cases h2
        · split at h1
          · cases h1
          · exact hc.rdy o t h1 h2 h3) hlc ⟨_, by rw [thr, if_pos rfl], by simp⟩ hsl (fun _ => hc0 hact)
    have hne : ∀ i ∈ ch, i ≠ x.m.hs.objs.length + 1 := fun i hi e => (hc.chain i hi).1 (e ▸ hlc)
    have hu' : Up E.C (E.C.step (.up w) (.call (x.m.hs.objs.length + 1) nm args)) := by
      simp only [RSpec.step, CEvent.outer, true_or, if_true]; exact ⟨by simp, by simp, by simp⟩
    rw [hd, hw]
    refine ⟨hs0, hu', .inl ⟨L, updL ct _ .out, dr, _, false, none, invoke x.m.hs.objs.length, ex.canon, ⟨rfl, rfl, ?_, by rw [updL_self]; trivial, hC, fun th e => (by cases e), ?_, ?_⟩, by
      show (if _ = _ then (⟨some (invoke x.m.hs.objs.length, ex.canon), (x.m.slot (x.m.hs.objs.length + 1)).stack⟩ : Slot) else _).prog = _
      rw [if_pos rfl], ?_⟩⟩
    · rw [updL_self]; show (if _ = _ then (⟨some (invoke x.m.hs.objs.length, ex.canon), (x.m.slot (x.m.hs.objs.length + 1)).stack⟩ : Slot) else _).stack = []
      rw [if_pos rfl]; exact hc.idle _ hlc (by simp)
    · exact hl.off.congr fun i hi => ⟨hsl i (hne i hi), updL_ne _ _ (hne i hi), rfl⟩
    · intro i t h1 h2 h3
      have := lt i (.inl h1)
      refine hrn i t h1 ?_ h3
      have h2 : (startHs x.m.hs ex args n).thread? i = some t := h2
      rw [thr, if_neg (by omega), if_neg (by omega)] at h2; exact h2
    · rw [updL_self]; exact hp

/-- 불변식이 선 채 멈춘 읽기의 걸음 -/
theorem jm_step (hS : SysOk E S) {x y : E.C.Rd} {s : store} {oe : Option Ev} (hs0 : StOk E s) (hu : Up E.C x.q) (h : JM E S x s st) (hs : E.C.CStep x oe y) : Res E S x s st oe y := by
  obtain ⟨L, ct, dr, hd, hJ, hc, ht⟩ := h
  obtain ⟨oc, hm, hal, hq⟩ := hs
  have hq : y.q = stepO E.C x.q oc := by rw [hq]; cases oc <;> rfl
  have ey : y = ⟨stepO E.C x.q oc, y.m⟩ := by cases y; simp_all
  rcases ht with ⟨ha, hch, hrn⟩ | ⟨a, l, p, cn, t, ha, hl, hnc, hsl, hpr, hth, hst, hlk, hdc, hrn, hF⟩
  · cases oe with
    | none =>
      show Inv E S y s st
      rcases out_of hm (fun a h => by rw [ha] at h; cases h) with ⟨a, _, _, _, h, -⟩ | ⟨th, -, h2, rfl, h3⟩ | ⟨ch, h1, h2⟩
      · rw [ha] at h; cases h
      · obtain ⟨l, t, g1, g2, g3⟩ := ready_of hc h2
        rw [ey, h3, wake_eq, hd, ← hch]
        exact wake_J hS hc hs0 hu (D := NoP) (by rw [hch]; rfl) (by rw [hch]; exact hrn) g1 g2 g3 (⟨.inl ⟨hJ, h2⟩, hS.blk _ _ _ _ hJ fun i t h4 h5 => by
          by_cases h6 : t.status = .blocked
          · exact h6
          · have := hrn i t h4 h5 h6; simp at this⟩)
      · have : ch = [] := by simp [Mach.outside, ha] at h1; exact h1
        subst this
        rw [hch] at hc
        refine out_ok hS hd hc hJ hs0 hu (D := NoP) rfl hrn (fun _ => rfl) h2 hal hq fun _ _ _ hu' hJ' hc' hr' => ⟨hs0, hu', .inr (.inl ⟨L, ct, dr, hd, hJ', ?_, .inl ⟨ha, hch, hr'⟩⟩)⟩
        show Com E S _ x.m.slot x.m.chain _ _ _ _ _
        rw [hch]; exact hc'
    | some e =>
      generalize hmx : y.m = m' at hm
      generalize hoe : some e = oe at hm
      cases hm <;> first | (exfalso; have h1 := ‹x.m.active = some _›; rw [ha] at h1; cases h1; done) | (cases hoe; trivial) | (cases hoe)
  · have hlive : L a ≠ none := by rw [hl]; simp
    have hpush : Com E S x.m.hs x.m.slot (a :: x.m.chain) st L ct dr none := hc.push hlive ⟨t, hth, hst⟩ hnc.1 hnc.2
    have hpm : ∀ (k : Prog Unit) (cn' : Canon), PW E S (ct a) a cn' k ⟨x.q, x.m.hs, updL L a none, (dr a).1, none⟩ s → Inv E S ⟨x.q, x.m.run a k cn'⟩ s st := by
      intro k cn' hw
      have hP : PC E S x.m st (updL L a none) ct dr a (dr a).1 none := ⟨hd, ha, by rw [hsl], hpr, hc.wake (fun _ _ => rfl) rfl hlive ⟨t, hth, hst⟩ hnc.1 hnc.2, fun th e => (by cases e), hlk, hrn.pop⟩
      exact ⟨hs0, hu, .inl (hP.pm hw)⟩
    rcases hF with ⟨g, k, rfl, hB⟩ | ⟨task, k, rfl, hB, hB'⟩
    · cases oe with
      | none =>
        show Inv E S y s st
        rcases out_of hm (fun b h => by rw [ha] at h; cases h; exact ⟨g, k, cn, by rw [hsl]⟩) with ⟨b, g', k', c', h1, h2, h3, h4, rfl⟩ | ⟨th, h1, -⟩ | ⟨ch, h1, h2⟩
        · rw [ha] at h1; cases h1; rw [hsl] at h2; cases h2
          rw [ey, h4]; exact hpm _ _ (hB L _ _ s hJ hs0 hu hl h3)
        · rw [ha] at h1; cases h1
        · have : ch = a :: x.m.chain := by simp [Mach.outside, ha, hsl] at h1; exact h1.symm
          subst this
          refine out_ok hS hd hpush hJ hs0 hu (D := NoP) ⟨fun h => (by cases h), hdc, hlk⟩ hrn (fun h => by rw [ha] at h; cases h) h2 hal hq fun {n oc hs'} hm _ _ hu' hJ' hc' hr' => ⟨hs0, hu', .inr (.inl ⟨L, ct, dr, hd, hJ', hc'.tail.1, .inr ?_⟩)⟩
          obtain ⟨-, t', h5, h6⟩ := hc'.chain a (List.mem_cons_self ..)
          exact ⟨a, l, _, cn, t', ha, hl, ⟨hnc.1, hc'.low.1⟩, hsl, hpr, h5, h6, hlk, hdc, hr', .inl ⟨g, k, rfl, hB⟩⟩
      | some e =>
        generalize hmx : y.m = m' at hm
        generalize hoe : some e = oe at hm
        cases hm <;> first | (exfalso; have h1 := ‹x.m.active = some _›; rw [ha] at h1; cases h1; simp only [hsl] at *; simp at *; done) | (cases hoe; trivial) | (cases hoe)
    · have hbl := fun hnr : ¬ Resolved x.m.hs task => by
        obtain ⟨g1, g2⟩ := hB' L _ _ s hJ hs0 hu hl hnr
        refine g2 fun i t h1 h2 h3 => ?_
        have h4 := hrn i t
        rw [hnc.2 g1] at h4
        by_cases h5 : t.status = .blocked
        · exact h5
        · exact (h1 (by simpa using h4 h2 h3 h5)).elim
      generalize hmx : y.m = m' at hm ey
      have ho : x.m.outside = none := by simp [Mach.outside, ha, hsl]
      cases hm
      all_goals first
        | trivial
        | (exfalso; have e := ‹x.m.outside = some _›; rw [ho] at e; cases e; done)
        | (exfalso; have h1 := ‹x.m.active = none›; rw [ha] at h1; cases h1; done)
        | (have h1 := ‹x.m.active = some _›; rw [ha] at h1; cases h1)
      all_goals first | (exfalso; simp only [hsl] at *; simp at *; done) | skip
      case inr.inr.waitDone.refl =>
        have h3 := ‹(x.m.slot a).prog = _›
        rw [hsl] at h3; cases h3
        rw [ey]; exact hpm _ _ (hB L _ _ s hJ hs0 hu hl ‹_›)
      case inr.inr.waitRun.refl =>
        have h6 := ‹x.m.hs.threadReady _ = true›
        have h7 := ‹(x.m.slot a).prog = _›
        rw [hsl] at h7; cases h7
        have h7 : ¬ Resolved x.m.hs task := ‹_›
        obtain ⟨l', t', g1, g2, g3⟩ := ready_of hc h6
        rw [ey, wake_eq, hd]
        exact wake_J hS hpush hs0 hu (D := NoP) ⟨fun h => (by cases h), hdc, hlk⟩ hrn g1 g2 g3 ⟨.inl ⟨hJ, h6⟩, (hbl h7).1⟩
      case inr.inr.waitTrap.refl =>
        have h3 := ‹(x.m.slot a).prog = _›
        rw [hsl] at h3; cases h3
        have := (hbl ‹_›).2 ‹_›
        rw [ey]
        obtain ⟨k1, k2⟩ := hc.rest (fun _ h => by cases h)
        exact ⟨hs0, trap_step this, .inr (.inr (.inr ⟨rfl, k1, k2⟩))⟩
      all_goals (exfalso; simp only [hsl] at *; simp at *; done)

/-! ## 프로그램의 걸음 -/

theorem nc_sem (c : Ct E.C Λ) : (SX E S).nc.Le (c.sem E S) := by
  cases c with
  | base D => exact ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h⟩
  | _ => exact Sem.Le.refl _

theorem semB (c : Ct E.C Λ) {b a cn D w s} (h : (c.sem E S).B b a cn D w s) : (SX E S).B b a cn D w s := by cases c <;> exact h

theorem semRe (c : Ct E.C Λ) {a cn xs Q w s} (h : (c.sem E S).Re a cn xs Q w s) : (SX E S).Re a cn xs Q w s := by cases c <;> exact h

theorem st_acts {hs : HState} {slot : Nat → Slot} {chain : List Nat} (h : Com E S hs slot chain st L ct dr (some a)) (ho : (ct a).own) : st (tidOf hs a) = (ct a).acts :=
  h.own a (.inr rfl) ho

/-- 코어를 부른다 -/
theorem call_core (h : PC E S m st L ct dr a d none) {q : RSpec.Ph E.C.W} {s : store} (hs0 : StOk E s) (hu : Up E.C q) {k : Option (List Nat) → Prog Unit} {cn : Canon}
    (hk : k none = .trap) {t : String ⊕ Nat} {vs : List val}
    (hw : (ct a).sem E S |>.Ca t a cn vs (fun vs' w' s' => ∀ rs, coreResults vs' = some rs → PW E S (ct a) a cn (k (some rs)) w' s') ⟨q, m.hs, L, d, none⟩ s) :
    ∃ fa fi t1 t2, (match t with | .inl nm => expB E.mi.EXPORTS nm fa = true | .inr f => f = fa) ∧ E.F[fa]? = some fi ∧ E.tys[fa]? = some (t1, t2) ∧
      (ArgsOk s vs t1 → Inv E S ⟨q, m.setSlot a { prog := none, stack := ⟨k, cn⟩ :: (m.slot a).stack }⟩ s (upd st (m.tid a) (entry vs fa fi :: st (m.tid a)))) := by
  cases hc : ct a with
  | base D =>
    rw [hc] at hw
    obtain ⟨fa, fi, t1, t2, T, h1, h2, h3, h4, h5⟩ := SX_unfold.2.1 _ _ _ _ _ _ _ hw
    refine ⟨fa, fi, t1, t2, h1, h2, h3, fun ha => ⟨hs0, hu, .inr (.inr (.inl ?_))⟩⟩
    have hst : st (m.tid a) = [] := by have := st_acts h.com (by rw [hc]; trivial); rw [hc] at this; exact this
    have hstk : (m.slot a).stack = [] := by rw [h.stk, hc]; rfl
    rw [hst, hstk]
    have hsl : ∀ i, i ≠ a → (m.setSlot a { prog := none, stack := [⟨k, cn⟩] }).slot i = m.slot i := fun i e => if_neg e
    refine ⟨L, updL ct a (.core ⟨k, cn⟩ (entry vs fa fi) D), dr, a, d, ⟨k, cn⟩, entry vs fa fi, D, h.dead, h.act, by simp, by simp [Mach.setSlot], .inl (by simp [Mach.setSlot]),
      h.com.mode (.core ⟨k, cn⟩ (entry vs fa fi) D) (by rw [hc]; trivial) trivial ⟨hk, rfl, rfl, rfl⟩ hsl, ?_, h.rn, T, h4, .inr (by simp [entry, sdepth_append, sdepth]), h5 ha⟩
    have hl := h.link; rw [hc] at hl
    exact hl.congr fun i hi => ⟨hsl i (h.nc i hi), updL_ne _ _ (h.nc i hi), rfl⟩
  | _ => rw [hc] at hw; exact hw.elim

theorem back_exit (h : PC E S m st L ct dr a d none) {q : RSpec.Ph E.C.W} {s : store} (hs0 : StOk E s) (hu : Up E.C q) {D : SP E.C Λ}
    (hstk : (ct a).stack = []) (hacts : (ct a).acts = []) (hD : (ct a).D = D) (hw : Exit E S a D ⟨q, m.hs, L, d, none⟩ s) :
    Inv E S ⟨q, ((m.setProg a none).modThread a fun t => { t with status := .exited }).popChain⟩ s st := by
  have em := mk_eq m h.dead
  obtain ⟨-, t, hth, hnb⟩ := h.com.act_ok a rfl
  have thr : ∀ o, (exitHs m.hs a).thread? o = if o = a then some { t with status := .exited } else m.hs.thread? o := fun o => thr_modT hth _ o
  have hC := h.com.exit (hs' := exitHs m.hs a) (slot' := fun u => if u = a then { m.slot a with prog := none } else m.slot u)
    (fun o e => by rw [thr, if_neg e]) (fun t' h1 => by rw [thr, if_pos rfl] at h1; cases h1; simp) (fun i e => if_neg e) (by simp [h.stk, hstk]) hacts
  have hlk : Link E S (fun u => if u = a then { m.slot a with prog := none } else m.slot u) ct dr d D m.chain := hD ▸ h.link.slot fun i hi => if_neg (h.nc i hi)
  have hm : (((m.setProg a none).modThread a fun t => { t with status := .exited }).popChain) =
      ⟨exitHs m.hs a, fun u => if u = a then { m.slot a with prog := none } else m.slot u, m.chain.head?, m.chain.tail, false⟩ := by
    rw [modThread_eq]
    have : ({ (m.setProg a none) with hs := modT (m.setProg a none).hs a fun t => { t with status := .exited } } : Mach) =
      ⟨exitHs m.hs a, fun u => if u = a then { m.slot a with prog := none } else m.slot u, m.active, m.chain, m.dead⟩ := rfl
    rw [this, popChain_mk, h.dead]
  rw [hm]
  have hrn : Rn L (exitHs m.hs a) m.chain := fun i t' h1 h2 h3 => by
    have hia : i ≠ a := by rintro rfl; exact h1 (h.com.act_ok i rfl).1
    rw [thr, if_neg hia] at h2; exact h.rn i t' h1 h2 h3
  obtain ⟨-, hw⟩ := hw
  cases d with
  | false => exact pop_J hC hw hs0 hu hlk hrn
  | true =>
    simp only [if_true] at hw
    cases hch : m.chain with
    | nil => rw [hch] at hlk; cases hlk
    | cons f rest =>
      rw [hch] at hlk hC hrn
      obtain ⟨p, cn, k1, k2⟩ := hlk.1 rfl _ _ hw
      obtain ⟨h1, t', h2, h3⟩ := hC.chain f (List.mem_cons_self ..)
      obtain ⟨hC', hn⟩ := hC.tail
      obtain ⟨l, hl0⟩ := Option.ne_none_iff_exists'.mp h1
      obtain ⟨_, _, _, -, -, k3, -⟩ := hC.sus f l hl0
      exact ⟨hs0, hu, .inl ⟨updL L f none, ct, dr, f, (dr f).1, none, p, cn,
        ⟨rfl, rfl, congrArg Slot.stack k1, k3, hC'.wake (fun _ _ => rfl) rfl h1 ⟨t', h2, h3⟩ hn hC.low.1, fun th e => (by cases e), hlk.2.2, hrn.pop⟩, congrArg Slot.prog k1, k2⟩⟩

/-- 도는 칸이 메모를 남기고 자리를 내준다 -/
theorem PC.sus (h : PC E S m st L ct dr a d none) {l : Λ} {p : Prog Unit} {cn : Canon} (hp : (m.slot a).prog = some (p, cn)) {c : Option Nat} (hF : ChF E S a l (d, c) (ct a) cn p) :
    Com E S m.hs m.slot m.chain st (updL L a (some l)) ct (updL dr a (d, c)) none ∧ a ∉ m.chain ∧ Link E S m.slot ct (updL dr a (d, c)) d (ct a).D m.chain ∧
      Rn (updL L a (some l)) m.hs (a :: m.chain) := by
  obtain ⟨-, t, hth, hnb⟩ := h.com.act_ok a rfl
  exact ⟨h.com.park (fun _ _ => rfl) rfl ⟨t, p, cn, hth, slot_eq hp h.stk, h.prog, .inr ⟨hnb, hF⟩⟩, fun hi => h.nc a hi rfl,
    h.link.congr fun i hi => ⟨rfl, rfl, updL_ne _ _ (h.nc i hi)⟩, fun i t h1 h2 h3 => by
      by_cases e : i = a
      · exact e ▸ List.mem_cons_self ..
      · rw [updL_ne _ _ e] at h1; exact .tail _ (h.rn i t h1 h2 h3)⟩

theorem jm_of (h : PC E S m st L ct dr a d none) {q : RSpec.Ph E.C.W} {s : store} {l : Λ} {p : Prog Unit} {cn : Canon} (hp : (m.slot a).prog = some (p, cn))
    (hF : ((∃ g k, p = .turn g k ∧ Back E S a l d (fun _ hs _ => g hs = true) id (PW E S (ct a) a cn k)) ∨
     (∃ task k, p = .waitResolved task k ∧ Back E S a l d (fun _ hs _ => Resolved hs task) id (PW E S (ct a) a cn k) ∧
        BackT E S a l task)))
    (hJ : S.J (updL L a (some l)) q m.hs s) : JM E S ⟨q, m⟩ s st := by
  obtain ⟨h1, h2, h3, h4⟩ := h.sus (c := none) hp (hF.imp id .inl)
  obtain ⟨-, t, hth, hnb⟩ := h.com.act_ok a rfl
  exact ⟨updL L a (some l), ct, updL dr a (d, none), h.dead, hJ, h1, .inr ⟨a, l, p, cn, t, h.act, updL_self _ _ _, ⟨h2, h.com.low.1⟩, slot_eq hp h.stk, h.prog, hth, hnb, by rw [updL_self]; exact h3, by rw [updL_self]; simp, h4, by rw [updL_self]; exact hF⟩⟩

/-- 스레드 `th`를 만든다 -/
theorem spawn_ok (h : PC E S m st L ct dr a d none) {q : RSpec.Ph E.C.W} {s : store} (hs0 : StOk E s) (hu : Up E.C q) {th n : Nat} {k : Prog Unit} {cn : Canon} {t : ThreadObj} {task : TaskObj}
    (h1 : m.hs.thread? th = some t) (h2 : m.hs.task? t.task = some task) (hn : m.FreeTid n)
    (hw : PW E S (ct a) a cn (.spawn th k) ⟨q, m.hs, L, d, none⟩ s) :
    Inv E S ⟨q, (({ m with hs := m.hs.setObj th (.thread { t with tid := n, status := .blocked }) }.setSlot th
          { prog := some (bodyOf t.body, task.canon), stack := [] }).run a k cn)⟩ s st := by
  obtain ⟨t', task', g1, g2, g3, ⟨g4, gb⟩, g5, -, g6⟩ := hw
  rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
  have g6 := g6 n hn
  have thr : ∀ o, (m.hs.setObj th (.thread { t with tid := n, status := .blocked })).thread? o = if o = th then some { t with tid := n, status := .blocked } else m.hs.thread? o := thr_set h1 _
  have ho : ∀ o, o ≠ th → (m.hs.setObj th (.thread { t with tid := n, status := .blocked })).thread? o = m.hs.thread? o := fun o e => by rw [thr, if_neg e]
  have ht := (thr th).trans (if_pos rfl)
  have hfree : ∀ i, Live L (some a) i → (ct i).own → tidOf m.hs i ≠ n := fun i hi _ e => by
    obtain ⟨t', h⟩ := h.com.thr hi; exact hn i t' h (by rw [← tidOf_of h]; exact e)
  have hstn : st n = [] := by
    apply Classical.byContradiction; intro hne
    obtain ⟨i, k1, k2, k3⟩ := h.com.sts n hne; exact hfree i k1 k2 k3
  have hne : ∀ i ∈ m.chain, i ≠ th := fun i hi e => (h.com.chain i hi).1 (e ▸ g3)
  have hsl : ∀ i, i ≠ th → (m.setSlot th { prog := some (bodyOf t.body, task.canon), stack := [] }).slot i = m.slot i := fun i e => if_neg e
  have hsl' : (m.setSlot th { prog := some (bodyOf t.body, task.canon), stack := [] }).slot th = ⟨some (bodyOf t.body, task.canon), []⟩ := if_pos rfl
  have mk : ∀ (x : Option Λ) (D : SP E.C Λ), (∀ l, x = some l → Sus E S (m.hs.setObj th (.thread { t with tid := n, status := .blocked }))
      (m.setSlot th { prog := some (bodyOf t.body, task.canon), stack := [] }).slot th l (.base D) (false, none)) → ∀ fr, (∀ o, fr = some o → o = th ∧ x = none) →
      PC E S ({ m with hs := m.hs.setObj th (.thread { t with tid := n, status := .blocked }) }.setSlot th
          { prog := some (bodyOf t.body, task.canon), stack := [] }) st (updL L th x) (updL ct th (.base D)) (updL dr th (false, none)) a d fr := by
    intro x D hx fr hfr
    refine ⟨h.dead, h.act, ?_, by rw [updL_ne _ _ (Ne.symm g4)]; exact h.prog, h.com.spawn ho g3 g4 ht g5 hfree hstn hsl (by rw [hsl']) x D (false, none) hx, ?_, ?_, ?_⟩
    · rw [updL_ne _ _ (Ne.symm g4)]; exact (congrArg Slot.stack (hsl a (Ne.symm g4))).trans h.stk
    · intro o ho1
      obtain ⟨rfl, hx0⟩ := hfr o ho1
      refine ⟨by rw [updL_self]; exact hx0, ⟨by simpa using Ne.symm g4, fun e1 => gb (e1.back h1 ht rfl fun tk h => ⟨tk, TS.set h1 _ _ _ h, rfl⟩)⟩, _, task, ht, ?_, hsl', ?_, hstn⟩
      · have hnt : t.task ≠ o := fun e => by
          rw [e] at h2; unfold HState.thread? at h1; unfold HState.task? at h2
          cases hob : m.hs.obj o with
          | none => rw [hob] at h1; cases h1
          | some y => rw [hob] at h1 h2; cases y <;> simp at h1 h2
        show (m.hs.setObj o _).task? t.task = _
        rw [← h2]; unfold HState.task? HState.obj HState.setObj
        dsimp only; rw [List.getElem?_set_ne (Ne.symm hnt)]
      · intro i hi hio
        by_cases e : i = o
        · subst e
          rcases hi with hi | hi
          · rw [updL_self] at hi; exact (hi hx0).elim
          · cases hi; exact (g4 rfl).elim
        · rw [updL_ne _ _ e] at hio
          rw [live_ne e _ Iff.rfl] at hi
          have := hfree i hi hio
          have h9 : tidOf (m.hs.setObj o (.thread { t with tid := n, status := .blocked })) i = tidOf m.hs i := by unfold tidOf; rw [ho i e]
          exact fun h10 => this (h9.symm.trans h10)
    · rw [updL_ne _ _ (Ne.symm g4)]
      exact h.link.congr fun i hi => ⟨hsl i (hne i hi), updL_ne _ _ (hne i hi), updL_ne _ _ (hne i hi)⟩
    · intro i t' h7 h8 h9
      by_cases e : i = th
      · subst e; have := ht.symm.trans h8; cases this; exact (h9 rfl).elim
      · rw [updL_ne _ _ e] at h7; exact h.rn i t' h7 ((ho i e).symm.trans h8) h9
  refine ⟨hs0, hu, .inl ?_⟩
  rcases g6 with g6 | ⟨l, D, g6, g7⟩
  · refine (mk none NoP (fun _ h => by cases h) (some th) (fun o e => by cases e; exact ⟨rfl, rfl⟩)).pm ?_
    have : updL L th none = L := by funext i; unfold updL; split <;> simp_all
    rw [updL_ne _ _ (Ne.symm g4), this]; exact g6
  · refine (mk (some l) D (fun l' e => ?_) none (fun _ e => by cases e)).pm ?_
    · cases e
      refine ⟨_, _, _, ht, hsl', trivial, .inl ⟨rfl, g6.mono fun w s h => ?_⟩⟩
      exact SX_unfold.1 _ _ _ _ _ _ (semB _ h)
    · rw [updL_ne _ _ (Ne.symm g4)]; exact g7

/-- 스레드 `th`를 돌리고 기다린다 -/
theorem resume_ok (hS : SysOk E S) (h : PC E S m st L ct dr a d fr) {q : RSpec.Ph E.C.W} {s : store} (hs0 : StOk E s) (hu : Up E.C q) {th : Nat} {k : Prog Unit} {cn : Canon}
    (hw : PW E S (ct a) a cn (.resume th k) ⟨q, m.hs, L, d, fr⟩ s) :
    Inv E S ⟨q, { (m.run a k cn).wake th with active := some th, chain := a :: m.chain }⟩ s st := by
  obtain ⟨g0, l, t, g1, g2, g3⟩ := hw
  have hfr : ∀ i, i ≠ a → (m.run a k cn).slot i = m.slot i := fun i e => by rw [run_slot, if_neg e]
  have h' : PC E S (m.run a k cn) st L ct dr a d none := { h.run k cn with fr := fun _ e => by cases e }
  obtain ⟨-, t0, hth, hnb⟩ := h.com.act_ok a rfl
  have hp : ((m.run a k cn).slot a).prog = some (k, cn) := by rw [run_slot, if_pos rfl]
  obtain ⟨hC, hn, hL, hR⟩ := h'.sus (c := some th) hp (.inr (.inr ⟨th, rfl, g2⟩))
  have hla : updL L a (some l) a ≠ none := by simp
  have hC2 := hC.push hla ⟨t0, hth, hnb⟩ hn h.com.low.1
  rw [wake_eq]
  show Inv E S ⟨q, ⟨wakeHs m.hs th, (m.run a k cn).slot, some th, a :: m.chain, m.dead⟩⟩ s st
  rw [h.dead]
  rcases g3 with ⟨rfl, task, g4, g5⟩ | ⟨rfl, g4, lt, g5, g6, g7⟩
  · obtain ⟨k1, k2, t', task', k3, k4, k5, k6, k7⟩ := h.fr th rfl
    rw [g1] at k3; cases k3; rw [g4] at k4; cases k4
    have thr : ∀ o, (wakeHs m.hs th).thread? o = if o = th then some { t with ready := none, status := .running } else m.hs.thread? o := wake_thr g1
    have hC3 := hC2.fresh (hs' := wakeHs m.hs th) (fun o e => by rw [thr, if_neg e]; rfl) (by rw [updL_ne _ _ g0]; exact k1) ((thr th).trans (if_pos rfl)) (by simp)
      (fun i hi ho => by
        refine k6 i ?_ ho
        rcases hi with hi | hi
        · by_cases e : i = a
          · exact .inr (e ▸ rfl)
          · rw [updL_ne _ _ e] at hi; exact .inl hi
        · cases hi) k7
      (fun w' s' => PW E S (ct a) a cn k ⟨w'.q, w'.hs, updL w'.L a none, d, none⟩ s')
      (fun e1 => (k2.2 (e1.back g1 ((thr th).trans (if_pos rfl)) rfl fun tk h => ⟨tk, TS.mod _ _ _ _ _ h, rfl⟩)).elim)
    refine ⟨hs0, hu, .inl ⟨_, _, _, th, true, none, bodyOf t.body, task.canon, ⟨rfl, rfl, ?_, by rw [updL_self]; trivial, hC3, fun _ e => (by cases e), ?_, ?_⟩, ?_, ?_⟩⟩
    · rw [updL_self]; show ((m.run a k cn).slot th).stack = []; rw [hfr th g0, k5]
    · rw [updL_self]
      refine ⟨fun _ w' s' hD => ⟨k, cn, ?_, ?_⟩, ?_, ?_⟩
      · rw [run_slot, if_pos rfl, updL_ne _ _ (Ne.symm g0), h.stk]
      · rw [updL_ne _ _ (Ne.symm g0), updL_self]; exact hD
      · rw [updL_self]; intro c e; cases e
        exact ⟨g0, fun hi => (h.com.chain _ hi).1 k1⟩
      · have hne : ∀ i ∈ m.chain, i ≠ th := fun i hi e => (h.com.chain i hi).1 (e ▸ k1)
        rw [updL_self, updL_ne _ _ (Ne.symm g0)]
        exact hL.congr fun i hi => ⟨rfl, updL_ne _ _ (hne i hi), rfl⟩
    · intro i t' h7 h8 h9
      by_cases e : i = th
      · subst e; rw [updL_ne _ _ g0] at h7; exact (h7 k1).elim
      · have h8 : (wakeHs m.hs th).thread? i = some t' := h8
        rw [thr, if_neg e] at h8; exact hR i t' h7 h8 h9
    · show ((m.run a k cn).slot th).prog = _; rw [hfr th g0, k5]
    · rw [updL_self]; exact SX_unfold.1 _ _ _ _ _ _ (semB _ g5)
  · exact wake_J hS hC2 hs0 hu (D := NoP) ⟨fun h => (by cases h), by
      rw [updL_self]; intro c e; cases e
      exact ⟨g0, fun hi => by obtain ⟨-, t', h1, h2⟩ := h.com.chain _ hi; rw [g1] at h1; cases h1; exact h2 g4⟩, by rw [updL_self]; exact hL⟩ hR (by rw [updL_ne _ _ g0]; exact g5) g1 g4 ⟨.inr g7.1, g7.2⟩

/-- 막힌다 -/
theorem block_ok (hS : SysOk E S) (h : PC E S m st L ct dr a d fr) {q : RSpec.Ph E.C.W} {s : store} (hs0 : StOk E s) (hu : Up E.C q) {sw : Option Nat} {k : Prog Unit} {cn : Canon}
    : PW E S (ct a) a cn (.block sw k) ⟨q, m.hs, L, d, fr⟩ s → Inv E S ⟨q, (let m' := (m.run a k cn).modThread a fun t => { t with status := .blocked }
         match sw with
         | some o => { m'.wake o with active := some o }
         | none => m'.popChain)⟩ s st := by
  intro hw
  obtain ⟨e, l, g1, g2, g3⟩ := hw
  dsimp only at e; subst e
  have h' : PC E S (m.run a k cn) st L ct dr a d none := h.run k cn
  obtain ⟨-, t0, hth, hnb⟩ := h.com.act_ok a rfl
  have thr : ∀ o, (blockHs m.hs a).thread? o = if o = a then some { t0 with status := .blocked } else m.hs.thread? o := fun o => thr_modT hth _ o
  have ht := (thr a).trans (if_pos rfl)
  have hp : (m.run a k cn).slot a = ⟨some (k, cn), (ct a).stack⟩ := by rw [run_slot, if_pos rfl, h.stk]
  have hC := h'.com.park (hs' := blockHs m.hs a) (l := l) (d := (false, none)) (fun o e => by rw [thr, if_neg e]; rfl) (by rw [tidOf_of ht]; exact (tidOf_of (hs := m.hs) hth).symm)
    ⟨_, k, cn, ht, hp, h.prog, .inl ⟨rfl, g2⟩⟩
  have hl : Link E S (m.run a k cn).slot ct (updL dr a (false, none)) false NoP m.chain := (h'.link.congr fun i hi => ⟨rfl, rfl, updL_ne _ _ (h.nc i hi)⟩).off
  have em : ((m.run a k cn).modThread a fun t => { t with status := .blocked }) = ⟨blockHs m.hs a, (m.run a k cn).slot, m.active, m.chain, false⟩ := by
    rw [modThread_eq]; show Mach.mk _ _ _ _ m.dead = _; rw [h.dead]; rfl
  dsimp only
  rw [em]
  have hr : Rn (updL L a (some l)) (blockHs m.hs a) m.chain := by
    intro i t' h7 h8 h9
    by_cases e : i = a
    · subst e; rw [ht] at h8; cases h8; exact (h9 rfl).elim
    · rw [updL_ne _ _ e] at h7; rw [thr, if_neg e] at h8; exact h.rn i t' h7 h8 h9
  cases sw with
  | none => dsimp only; rw [popChain_mk]; exact pop_J hC (g1 rfl) hs0 hu hl hr
  | some o =>
    obtain ⟨k0, lo, t, k1, k2, k3, k4⟩ := g3 o rfl
    dsimp only; rw [wake_eq]
    exact wake_J hS hC hs0 hu hl hr (by rw [updL_ne _ _ k0]; exact k1) ((thr o).trans ((if_neg k0).trans k2)) k3 ⟨.inr k4.1, k4.2⟩

/-- 프로그램이 도는 읽기의 걸음 -/
theorem pm_step (hS : SysOk E S) {x y : E.C.Rd} {s : store} {oe : Option Ev} (hs0 : StOk E s) (hu : Up E.C x.q) (h : PM E S x s st) (hs : E.C.CStep x oe y) : Res E S x s st oe y := by
  obtain ⟨L, ct, dr, a, d, fr, p, cn, hP, hp, hw⟩ := h
  have hs' := hs
  obtain ⟨oc, hm, hal, hq⟩ := hs
  have hq : y.q = stepO E.C x.q oc := by rw [hq]; cases oc <;> rfl
  have ey : y = ⟨stepO E.C x.q oc, y.m⟩ := by cases y; simp_all
  have ha := hP.act
  have hfr : ∀ {p'}, (w : PW E S (ct a) a cn p' ⟨x.q, x.m.hs, L, d, fr⟩ s) → fr = none → PC E S x.m st L ct dr a d none := fun _ e => e ▸ hP
  have go : ∀ {p' : Prog Unit} {cn' : Canon} {s' : store}, StOk E s' → PW E S (ct a) a cn' p' ⟨x.q, x.m.hs, L, d, fr⟩ s' → Inv E S ⟨x.q, x.m.run a p' cn'⟩ s' st :=
    fun h1 h2 => ⟨h1, hu, .inl (hP.pm h2)⟩
  by_cases hT : (∃ g k, p = .turn g k) ∨ (∃ task k, p = .waitResolved task k)
  · rcases hT with ⟨g, k, rfl⟩ | ⟨task, k, rfl⟩
    · obtain ⟨e, hw⟩ := hw; dsimp only at e; subst e
      rcases hw with ⟨h1, h2⟩ | ⟨l, h1, h2⟩
      · cases oe with
        | none =>
          show Inv E S y s st
          rcases out_of hm (fun b h => by rw [ha] at h; cases h; exact ⟨g, k, cn, hp⟩) with ⟨b, g', k', c', h3, h4, h5, h6, rfl⟩ | ⟨th, h3, -⟩ | ⟨ch, h3, h4⟩
          · rw [ha] at h3; cases h3; rw [hp] at h4; cases h4
            rw [ey, h6]; exact go hs0 (h2 h5)
          · rw [ha] at h3; cases h3
          · exfalso
            have hr : ReqOk E.C x.q oc := by
              intro e he ho1
              subst he
              have := hal.2.2.2 ho1
              split at this
              · rename_i w hw; exact ⟨w, hw, this⟩
              · exact this.elim
            generalize hym : y.m = m' at *
            cases h4 with
            | start => have := hal.2.2.1 (.inl ⟨_, _, _, rfl⟩); rw [ha] at this; cases this
            | move h => exact h1 _ _ _ _ h hr
            | run h _ => exact h1 _ _ _ _ h hr
        | some e =>
          generalize hmx : y.m = m' at hm
          generalize hoe : some e = oe at hm
          cases hm <;> first | (exfalso; have h1 := ‹x.m.active = some _›; rw [ha] at h1; cases h1; simp only [hp] at *; simp at *; done) | (cases hoe; trivial) | (cases hoe)
      · exact jm_step hS hs0 hu (by cases x; exact jm_of hP hp (.inl ⟨g, k, rfl, h2⟩) h1) hs'
    · rcases hw with ⟨h1, h2⟩ | ⟨e, l, h1, h2, h3⟩
      · generalize hmx : y.m = m' at hm ey
        have ho : x.m.outside = none := by simp [Mach.outside, ha, hp]
        have h1 : ((x.m.hs.task? task).map (·.state)) = some .RESOLVED := h1
        cases hm
        all_goals first
          | trivial
          | (exfalso; have e := ‹x.m.outside = some _›; rw [ho] at e; cases e; done)
          | (exfalso; have h1 := ‹x.m.active = none›; rw [ha] at h1; cases h1; done)
          | (have h1 := ‹x.m.active = some _›; rw [ha] at h1; cases h1)
        all_goals have h3 := ‹(x.m.slot a).prog = _›; rw [hp] at h3; cases h3
        all_goals first | (rw [ey]; exact go hs0 h2) | contradiction
      · dsimp only at e; subst e
        exact jm_step hS hs0 hu (by cases x; exact jm_of hP hp (.inr ⟨task, k, rfl, h2, h3⟩) h1) hs'
  · have ho : x.m.outside = none := by
      unfold Mach.outside; rw [ha]; dsimp only; rw [hp]
      split
      · rename_i g k c e; cases e; exact (hT (.inl ⟨_, _, rfl⟩)).elim
      · rfl
    generalize hmx : y.m = m' at hm ey
    cases hm
    all_goals first
      | trivial
      | (exfalso; have e := ‹x.m.outside = some _›; rw [ho] at e; cases e; done)
      | (exfalso; have h1 := ‹x.m.active = none›; rw [ha] at h1; cases h1; done)
      | (obtain rfl := Option.some.inj (ha.symm.trans ‹x.m.active = some _›))
    all_goals first
      | (exfalso; cases hp.symm.trans ‹(x.m.slot a).prog = none›; done)
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans ‹(x.m.slot a).prog = some _›)))
    case read h1 h2 => intro s' ha'; obtain rfl := ha'.1; rw [ey]; exact go hs0 (hw _ ‹_› ha')
    case write => intro s' ha'; rw [ey]; have := memWrite_wf hs0.1 hs0.2.1 ha'; have h4 : StOk E s' := ⟨this.1, this.2, (hostAccess_funcs ha').trans hs0.2.2⟩; exact go h4 (hw _ ha' h4)
    case size => intro s' ha'; obtain rfl := ha'.1; rw [ey]; exact go hs0 (hw _ ha')
    case tableSize => intro s' ha'; obtain rfl := ha'.1; rw [ey]; exact go hs0 (hw _ ha')
    case tableGet => intro s' ha'; obtain rfl := ha'.1; rw [ey]; exact go hs0 (hw _ ha')
    case takes => intro s' ha'; obtain rfl := ha'.1; rw [ey]; exact go hs0 (hw _ _ _ ‹_› ha')
    case realloc =>
      rw [ey]; refine go hs0 ?_
      have h5 := SX_unfold.2.2 _ _ _ _ _ _ (semRe (ct a) hw)
      exact twp_bind _ (twp_mono (nc_sem (ct a)) (fun _ _ _ h => h) (fun _ _ _ h => False.elim h) _ (fun _ _ _ h => h) h5)
    case reallocBy =>
      rw [ey]; refine go hs0 ?_
      have h5 := SX_unfold.2.2 _ _ _ _ _ _ (semRe (ct a) hw)
      exact twp_bind _ (twp_mono (nc_sem (ct a)) (fun _ _ _ h => h) (fun _ _ _ h => False.elim h) _ (fun _ _ _ h => h) h5)
    case call =>
      obtain ⟨e, hk, hw⟩ := hw; dsimp only at e; subst e
      rw [ey]; exact call_core hP hs0 hu hk (hw _ ‹_›)
    case callRef =>
      obtain ⟨e, hk, hw⟩ := hw; dsimp only at e; subst e
      rw [ey]; obtain ⟨fa, fi, t1, t2, rfl, h6⟩ := call_core hP hs0 hu hk (hw _ ‹_›)
      exact ⟨fi, t1, t2, h6⟩
    case answer vs _ hcar _ _ _ =>
      obtain ⟨e, ⟨r, rfl⟩, hw⟩ := hw; dsimp only at e; subst e
      intro b l hbl
      cases hc : ct a with
      | imp fr act An D =>
        have hst := st_acts hP.com (by rw [hc]; trivial)
        rw [hc] at hst hw
        have hbl' : st (tidOf x.m.hs a) = b :: l := hbl
        rw [hst] at hbl'; cases hbl'
        have hok := hP.com.oks a (.inr rfl)
        rw [hc] at hok
        obtain ⟨k0, k1, k2, T, fa, args, fi, t1, t2, K, k3, k4, k5, kd, k6⟩ := hok
        refine ⟨fa, fi, t1, t2, args, K, k3, k4, k5, fun hwt => ?_⟩
        obtain ⟨k7, k8⟩ := k6 _ _ _ hw rfl
        rw [ey]
        refine ⟨hs0, hu, .inr (.inr (.inl ?_))⟩
        have hsl : ∀ i, i ≠ a → (x.m.run a (.ret r) cn).slot i = x.m.slot i := fun i e => by rw [run_slot, if_neg e]
        have hstk := hP.stk; rw [hc] at hstk
        refine ⟨L, updL ct a (.core fr ⟨none, b.frame, K (vs.map val.to_instr), none, none⟩ D), dr, a, d, fr, _, D, hP.dead, ha, updL_self _ _ _,
          by show ((x.m.run a _ cn).slot a).stack = _; rw [run_slot, if_pos rfl]; exact hstk, .inr ⟨cn, by show ((x.m.run a _ cn).slot a).prog = _; rw [run_slot, if_pos rfl]⟩,
          hP.com.mode (.core fr ⟨none, b.frame, K (vs.map val.to_instr), none, none⟩ D) (by rw [hc]; trivial) trivial ⟨k0, rfl, rfl, rfl⟩ hsl, ?_, hP.rn, T, k7, kd.imp id (Nat.le_trans (k4.sdepth vs)), k8 vs hcar hwt⟩
        have hl := hP.link; rw [hc] at hl
        exact hl.congr fun i hi => ⟨hsl i (hP.nc i hi), updL_ne _ _ (hP.nc i hi), rfl⟩
      | _ => rw [hc] at hw; exact hw.elim
    case pick => rw [ey]; exact go hs0 (hw _ ‹_›)
    case get => rw [ey]; exact go hs0 hw
    case self => rw [ey]; exact go hs0 hw
    case put =>
      obtain ⟨e, hk, hw⟩ := hw; dsimp only at e; subst e
      rw [ey]; exact ⟨hs0, hu, .inl ((hP.put hk).pm hw)⟩
    case emit => rw [ey]; exact ⟨hs0, hw.1, .inl (hP.pm hw.2)⟩
    case recv e _ hPe _ _ _ =>
      have hr : ReqOk E.C x.q (some e) := by
        intro e he ho1
        cases he
        have := hal.2.2.2 ho1
        split at this
        · rename_i w hw; exact ⟨w, hw, this⟩
        · exact this.elim
      have := hw _ hPe hr
      rw [ey]; exact ⟨hs0, this.1, .inl (hP.pm this.2)⟩
    case spawn t task n _ h1 h2 h3 _ _ _ =>
      have e : fr = none := by obtain ⟨_, _, _, _, _, _, _, e, _⟩ := hw; exact e
      subst e
      rw [ey]; exact spawn_ok hP hs0 hu h1 h2 h3 hw
    case resume => rw [ey]; exact resume_ok hS hP hs0 hu hw
    case block => rw [ey]; exact block_ok hS hP hs0 hu hw
    case goto =>
      rw [ey]; refine go hs0 ?_
      cases hc : ct a with
      | base D => rw [PW, hc] at hw; exact SX_unfold.1 _ _ _ _ _ _ hw
      | _ => rw [PW, hc] at hw; exact hw.elim
    case done =>
      have e : fr = none ∧ (ct a).stack = [] ∧ (ct a).acts = [] ∧ Exit E S a (ct a).D ⟨x.q, x.m.hs, L, d, fr⟩ s := by
        cases hc : ct a with
        | base D => rw [PW, hc] at hw; exact ⟨hw.1, rfl, rfl, hw⟩
        | out => rw [PW, hc] at hw; exact ⟨hw.1, rfl, rfl, hw⟩
        | _ => rw [PW, hc] at hw; exact hw.elim
      obtain ⟨rfl, e1, e2, e3⟩ := e
      rw [ey, if_pos (hP.stk.trans e1)]
      exact back_exit hP hs0 hu e1 e2 rfl e3
    case trap =>
      rw [ey]
      obtain ⟨k1, k2⟩ := hP.com.rest (fun b h => by cases h; exact hP.prog)
      exact ⟨hs0, trap_step hw, .inr (.inr (.inr ⟨rfl, k1, k2⟩))⟩
    all_goals (exfalso; exact hT (by simp))

/-! ## 코어가 도는 동안 -/

/-- 코어 구간은 저장소의 모양(공유 메모리 없음, 함수 표)과 깊이의 한도를 지킨다 -/
theorem wpa_st {I : Impl} {R : Foot} {Φ : state → List instr → Prop} {F : List funcinst} {z : state} {l : List instr} (h : WPA I R Φ z l) :
    ∀ s f, z = .«%;%» s f → NoShared s → s.FUNCS = F → (R.trap ∨ sdepth l ≤ R.dep) →
      WPA I R (fun z l => Φ z l ∧ (∀ s f, z = .«%;%» s f → NoShared s ∧ s.FUNCS = F) ∧ (R.trap ∨ sdepth l ≤ R.dep)) z l := by
  unfold WPA at *
  useI I, noHost
  induction h with
  | done h => exact fun s f e h1 h2 h3 => .done ⟨h, fun s' f' e' => by rw [e] at e'; cases e'; exact ⟨h1, h2⟩, h3⟩
  | trap a b c d => exact fun _ _ _ _ _ _ => .trap a b c d
  | @step z l a b c d e f _ ih =>
    intro s0 f0 e0 h1 h2 h3
    refine .step a b c d e f fun z' l' hs => ?_
    have hd := (f z' l' hs).2
    cases z' with
    | «%;%» s1 f1 =>
      subst e0
      refine ih _ _ hs s1 f1 rfl (istep_noShared (I := I) h1 hs) ((istep_funcs (I := I) hs).trans h2) ?_
      rcases hd with hd | hd
      · exact .inl hd
      · rcases h3 with h3 | h3
        · exact .inl h3
        · right; omega

theorem cm_gwf {x : E.C.Rd} {s : store} (hs0 : StOk E s) (hu : Up E.C x.q) (h : CM E S x s st) : GWF E (fun x s st => Inv E S x s st) x s st := by
  obtain ⟨L, ct, dr, a, d, fr, act, D, hd, ha, hct, hstk, hpr, hC, hl, hrn, T, hT, hdep, hw⟩ := h
  have hown : (ct a).own := by rw [hct]; trivial
  have hst := st_acts hC hown
  have hok := hC.oks a (.inr rfl)
  rw [hct] at hst hok
  obtain ⟨k0, k1, k2, k3⟩ := hok
  have key : ∀ t, t ≠ x.m.tid a → ∀ b ∈ st t, b.wait.isSome ∧ b.waitx = none ∧ b.boot = none := by
    intro t ht b hb
    obtain ⟨i, h1, h2, h3⟩ := hC.sts t (by intro e; rw [e] at hb; cases hb)
    have hia : i ≠ a := by rintro rfl; exact ht h3.symm
    have h4 := hC.own i h1 h2
    have h5 := hC.oks i h1
    have h6 : (ct i).prog := by
      rcases h1 with h1 | h1
      · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h1
        obtain ⟨_, _, _, _, _, h6, _⟩ := hC.sus i l hl; exact h6
      · cases h1; exact (hia rfl).elim
    rw [h3] at h4; rw [h4] at hb
    cases hc : ct i with
    | base D => rw [hc] at hb; cases hb
    | out => rw [hc] at hb; cases hb
    | core fr act D => rw [hc] at h6; exact h6.elim
    | imp fr act An D =>
      rw [hc] at hb h5
      obtain rfl : b = act := by simpa [Ct.acts] using hb
      obtain ⟨-, k1, k2, _, _, _, _, _, _, _, k3, -⟩ := h5
      exact ⟨by rw [k3]; rfl, k2, k1⟩
  have hsa : st (x.m.tid a) = [act] := hst
  refine ⟨hs0.1, hs0.2.1, hs0.2.2, hu, fun t b hb => ?_, .inr ?_⟩
  · by_cases e : t = x.m.tid a
    · rw [e, hsa] at hb; obtain rfl : b = act := by simpa using hb
      exact ⟨k2, k1⟩
    · exact (key t e b hb).2
  let m' : Mach := x.m.setProg a none
  have hm' : (m'.slot a) = ⟨none, [fr]⟩ := by
    show (if a = a then ({ x.m.slot a with prog := none } : Slot) else _) = _; rw [if_pos rfl]; exact congrArg (Slot.mk none) hstk
  have hsl' : ∀ i, i ≠ a → m'.slot i = x.m.slot i := fun i e => if_neg e
  have hl' : Link E S m'.slot ct dr d D m'.chain := hl.slot fun i hi => hsl' i fun e => (hC.chain i hi).1 (e ▸ (hC.act_ok a rfl).1)
  have hC' : Com E S m'.hs m'.slot m'.chain st L ct dr (some a) := hC.setSlot hsl'
  have hnc : ∀ i ∈ m'.chain, i ≠ a := fun i hi e => (hC.chain i hi).1 (e ▸ (hC.act_ok a rfl).1)
  -- 문맥을 바꾸고 다시 프로그램을 돌린다
  have back : ∀ (c : Ct E.C Λ) (sl : Slot) (p : Prog Unit) (cn : Canon) (s' : store), c.own → c.prog → CtOk E S a c → c.D = D → sl = ⟨some (p, cn), c.stack⟩ → StOk E s' →
      PW E S c a cn p ⟨x.q, x.m.hs, L, d, none⟩ s' → Inv E S ⟨x.q, m'.setSlot a sl⟩ s' (upd st (x.m.tid a) c.acts) := by
    rintro c sl p cn s' h1 h2 h3 h4 rfl h5 h6
    have hsl2 : ∀ i, i ≠ a → (m'.setSlot a ⟨some (p, cn), c.stack⟩).slot i = m'.slot i := fun i e => if_neg e
    have hsl3 : (m'.setSlot a ⟨some (p, cn), c.stack⟩).slot a = ⟨some (p, cn), c.stack⟩ := if_pos rfl
    refine ⟨h5, hu, .inl ⟨L, updL ct a c, dr, a, d, none, p, cn, ⟨hd, ha, by rw [updL_self]; exact congrArg Slot.stack hsl3, by rw [updL_self]; exact h2,
      hC'.mode c hown h1 h3 hsl2, fun _ e => (by cases e), ?_, hrn⟩, congrArg Slot.prog hsl3, by rw [updL_self]; exact h6⟩⟩
    rw [updL_self, h4]
    exact hl'.congr fun i hi => ⟨hsl2 i (hnc i hi), updL_ne _ _ (hnc i hi), rfl⟩
  have hact' : m'.active = some a := ha
  refine ⟨x.m.tid a, act, [], ⟨x.q, m'⟩, hsa, k3, fun u b hu hb => (key u hu b (List.mem_of_mem_head? hb)).1, ⟨⟨hd, a, fr, [], ha, rfl, by rw [hm'], by rw [hm']⟩, rfl, ?_⟩, T, E.C.depth, by simp, ?_, ?_, ?_⟩
  · rcases hpr with hpr | ⟨c, hpr⟩
    · left
      have : m' = x.m := by
        cases x with | mk q m => cases m with | mk hs slot active chain dead =>
        show Mach.mk _ _ _ _ _ = _
        congr 1; funext u
        show (if u = a then ({ slot a with prog := none } : Slot) else slot u) = _
        split
        · rename_i e; subst e; exact (slot_eq hpr rfl).symm ▸ rfl
        · rfl
      cases x; simp only at this ⊢; rw [this]
    · exact .inr ⟨hd, a, c, fr, [], ha, hpr, hstk, rfl⟩
  · exact hdep
  · intro hTT s' h1 h2 h3 k x' hs
    obtain ⟨oc, hm, hal, hq⟩ := hs
    generalize hmx : x'.m = m2 at hm
    generalize hoe : some (Event.trap (x.m.tid a) k) = oe at hm
    cases hm <;> first | (cases hoe; done) | skip
    case coreFail g1 g2 g3 g4 g5 =>
      cases hact'.symm.trans g2
      rw [hm'] at g4; cases g4
      have ex : x' = ⟨x.q, m'.setSlot a ⟨some (fr.k none, fr.canon), []⟩⟩ := by cases x'; simp only at hq hmx ⊢; rw [hq, hmx]
      rw [ex]
      exact back (.base D) _ _ _ s' trivial trivial trivial rfl rfl ⟨h1, h2, h3⟩ (by rw [k0]; exact hT hTT)
  · have h1 := wpa_st (F := E.F) hw.unfold s act.frame rfl hs0.2.1 hs0.2.2 hdep
    refine wpa_mono ?_ h1
    rintro z l ⟨h2 | h2, h3, hd3⟩
    · obtain ⟨hz, s', f', vs, rfl, rfl, h4, h5⟩ := h2
      obtain ⟨h6, h7⟩ := h3 _ _ rfl
      have hs' : StOk E s' := ⟨store_wf_of hz, h6, h7⟩
      refine ⟨s', f', rfl, hz, h7, .inl ⟨vs, rfl, h4, fun x' hs => ?_⟩⟩
      obtain ⟨oc, hm, hal, hq⟩ := hs
      generalize hmx : x'.m = m2 at hm
      generalize hoe : some (Event.ret (x.m.tid a) vs) = oe at hm
      cases hm <;> first | (cases hoe; done) | skip
      case coreFail hh => cases hoe; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      case coreRet g1 g2 g3 g4 g5 =>
        cases hact'.symm.trans g2
        simp only [Option.some.injEq, Event.ret.injEq] at hoe; obtain ⟨-, rfl⟩ := hoe
        rw [hm'] at g4; cases g4
        have hrs := g5
        generalize hgr : (some _ : Option (List Nat)) = r at hrs hmx
        obtain ⟨rs, rfl⟩ : ∃ rs, r = some rs := ⟨_, hgr.symm⟩
        have ex : x' = ⟨x.q, m'.setSlot a ⟨some (fr.k (some rs), fr.canon), []⟩⟩ := by cases x'; simp only at hq hmx ⊢; rw [hq, hmx]
        rw [ex]
        exact back (.base D) _ _ _ s' trivial trivial trivial rfl rfl hs' (h5 hs' _ hrs)
    · have hz := h2.wf
      obtain ⟨s', F, fa, fi, nm, t1, t2, args, K, rfl, A, a2, a3, a4, a7⟩ := h2
      obtain ⟨h6, h7⟩ := h3 _ _ rfl
      have hs' : StOk E s' := ⟨a2, h6, h7⟩
      obtain ⟨im, xs, h8, h9, h10⟩ := a7 hs'
      refine ⟨s', F, rfl, hz, h7, .inr ⟨fa, fi, t1, t2, args, K, nm, im, xs, A, h7 ▸ a3, a4, h8, h9, fun x' hs => ?_⟩⟩
      obtain ⟨oc, hm, hal, hq⟩ := hs
      generalize hmx : x'.m = m2 at hm
      generalize hoe : some (Event.importCall (x.m.tid a) nm args) = oe at hm
      cases hm <;> first | (cases hoe; done) | skip
      case coreFail hh => cases hoe; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      case importCall g1 g2 g3 g4 g5 g6 =>
        cases hact'.symm.trans g2
        simp only [Option.some.injEq, Event.importCall.injEq] at hoe; obtain ⟨-, rfl, rfl⟩ := hoe
        rw [hm'] at g4; cases g4
        rw [h9] at g5; cases g5
        rw [h8] at g6; cases g6
        have ex : x' = ⟨x.q, m'.setSlot a ⟨some (impProg im xs, impCanon im fr.canon), [fr]⟩⟩ := by
          cases x'; simp only at hq hmx ⊢; rw [hq, hmx]
          cases im <;> (show RSpec.Rd.mk _ (m'.setSlot a ⟨_, (m'.slot a).stack⟩) = _; rw [hm']; rfl)
        rw [ex]
        refine back (.imp fr ⟨none, F, l, some (fa, args), none⟩ _ D) _ _ _ s' trivial trivial ⟨k0, rfl, rfl, T, fa, args, fi, t1, t2, K, rfl, A, h7 ▸ a3, hd3, fun rs w s h _ => h⟩ rfl rfl hs' h10

/-! ## 건전성 -/

theorem dead_step {x y : E.C.Rd} {s : store} {oe : Option Ev} (hd : x.m.dead = true) (hs : E.C.CStep x oe y) : Res E S x s st oe y := by
  obtain ⟨oc, hm, -⟩ := hs
  generalize y.m = m' at hm
  cases hm <;> first | trivial | (exfalso; have h := ‹x.m.dead = false›; rw [hd] at h; cases h)

theorem inv_gwf (hS : SysOk E S) {x : E.C.Rd} {s : store} (h : Inv E S x s st) : GWF E (fun x s st => Inv E S x s st) x s st := by
  obtain ⟨hs0, hu, h⟩ := h
  have mk : (Resting st ∧ ∀ t, ∀ a ∈ st t, a.waitx = none ∧ a.boot = none) → (∀ oe y, E.C.CStep x oe y → Res E S x s st oe y) →
      GWF E (fun x s st => Inv E S x s st) x s st := by
    rintro ⟨h1, h2⟩ h3
    exact ⟨hs0.1, hs0.2.1, hs0.2.2, hu, h2, .inl ⟨h1, fun y hs => h3 _ y hs, fun t acc y s' hs ha => h3 _ y hs s' ha, fun t i nm args y hs => h3 _ y hs, fun t fa args y hs => h3 _ y hs,
      fun t vs y a l hs he => h3 _ y hs a l he⟩⟩
  rcases h with h | h | h | ⟨h1, h2⟩
  · refine mk ?_ fun oe y hs => pm_step hS hs0 hu h hs
    obtain ⟨L, ct, dr, a, d, fr, p, cn, hP, -⟩ := h
    exact hP.com.rest fun b h => by cases h; exact hP.prog
  · refine mk ?_ fun oe y hs => jm_step hS hs0 hu h hs
    obtain ⟨L, ct, dr, -, -, hc, -⟩ := h
    exact hc.rest fun _ h => by cases h
  · exact cm_gwf hs0 hu h
  · exact mk h2 fun oe y hs => dead_step h1 hs

/-- **엔진의 건전성**: 불변식이면 앞으로 무슨 일이 있어도 명세를 어기지 않는다 -/
theorem inv_gw (hS : SysOk E S) {x : E.C.Rd} {s : store} (h : Inv E S x s st) : GW E x s st :=
  GW.coind (fun x s st => Inv E S x s st) (fun _ _ _ h => (inv_gwf hS h).mono fun _ _ _ => .inl) h

/-- 인스턴스화가 끝난 자리 -/
theorem sys_gw (hS : SysOk E S) {s : store} (hs0 : StOk E s) (hJ : S.J (fun _ => none) (.up E.C.init) (initMach E.C.deterministic).hs s)
    {x : E.C.Rd} (hx : E.C.Run ⟨.up E.C.init, initMach E.C.deterministic⟩ [] x) : GW E x s (fun _ => []) := by
  refine GW.sil (inv_gw hS ⟨hs0, ⟨by simp, by simp, by simp⟩, .inr (.inl ⟨fun _ => none, fun _ => .out, fun _ => (false, none), rfl, hJ, ?_, .inl ⟨rfl, rfl, fun _ _ h => (h rfl).elim⟩⟩)⟩) hx
  have hl : ∀ i, ¬ Live (fun _ => (none : Option Λ)) none i := by rintro i (h | h); exact h rfl; cases h
  exact ⟨fun _ _ h => (by cases h), fun o t h => (by simp [initMach, HState.thread?, HState.obj] at h), fun _ _ _ => rfl, fun _ h => (by cases h), fun i h => (hl i h).elim,
    fun i h => (hl i h).elim, fun t h => (h rfl).elim, fun i _ h => (hl i h).elim, trivial, .nil, fun _ h => (by cases h)⟩

end

end Jeongbon.Assemble.React
