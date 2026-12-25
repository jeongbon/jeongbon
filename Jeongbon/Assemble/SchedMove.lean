import Jeongbon.Assemble.SchedInv

/-!
# 성분 프로그램 WP의 엔진 2: 칸이 멈추고, 깨고, 끝나고, 생기는 일 (무신뢰, design.md 8.12.1의 2)
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ}
variable {hs hs' : HState} {slot slot' : Nat → Slot} {chain chain' : List Nat} {st st' : Nat → List Activation} {L L' : Nat → Option Λ}
  {ct ct' : Nat → Ct E.C Λ} {dr dr' : Nat → Bool × Option Nat} {act act' : Option Nat}

theorem live_ne {i a : Nat} {act act' : Option Nat} (e : i ≠ a) (x : Option Λ) (h : act' = some i ↔ act = some i) : Live (updL L a x) act' i ↔ Live L act i := by
  unfold Live; rw [updL_ne _ _ e, h]

/-- 도는 칸 `a`가 자리를 내준다 -/
theorem Com.park (h : Com E S hs slot chain st L ct dr (some a)) (ho : ∀ o, o ≠ a → hs'.thread? o = hs.thread? o)
    (ht : tidOf hs' a = tidOf hs a) {l : Λ} {d : Bool × Option Nat} (hs1 : Sus E S hs' slot a l (ct a) d) (hk : TS hs hs' := by ts_same) :
    Com E S hs' slot chain st (updL L a (some l)) ct (updL dr a d) none := by
  have la : Live L (some a) a := .inr rfl
  have hc : ∀ i ∈ chain, i ≠ a := fun i hi e => (h.chain i hi).1 (e ▸ (h.act_ok a rfl).1)
  refine h.at a (fun i t e _ h1 => ⟨t, by rw [ho i e]; exact h1, rfl, rfl⟩) (fun _ _ => rfl) (fun _ e => updL_ne _ _ e) (fun _ _ => rfl) (fun _ e => updL_ne _ _ e)
    (fun i e => by simp [Ne.symm e]) (fun o t h1 h2 h3 => ?_) (fun l' hl => ?_) (fun h1 => by simp at h1) (fun h1 => by cases h1) (fun _ => h.oks a la)
    (fun _ h2 => ?_) (fun _ _ _ _ => rfl) (fun t ht' => ?_) h.nodup (fun i hi => ?_) (h.low.2.same (fun i hi => ho i (hc i hi)) hk)
  · by_cases e : o = a
    · subst e; simp
    · rw [updL_ne _ _ e]; rw [ho o e] at h1; exact h.rdy o t h1 h2 h3
  · simp only [updL_self, Option.some.injEq] at hl ⊢; subst hl; exact hs1
  · rw [ht]; exact ⟨h.own a la h2, fun i h3 h4 h5 h6 => h3 (h.inj i a h4 h5 la h2 h6)⟩
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht'
    by_cases e : i = a
    · subst e; exact .inl ⟨.inl (by simp), g2, ht.trans g3⟩
    · exact .inr ⟨i, e, g1, g2, g3⟩
  · rw [updL_ne _ _ (hc i hi), ho i (hc i hi)]; exact h.chain i hi

/-- 자리를 내준 칸 `a`가 다시 돈다 -/
theorem Com.wake (h : Com E S hs slot chain st L ct dr none) (ho : ∀ o, o ≠ a → hs'.thread? o = hs.thread? o)
    (ht : tidOf hs' a = tidOf hs a) (hl : L a ≠ none) (hst : ∃ t, hs'.thread? a = some t ∧ t.status ≠ .blocked) (hc : a ∉ chain) (hb : Btm hs' a → chain = []) (hk : TS hs hs' := by ts_same) :
    Com E S hs' slot chain st (updL L a none) ct dr (some a) := by
  have la : Live L none a := .inl hl
  have hc : ∀ i ∈ chain, i ≠ a := fun i hi e => hc (e ▸ hi)
  refine h.at a (fun i t e _ h1 => ⟨t, by rw [ho i e]; exact h1, rfl, rfl⟩) (fun _ _ => rfl) (fun _ e => updL_ne _ _ e) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i e => by simp [Ne.symm e]) (fun o t h1 h2 h3 => ?_) (fun l' hl => by simp at hl) (fun _ h1 => (h1 rfl).elim) (fun _ => ⟨by simp, hst⟩) (fun _ => h.oks a la)
    (fun _ h2 => ?_) (fun _ _ _ _ => rfl) (fun t ht' => ?_) h.nodup (fun i hi => ?_) ⟨hb, h.low.same (fun i hi => ho i (hc i hi)) hk⟩
  · by_cases e : o = a
    · subst e; obtain ⟨t', k1, k2⟩ := hst; rw [h1] at k1; cases k1; exact (k2 h2).elim
    · rw [updL_ne _ _ e]; rw [ho o e] at h1; exact h.rdy o t h1 h2 h3
  · rw [ht]; exact ⟨h.own a la h2, fun i h3 h4 h5 h6 => h3 (h.inj i a h4 h5 la h2 h6)⟩
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht'
    by_cases e : i = a
    · subst e; exact .inl ⟨.inr rfl, g2, ht.trans g3⟩
    · exact .inr ⟨i, e, g1, g2, g3⟩
  · rw [updL_ne _ _ (hc i hi), ho i (hc i hi)]; exact h.chain i hi

theorem Com.push (h : Com E S hs slot chain st L ct dr none) (hl : L a ≠ none) (hst : ∃ t, hs.thread? a = some t ∧ t.status ≠ .blocked) (hc : a ∉ chain) (hb : Btm hs a → chain = []) :
    Com E S hs slot (a :: chain) st L ct dr none :=
  ⟨h.sus, h.rdy, h.idle, h.act_ok, h.oks, h.own, h.sts, h.inj, ⟨hb, h.low⟩, List.nodup_cons.mpr ⟨hc, h.nodup⟩, fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hl, hst⟩
    · exact h.chain i hi⟩

theorem Com.tail (h : Com E S hs slot (a :: chain) st L ct dr none) : Com E S hs slot chain st L ct dr none ∧ a ∉ chain :=
  ⟨⟨h.sus, h.rdy, h.idle, h.act_ok, h.oks, h.own, h.sts, h.inj, h.low.2, (List.nodup_cons.mp h.nodup).2, fun i hi => h.chain i (.tail _ hi)⟩, (List.nodup_cons.mp h.nodup).1⟩

/-- 도는 칸 `a`가 끝난다 -/
theorem Com.exit (h : Com E S hs slot chain st L ct dr (some a)) (ho : ∀ o, o ≠ a → hs'.thread? o = hs.thread? o)
    (hst : ∀ t, hs'.thread? a = some t → t.status ≠ .blocked) (hS : ∀ i, i ≠ a → slot' i = slot i) (hs0 : (slot' a).stack = []) (hacts : (ct a).acts = []) (hk : TS hs hs' := by ts_same) :
    Com E S hs' slot' chain st L ct dr none := by
  have la : Live L (some a) a := .inr rfl
  have hn := (h.act_ok a rfl).1
  have hc : ∀ i ∈ chain, i ≠ a := fun i hi e => (h.chain i hi).1 (e ▸ hn)
  have nl : ¬ Live L none a := by rintro (h | h); exact h hn; cases h
  refine h.at a (fun i t e _ h1 => ⟨t, by rw [ho i e]; exact h1, rfl, rfl⟩) hS (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i e => by simp [Ne.symm e]) (fun o t h1 h2 h3 => ?_) (fun l' hl => by rw [hn] at hl; cases hl) (fun _ _ => hs0) (fun h1 => by cases h1) (fun h1 => (nl h1).elim)
    (fun h1 => (nl h1).elim) (fun _ _ _ _ => rfl) (fun t ht' => ?_) h.nodup (fun i hi => ?_) (h.low.2.same (fun i hi => ho i (hc i hi)) hk)
  · by_cases e : o = a
    · subst e; exact (hst t h1 h2).elim
    · rw [ho o e] at h1; exact h.rdy o t h1 h2 h3
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht'
    by_cases e : i = a
    · subst e; exact (ht' (g3 ▸ (h.own i g1 g2).trans hacts)).elim
    · exact .inr ⟨i, e, g1, g2, g3⟩
  · rw [ho i (hc i hi)]; exact h.chain i hi

theorem not_live {a : Nat} (h : L a = none) : ¬ Live L none a := by rintro (h1 | h1); exact h1 h; cases h1

/-- 바깥이 칸 `a`를 시작한다 -/
theorem Com.enter (h : Com E S hs slot chain st L ct dr none) (hT : ∀ i, Live L none i → hs'.thread? i = hs.thread? i)
    (hR : ∀ o t, hs'.thread? o = some t → t.status = .blocked → t.ready.isSome → L o ≠ none) (hl : L a = none)
    (hst : ∃ t, hs'.thread? a = some t ∧ t.status ≠ .blocked) (hS : ∀ i, i ≠ a → slot' i = slot i) (hb : Btm hs' a → chain = []) (hk : TS hs hs' := by ts_same) :
    Com E S hs' slot' chain st L (updL ct a .out) dr (some a) := by
  have nl := not_live hl
  refine h.at a (fun i t _ h2 h1 => ⟨t, by rw [hT i h2]; exact h1, rfl, rfl⟩) hS (fun _ _ => rfl) (fun _ e => updL_ne _ _ e) (fun _ _ => rfl)
    (fun i e => by simp [Ne.symm e]) hR (fun l' h1 => by rw [hl] at h1; cases h1) (fun _ h1 => (h1 rfl).elim) (fun _ => ⟨hl, hst⟩) (fun _ => by rw [updL_self]; trivial)
    (fun _ h2 => by rw [updL_self] at h2; exact h2.elim) (fun _ _ _ _ => rfl) (fun t ht' => ?_) h.nodup (fun i hi => ?_) ⟨hb, h.low.same (fun i hi => hT i (.inl (h.chain i hi).1)) hk⟩
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht'
    exact .inr ⟨i, fun e => nl (e ▸ g1), g1, g2, g3⟩
  · rw [hT i (.inl (h.chain i hi).1)]; exact h.chain i hi

/-- 새 스레드 `a`가 바로 돈다 -/
theorem Com.fresh (h : Com E S hs slot chain st L ct dr none) (ho : ∀ o, o ≠ a → hs'.thread? o = hs.thread? o) (hl : L a = none)
    {t : ThreadObj} (h1 : hs'.thread? a = some t) (h2 : t.status ≠ .blocked) (h3 : ∀ i, Live L none i → (ct i).own → tidOf hs i ≠ t.tid) (h4 : st t.tid = []) (D : SP E.C Λ) (hb : Btm hs' a → chain = []) (hk : TS hs hs' := by ts_same) :
    Com E S hs' slot chain st L (updL ct a (.base D)) dr (some a) := by
  have nl := not_live hl
  have hc : ∀ i ∈ chain, i ≠ a := fun i hi e => (h.chain i hi).1 (e ▸ hl)
  refine h.at a (fun i t e _ h1 => ⟨t, by rw [ho i e]; exact h1, rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ e => updL_ne _ _ e) (fun _ _ => rfl)
    (fun i e => by simp [Ne.symm e]) (fun o t' g1 g2 g3 => ?_) (fun l' h1 => by rw [hl] at h1; cases h1) (fun _ h1 => (h1 rfl).elim) (fun _ => ⟨hl, t, h1, h2⟩)
    (fun _ => by rw [updL_self]; trivial)
    (fun _ _ => by rw [updL_self, tidOf_of h1]; exact ⟨h4, fun i _ g1 g2 => h3 i g1 g2⟩) (fun _ _ _ _ => rfl) (fun t ht' => ?_) h.nodup (fun i hi => ?_) ⟨hb, h.low.same (fun i hi => ho i (hc i hi)) hk⟩
  · by_cases e : o = a
    · subst e; rw [h1] at g1; cases g1; exact (h2 g2).elim
    · rw [ho o e] at g1; exact h.rdy o t' g1 g2 g3
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht'
    exact .inr ⟨i, fun e => nl (e ▸ g1), g1, g2, g3⟩
  · rw [ho i (hc i hi)]; exact h.chain i hi

/-- 도는 칸 `a`의 문맥이 바뀐다 (코어 호출, import) -/
theorem Com.mode (h : Com E S hs slot chain st L ct dr (some a)) (c : Ct E.C Λ) (h1 : (ct a).own) (h2 : c.own) (h3 : CtOk E S a c)
    (hS : ∀ i, i ≠ a → slot' i = slot i) : Com E S hs slot' chain (upd st (tidOf hs a) c.acts) L (updL ct a c) dr (some a) := by
  have la : Live L (some a) a := .inr rfl
  have ha := h.act_ok a rfl
  refine h.at a (fun i t _ _ h1 => ⟨t, h1, rfl, rfl⟩) hS (fun _ _ => rfl) (fun _ e => updL_ne _ _ e) (fun _ _ => rfl) (fun _ _ => Iff.rfl) h.rdy
    (fun l hl => by rw [ha.1] at hl; cases hl) (fun _ h1 => (h1 rfl).elim) (fun _ => ha) (fun _ => by rw [updL_self]; exact h3)
    (fun _ _ => ⟨by rw [updL_self]; simp [upd], fun i g1 g2 g3 g4 => g1 (h.inj i a g2 g3 la h1 g4)⟩)
    (fun i g1 g2 g3 => ?_) (fun t ht => ?_) h.nodup h.chain h.low
  · have : tidOf hs i ≠ tidOf hs a := fun e => g1 (h.inj i a g2 g3 la h1 e)
    simp [upd, this]
  · by_cases e : t = tidOf hs a
    · exact .inl ⟨la, by rw [updL_self]; exact h2, e.symm⟩
    · have ht : st t ≠ [] := by simpa [upd, e] using ht
      obtain ⟨i, g1, g2, g3⟩ := h.sts t ht
      exact .inr ⟨i, fun e' => e (e' ▸ g3.symm), g1, g2, g3⟩

/-- 새 스레드 `b`에 코어 스레드 번호를 준다 -/
theorem Com.spawn (h : Com E S hs slot chain st L ct dr (some a)) (ho : ∀ o, o ≠ b → hs'.thread? o = hs.thread? o) (hl : L b = none) (hab : b ≠ a)
    {t : ThreadObj} (h1 : hs'.thread? b = some t) (h2 : t.ready = none) (h3 : ∀ i, Live L (some a) i → (ct i).own → tidOf hs i ≠ t.tid) (h4 : st t.tid = [])
    (hS : ∀ i, i ≠ b → slot' i = slot i) (hs0 : (slot' b).stack = []) (x : Option Λ) (D : SP E.C Λ) (d : Bool × Option Nat)
    (hsus : ∀ l, x = some l → Sus E S hs' slot' b l (.base D) d) (hk : TS hs hs' := by ts_same) :
    Com E S hs' slot' chain st (updL L b x) (updL ct b (.base D)) (updL dr b d) (some a) := by
  have nl : ¬ Live L (some a) b := by rintro (h1 | h1); exact h1 hl; cases h1; exact hab rfl
  have hc : ∀ i ∈ chain, i ≠ b := fun i hi e => (h.chain i hi).1 (e ▸ hl)
  refine h.at b (fun i t e _ h1 => ⟨t, by rw [ho i e]; exact h1, rfl, rfl⟩) hS (fun _ e => updL_ne _ _ e) (fun _ e => updL_ne _ _ e) (fun _ e => updL_ne _ _ e)
    (fun _ _ => Iff.rfl) (fun o t' g1 g2 g3 => ?_) (fun l' g1 => ?_) (fun _ _ => hs0) (fun h1 => by cases h1; exact (hab rfl).elim)
    (fun _ => by rw [updL_self]; trivial)
    (fun _ _ => by rw [updL_self, tidOf_of h1]; exact ⟨h4, fun i _ g1 g2 => h3 i g1 g2⟩) (fun _ _ _ _ => rfl) (fun t ht' => ?_) h.nodup (fun i hi => ?_) (h.low.same (fun i hi => ho i ((List.mem_cons.mp hi).elim (fun e => e ▸ Ne.symm hab) (hc i))) hk)
  · by_cases e : o = b
    · subst e; rw [h1] at g1; cases g1; rw [h2] at g3; cases g3
    · rw [updL_ne _ _ e]; rw [ho o e] at g1; exact h.rdy o t' g1 g2 g3
  · simp only [updL_self] at g1 ⊢; exact hsus l' g1
  · obtain ⟨i, g1, g2, g3⟩ := h.sts t ht'
    exact .inr ⟨i, fun e => nl (e ▸ g1), g1, g2, g3⟩
  · rw [updL_ne _ _ (hc i hi), ho i (hc i hi)]; exact h.chain i hi

/-- 모두 쉬고 있는 스택 -/
theorem Com.rest (h : Com E S hs slot chain st L ct dr act) (ha : ∀ a, act = some a → (ct a).prog) :
    Resting st ∧ ∀ t, ∀ a ∈ st t, a.waitx = none ∧ a.boot = none := by
  have key : ∀ t, ∀ a ∈ st t, a.wait.isSome ∧ a.waitx = none ∧ a.boot = none := by
    intro t a hm
    obtain ⟨i, h1, h2, h3⟩ := h.sts t (by intro e; rw [e] at hm; cases hm)
    have h4 := h.own i h1 h2
    have h5 := h.oks i h1
    have h6 : (ct i).prog := by
      rcases h1 with h1 | h1
      · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h1
        obtain ⟨_, _, _, _, _, h6, _⟩ := h.sus i l hl; exact h6
      · exact ha i h1
    rw [h3] at h4; rw [h4] at hm
    cases hc : ct i with
    | base D => rw [hc] at hm; cases hm
    | out => rw [hc] at hm; cases hm
    | core fr act D => rw [hc] at h6; exact h6.elim
    | imp fr act An D =>
      rw [hc] at hm h5
      obtain rfl : a = act := by simpa [Ct.acts] using hm
      obtain ⟨-, k1, k2, _, _, _, _, _, _, _, k3, -⟩ := h5
      exact ⟨by rw [k3]; rfl, k2, k1⟩
  exact ⟨fun t a h1 => (key t a (List.mem_of_mem_head? h1)).1, fun t a h1 => (key t a h1).2⟩

/-! ## 사슬 -/

theorem Link.congr {slot slot' : Nat → Slot} {ct ct' : Nat → Ct E.C Λ} {dr dr' : Nat → Bool × Option Nat} : ∀ {chain : List Nat} {d : Bool} {D : SP E.C Λ},
    (∀ i ∈ chain, slot' i = slot i ∧ ct' i = ct i ∧ dr' i = dr i) → Link E S slot ct dr d D chain → Link E S slot' ct' dr' d D chain
  | [], _, _, _, h => h
  | f :: rest, d, D, hi, h => by
    obtain ⟨h1, h2, h3⟩ := hi f (List.mem_cons_self ..)
    refine ⟨fun hd w s hD => ?_, by rw [h3]; exact h.2.1, ?_⟩
    · obtain ⟨p, cn, k1, k2⟩ := h.1 hd w s hD
      exact ⟨p, cn, by rw [h1, h2]; exact k1, by rw [h2, h3]; exact k2⟩
    · rw [h2, h3]; exact Link.congr (fun i h => hi i (.tail _ h)) h.2.2

theorem Link.off {chain : List Nat} {d : Bool} {D D' : SP E.C Λ} (h : Link E S slot ct dr d D chain) : Link E S slot ct dr false D' chain := by
  cases chain with
  | nil => rfl
  | cons f rest => exact ⟨fun h => (by cases h), h.2⟩

end

end Jeongbon.Assemble.React
