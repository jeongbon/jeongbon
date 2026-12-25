import Jeongbon.Assemble.ReactJ

/-!
# 표준 불변식 위의 import: 스레드 (무신뢰, design.md 8.12.1의 2)

`thread.new-indirect`로 만든 스레드는 처음부터 멈춰 선 스레드(`Memo.wait`, `ready = none`)이다. 멈춰 선 스레드의 메모에
그 스레드가 깨어났을 때 할 일의 의무를 묶어 두면, 만드는 일과 멈추는 일이 같은 규칙(`wake`) 하나로 이어진다.

- `wake`: 멈춰 선 스레드가 깨어난다. 누가 깨웠는지는 묻지 않는다.
- `w_block`: 멈춘다. `sw`는 바로 이어서 돌 스레드이다.
- `Base.fresh`, `Base.share`, `Base.adopt`: 스레드를 만든다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C G → store → Prop} {W : CW E.C G} {L : Nat → Option (Memo E.C G)} {hs hs' : HState} {a o : Nat} {d : Bool} {s : store} {act : Option Nat}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C G)} {Go : Body → SP E.C (Memo E.C G)} {cn : Canon} {α β : Type} {Q : β → SP E.C (Memo E.C G)} {q : RSpec.Ph E.C.W}
variable {X : Sem E.C (Memo E.C G)}

/-- 멈춰 선 스레드가 깨어난다 -/
theorem wake {L' : Nat → Option (Memo E.C G)} {q' s'} {so : Bool} {g : G} {tk th} (hJ : (stdS E K I).J L' q' hs' s') (hl : L' a = some (.wait so g tk th))
    (hr : (hs'.threadReady a = true ∨ (stdS E K I).Rs L' a (.wait so g tk th) q' hs' s') ∧ (stdS E K I).Rq L') :
    ∃ W' tk' th', q' = .up W'.w ∧ I W' s' ∧ W'.L a = some g ∧ TkCh so tk tk' ∧ (W'.sh th.task).isNone = so ∧ th'.task = th.task ∧
      (∀ i, th.index = some i → th'.index = some i) ∧ (side th = false → th'.index = th.index) ∧ (side th = true → th'.index ≠ none) ∧
      th' = { th with index := th'.index, ready := none, status := .running } ∧
      ((∀ r, th.ready = some r → r.holds (wakeHs hs' a) = true) ∨ (tk.state = .INITIAL ∧ tk'.state = .PENDING_CANCEL)) ∧ (W'.pk a ≠ some true ∨ tk.state = .INITIAL) ∧
      Wk (K := K) a tk' th' { W' with L := upd W'.L a none, pk := upd W'.pk a none } ⟨q', wakeHs hs' a, updL L' a none, false, none⟩ := by
  obtain ⟨W0, p, eq, hb', hI', hpk⟩ : ∃ W0 p, q' = .up W0.w ∧ Base E K W0 L' hs' none ∧ I { W0 with pk := upd W0.pk a p } s' ∧ (p ≠ some true ∨ tk.state = .INITIAL) := by
    obtain ⟨W', P', rfl, hb', hp', h4⟩ := hJ
    have hI' : I W' s' := by
      rcases hp' with ⟨_, _, _, _, h6, -⟩ | ⟨-, rfl⟩
      · exact (hr.2 _ _ _ _ _ h6).elim
      · exact h4
    have e : { W' with pk := upd W'.pk a (W'.pk a) } = W' := by
      have : upd W'.pk a (W'.pk a) = W'.pk := by funext j; unfold upd; split <;> simp_all
      rw [this]
    have nr : hs'.threadReady a = true → W'.pk a ≠ some true := by
      intro h6 h7
      obtain ⟨_, _, _, _, t, -, -, h8, h9⟩ := hb'.ext.pks _ _ h7
      unfold HState.threadReady at h6; rw [h8] at h6; simp [h9] at h6
    rcases hr.1 with h6 | h6 | ⟨h6, -⟩ | ⟨_, -, -, -, -, W1, h7, h8, h9⟩
    · exact ⟨W', _, rfl, hb', by rw [e]; exact hI', .inl (nr h6)⟩
    · exact ⟨W', _, rfl, hb', by rw [e]; exact hI', .inl (nr h6)⟩
    · exact ⟨W', _, rfl, hb', by rw [e]; exact hI', .inr h6⟩
    · exact ⟨W1, _, h7, h8, h9, .inl (by cases W1.pk a <;> simp)⟩
  subst eq
  obtain ⟨⟨tk', th1, hch, htc, hsl⟩, hm1, hbl, -, -, hso, hsi⟩ := hb'.mem _ _ hl
  have et : th1.task = th.task := htc.task
  have hidx : side th = true → th1.index ≠ none := by
    intro hs2 hi
    have hs1 : side th1 = true := htc.side.trans hs2
    rcases hr.1 with h6 | h6 | ⟨-, h6, -⟩ | ⟨t, h6, -, h7, -, -⟩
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
    rcases hr.1 with h6 | h6 | ⟨h6, h7, h8⟩ | ⟨t, h6, -, -, h7, -⟩
    · exact .inl (hr' h6)
    · exact .inl (hr' h6)
    · refine .inr ⟨h6, ?_⟩
      obtain ⟨k, h9⟩ := hsl.tsk
      rw [et] at h9
      unfold HState.hasPendingCancel at h8; rw [h9] at h8; simpa using h8
    · exact .inl h7
  have hb2 := (hb'.dropPk a).unpark0 hl (by simp [upd])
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
  refine ⟨{ W0 with pk := upd W0.pk a p }, tk', th', rfl, hI', by dsimp only; rw [hb'.gs, hl]; rfl, hch, hso, rfl, htc.idx, htc.idm, hidx, rfl, hh.imp_left fun h r hr => holds_wake _ _ _ (h r hr), hpk.imp_left fun h => by simpa [upd] using h, ?_⟩
  dsimp only
  rw [e2, upd_upd]
  exact ⟨⟨rfl, rfl, k4, updL_eq' _ _ _, ⟨_, k5.thr, by simp [th']⟩⟩, k5, by simp [th'], nt', hc', hsd, fun h6 => hb'.ext.sds _ _ _ hl rfl h6⟩

/-- 멈춘다. `ready`가 없으면 누가 깨워 줄 때까지 돌지 않는다. -/
theorem w_block {tk th} (h : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) (h3 : tk.ft.async_ = true) (h4 : tk.thread = some (th.task + 2)) (h5 : side th = true → th.index ≠ none) {g : G} {sw : Option Nat}
    (hI : I { W with L := upd W.L a (some g), pk := if th.ready = none then upd W.pk a (some true) else W.pk } s)
    (hsw : ∀ o, sw = some o → ∃ so g tk0 th0 t, L o = some (.wait so g tk0 th0) ∧ hs.thread? o = some t ∧ t.ready = none ∧ (side t = true → t.index ≠ none) ∧ ∀ r, th0.ready = some r → r.holds (blockHs hs a) = true)
    (hsI : ∀ o, sw = some o → let Wb : CW E.C G := { W with L := upd W.L a (some g), pk := if th.ready = none then upd W.pk a (some true) else W.pk }; I { Wb with pk := upd Wb.pk o ((Wb.pk o).map fun _ => false) } s)
    {f : Unit → Prog β}
    (hk : ∀ W' L' hs' s' tk', I W' s' → (W'.pk a ≠ some true ∨ tk.state = .INITIAL) → StOk E s' → W'.L a = some g → (W'.sh th.task).isNone = (W.sh th.task).isNone → TkCh (W.sh th.task).isNone tk tk' →
      ((∀ r, th.ready = some r → r.holds hs' = true) ∨ (tk.state = .INITIAL ∧ tk'.state = .PENDING_CANCEL)) →
      Wk (K := K) a tk' { th with ready := none, status := .running } { W' with L := upd W'.L a none, pk := upd W'.pk a none } ⟨.up W'.w, hs', L', false, none⟩ →
      TWP E (stdS E K I) X An Go cn a (f ()) Q ⟨.up W'.w, hs', L', false, none⟩ s') :
    TWP E (stdS E K I) X An Go cn a ((Prog.block sw (.ret ())).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  have hq : q = .up W.w := h.run.q
  have hla := h.run.la; dsimp only at hla
  let thb : ThreadObj := { th with status := .blocked }
  obtain ⟨k2, k3⟩ := h.setTh thb rfl rfl
  have e1 : blockHs hs a = hs.setObj a (.thread thb) := by
    have := h.slt.thr; dsimp only at this; unfold blockHs modT; rw [this]
  rw [← e1] at k2 k3
  have hle := h.slt.le
  have hnt : NoTurn (updL L a (some (.wait (W.sh th.task).isNone g tk thb))) := by
    intro i so φ tk th h4
    by_cases e : i = a
    · rw [e, updL_eq'] at h4; cases h4
    · rw [updL_ne' _ e] at h4; exact h.nt _ _ _ _ _ h4
  have hsdS : side thb = true → (W.sh th.task).isNone = false := fun h2 => by cases h3 : W.sh th.task with | none => exact (h.sd h2 h3).elim | some => rfl
  have hp := k2.park hla k3 (m := .wait (W.sh th.task).isNone g tk thb) ⟨⟨_, _, .refl _ _, .refl fun a1 a2 => (h5 a1 a2).elim, k3⟩, by rw [updL_ne' _ (by show th.task + 1 ≠ a; omega)]; exact h.cal, rfl, h3, h4, rfl, hsdS⟩ (by rintro _ ⟨⟩; exact h.sn)
  have hB : Base E K { W with L := upd W.L a (some g), pk := if th.ready = none then upd W.pk a (some true) else W.pk } (updL L a (some (.wait (W.sh th.task).isNone g tk thb))) (blockHs hs a) none := by
    by_cases hr : th.ready = none
    · rw [if_pos hr]; exact hp.setPk (updL_eq' _ _ _) hr k3.thr hr
    · rw [if_neg hr]; exact hp
  refine ⟨rfl, .wait (W.sh th.task).isNone g tk thb, ⟨{ W with L := upd W.L a (some g), pk := if th.ready = none then upd W.pk a (some true) else W.pk }, I, hq, hB, .inr ⟨hnt, rfl⟩, hI⟩, ?_, fun o e => ?_⟩
  · intro L' q' hs' s' hJ hs0' hu hl hr
    obtain ⟨W', tk', th', rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, bp, b11⟩ := wake hJ hl hr
    have ei : th'.index = th.index := by
      cases hx : side th with
      | false => exact b7 hx
      | true =>
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (h5 hx)
        rw [hi]; exact b6 i hi
    rw [ei] at b9
    subst b9
    exact hk W' _ _ s' tk' b1 bp hs0' b2 b4 b3 b10 b11
  · obtain ⟨so, g0, tk0, th0, t, a1, a2, a3, a4, a5⟩ := hsw o e
    have hoa : o ≠ a := by rintro rfl; rw [hla] at a1; cases a1
    have hm := h.run.base.mem _ _ a1
    obtain ⟨⟨tk1, th1, -, htc, hsl⟩, -, hbl, -⟩ := hm
    have h7 := hsl.thr; dsimp only at h7; rw [a2] at h7; cases h7
    exact ⟨hoa, _, t, a1, a2, by rw [htc.status]; exact hbl, .inr (.inr ⟨t, by rw [e1, thr_set h.slt.thr, if_neg hoa]; exact a2, a3, a4, a5, { W with L := upd W.L a (some g), pk := if th.ready = none then upd W.pk a (some true) else W.pk }, hq, hB, hsI o e⟩), hnt⟩

/-! ## 스레드를 만든다 -/

/-- 새 객체 하나만 바뀌었다 -/
theorem Base.fresh (hb : Base E K W L hs act) (h1 : SK0 (· = o) hs hs') (ho : hs.objs.length ≤ o) (hk : TabKeep (· = o) hs hs') {V : HV} (hr : Rel V hs') (he : hs'.exclusive = hs.exclusive) (ha : ∀ i, act = some i → L i = none) {g : Nat → Option Nat} {n : Nat} (hg : TabOk hs'.threads g n) :
    Base E K { W with V := V, nt := n } L hs' act := by
  have no : ∀ {u t}, hs.thread? u = some t → u ≠ o := by rintro u t h rfl; have := thr_lt h; omega
  have nk : ∀ {u t}, hs.task? u = some t → u ≠ o := by rintro u t h rfl; have := obj_lt (tsk_obj.mp h); omega
  refine ⟨hr, he.trans hb.ex, hb.gs, ⟨g, hg⟩, fun i m hi => ?_, ?_⟩
  · have h2 := hb.mem i m hi
    obtain ⟨t, h3⟩ := h2.lt
    refine h2.sk h1 hk (no h3) (fun task h4 => ?_) (fun task h4 h5 tk h6 => (nk h6 h5).elim) fun u t h4 h5 => (no h5 h4).elim
    obtain ⟨⟨u, h5⟩, ⟨v, h6, -⟩, -⟩ := h2.cal h4
    exact ⟨nk h5, no h6⟩
  · exact hb.ext.sk h1 (fun t b c h2 => .inl ⟨by obtain ⟨⟨tk, h3, -⟩, -⟩ := hb.ext.shs _ _ _ h2; exact nk h3, h2⟩) (fun u t h2 h3 => (no h3 h2).elim) ha

/-- 태스크가 스레드를 여럿 갖게 된다 -/
theorem Base.share (hb : Base E K W L hs (some a)) (hla : L a = none) {tk th} (hs1 : Slt hs a tk th) (hm : side th = false) (h0 : W.sh th.task = none) (h2 : tk.thread = some (th.task + 2)) {b c : Bool} (h3 : ShOk b c tk.state) :
    Base E K { W with sh := upd W.sh th.task (some (b, c)) } L hs (some a) := by
  have hn : a = th.task + 2 := by rcases hs1.num with ⟨-, h⟩ | ⟨h, -⟩; exact h; rw [hm] at h; cases h
  obtain ⟨k, htk⟩ := hs1.tsk
  refine ⟨hb.rel, hb.ex, hb.gs, hb.tab, fun i m hi => ?_, ⟨fun t b' c' h4 => ?_, hb.ext.tbs, hb.ext.pks, fun t h4 => ?_, hb.ext.sds⟩⟩
  · have h4 := hb.mem i m hi
    have key : ∀ {so : Bool} {u : Nat} {t : ThreadObj}, u = i → ((side t = false ∧ u = t.task + 2) ∨ (side t = true ∧ t.task + 2 < u)) → (W.sh t.task).isNone = so ∧ (side t = true → so = false) → ((upd W.sh th.task (some (b, c))) t.task).isNone = so ∧ (side t = true → so = false) := by
      intro so u t e h5 h6
      by_cases h7 : t.task = th.task
      · exfalso
        rw [h7, h0] at h6
        rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
        · rw [h7, ← hn, e] at h5; rw [h5, hla] at hi; cases hi
        · have := h6.2 h5; rw [← h6.1] at this; cases this
      · simp only [upd]; rw [if_neg h7]; exact h6
    cases m with
    | dead => exact h4.elim
    | call => exact h4
    | wait so g tk1 th1 =>
      obtain ⟨⟨tk2, th2, h5, h6, h7⟩, h8, h9, h10, h11, h12⟩ := h4
      have := h7.num; rw [h6.task, h6.side] at this
      exact ⟨⟨tk2, th2, h5, h6, h7⟩, h8, h9, h10, h11, key rfl this h12⟩
    | turn so φ tk1 th1 =>
      obtain ⟨h7, h8, h9, h10, h12⟩ := h4
      exact ⟨h7, h8, h9, h10, key rfl h7.num h12⟩
  · simp only [upd] at h4; split at h4
    · rename_i e; subst e; cases h4
      exact ⟨⟨_, htk, h3, h2⟩, fun _ h5 => (h5 (by rw [hn])).elim⟩
    · exact hb.ext.shs _ _ _ h4
  · simp only [upd] at h4; split at h4
    · rename_i e; subst e
      exact ⟨hs1.cal, th, by rw [← hn]; exact hs1.thr, hm⟩
    · exact hb.ext.shc _ h4

/-- 만든 스레드를 멈춰 선 스레드로 둔다 -/
theorem Base.adopt (hb : Base E K W L hs (some a)) (ho : L o = none) (hoa : o ≠ a) {tk : TaskObj} {th0 : ThreadObj} {i : Nat} {g : G} (hs1 : Slt hs o tk { th0 with index := some i }) (h1 : side th0 = true) (h2 : th0.status = .blocked) (h3 : th0.ready = none)
    (h4 : th0.index = none) (h5 : tk.ft.async_ = true) (h6 : tk.thread = some (th0.task + 2)) (h7 : W.sh th0.task ≠ none) (h8 : CalOk L th0.task) :
    Base E K { W with L := upd W.L o (some g), sd := upd W.sd o true, tb := upd W.tb i (some o), pk := upd W.pk o (some true) } (updL L o (some (.wait false g tk th0))) hs (some a) := by
  have hle : th0.task + 2 ≤ o := hs1.le
  have hm : MemoOk E K W.sh hs (updL L o (some (.wait false g tk th0))) (some a) o (.wait false g tk th0) := by
    refine ⟨⟨tk, { th0 with index := some i }, .refl _ _, ⟨rfl, fun j hj => (by rw [h4] at hj; cases hj), fun h => (by rw [h1] at h; cases h), .inl rfl, fun _ h => (by cases h)⟩, hs1⟩, ?_, h2, h5, h6, ?_, fun _ => rfl⟩
    · rw [updL_ne' _ (by omega)]; exact h8
    · cases h : W.sh th0.task with | none => exact (h7 h).elim | some => rfl
  have b1 : Base E K { W with L := upd W.L o (some g), sd := upd W.sd o true } (updL L o (some (.wait false g tk th0))) hs (some a) := by
    refine ⟨hb.rel, hb.ex, fun u => ?_, hb.tab, fun u m' hu => ?_, ⟨fun t b c h9 => ⟨(hb.ext.shs t b c h9).1, fun h10 h11 => (hb.ext.shs t b c h9).2 ?_ h11⟩, hb.ext.tbs, fun u b h9 => ?_, hb.ext.shc, fun u m' th' h9 h10 h11 => ?_⟩⟩
    · unfold updL; simp only [upd]; split <;> first | rfl | exact hb.gs u
    · by_cases e : u = o
      · subst e; rw [updL_eq'] at hu; cases hu; exact hm
      · rw [updL_ne' _ e] at hu
        have h9 := hb.mem u m' hu
        refine h9.congr (fun task e1 h10 h11 => ?_) fun task h10 => .inl ?_
        · by_cases e2 : task + 2 = o
          · rw [e2]; exact ⟨ho, by rw [← e2]; exact h11⟩
          · rw [updL_ne' _ e2] at h10; exact ⟨h10, h11⟩
        · obtain ⟨h11, h12, -⟩ := h9.cal h10
          exact updL_ne' _ (Ne.symm (hs1.not_cal h11 h12)) _
    · by_cases e2 : t + 2 = o
      · rw [e2]; exact ho
      · rw [updL_ne' _ e2] at h10; exact h10
    · obtain ⟨so, g', tk', th', t, h10, h11⟩ := hb.ext.pks u b h9
      exact ⟨so, g', tk', th', t, by rw [updL_ne' _ (by rintro rfl; rw [ho] at h10; cases h10)]; exact h10, h11⟩
    · simp only [upd]
      by_cases e : u = o
      · rw [if_pos e]
      · rw [if_neg e]; rw [updL_ne' _ e] at h9; exact hb.ext.sds u m' th' h9 h10 h11
  exact (b1.setTb hs1.thr rfl).setPk (updL_eq' _ _ _) h3 hs1.thr h3

/-- `thread.new-indirect`의 스레드가 끝난다 -/
theorem w_exitS {tk th} {i : Nat} (h : Wk (K := K) a tk th W ⟨q, hs, L, false, none⟩) (h2 : th.index = some i) (h3 : side th = true) {D : SP E.C (Memo E.C G)} (h1 : I { W with nt := W.nt - 1 } s) :
    TWP E (stdS E K I) X An Go cn a (do
      let i ← need (← getThread (← currentThread)).index
      let s ← getState
      let (_, h) ← need (s.threads.remove i)
      putState { s with threads := h }) (fun _ => Exit E (stdS E K I) a D) ⟨q, hs, L, false, none⟩ s := by
  have hb := h.run.base; have hs1 := h.slt; have hla := h.run.la; have hq := h.run.q
  dsimp only at hb hs1 hla hq
  obtain ⟨g, hg⟩ := hb.tab
  obtain ⟨k0, O⟩ := hs1.own hb.rel hg
  have gi : g i = some a := by rw [← hg.get]; exact hs1.idx i h2
  refine t_self (t_getThread hs1.thr ?_)
  rw [h2]
  refine t_get ?_
  obtain ⟨t, h5, h6⟩ := hg.remove gi
  show TWP E _ X _ Go cn a ((need (hs.threads.remove i)).bind _) _ _ s
  rw [h5]
  refine ⟨rfl, keep_same rfl, ?_⟩
  have O' := O.setTab h6
  have hk : TabKeep (fun o => o = th.task ∨ o = a) hs { hs with threads := t } := by
    intro j i' h3 h4
    rw [hg.get] at h4; rw [O'.tab.get]; simp only [upd]
    rw [if_neg]; exact h4
    rintro rfl; rw [gi] at h4; cases h4; exact h3 (.inr rfl)
  have h7 := (hb.own hla hs1 h.nt h.sd O' hk rfl rfl rfl (fun _ h => h) (f := id) .same).1
  rw [CW.shS_id] at h7
  have r1 : Run E K a { W with nt := W.nt - 1 } ⟨q, { hs with threads := t }, L, false, none⟩ := ⟨hq, rfl, ⟨h7.rel, hb.ex, h7.gs, h7.tab, h7.mem, h7.ext⟩, hla, ⟨_, O'.thr, h.st⟩⟩
  have h8 := r1.done fun task h9 h10 => by
    exfalso
    obtain ⟨⟨-, u, h11, h12⟩, -⟩ := hb.mem _ _ h9
    rw [← h10, hs1.thr] at h11; cases h11; rw [h3] at h12; cases h12
  exact ⟨rfl, ⟨{ W with nt := W.nt - 1 }, I, hq, h8, .inr ⟨h.nt, rfl⟩, h1⟩⟩

end

/-! ## 멈춰 선 다른 스레드를 깨운다 -/

section
variable {E : Env0} {K : Contracts} {G : Type} {W : CW E.C G} {L : Nat → Option (Memo E.C G)} {hs hs' : HState} {a o : Nat} {act : Option Nat}

theorem holds_rel (ho : ∀ u, hs'.obj u = hs.obj u ∨ ∃ t t', hs.obj u = some (.thread t) ∧ hs'.obj u = some (.thread t') ∧ t'.task = t.task) (hb : hs'.backpressure = hs.backpressure) (he : hs'.exclusive = hs.exclusive)
    (r : Ready) (h1 : r.holds hs = true) : r.holds hs' = true := by
  have e1 : ∀ u, hs'.task? u = hs.task? u := fun u => by
    unfold HState.task?; rcases ho u with h | ⟨t, t', h, h2, -⟩
    · rw [h]
    · rw [h, h2]
  have e2 : hs'.hasPendingEvent = hs.hasPendingEvent := funext fun u => by
    unfold HState.hasPendingEvent HState.waitable?; rcases ho u with h | ⟨t, t', h, h2, -⟩
    · rw [h]
    · rw [h, h2]
  have e3 : ∀ u, hs'.wsetHasPending u = hs.wsetHasPending u := fun u => by
    unfold HState.wsetHasPending; rw [e2]; rcases ho u with h | ⟨t, t', h, h2, -⟩
    · rw [h]
    · rw [h, h2]
  have e4 : hs'.hasPendingCancel = hs.hasPendingCancel := funext fun u => by unfold HState.hasPendingCancel; rw [e1]
  have e5 : ∀ u, (hs'.thread? u).map (·.task) = (hs.thread? u).map (·.task) := fun u => by
    unfold HState.thread?; rcases ho u with h | ⟨t, t', h, h2, h3⟩
    · rw [h]
    · rw [h, h2]; simp [h3]
  have e6 : ∀ u, hs'.subtaskResolved u = hs.subtaskResolved u := fun u => by
    unfold HState.subtaskResolved; rcases ho u with h | ⟨t, t', h, h2, -⟩
    · rw [h]
    · rw [h, h2]
  cases r <;> simp only [Ready.holds, HState.hasBackpressure, e1, e2, e3, e4, e5, e6, hb, he] at h1 ⊢ <;> exact h1

theorem holds_thr {t t' : ThreadObj} (h : hs.thread? o = some t) (h2 : t'.task = t.task) (r : Ready) (h1 : r.holds hs = true) : r.holds (hs.setObj o (.thread t')) = true := by
  have ho := thr_obj.mp h
  refine holds_rel (hs := hs) (hs' := hs.setObj o (.thread t')) (fun u => ?_) rfl rfl r h1
  rw [obj_set _ _ _ _ (obj_lt ho)]
  by_cases e : u = o
  · subst e; exact .inr ⟨t, t', ho, by rw [if_pos rfl], h2⟩
  · exact .inl (if_neg e)

theorem keep_any {live : Nat → Prop} {t t' : ThreadObj} (h : hs.thread? o = some t) (h1 : t'.tid = t.tid) (h2 : t'.status = t.status) (hl : t'.ready.isSome = true → live o) : Keep a live hs (hs.setObj o (.thread t')) := by
  have e := thr_set h t'
  refine ⟨by simp [HState.setObj], fun u t1 h3 => ?_, fun u t1 h3 => .inl ?_⟩
  · by_cases h4 : u = o
    · subst h4; rw [h] at h3; cases h3; exact ⟨t', by rw [e, if_pos rfl], h1, h2, fun h => .inr (.inl (hl h))⟩
    · exact ⟨t1, by rw [e, if_neg h4]; exact h3, rfl, rfl, .inl⟩
  · by_cases h4 : u = o
    · subst h4; exact ⟨t, h⟩
    · rw [e, if_neg h4] at h3; exact ⟨t1, h3⟩

theorem keep_live {live : Nat → Prop} {t : ThreadObj} (h : hs.thread? o = some t) (r : Option Ready) (hl : live o) : Keep a live hs (hs.setObj o (.thread { t with ready := r })) := keep_any h rfl rfl fun _ => hl

/-- 멈춰 선 스레드 `o`의 `ready`를 바꾼다 -/
theorem Base.poke (hb : Base E K W L hs act) {so g tk0 th0 t} (h1 : L o = some (.wait so g tk0 th0)) (h2 : hs.thread? o = some t) {r : Option Ready} (h3 : r = none ∨ (th0.ready = none ∧ r = some .always ∧ t.index ≠ none))
    {p : Option Bool} (hp : ∀ b, p = some b → th0.ready = none ∧ r = if b then none else some .always) :
    Base E K { W with pk := upd W.pk o p } L (hs.setObj o (.thread { t with ready := r })) act := by
  obtain ⟨⟨tk1, th1, htk, htc, hsl⟩, hrest⟩ := hb.mem _ _ h1
  have : th1 = t := by have := hsl.thr; rw [h2] at this; cases this; rfl
  subst this
  have hbl : th1.status = .blocked := htc.status.trans hrest.2.1
  have S := sk0_thr (x := (· = o)) (t' := { th1 with ready := r }) h2 rfl
  have e := thr_set h2 { th1 with ready := r }
  have nk : ∀ {u t}, hs.task? u = some t → u ≠ o := by rintro u t h rfl; rw [tsk_obj, thr_obj.mp h2] at h; cases h
  have nc : ∀ {u t}, hs.thread? u = some t → t.status ≠ .blocked → u ≠ o := by rintro u t h h4 rfl; rw [h2] at h; cases h; exact h4 hbl
  refine ⟨hb.rel.thr h2 _, hb.ex, hb.gs, hb.tab, fun u m hu => ?_, ⟨fun u b c h4 => ?_, fun u j h4 => ?_, fun u b h4 => ?_, fun u h4 => ?_, hb.ext.sds⟩⟩
  · have hm := hb.mem u m hu
    by_cases hou : u = o
    · subst hou; rw [h1] at hu; cases hu
      refine ⟨⟨tk1, { th1 with ready := r }, htk, ⟨?_, htc.idx, htc.idm, ?_, ?_⟩, ?_⟩, hrest⟩
      · have h5 := htc.eq
        cases th1; cases th0; simp only [ThreadObj.mk.injEq] at h5 ⊢; simp_all
      · rcases h3 with h3 | ⟨h3, h4, -⟩
        · exact .inr (.inl h3)
        · exact .inr (.inr ⟨h3, h4⟩)
      · intro _ h5
        rcases h3 with h3 | ⟨-, -, h4⟩
        · exact h3
        · exact (h4 h5).elim
      · obtain ⟨k, h5⟩ := hsl.tsk
        obtain ⟨k', h6⟩ := S.tsk _ _ (nk h5) h5
        obtain ⟨c, h7, h8, h9⟩ := hsl.cal
        exact ⟨by rw [e, if_pos rfl], ⟨k', h6⟩, hsl.num, hsl.idx, ⟨c, S.thr _ _ (nc h7 h8) h7, h8, h9⟩⟩
    · refine hm.sk S (fun _ _ _ h => h) hou (fun task h4 => ?_) (fun task h4 h5 tk h6 => (nk h6 h5).elim) fun u t h4 h5 => ?_
      · have : ∃ tk th, Slt hs u tk th ∧ th.task = task := by
          cases m with
          | dead => exact hm.elim
          | call => cases h4
          | wait so' g' tk' th' => cases h4; obtain ⟨⟨tk2, th2, -, h6, h7⟩, -⟩ := hm; exact ⟨tk2, th2, h7, h6.task⟩
          | turn so' φ' tk' th' => cases h4; exact ⟨tk', th', hm.1, rfl⟩
        obtain ⟨tk2, th2, h5, rfl⟩ := this
        obtain ⟨k, h6⟩ := h5.tsk
        obtain ⟨c, h7, h8, -⟩ := h5.cal
        exact ⟨nk h6, nc h7 h8⟩
      · subst h4; rw [h2] at h5; cases h5; exact ⟨{ th1 with ready := r }, by rw [e, if_pos rfl], rfl⟩
  · obtain ⟨⟨tk, h5, h6, h7⟩, h8⟩ := hb.ext.shs _ _ _ h4
    obtain ⟨k, h9⟩ := S.tsk _ _ (nk h5) h5
    exact ⟨⟨_, h9, h6, h7⟩, fun a1 a2 => (h8 a1 a2).imp fun _ h => ⟨S.thr _ _ (nc h.1 h.2) h.1, h.2⟩⟩
  · obtain ⟨t', h5, h6⟩ := hb.ext.tbs _ _ h4
    rw [e]; split
    · rename_i h7; subst h7; rw [h2] at h5; cases h5; exact ⟨_, rfl, h6⟩
    · exact ⟨t', h5, h6⟩
  · simp only [upd] at h4
    split at h4
    · rename_i h5; subst h5
      obtain ⟨h6, h7⟩ := hp b h4
      exact ⟨so, g, tk0, th0, _, h1, h6, by rw [e, if_pos rfl], h7⟩
    · rename_i h5
      obtain ⟨so', g', tk', th', t', h6, h7, h8, h9⟩ := hb.ext.pks _ _ h4
      exact ⟨so', g', tk', th', t', h6, h7, by rw [e, if_neg h5]; exact h8, h9⟩
  · obtain ⟨⟨c, h5, h6, h7⟩, y, h8, h9⟩ := hb.ext.shc _ h4
    refine ⟨⟨c, S.thr _ _ (nc h5 h6) h5, h6, h7⟩, ?_⟩
    rw [e]; split
    · rename_i h10; rw [h10, h2] at h8; cases h8; exact ⟨_, rfl, h9⟩
    · exact ⟨y, h8, h9⟩

end

/-! ## 의무 -/

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

/-- 스레드 `a`가 깨어난 뒤의 세상 -/
abbrev CW.woke {C : RSpec} {G : Type} (W : CW C G) (a : Nat) : CW C G := { W with L := upd W.L a none, pk := upd W.pk a none }

/-- `thread.index` -/
def ThrIdxOk (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∀ i, 0 < i → i < 2 ^ 28 → (∀ o, W.tb i = some o → W.L o = none) → Q [(.i32, i)] r { W with tb := upd W.tb i (some r.a) } s

/-- 자리를 내주고 멈춘다. `p`: 누가 깨워 줄 때까지 돌지 않는다. `sw`: 바로 이어서 돌릴 스레드 (멈춰 서 있었으면 그 앞에 깨운 것으로 친다) -/
def Slp (r : CS) (W : CW E.C (WT G)) (s : store) (p : Bool) (sw : Option Nat) (Q : AnsP E.C G) : Prop :=
  r.ex.ft.async_ = true ∧ ∃ g, let Wb : CW E.C (WT G) := { W with L := upd W.L r.a (some ⟨g, r, .core⟩), pk := if p then upd W.pk r.a (some true) else W.pk }
    I Wb s ∧ (∀ o, sw = some o → I { Wb with pk := upd Wb.pk o ((Wb.pk o).map fun _ => false) } s) ∧
    ∀ W' s', I W' s' → W'.L r.a = some ⟨g, r, .core⟩ → W'.pk r.a ≠ some true → Q [(.i32, 0)] r (W'.woke r.a) s'

/-- `thread.resume-later` -/
def ResLaterOk (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i o, xs[0]? = some (t, i) ∧ W.tb i = some o ∧ W.pk o = some true ∧ Q [] r { W with pk := upd W.pk o (some false) } s

/-- `thread.suspend-then-resume`와 `thread.yield-then-resume` -/
def ThenResOk (y : Bool) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i o, xs[0]? = some (t, i) ∧ W.tb i = some o ∧ W.pk o = some true ∧ Slp E I r W s (!y) (some o) Q

/-- `thread.suspend-then-promote`와 `thread.yield-then-promote`: 그 스레드가 돌 수 있으면 바로 이어서 돌린다 -/
def ThenProOk (y : Bool) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i o, xs[0]? = some (t, i) ∧ W.tb i = some o ∧ o ≠ r.a ∧ W.L o ≠ none ∧
    (W.pk o ≠ some true → Slp E I r { W with pk := upd W.pk o ((W.pk o).map fun _ => true) } s (!y) (some o) Q) ∧
    (W.pk o ≠ some false → if y then YieldOk E I r W s Q else Slp E I r W s true none Q)

/-- 태스크 `r`에 새로 만든 스레드 `o` -/
def CS.kid (r : CS) (o : Nat) : CS := { task := r.task, ex := r.ex, me := some o, solo := false }

/-- 스레드가 도는 함수의 의무: 깨어나면 함수를 부르고, 끝난다 -/
def ThrOk (fa : Nat) (x : CoreValType × Nat) (g : G) (r : CS) : Prop :=
  ∀ W s, I W s → W.L r.a = some ⟨g, r, .thr⟩ → W.pk r.a ≠ some true → ∀ vs, CarriesAll [x] vs →
    CoreT E K I (.inr fa) vs r (W.woke r.a) s fun vs' r' W' s' => vs' = [] ∧ Dn E r' W' ∧ I { W' with nt := W'.nt - 1 } s'

/-- 스레드 `o`를 만든 뒤의 세상 -/
def CW.born {C : RSpec} {G : Type} (W : CW C (WT G)) (r : CS) (o i : Nat) (g : G) : CW C (WT G) :=
  { W with nt := W.nt + 1, sh := if r.solo then upd W.sh r.task (some (r.ret, r.can)) else W.sh, tb := upd W.tb i (some o), sd := upd W.sd o true,
           pk := upd W.pk o (some true), L := upd W.L o (some ⟨g, r.kid o, .thr⟩) }

/-- `thread.new-indirect` -/
def ThrNewOk (tb : Nat) (is64 : Bool) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t1 fi t2 c fa, let pt : CoreValType := if is64 then .i64 else .i32
    xs[0]? = some (t1, fi) ∧ xs[1]? = some (t2, c) ∧ r.ex.ft.async_ = true ∧ Room E W ∧
    (∀ n, HostAccess s (.tableSize tb n) s → fi < n) ∧ (∀ rf, HostAccess s (.tableGet tb fi rf) s → refFunc rf = some fa) ∧
    (∀ ts rs, HostAccess s (.funcType fa ts rs) s → ts = [pt.toVal] ∧ rs = []) ∧
    Q [(.i32, 0xffffffff)] r W s ∧
    ∀ o, W.L o = none → r.task + 2 < o → r.a ≠ o → ∃ g, ThrOk E K I fa (pt, c) g (r.kid o) ∧ ∀ i, 0 < i → i < 2 ^ 28 → (∀ o, W.tb i = some o → W.L o = none ∧ o ≠ r.a) → Q [(.i32, i)] { r with solo := false } (W.born r o i g) s
end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q0 : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))} {Q : AnsP E.C G} {xs : List (CoreValType × Nat)}
variable {q : RSpec.Ph E.C.W} {hs : HState} {L : Nat → Option (Memo E.C (WT G))} {a : Nat} {tk : TaskObj} {th : ThreadObj}

/-- 스레드 표의 자리는 2^28보다 작다 -/
theorem tab_lt {t : Table} {g : Nat → Option Nat} {n i e : Nat} (h : TabOk t g n) (hi : g i = some e) : 0 < i ∧ i < 2 ^ 28 := by
  obtain ⟨h1, h2, -⟩ := h.idx hi
  have h3 := (List.getElem?_eq_some_iff.mp h1).1
  have h4 := h.lim
  simp only [TMAX] at h4
  exact ⟨h2, by omega⟩

/-- 살아 있는 스레드의 번호는 하나뿐이다 -/
theorem tb_live {act : Option Nat} (hb : Base E K W L hs act) {i o : Nat} (h1 : W.tb i = some o) (h2 : W.L o ≠ none) : hs.threads.get i = some o ∧
    ∃ so g tk0 th0 t, L o = some (.wait so g tk0 th0) ∧ hs.thread? o = some t ∧ t.index = some i ∧ t.status = .blocked ∧ ThCh th0 t := by
  obtain ⟨t, h3, h4⟩ := hb.ext.tbs _ _ h1
  rw [hb.gs] at h2
  cases h5 : L o with
  | none => rw [h5] at h2; exact (h2 rfl).elim
  | some m =>
    rw [h5] at h2
    cases m with
    | wait so g tk0 th0 =>
      obtain ⟨⟨tk1, th1, -, h7, h8⟩, -, h9, -⟩ := hb.mem _ _ h5
      have h10 := h8.thr; rw [h3] at h10; cases h10
      exact ⟨h8.idx i h4, so, g, tk0, th0, t, rfl, h3, h4, h7.status.trans h9, h7⟩
    | _ => exact (h2 rfl).elim

theorem i_thrIdx (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : ThrIdxOk E r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin .threadIndex xs) Never wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  refine t_self (t_getThread hw.slt.thr ?_)
  obtain ⟨i, hi⟩ := ht.idx
  rw [hi]
  obtain ⟨g, hg⟩ := hw.run.base.tab
  have h2 := hw.slt.idx i hi
  have h3 := tab_lt hg (by rw [← hg.get]; exact h2)
  have hb := hw.run.base.setTb hw.slt.thr hi
  refine i_ans hA (r := r) (W := { W with tb := upd W.tb i (some r.a) }) ⟨tk, th, _, _, rfl, ht, ⟨⟨rfl, rfl, hb, hw.run.la, hw.run.thr⟩, hw.slt, hw.st, hw.nt, hw.cal, hw.sd, hw.sn⟩⟩ hs0 (h1 i h3.1 h3.2 fun o ho => ?_)
  apply Classical.byContradiction
  intro h4
  obtain ⟨h5, _, _, _, _, _, h6, -⟩ := tb_live hw.run.base ho h4
  dsimp only at h2; rw [h2] at h5; cases h5
  have := hw.run.la; dsimp only at this h6; rw [h6] at this; cases this

/-- 멈추고, 깨어나면 0을 답한다 -/
theorem o_block {tk th} (hA : Ans E K r d An Q) (hw : Wk (K := K) r.a tk th W ⟨q, hs, L, d, none⟩) (ht : TkOk r W.sh tk { th with ready := none, status := .running }) {p : Bool} (hp : p = th.ready.isNone) {sw : Option Nat} (h1 : Slp E I r W s p sw Q)
    (hsw : ∀ o, sw = some o → ∃ so g tk0 th0 t, L o = some (.wait so g tk0 th0) ∧ hs.thread? o = some t ∧ t.ready = none ∧ (side t = true → t.index ≠ none) ∧ ∀ r', th0.ready = some r' → r'.holds (blockHs hs r.a) = true) :
    TWP E (stdS E K I) X An Go cn r.a ((Prog.block sw (.ret ())).bind fun _ => answer [(.i32, 0)]) Never ⟨q, hs, L, d, none⟩ s := by
  obtain ⟨ha, g, h2, h2', h3⟩ := h1
  have et : th.task = r.task := ht.task
  have ep : (if p = true then upd W.pk r.a (some true) else W.pk) = if th.ready = none then upd W.pk r.a (some true) else W.pk := by subst hp; cases th.ready <;> rfl
  dsimp only at h2 h2'
  rw [ep] at h2 h2'
  refine w_block hw (by rw [ht.ft]; exact ha) (by rw [ht.thread, et]) (fun _ => by obtain ⟨i, hi⟩ := ht.idx; dsimp only at hi; rw [hi]; simp) (g := ⟨g, r, .core⟩) h2 hsw h2'
    fun W' L' hs' s' tk' a1 ap a2 a3 a4 a5 _ a6 => ?_
  · exact i_ans (d := false) (fun rs r' W' s' d' wd' b1 b2 => hA rs r' W' s' d' wd' b1 (fun h => by have := b2 h; cases this))
      ⟨tk', _, _, _, rfl, ht.wait (W' := W'.woke r.a) (by rw [← et]; exact a5) (by rw [← et]; exact a4) a6 rfl, a6⟩ a2 (h3 W' s' a1 a3 (ap.resolve_right ht.st.ne))

theorem thr_clean {r : CS} {sh tk th} (ht : TkOk r sh tk th) : ({ th with ready := none, status := .running } : ThreadObj) = th := by
  have h1 := ht.ready; have h2 := ht.run
  cases th; simp only at h1 h2; subst h1 h2; rfl

theorem i_suspend (hA : Ans E K r d An Q) (h : On E K r W d wd) (h1 : Slp E I r W s true none Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin .threadSuspend xs) Never wd s := by
  refine o_ml h ?_
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  exact o_block (sw := none) hA hw (by rw [thr_clean ht]; exact ht) (by rw [ht.ready]; rfl) h1 (fun _ h => by cases h)

/-- 스레드 번호로 그 스레드를 찾는다 -/
theorem o_threadAt {o i a : Nat} (h1 : hs.threads.get i = some o) {f : Nat → Prog β} (h2 : TWP E (stdS E K I) X An Go cn a (f o) Q0 ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((threadAt i).bind f) Q0 ⟨q, hs, L, d, none⟩ s := by
  show TWP E _ X An Go cn a ((need (hs.threads.get i)).bind f) Q0 _ s
  rw [h1]; exact h2

theorem o_suspended {o a : Nat} {t} (h1 : hs.thread? o = some t) (h2 : t.status = .blocked) (h3 : t.ready = none) {f : Unit → Prog β} (h4 : TWP E (stdS E K I) X An Go cn a (f ()) Q0 ⟨q, hs, L, d, none⟩ s) :
    TWP E (stdS E K I) X An Go cn a ((threadSuspended o).bind fun b => (trapIf ((!b) = true)).bind f) Q0 ⟨q, hs, L, d, none⟩ s := by
  refine twp_bind _ (t_getThread h1 ?_)
  show TWP E _ X An Go cn a _ _ _ s
  rw [h2, h3]
  exact h4

theorem pk_live {act : Option Nat} (hb : Base E K W L hs act) {o : Nat} {b : Bool} (h : W.pk o = some b) : W.L o ≠ none := by
  obtain ⟨so, g, tk, th, t, h1, -⟩ := hb.ext.pks _ _ h
  rw [hb.gs, h1]; simp [gOf]

theorem pk_ready {act : Option Nat} (hb : Base E K W L hs act) {o : Nat} {b : Bool} (h : W.pk o = some b) {so g tk0 th0 t} (h1 : L o = some (.wait so g tk0 th0)) (h2 : hs.thread? o = some t) :
    th0.ready = none ∧ t.ready = if b then none else some .always := by
  obtain ⟨so', g', tk', th', t', h3, h4, h5, h6⟩ := hb.ext.pks _ _ h
  rw [h1] at h3; cases h3; rw [h2] at h5; cases h5; exact ⟨h4, h6⟩

theorem Wk.poke {tk th} (hw : Wk (K := K) r.a tk th W ⟨q, hs, L, d, none⟩) {o so g tk0 th0 t} (h1 : L o = some (.wait so g tk0 th0)) (h2 : hs.thread? o = some t) {rd : Option Ready} (h3 : rd = none ∨ (th0.ready = none ∧ rd = some .always ∧ t.index ≠ none))
    {p : Option Bool} (hp : ∀ b, p = some b → th0.ready = none ∧ rd = if b then none else some .always) :
    Wk (K := K) r.a tk th { W with pk := upd W.pk o p } ⟨q, hs.setObj o (.thread { t with ready := rd }), L, d, none⟩ := by
  have hb := hw.run.base.poke h1 h2 h3 hp
  have hoa : r.a ≠ o := by rintro rfl; have := hw.run.la; dsimp only at this; rw [h1] at this; cases this
  have S := sk0_thr (x := (· = o)) (t' := { t with ready := rd }) h2 rfl
  have hbl : t.status = .blocked := by
    obtain ⟨⟨tk1, th1, -, h7, h8⟩, -, h9, -⟩ := hw.run.base.mem _ _ h1
    have h10 := h8.thr; dsimp only at h10; rw [h2] at h10; cases h10; exact h7.status.trans h9
  obtain ⟨k, h4⟩ := hw.slt.tsk
  obtain ⟨c, h5, h6, -⟩ := hw.slt.cal
  dsimp only at h4 h5
  have hs2 := hw.slt.sk (hs' := hs.setObj o (.thread { t with ready := rd })) S (fun _ _ _ h => h) hoa (by rintro rfl; rw [tsk_obj, thr_obj.mp h2] at h4; cases h4) (by rintro rfl; rw [h2] at h5; cases h5; exact h6 hbl)
  exact ⟨⟨hw.run.q, rfl, hb, hw.run.la, ⟨_, hs2.thr, hw.st⟩⟩, hs2, hw.st, hw.nt, hw.cal, hw.sd, hw.sn⟩

theorem i_resLater (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (h1 : ResLaterOk E xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin .threadResumeLater xs) Never wd s := by
  refine o_ml h ?_
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  obtain ⟨t0, i, o, h2, h3, h4, h5⟩ := h1
  have hb := hw.run.base; dsimp only at hb
  obtain ⟨g1, so, g, tk0, th0, t, g2, g3, g4, g5, g6⟩ := tb_live hb h3 (pk_live hb h4)
  obtain ⟨g7, g8⟩ := pk_ready hb h4 g2 g3
  refine i_arg h2 (o_threadAt g1 (o_suspended g3 g5 g8 ?_))
  have hw' := hw.poke g2 g3 (rd := some .always) (.inr ⟨g7, rfl, by rw [g4]; simp⟩) (p := some false) (by rintro _ ⟨⟩; exact ⟨g7, rfl⟩)
  refine twp_bind _ (t_getThread g3 ⟨rfl, keep_live g3 _ (by dsimp only; rw [g2]; simp), ?_⟩)
  show TWP E (stdS E K I) X An Go cn r.a (answer []) Never ⟨.up W.w, hs.setObj o (.thread { t with ready := some .always }), L, d, none⟩ s
  exact i_ans hA (r := r) (W := { W with pk := upd W.pk o (some false) }) ⟨tk, th, _, _, rfl, ht, hw'⟩ hs0 h5

/-- 멈춰 선 스레드로 바로 넘어간다 -/
theorem swap_ok (hw : Wk (K := K) a tk th W ⟨q, hs, L, d, none⟩) {o i : Nat} (h3 : W.tb i = some o) (h4 : W.pk o = some true) :
    ∀ o', some o = some o' → ∃ so g tk0 th0 t, L o' = some (.wait so g tk0 th0) ∧ hs.thread? o' = some t ∧ t.ready = none ∧ (side t = true → t.index ≠ none) ∧ ∀ r', th0.ready = some r' → r'.holds (blockHs hs a) = true := by
  rintro _ ⟨⟩
  have hb := hw.run.base; dsimp only at hb
  obtain ⟨-, so, g, tk0, th0, t, g2, g3, g4, -⟩ := tb_live hb h3 (pk_live hb h4)
  obtain ⟨g7, g8⟩ := pk_ready hb h4 g2 g3
  exact ⟨so, g, tk0, th0, t, g2, g3, g8, fun _ => by rw [g4]; simp, fun r' h => by rw [g7] at h; cases h⟩

/-- 곧 다시 돌 수 있게 해 두고 멈춘다 -/
theorem o_yblock {tk th} (hA : Ans E K r d An Q) (hw : Wk (K := K) r.a tk th W ⟨q, hs, L, d, none⟩) (ht : TkOk r W.sh tk th) {sw : Option Nat} (h1 : Slp E I r W s false sw Q)
    (hsw : ∀ hs' th', Wk (K := K) r.a tk th' W ⟨q, hs', L, d, none⟩ → (∀ o t, o ≠ r.a → hs.thread? o = some t → hs'.thread? o = some t) → (∀ r' : Ready, r'.holds hs = true → r'.holds hs' = true) →
      ∀ o, sw = some o → ∃ so g tk0 th0 t, L o = some (.wait so g tk0 th0) ∧ hs'.thread? o = some t ∧ t.ready = none ∧ (side t = true → t.index ≠ none) ∧ ∀ r', th0.ready = some r' → r'.holds (blockHs hs' r.a) = true) :
    TWP E (stdS E K I) X An Go cn r.a (((currentThread.bind fun me => (startWaiting me .always).bind fun _ => Prog.block sw (.ret ()))).bind fun _ => answer [(.i32, 0)]) Never ⟨q, hs, L, d, none⟩ s := by
  rw [prog_assoc]
  refine t_self ?_
  rw [prog_assoc]
  obtain ⟨k2, k3⟩ := hw.setTh { th with ready := some .always } rfl rfl
  have e := thr_set hw.slt.thr { th with ready := some .always }
  dsimp only at e
  refine twp_bind _ (t_getThread hw.slt.thr ⟨rfl, keep_th hw.slt.thr rfl rfl, ?_⟩)
  have hw' : Wk (K := K) r.a tk { th with ready := some .always } W ⟨q, hs.setObj r.a (.thread { th with ready := some .always }), L, d, none⟩ := ⟨⟨hw.run.q, rfl, k2, hw.run.la, ⟨_, k3.thr, hw.st⟩⟩, k3, hw.st, hw.nt, hw.cal, hw.sd, hw.sn⟩
  exact o_block (X := X) hA hw' (by have := thr_clean ht; exact this ▸ ht) rfl h1 (hsw _ _ hw' (fun o t h2 h3 => by rw [e, if_neg h2]; exact h3) fun r' h => holds_thr hw.slt.thr (by rfl) r' h)

theorem i_thenRes (hA : Ans E K r d An Q) (h : On E K r W d wd) {y : Bool} (h1 : ThenResOk E I y xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin (if y then .threadYieldThenResume else .threadSuspendThenResume) xs) Never wd s := by
  obtain ⟨t0, i, o, h2, h3, h4, h5⟩ := h1
  have go : ∀ {hs L tk th}, wd = ⟨.up W.w, hs, L, d, none⟩ → Wk (K := K) r.a tk th W wd → ∀ {f : Nat → Prog Unit}, TWP E (stdS E K I) X An Go cn r.a (f o) Never wd s → TWP E (stdS E K I) X An Go cn r.a ((threadAt i).bind fun o => (threadSuspended o).bind fun b => (trapIf ((!b) = true)).bind fun _ => f o) Never wd s := by
    rintro hs L tk th rfl hw f h6
    have hb := hw.run.base; dsimp only at hb
    obtain ⟨g1, so, g, tk0, th0, t, g2, g3, g4, g5, g6⟩ := tb_live hb h3 (pk_live hb h4)
    obtain ⟨g7, g8⟩ := pk_ready hb h4 g2 g3
    exact o_threadAt g1 (o_suspended g3 g5 g8 h6)
  cases y with
  | false =>
    refine o_ml h (i_arg h2 ?_)
    obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
    exact go rfl hw (o_block (sw := some o) hA hw (by rw [thr_clean ht]; exact ht) (by rw [ht.ready]; rfl) h5 (swap_ok hw h3 h4))
  | true =>
    refine o_ml h (i_arg h2 ?_)
    obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
    exact go rfl hw (o_yblock (sw := some o) hA hw ht h5 fun hs' th' hw' _ _ => swap_ok hw' h3 h4)

theorem i_thenPro (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {y : Bool} (h1 : ThenProOk E I y xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin (if y then .threadYieldThenPromote else .threadSuspendThenPromote) xs) Never wd s := by
  obtain ⟨t0, i, o, h2, h3, h4, h5, h6, h7⟩ := h1
  have h := h
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := id h
  have hb := hw.run.base; dsimp only at hb
  obtain ⟨g1, so, g, tk0, th0, t, g2, g3, g4, g5, g6⟩ := tb_live hb h3 h5
  have hidx : ¬ th.index = some i := by
    intro h8; have := hw.slt.idx i h8; dsimp only at this; rw [this] at g1; cases g1; exact h4 rfl
  have go : ∀ {f : Nat → Prog Unit}, TWP E (stdS E K I) X An Go cn r.a (f o) Never ⟨.up W.w, hs, L, d, none⟩ s →
      TWP E (stdS E K I) X An Go cn r.a (currentThread.bind fun me => (getThread me).bind fun x => (trapIf (x.index = some i)).bind fun _ => (threadAt i).bind f) Never ⟨.up W.w, hs, L, d, none⟩ s :=
    fun h8 => t_self (t_getThread hw.slt.thr (trap_if hidx (o_threadAt g1 h8)))
  -- 돌 수 있으면
  have rdy : hs.threadReady o = true → W.pk o ≠ some true ∧ Wk (K := K) r.a tk th { W with pk := upd W.pk o ((W.pk o).map fun _ => true) } ⟨.up W.w, hs.setObj o (.thread { t with ready := none }), L, d, none⟩ ∧
      (hs.setObj o (.thread { t with ready := none })).thread? o = some { t with ready := none } ∧ ∀ r', th0.ready = some r' → r'.holds (hs.setObj o (.thread { t with ready := none })) = true := by
    intro h8
    unfold HState.threadReady at h8; rw [g3] at h8
    have h8 : t.status = .blocked ∧ t.ready.any (Ready.holds hs) = true := by simpa using h8
    refine ⟨fun h9 => ?_, hw.poke g2 g3 (.inl rfl) fun b h9 => ?_, by rw [thr_set g3, if_pos rfl], fun r' h9 => holds_thr g3 (by rfl) r' ?_⟩
    · rw [(pk_ready hb h9 g2 g3).2] at h8; simp at h8
    · cases h10 : W.pk o with
      | none => rw [h10] at h9; cases h9
      | some b' => rw [h10] at h9; cases h9; exact ⟨(pk_ready hb h10 g2 g3).1, rfl⟩
    · rcases g6.rdy with h10 | h10 | ⟨h10, -⟩
      · rw [h10, h9] at h8; simpa using h8.2
      · rw [h10] at h8; simp at h8
      · rw [h10] at h9; cases h9
  have nrdy : hs.threadReady o ≠ true → W.pk o ≠ some false := by
    intro h8 h9
    apply h8
    unfold HState.threadReady; rw [g3]; dsimp only; rw [(pk_ready hb h9 g2 g3).2, g5]; rfl
  have stop : ∀ {f : Unit → Prog Unit}, TWP E (stdS E K I) X An Go cn r.a (f ()) Never ⟨.up W.w, hs.setObj o (.thread { t with ready := none }), L, d, none⟩ s → TWP E (stdS E K I) X An Go cn r.a ((stopWaiting o).bind f) Never ⟨.up W.w, hs, L, d, none⟩ s :=
    fun h8 => twp_bind _ (t_getThread g3 ⟨rfl, keep_live g3 _ (by dsimp only; rw [g2]; simp), h8⟩)
  have sws : ∀ {hs' th'}, hs'.thread? o = some { t with ready := none } → Wk (K := K) r.a tk th' { W with pk := upd W.pk o ((W.pk o).map fun _ => true) } ⟨.up W.w, hs', L, d, none⟩ → (∀ r', th0.ready = some r' → r'.holds hs' = true) →
      ∀ o', some o = some o' → ∃ so g tk0 th0 t, L o' = some (.wait so g tk0 th0) ∧ hs'.thread? o' = some t ∧ t.ready = none ∧ (side t = true → t.index ≠ none) ∧ ∀ r', th0.ready = some r' → r'.holds (blockHs hs' r.a) = true := by
    rintro hs' th' h8 hw' h9 _ ⟨⟩
    refine ⟨so, g, tk0, th0, _, g2, h8, rfl, fun _ => by dsimp only; rw [g4]; simp, fun r' h10 => ?_⟩
    have h11 := hw'.slt.thr; dsimp only at h11
    unfold blockHs modT; rw [h11]; exact holds_thr h11 (by rfl) r' (h9 r' h10)
  cases y with
  | false =>
    refine o_ml h (i_arg h2 (go ?_))
    show TWP E _ X An Go cn r.a ((if hs.threadReady o = true then (stopWaiting o).bind fun _ => suspendThenResume o else suspend).bind fun _ => answer [(.i32, 0)]) _ _ s
    by_cases h8 : hs.threadReady o = true
    · rw [if_pos h8, prog_assoc]
      obtain ⟨b1, b2, b3, b4⟩ := rdy h8
      exact stop (o_block (W := { W with pk := upd W.pk o ((W.pk o).map fun _ => true) }) (sw := some o) hA b2 (by rw [thr_clean ht]; exact ht) (by rw [ht.ready]; rfl) (h6 b1) (sws b3 b2 b4))
    · rw [if_neg h8]
      exact o_block (sw := none) hA hw (by rw [thr_clean ht]; exact ht) (by rw [ht.ready]; rfl) (h7 (nrdy h8)) (fun _ h => by cases h)
  | true =>
    refine o_ml h (i_arg h2 (go ?_))
    show TWP E _ X An Go cn r.a ((if hs.threadReady o = true then (stopWaiting o).bind fun _ => yieldThenResume o else yield_).bind fun _ => answer [(.i32, 0)]) _ _ s
    by_cases h8 : hs.threadReady o = true
    · rw [if_pos h8, prog_assoc]
      obtain ⟨b1, b2, b3, b4⟩ := rdy h8
      exact stop (o_yblock (W := { W with pk := upd W.pk o ((W.pk o).map fun _ => true) }) (sw := some o) hA b2 ht (h6 b1) fun hs' th' hw' c1 c2 => sws (c1 _ _ h4 b3) hw' fun r' h9 => c2 _ (b4 r' h9))
    · rw [if_neg h8]
      exact o_wait h hs0 (h7 (nrdy h8)) fun W' s' q hs' L' d' a1 a2 a3 a4 a5 => i_ans (d := d') (fun rs r' W' s' d2 wd' b1 b2 => hA rs r' W' s' d2 wd' b1 (a4 ∘ b2)) a5 a2 a1

/-! ## 새 스레드 -/

/-- 스레드가 여럿이 되어도 상태는 그대로이다 -/
theorem TkOk.share {sh : Nat → Option (Bool × Bool)} (h : TkOk r sh tk th) : TkOk { r with solo := false } (if r.solo then upd sh r.task (some (r.ret, r.can)) else sh) tk th := by
  have h1 := h.st; have h2 := h.so
  refine ⟨h.callee, h.ft, h.canon, h.args, h.res, ?_, h.thread, h.task, h.idx, h.sto, h.run, h.ready, h.canc, ?_, h.sd⟩
  · unfold StR CS.rt CS.cn at h1 ⊢
    cases h3 : r.solo with
    | true => rw [h3] at h1; simpa [upd] using h1
    | false => rw [h3] at h1; simpa using h1
  · cases h3 : r.solo with
    | true => simp [upd]
    | false => rw [h3] at h2; simpa using h2

/-- 만든 스레드의 처음 모습 -/
def thr0 (task fa n : Nat) (x : CoreValType × Nat) : ThreadObj := { task := task, body := .indirect task fa x, tid := n, status := .blocked }

/-- 만든 스레드가 깨어나 함수를 부르고 끝난다 -/
theorem thr_back {o n fa : Nat} {x : CoreValType × Nat} {g : G} {D : SP E.C (Memo E.C (WT G))} (ht : TkOk r W.sh tk th) (h1 : ThrOk E K I fa x g (r.kid o)) :
    BackW E (stdS E K I) o (.wait false ⟨g, r.kid o, .thr⟩ tk (thr0 r.task fa n x)) ((SX E (stdS E K I)).B (.indirect r.task fa x) o tk.canon D) := by
  intro L' q' hs' s' hJ hs0 hu hl hr
  obtain ⟨W', tk', th', rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, bp, b11⟩ := wake hJ hl hr
  have hsn : W'.sh r.task ≠ none := by intro h; have b4 : (W'.sh r.task).isNone = false := b4; rw [h] at b4; cases b4
  obtain ⟨st, res, rfl⟩ : ∃ st res, tk' = { tk with state := st, result := res } := b3
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (b8 rfl)
  rw [hi] at b9
  have e1 : (r.kid o).solo = ((W'.woke o).sh (r.kid o).task).isNone := b4.symm
  have ht' : TkOk (r.kid o) (W'.woke o).sh { tk with state := st, result := res } th' :=
    { callee := ht.callee, ft := ht.ft, canon := ht.canon, args := ht.args, res := ht.res, st := StR.of (r := r.kid o) b11 e1 b5 (fun h => by cases h), thread := ht.thread, task := b5, idx := ⟨i, hi⟩
      sto := by rw [b9]; rfl
      run := by rw [b9]
      ready := by rw [b9]
      canc := by rw [b9]; rfl
      so := e1
      sd := by rw [b9]; rfl }
  refine SX_fold.1 _ _ _ _ _ _ ?_
  rw [ht.canon]
  show TWP E (stdS E K I) (SX E (stdS E K I)) Never _ r.ex.canon o (indirectBody fa x) _ _ s'
  refine ⟨rfl, rfl, fun vs hv => ?_⟩
  refine (SX E (stdS E K I)).monoCa ?_ (SX_fold.2.1 _ _ _ _ _ _ _ (h1 W' s' b1 b2 (bp.resolve_right ht.st.ne) vs hv false _ ⟨_, th', _, _, rfl, ht', b11⟩ hs0))
  rintro vs' wd' s2 ⟨r', W2, d', h0, h2, h3, h4, h5, h6, rfl, h7, h8⟩ rs hrs
  have : rs = [] := by simpa [coreResults] using hrs.symm
  subst this
  have hd : d' = false := by cases d' with | false => rfl | true => cases h0 rfl
  subst hd
  obtain ⟨tk2, th2, hs2, L2, rfl, ht2, hw2⟩ := h2
  have ea : r'.a = o := by unfold CS.a; rw [h5]; rfl
  rw [ea] at hw2
  obtain ⟨j, hj⟩ := ht2.idx
  refine trap_if (by simp) (w_exitS hw2 hj (by rw [ht2.sd, h5]; rfl) h8)

theorem i_thrNew (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) (hX : (SX E (stdS E K I)).nc.Le X) {tb : Nat} {is64 : Bool} (h1 : ThrNewOk E K I tb is64 xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin (.threadNewIndirect tb is64) xs) Never wd s := by
  obtain ⟨t1, fi, t2, c, fa, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h1
  have h := h
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := id h
  have et := ht.task
  refine twp_bind _ (t_self (t_getThread hw.slt.thr ?_))
  show TWP E (stdS E K I) X An Go cn r.a _ Never _ s
  rw [et]
  refine o_ml h (i_arg h2 (i_arg h3 fun n hn => trap_if (by have := h6 n hn; omega) fun rf hrf => ?_))
  rw [h7 rf hrf]
  intro ts rs b hb htk
  obtain rfl : b = true := hb.mpr (h8 ts rs htk)
  refine trap_if (by simp) (t_get ?_)
  generalize hpt : (if is64 = true then CoreValType.i64 else CoreValType.i32) = pt at h8 h10 ⊢
  -- 실패
  have fail : TWP E (stdS E K I) X An Go cn r.a (answer [(.i32, 0xffffffff)]) Never ⟨.up W.w, hs, L, d, none⟩ s := i_ans hA h hs0 h9
  -- 만든다
  have make : TWP E (stdS E K I) X An Go cn r.a ((newThread r.task (.indirect r.task fa (pt, c))).bind fun th => getState.bind fun s => (need (s.threads.add th)).bind fun (i, h) => (putState { s with threads := h }).bind fun _ =>
      (Abi.modThread th fun t => { t with index := some i }).bind fun _ => answer [(.i32, i)]) Never ⟨.up W.w, hs, L, d, none⟩ s := by
    have hb := hw.run.base; have hla := hw.run.la; have hs1 := hw.slt
    dsimp only at hb hla hs1
    have hle := hs1.le
    have hal := thr_lt hs1.thr
    let o := hs.objs.length
    obtain ⟨g0, hg0⟩ := hb.tab
    let b0 : ThreadObj := { task := r.task, body := .indirect r.task fa (pt, c) }
    let hsa : HState := (hs.newObj (.thread b0)).2
    have ta : hsa.thread? o = some b0 := by simp only [hsa, o, thr_new, if_true]
    have ho : L o = none := hb.lok.fresh (Nat.le_refl _)
    obtain ⟨k0, hk0⟩ := hs1.tsk
    have hkl := obj_lt (tsk_obj.mp hk0)
    have ska : SK0 (· = o) hs hsa := by
      refine ⟨by simp [hsa, HState.newObj], fun u t h0 h2 => by simp only [hsa]; rw [thr_new, if_neg (Nat.ne_of_lt (thr_lt h2))]; exact h2, fun u t h0 h2 => ?_, fun u t h0 h2 => ⟨t.numBorrows, ?_⟩, rfl⟩
      · simp only [hsa] at h2; rw [thr_new, if_neg h0] at h2; exact .inl h2
      · simp only [hsa]; rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt (obj_lt (tsk_obj.mp h2)))]; exact tsk_obj.mp h2
    have hka : hsa.task? th.task = some { tk with numBorrows := k0 } := by
      simp only [hsa]; rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt hkl)]; exact tsk_obj.mp hk0
    have hWo : W.L o = none := by rw [hb.gs, ho]; rfl
    obtain ⟨g, g1, g2⟩ := h10 o hWo (by show r.task + 2 < o; rw [← et]; show _ < hs.objs.length; omega) (by show r.a ≠ hs.objs.length; omega)
    refine ⟨rfl, keep_new (hs := hs) (.thread b0) (by rintro t ⟨⟩; rfl), ?_⟩
    refine ⟨b0, { tk with numBorrows := k0 }, ta, by show hsa.task? r.task = _; rw [← et]; exact hka, ho, by show hs.objs.length ≠ r.a; omega, rfl, rfl, fun n hn => .inr ⟨.wait false ⟨g, r.kid o, .thr⟩ tk (thr0 r.task fa n (pt, c)), NoP, ?_, ?_⟩⟩
    · exact fun L1 q1 hs1 s1 c1 c2 c3 c4 c5 => hX.1 _ _ _ _ _ _ (thr_back (D := NoP) ht g1 L1 q1 hs1 s1 c1 c2 c3 c4 c5)
    · let b1 : ThreadObj := thr0 r.task fa n (pt, c)
      let hs2 : HState := hsa.setObj o (.thread b1)
      have t2 : hs2.thread? o = some b1 := by simp only [hs2]; rw [thr_set ta, if_pos rfl]
      show TWP E (stdS E K I) X An Go cn r.a ((need (hs2.threads.add o)).bind fun (i, h) => (putState { hs2 with threads := h }).bind fun _ =>
        (Abi.modThread o fun t => { t with index := some i }).bind fun _ => answer [(.i32, i)]) Never ⟨.up W.w, hs2, updL L o (some (.wait false ⟨g, r.kid o, .thr⟩ tk b1)), d, none⟩ s
      by_cases hn' : W.nt < TMAX
      · obtain ⟨i, T, a5, a6, a7, a8, a9⟩ := hg0.add hn' o
        rw [show hs2.threads.add o = some (i, T) from a5]
        let hs3 : HState := { hs2 with threads := T }
        have t3 : hs3.thread? o = some b1 := t2
        refine ⟨rfl, keep_same rfl, ?_⟩
        show TWP E (stdS E K I) X An Go cn r.a ((Abi.modThread o fun t => { t with index := some i }).bind fun _ => answer [(.i32, i)]) Never ⟨.up W.w, hs3, updL L o (some (.wait false ⟨g, r.kid o, .thr⟩ tk b1)), d, none⟩ s
        refine twp_bind _ (t_getThread t3 ⟨rfl, keep_any t3 rfl rfl (fun h => by cases h), ?_⟩)
        let b2 : ThreadObj := { b1 with index := some i }
        let hs4 : HState := hs3.setObj o (.thread b2)
        show TWP E (stdS E K I) X An Go cn r.a (answer [(.i32, i)]) Never ⟨.up W.w, hs4, updL L o (some (.wait false ⟨g, r.kid o, .thr⟩ tk b1)), d, none⟩ s
        have t4 : hs4.thread? o = some b2 := by simp only [hs4]; rw [thr_set t3, if_pos rfl]
        have sk4 : SK0 (· = o) hs hs4 := by
          have c1 : SK0 (· = o) hsa hs2 := sk0_thr ta rfl
          have c2 : SK0 (· = o) hs2 hs3 := sk0_same rfl rfl
          have c3 : SK0 (· = o) hs3 hs4 := sk0_thr t3 rfl
          exact ska.trans (c1.trans (c2.trans c3))
        have hk4 : TabKeep (· = o) hs hs4 := by
          intro j u _ h4
          show T.get j = _
          rw [hg0.get] at h4; rw [a9.get]; simp only [upd]
          rw [if_neg (by rintro rfl; rw [a8] at h4; cases h4)]; exact h4
        have r4 : Rel W.V hs4 := by
          have r1 := Rel.thr (hb.rel.hid (x := .thread b0) trivial (by rintro t ⟨⟩)) ta b1
          exact (r1.same (hs' := hs3) rfl rfl r1.ml r1.bp r1.nw).thr t3 b2
        have bb := hb.fresh sk4 (Nat.le_refl _) hk4 r4 rfl (by rintro _ ⟨⟩; exact hla) (n := W.nt + 1) (g := upd g0 i (some o)) a9
        obtain ⟨c0, hc1, hc2, hc3, hc4⟩ := hs1.cal
        have hco := thr_lt hc1
        have hs4' : Slt hs4 r.a tk th := hs1.sk sk4 hk4 (by show r.a ≠ hs.objs.length; omega) (by show th.task ≠ hs.objs.length; omega) (by show th.task + 1 ≠ hs.objs.length; omega)
        have hso : Slt hs4 o tk { b1 with index := some i } := by
          refine ⟨t4, by obtain ⟨k, hk⟩ := hs4'.tsk; exact ⟨k, by show hs4.task? r.task = _; rw [← et]; exact hk⟩, .inr ⟨rfl, by show r.task + 2 < hs.objs.length; omega⟩, fun j hj => ?_, ?_⟩
          · cases hj; show T.get i = _; rw [a9.get]; simp [upd]
          · obtain ⟨c0, hc⟩ := hs4'.cal; rw [et] at hc; exact ⟨c0, hc⟩
        have hasy : tk.ft.async_ = true := by rw [ht.ft]; exact h4
        have hcal : CalOk L r.task := by rw [← et]; exact hw.cal
        have fin : ∀ {W1 : CW E.C (WT G)}, Base E K W1 L hs4 (some r.a) → W1.sh r.task ≠ none →
            { W1 with L := upd W1.L o (some ⟨g, r.kid o, .thr⟩), sd := upd W1.sd o true, tb := upd W1.tb i (some o), pk := upd W1.pk o (some true) } = W.born r o i g →
            Wk (K := K) r.a tk th (W.born r o i g) ⟨.up W.w, hs4, updL L o (some (.wait false ⟨g, r.kid o, .thr⟩ tk b1)), d, none⟩ := by
          intro W1 b1' hsh e1
          have b2' := b1'.adopt (g := ⟨g, r.kid o, .thr⟩) ho (by show hs.objs.length ≠ r.a; omega) hso rfl rfl rfl rfl hasy ht.thread hsh hcal
          rw [e1] at b2'
          have hsh' : (W.born r o i g).sh r.task ≠ none := by rw [← e1]; exact hsh
          refine ⟨⟨rfl, rfl, b2', by dsimp only; rw [updL_ne' _ (by show r.a ≠ hs.objs.length; omega)]; exact hla, ⟨th, hs4'.thr, hw.st⟩⟩, hs4', hw.st, fun u so φ tk' th' h => ?_, ?_, fun _ => by rw [et]; exact hsh', fun h => ?_⟩
          · dsimp only at h
            by_cases e : u = o
            · rw [e, updL_eq'] at h; cases h
            · rw [updL_ne' _ e] at h; exact hw.nt _ _ _ _ _ h
          · unfold CalOk; dsimp only; rw [updL_ne' _ (by show th.task + 1 ≠ hs.objs.length; omega)]; exact hw.cal
          · show upd W.sd o true r.a = true
            simp only [upd]; rw [if_neg (by show r.a ≠ hs.objs.length; omega)]; exact hw.sn h
        have hw4 : Wk (K := K) r.a tk th (W.born r o i g) ⟨.up W.w, hs4, updL L o (some (.wait false ⟨g, r.kid o, .thr⟩ tk b1)), d, none⟩ := by
          have hso1 := ht.so
          cases hsl : r.solo with
          | false =>
            refine fin bb ?_ ?_
            · intro h; rw [hsl] at hso1; dsimp only at h; rw [h] at hso1; cases hso1
            · unfold CW.born; rw [hsl]; rfl
          | true =>
            rw [hsl] at hso1
            have h0 : W.sh th.task = none := by rw [et]; cases h : W.sh r.task with | none => rfl | some => rw [h] at hso1; cases hso1
            have hst := ht.st
            unfold StR CS.rt CS.cn at hst; rw [hsl] at hst
            refine fin (bb.share hla hs4' (hw.main (.inl h0)).1 h0 (by rw [ht.thread, et]) (b := r.ret) (c := r.can) hst) (by rw [et]; simp [upd]) ?_
            unfold CW.born; rw [hsl, et]; rfl
        refine i_ans hA (r := { r with solo := false }) (W := W.born r o i g) ⟨tk, th, _, _, rfl, ht.share, hw4⟩ hs0 (g2 i a6 a7 fun o' ho' => ?_)
        refine ⟨Classical.byContradiction fun h4 => ?_, ?_⟩
        · have := (tb_live hb ho' h4).1
          rw [hg0.get, a8] at this; cases this
        · rintro rfl
          obtain ⟨t', h4, h6⟩ := hb.ext.tbs _ _ ho'
          have h7 := hs1.thr; rw [h4] at h7; cases h7
          have := hs1.idx _ h6
          rw [hg0.get, a8] at this; cases this
      · cases a5 : hs2.threads.add o with
        | none => exact h5.resolve_left hn'
        | some x =>
          exfalso
          rcases add_cases' hg0 (a := o) with a6 | a6
          · exact hn' a6
          · rw [show hs2.threads = hs.threads from rfl, a6] at a5; cases a5
  dsimp only
  split
  · exact make
  · intro n hn
    show TWP E (stdS E K I) X An Go cn r.a (if n = 1 then _ else _) Never _ s
    split
    · exact fail
    · exact make

end
end Jeongbon.Assemble.React
