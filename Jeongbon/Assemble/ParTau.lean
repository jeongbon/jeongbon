import Jeongbon.Assemble.ParStep2

/-!
# 여러 스레드 조립: 조용한 스텝과 내부 스텝 전체 (무신뢰, design.md 8.6)
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}
  {acts : Nat → Option (Actor × WAct)} {n : Nat} {c : Cfg} {rs : Option Nat → PR S.A U} {W : Conc.World (GG S.A U)}
variable {kp : Prop} {Φ : TR S.A U → state → List instr → Prop}

theorem quiet_nil : QuietA [] := fun _ h => by cases h

theorem quiet_mem {yy : Actor × WAct} (hq : QuietA yy.2.mem) {a k v : Nat} (h : MemIs acts n a k v) : MemIs (upd acts n (some yy)) (n + 1) a k v := by
  obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := yy)
  apply memIs_keep h
  rintro ⟨e', he', x', hx', -⟩
  rw [quiet_dat he' hq] at hx'; cases hx'

/-- 조용한 스텝의 상태 해석 -/
theorem quiet_core {yy : Actor × WAct} {t : Nat} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (ho : owner yy.1 yy.2 = some t) (hq : QuietA yy.2.mem) (p' : PR S.A U)
    (hheap : p'.o.heap = (rs (some t)).o.heap ∨ p'.o.heap = RA.unit) (hg : Upd (rs (some t)).o.ghost p'.o.ghost)
    (hk : ∀ ι p, p'.o.know ι = some p → (rs (some t)).o.know ι = some p ∨
      (W.reg ι = some p ∧ p.2 < n ∧ (∃ x, acts p.2 = some x ∧ x.2.ev.isSome) ∧ ∃ h, yy.1 = .host h)) :
    NoRaceAt (upd acts n (some yy)) n ∧ SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) W ∧
      LenC (upd acts n (some yy)) (n + 1) c.st ∧ DatC (upd acts n (some yy)) (n + 1) c.st := by
  obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := yy)
  have hA : StepA acts n t (fun u => (rs u).o) W yy e := stepA_quiet ho he hq
  have hW := stepW_quiet hs hA hq (r' := p'.o) hheap hg (fun ι p hp => (hk ι p hp).imp id fun h => .inr (.inr h)) (quiet_ws hs he hq)
  refine ⟨siw_race hs hA, by rw [own_setR]; exact (siw_step hs hW).2, lenC_step h.lenC he (fun _ => rfl) (quiet_len he hq),
    datC_step h.datC he (fun _ => rfl) fun a x hx => ?_⟩
  rw [quiet_dat he hq] at hx; cases hx

theorem quiet_busy {yy : Actor × WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hq : QuietA yy.2.mem)
    {ι : Nat} {y : ILoc} {cb : Nat} {f : Nat → Nat} (hr : W.reg ι = some (y, cb)) (hv : ValY (upd acts n (some yy)) (n + 1) y f) (hb : Busy M.busy ι y f) :
    Hold c rs ι := busy_keep hs h hr (fun _ _ _ hm => quiet_mem hq hm) hv hb

theorem setR_own {t : Nat} {p' : PR S.A U} (ho : p'.o = (rs (some t)).o) : (fun u => (setR rs (some t) p' u).o) = fun u => (rs u).o := by
  funext u; simp only [setR]; split
  · rename_i e; subst e; exact ho
  · rfl

/-- 자원 해석이 그대로인 내부 스텝. 깨움 빚은 바뀔 수 있다. -/
theorem step_sil {t : Nat} {a a' : Activation} {x : WAct} (h : PS M acts n c rs W) (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W)
    (ht : c.stacks t = [a]) (hev : x.ev = none) (hb : a'.boot = a.boot) (p' : PR S.A U) (d : List Nat) (hr : p'.r = (rs (some t)).r.owe d)
    (hS : p'.S0 = (rs (some t)).S0) (ho : p'.o = (rs (some t)).o) (hw : p'.w = (rs (some t)).w)
    (hown : ∀ mi, OwnA mi (rs (some t)).S0 a → OwnA mi (rs (some t)).S0 a')
    (hN : NoRaceAt (upd acts n (some (.thread t, x))) n)
    (H : ScAt (upd acts n (some (.thread t, x))) n → QueuesOk (upd acts n (some (.thread t, x))) (n + 1) →
      SIw (WSof M.K) (upd acts n (some (.thread t, x))) (n + 1) (fun u => (rs u).o) W ∧
      LenC (upd acts n (some (.thread t, x))) (n + 1) c.st ∧ DatC (upd acts n (some (.thread t, x))) (n + 1) c.st ∧
      (∀ a k v, MemIs acts n a k v → MemIs (upd acts n (some (.thread t, x))) (n + 1) a k v) ∧
      PO M (some t) [a'] p' ∧ (rs (some t)).mea.Step (Hold c rs) p'.mea ∧
      Lw M (upd acts n (some (.thread t, x))) (n + 1) (c.setTop t c.st a') (setR rs (some t) p') W) :
    Res1 M acts n c (c.setTop t c.st a') rs t (.thread t, x) := by
  refine ⟨hN, fun hsc hqk => ?_⟩
  obtain ⟨h2, h3, h4, hkeep, hPO, hmea, hlw⟩ := H hsc hqk
  refine ⟨p', W, by rw [setR_own ho]; exact h2, ?_, ?_, fun _ => ⟨by rw [ht]; simp, by rw [setTop_stk ht]; simp, hmea⟩⟩
  · refine ps_next h ht hev hb h.wf h3 h4 ?_ (Vw.act (ht ▸ h.virt t (by rw [ht]; simp)) hS hw (hown _)) hw rfl ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩ (fun _ => rfl) h.wri ?_ (fun ι y cb g hr' hv hb => ?_) hlw
    · exact (Classical.em M.sep).elim (fun hs => .inr ⟨hs, .refl _ _, .refl _⟩) fun hs => .inl ⟨hs, fun _ => virt_refl _⟩
    · obtain ⟨σ, sts, g1, g2, g3, g4⟩ := h.lin
      refine ⟨σ, sts, g1, fun u => ?_, fun u b hu => ?_, g4⟩
      · rw [g2]; simp only [setR]; split
        · rename_i e; injection e with e; subst e; rw [hr]; rfl
        · rfl
      · simp only [setR] at hu; split at hu
        · subst u; exact g3 (some t) b (by rw [← ho]; exact hu)
        · exact g3 u b hu
    · obtain ⟨u, g1, g2⟩ := busy_keep hs h hr' (fun k v _ hm => hkeep _ _ _ hm) hv hb
      refine ⟨u, g1, ?_⟩
      simp only [setR]; split
      · rename_i e; injection e with e; subst e; rw [hr]; exact g2
      · exact g2
  · rw [setTop_stk ht, ite_eq_left rfl]; exact hPO

/-- 조용한 스텝은 자원 해석을 그대로 둔다 -/
theorem quiet_same {yy : Actor × WAct} {t : Nat} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (ho : owner yy.1 yy.2 = some t) (hq : QuietA yy.2.mem) :
    NoRaceAt (upd acts n (some yy)) n ∧ SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (rs u).o) W ∧
      LenC (upd acts n (some yy)) (n + 1) c.st ∧ DatC (upd acts n (some yy)) (n + 1) c.st ∧
      ∀ a k v, MemIs acts n a k v → MemIs (upd acts n (some yy)) (n + 1) a k v := by
  obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := yy) hs h ho hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hp => .inl hp)
  rw [setR_own rfl] at h2
  exact ⟨h1, h2, h3, h4, fun _ _ _ hm => quiet_mem hq hm⟩

/-- 값도 빚도 그대로이고 멈추지 않는 내부 스텝의 `Lw` -/
theorem lw_sil {t : Nat} {a a' : Activation} {x : WAct} (h : PS M acts n c rs W) (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W)
    (ht : c.stacks t = [a]) (hw : a'.waitx = none) {p' : PR S.A U} (hd : ∀ i ∈ (rs (some t)).r.debt, i ∈ p'.r.debt)
    (hkeep : ∀ a k v, MemIs acts n a k v → MemIs (upd acts n (some (.thread t, x))) (n + 1) a k v) (hq : ∀ l, ¬ QAt l x (.WOKEN l)) :
    Lw M (upd acts n (some (.thread t, x))) (n + 1) (c.setTop t c.st a') (setR rs (some t) p') W := by
  refine lw_keep h.lw hs (fun u hu => by rw [setTop_stk ht, ite_eq_right hu]) (fun b w hb hw' => ?_) (fun _ _ hp => hp) (fun _ _ _ _ k v _ hm => hkeep _ k v hm)
    (fun _ ι hι => ⟨by rw [setTop_stk ht]; simp, hd ι hι⟩) hq
  rw [setTop_stk ht, ite_eq_left rfl] at hb; cases hb; rw [hw] at hw'; cases hw'

/-! ## 스레드가 하나의 꼴로 -/

/-- 살아 있는 스레드의 증명: 시작 함수와 호출을 한 꼴로 -/
structure Live (M : ConcMod I m S U) (a : Activation) (p : PR S.A U) (kp : Prop) (Φ : TR S.A U → state → List instr → Prop) : Prop where
  w1 : a.wait = none
  o : p.o = p.r.own p.S0
  wf : store.wf p.S0
  π : ∀ b k q, p.r.π (b, k) = some q → Shr p.S0 b
  gp : GP M kp Φ p a
  call : ¬ M.sep → a.boot = none → kp
  idle : a.boot ≠ none → p.r.st = .idle
  vals : ∀ r z l, Φ r z l → ∃ us : List val, l = us.map val.to_instr
  back : ∀ (a' : Activation) (p' : PR S.A U), a'.boot = a.boot → p'.w = p.w → a'.wait = none → p'.o = p'.r.own p'.S0 → store.wf p'.S0 →
    (∀ b k q, p'.r.π (b, k) = some q → Shr p'.S0 b) → (a.boot = none ∨ p'.r.st = p.r.st) → GP M kp Φ p' a' → ∀ t, PO M (some t) [a'] p'

theorem Live.dep {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) (hw : a.waitx = none) : sdepth a.instrs ≤ S.depth ∨ Mt S p.r p.c := by
  rcases L.gp with ⟨-, h, -⟩ | ⟨w, h, -⟩
  · exact h
  · rw [hw] at h; cases h

theorem Live.gs {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) (hw : a.waitx = none) : GS S I M.K M.busy kp Φ p (.«%;%» p.S0 a.frame) a.instrs := by
  rcases L.gp with ⟨-, -, h⟩ | ⟨w, h, -⟩
  · exact h
  · rw [hw] at h; cases h

theorem Live.pk {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) {w : Wx} (hw : a.waitx = some w) : Pk M kp Φ p a.frame w := by
  rcases L.gp with ⟨h, -⟩ | ⟨w', h, h'⟩
  · rw [hw] at h; cases h
  · rw [hw] at h; cases h; exact h'

theorem live_of {u : Option Nat} {a : Activation} {p : PR S.A U} (h : PO M u [a] p) : ∃ kp Φ, Live M a p kp Φ := by
  rcases h with ⟨h, -⟩ | ⟨a0, e, h1, h3, h4, h5, h7⟩
  · cases h
  · cases e
    rcases h7 with ⟨b1, b2, b3⟩ | ⟨b1, b3⟩ | ⟨b0, b1, b4, b2, b3⟩
    · refine ⟨_, _, h1, h3, h4, h5, b3, fun _ hn => (by rw [b1] at hn; cases hn), fun _ => b2, fun r z l hl => ⟨[], hl.2.1⟩, ?_⟩
      intro a' p' e1 _ e2 e4 e5 e6 e8 e9 t
      refine .inr ⟨a', rfl, e2, e4, e5, e6, .inl ⟨e1.trans b1, ?_, e9⟩⟩
      rcases e8 with e8 | e8
      · rw [b1] at e8; cases e8
      · exact e8.trans b2
    · refine ⟨_, _, h1, h3, h4, h5, b3, fun hs _ => hs, fun hn => absurd b1 hn, fun r z l hl => ?_, ?_⟩
      · obtain ⟨⟨-, -, -, vs, h, -⟩, -⟩ := hl; exact ⟨vs, h⟩
      · intro a' p' e1 ew e2 e4 e5 e6 e8 e9 t
        exact .inr ⟨a', rfl, e2, e4, e5, e6, .inr (.inl ⟨e1.trans b1, by rw [ew]; exact e9⟩)⟩
    · refine ⟨_, _, h1, h3, h4, h5, b3, fun _ hn => (by rw [b1] at hn; cases hn), fun _ => b2, fun r z l hl => ⟨[], hl.2.1⟩, ?_⟩
      intro a' p' e1 ew e2 e4 e5 e6 e8 e9 t
      refine .inr ⟨a', rfl, e2, e4, e5, e6, .inr (.inr ⟨b0, by rw [ew]; exact e1.trans b1, by rw [ew]; exact b4, ?_, by rw [ew]; exact e9⟩)⟩
      rcases e8 with e8 | e8
      · rw [b1] at e8; cases e8
      · exact e8.trans b2

theorem alive_one {t : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) (c.stacks t) p) (hh : (c.stacks t).head? = some a) : c.stacks t = [a] := by
  rcases hp with ⟨h, -⟩ | ⟨a0, e, -⟩
  · rw [h] at hh; cases hh
  · rw [e] at hh ⊢; cases hh; rfl

variable {eb : EngineBounds}

/-- IL 스텝 -/
theorem res_tau {t : Nat} {a : Activation} {ρ : Snap} {s' f' is' g vs i k} {macts : List Act}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hst : IStep I noHost (mkConfig (withSnap c.st ρ) a.frame a.instrs) (mkConfig s' f' is'))
    (hfoc : focus a.frame a.instrs = some (g, vs, i, k)) (hm : macts = memActs (withSnap c.st ρ) s' g vs (growFailed a.frame a.instrs is') i) :
    Res1 M acts n c (c.setTop t (commit c.st s' macts) { a with frame := f', instrs := is' }) rs t
      (.thread t, ⟨none, some (flopsOf i), pagesOf (commit c.st s' macts), macts⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, hent, hG, f, hf, hsh⟩ := gs_open (L.gs hwx)
  have hV := h.virt t (by rw [ht]; simp)
  rw [ht] at hV
  have real : Fp.wild ∉ fpF a.frame a.instrs → Real I c.st a.frame a.instrs s' f' is' macts := fun hw =>
    ⟨⟨ρ, g, vs, i, k, _, hst, hfoc, hm⟩, hw⟩
  rcases hsh with ⟨-, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1
  · obtain ⟨us, e⟩ := L.vals _ _ _ h2
    rw [e] at hst; useI I, noHost
    exact (no_step_vals (valsOf_map us) hst).elim
  · rw [h1] at hst; useI I, noHost
    exact (no_step_trap hst).elim
  · refine step_plain (kp := kp) (Φ := Φ) hs h ht hwx rfl (real fun hw => (h1.acc _ hw).elim) L.call hent hG L.o L.wf L.π hf h1 ?_
    intro S' p' e1 ew e2 e3 e4 e5 e6 e7
    subst e1
    exact L.back { a with frame := f', instrs := is' } p' rfl ew L.w1 e4 e5 e6 (.inr (by rw [e2])) (.inl ⟨hwx, e7, e3⟩) t
  · refine step_atom (kp := kp) (Φ := Φ) hs h ht hwx rfl (real fun hw => ?_) L.idle hent hG L.o L.wf L.π hf h1 ?_
    · obtain ⟨_, _, _, _, _, -, -, -, -, -, h2, -⟩ := h1; exact h2 _ hw
    intro S' p' e1 ew e3 e4 e5 e6 e7 e8
    subst e1
    exact L.back { a with frame := f', instrs := is' } p' rfl ew L.w1 e4 e5 e6 e8 (.inl ⟨hwx, e7, e3⟩) t
  · obtain ⟨g1, vs1, vs0, x, ao, k1, aty, i1, kk, b, h2, h3, h4, h5, -⟩ := h1
    exact (notify_no_step h2 h4 (shr_snap.2 (hV.shr.1 h5)) hst).elim
  · obtain ⟨g1, vs1, vs0, nt, x, ao, k1, aty, i1, cv, kt, y, cb, κ, h2, h3, h4, h5, -⟩ := h1
    exact (queue_no_step h2 rfl h4 (shr_snap.2 (hV.shr.1 h5)) hst).elim

/-- 스택 고갈 -/
theorem res_exhaust {t : Nat} {a : Activation} {s' f' is'}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hD : S.depth < eb.minDepth)
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hd : eb.minDepth ≤ depth a.instrs + (c.stacks t).length)
    (hst : IStep I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is')) (hlt : depth a.instrs < depth is') :
    Res1 M acts n c (c.setTop t c.st { a with instrs := [.TRAP] }) rs t (.thread t, ⟨none, some 0, pagesOf c.st, []⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp hd
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, hent, hG, f, hf, hsh⟩ := gs_open (L.gs hwx)
  have hV := h.virt t (by rw [ht]; simp)
  rw [ht] at hV
  obtain ⟨hfp, S', hst'⟩ := vw_deep hV h.wf L.wf hst hlt
  rcases hsh with ⟨-, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1
  · obtain ⟨us, e⟩ := L.vals _ _ _ h2
    rw [e] at hst; useI I, noHost
    exact (no_step_vals (valsOf_map us) hst).elim
  · rw [h1] at hst; useI I, noHost
    exact (no_step_trap hst).elim
  · obtain ⟨-, -, hdep, a1, hgood⟩ := h1.next _ _ hst'
    have hMt : Mt S p1.r p1.c := by
      rcases hdep with h2 | h2
      · have := depth_le_sdepth is'
        simp only [List.length_singleton] at hd; omega
      · exact h2
    have hne : ∃ g, f a1 = .node g := by
      cases he : f a1 with
      | leaf => rw [he] at hgood; exact hgood.elim
      | node g => exact ⟨g, rfl⟩
    obtain ⟨g, hg⟩ := hne
    let p' : PR S.A U := ⟨(rs (some t)).r, (rs (some t)).S0, p1.c, p1.T, f a1, (rs (some t)).o, (rs (some t)).w⟩
    have hM' : Mt S p'.r p'.c := by rw [hent.r] at hMt; exact hMt
    obtain ⟨q1, q2, q3, q4, q5⟩ := quiet_same (yy := (.thread t, ⟨none, some 0, pagesOf c.st, []⟩)) hs h rfl quiet_nil
    refine step_sil (a' := { a with instrs := [.TRAP] }) h hs ht rfl rfl p' _ rfl rfl rfl rfl (fun mi ho => ⟨⟨ho.1.1, ho.1.2.1, by simp [ownI]⟩, ho.2⟩) q1 fun _ _ => ⟨q2, q3, q4, q5, ?_, ?_, lw_sil (a' := { a with instrs := [.TRAP] }) (p' := p') h hs ht hwx (fun _ h => h) q5 (fun l => ?_)⟩
    · refine L.back { a with instrs := [.TRAP] } p' rfl rfl L.w1 L.o L.wf L.π (.inr rfl) (.inl ⟨hwx, .inr hM', ?_, fun k hk => ?_⟩) t
      · show Good S I M.K M.busy kp Φ (f a1) _ _ _ _
        rw [hg]; exact .inr (.inl ⟨hM', rfl⟩)
      · have := hM'.1; rw [hk] at this; cases this
    · exact mea_child hent rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) ⟨f, a1, hf, rfl⟩
    · intro hq; have := (find_queue hq).1; cases this
  · exfalso
    obtain ⟨_, _, _, _, _, -, h2, -⟩ := h1
    have hfp' : fpF a.frame a.instrs = [] := hfp
    cases h2 with
    | load h3 | store h3 | rmw h3 | cas h3 =>
      obtain ⟨V, ws, h4, -⟩ := foc_focus _ h3 []
      change foc a.frame [] a.instrs = _ at h4
      unfold fpF at hfp'; rw [h4] at hfp'; cases hfp'
  · obtain ⟨g1, vs1, vs0, x, ao, k1, aty, i1, kk, b, h2, h3, h4, h5, -⟩ := h1
    exact (notify_no_step h2 h4 h5 hst').elim
  · obtain ⟨g1, vs1, vs0, nt, x, ao, k1, aty, i1, cv, kt, y, cb, κ, h2, h3, h4, h5, -⟩ := h1
    exact (queue_no_step h2 rfl h4 h5 hst').elim

/-- 깨우기(경계 밖이면 trap)와 기다리기의 경우를 한데 모은 꼴 -/
theorem live_queue {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) (hwx : a.waitx = none) {g vs i k} (hf : focus a.frame a.instrs = some (g, vs, i, k))
    (hw : ∀ ws, fpP g ws i = [.wild]) : ∃ p1, Entered p p1 ∧ GS S I M.K M.busy kp Φ p1 (.«%;%» p.S0 a.frame) a.instrs ∧ ∃ f, p1.t = .node f ∧
      (NStep S (fun r' z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) p1.c r' z' l') p1.c p1.r (.«%;%» p.S0 a.frame) a.instrs ∨
        WtStep S M.busy (fun r' z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) p1.c r' z' l') p1.c p1.r (.«%;%» p.S0 a.frame) a.instrs) := by
  obtain ⟨p1, hent, hG, hsh⟩ := gs_open (L.gs hwx)
  obtain ⟨f, h1, h2⟩ := shape_wild (z := .«%;%» p.S0 a.frame) hf hw L.vals hsh
  exact ⟨p1, hent, hG, f, h1, h2⟩

theorem live_notify {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) (hwx : a.waitx = none) {g vs x ao k}
    (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k)) :
    ∃ p1, Entered p p1 ∧ GS S I M.K M.busy kp Φ p1 (.«%;%» p.S0 a.frame) a.instrs ∧ ∃ f, p1.t = .node f ∧
      NStep S (fun r' z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) p1.c r' z' l') p1.c p1.r (.«%;%» p.S0 a.frame) a.instrs := by
  obtain ⟨p1, h1, h2, f, h3, h4 | h4⟩ := live_queue L hwx hf (fun _ => rfl)
  · exact ⟨p1, h1, h2, f, h3, h4⟩
  · obtain ⟨g1, vs1, vs0, nt, x', ao', k1, aty, i1, cv, kt, y, cb, κ, h5, -⟩ := h4
    have h5' : focus a.frame a.instrs = _ := h5
    rw [hf] at h5'; cases h5'

theorem live_wait {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) (hwx : a.waitx = none) {g vs nt x ao k}
    (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k)) :
    ∃ p1, Entered p p1 ∧ GS S I M.K M.busy kp Φ p1 (.«%;%» p.S0 a.frame) a.instrs ∧ ∃ f, p1.t = .node f ∧
      WtStep S M.busy (fun r' z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) p1.c r' z' l') p1.c p1.r (.«%;%» p.S0 a.frame) a.instrs := by
  obtain ⟨p1, h1, h2, f, h3, h4 | h4⟩ := live_queue L hwx hf (fun _ => rfl)
  · obtain ⟨g1, vs1, vs0, x', ao', k1, aty, i1, kk, b, h5, -⟩ := h4
    have h5' : focus a.frame a.instrs = _ := h5
    rw [hf] at h5'; cases h5'
  · exact ⟨p1, h1, h2, f, h3, h4⟩

theorem quiet_lenRd (ma v : Nat) : QuietA [lenRd ma v] := fun x hx => by
  simp only [List.mem_singleton] at hx; exact .inl ⟨_, _, hx⟩

theorem len_is {yy : Actor × WAct} (h : PS M acts n c rs W) (hsc : ScAt (upd acts n (some yy)) n) {ma v : Nat} {q : List Act} (hy : yy.2.mem = lenRd ma v :: q) :
    v = (bytesOf c.st ma).length := by
  obtain ⟨e, he, hea⟩ := trace_new (acts := acts) (n := n) (yy := yy)
  refine read_len h.lenC hsc he (b := lenRd ma v) ?_ rfl
  unfold actAt; rw [hea, hy]
  simp [List.find?, lenRd, isQueue, loc?, lenLoc, lenReg]

theorem quiet_len2 {ma v : Nat} {q : Act} (hq : isQueue q = true) : QuietA [lenRd ma v, q] := fun y hy => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr hq

theorem hst_upd {t : Nat} {l : Relaxed.Loc} {v : Option (Actor × WAct)} (h : Asleep acts n t l) : Asleep (upd acts n v) n t l := by
  obtain ⟨i, s, x, h1, h2, h3, h4, h5⟩ := h
  exact ⟨i, s, x, h1, by simp only [upd, show i ≠ n by omega, ite_false]; exact h2, h3, h4, fun q x' hq hq' => by
    simp only [upd, show q ≠ n by omega, ite_false]; exact h5 q x' hq hq'⟩

theorem qthr_upd {v : Option (Actor × WAct)} (h : QThr acts n) : QThr (upd acts n v) n := fun q α x hq ha => by
  simp only [upd, show q ≠ n by omega, ite_false] at ha; exact h q α x hq ha

theorem qat_len {ma v : Nat} {q : Act} {l : Relaxed.Loc} {ev fl pg} (hq : isQueue q = true) (hl : loc? q = some l) : QAt l ⟨ev, fl, pg, [lenRd ma v, q]⟩ q := by
  unfold QAt
  rw [List.find?_cons_of_neg (by simp [lenRd, isQueue]), List.find?_cons_of_pos (by simp [hq, hl])]

theorem qat_mem {l : Relaxed.Loc} {x : WAct} {a : Act} (h : ∀ b ∈ x.mem, b ≠ a) : ¬ QAt l x a := fun hq => h a (find_queue hq).1 rfl

theorem res_notify {t : Nat} {a : Activation} {g vs vs0 x ao k} {aty : numtype} {i kk} {ma v j : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hH : Hst acts n c) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST .I32 kk]) (hma : sharedAddr c.st g x = some ma) (hj : j ≤ numNat .I32 kk) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) }) rs t
      (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v, .NOTIFY (dataLoc ma (numNat aty i + uNval ao.OFFSET)) j (numNat .I32 kk)]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, hent, hG, f, hf1, g1, vs1, vs0', x', ao', k1, aty', i1, kk', b, h2, h3, h4, h5, h6, h7, r', h9, h8⟩ := live_notify L hwx hf
  have h2' : focus a.frame a.instrs = _ := h2
  rw [hf] at h2'; cases h2'
  rw [hv] at h3
  have e := List.append_inj' h3 rfl
  obtain ⟨rfl, e⟩ := e
  cases e
  obtain ⟨h10, -⟩ := sharedAddr_iff.1 hma
  rw [h10] at h4; cases h4
  obtain ⟨hd, a1, hgood⟩ := h8 j hj
  rw [hent.r] at h9
  obtain ⟨d, hr', hsub⟩ : ∃ d, r' = (rs (some t)).r.owe d ∧ ∀ i ∈ d, i ∈ (rs (some t)).r.debt := by
    rcases h9 with rfl | ⟨-, _, _, _, -, -, -, rfl⟩
    · exact ⟨_, rfl, fun _ h => h⟩
    · exact ⟨_, rfl, fun i hi => (List.mem_filter.1 hi).1⟩
  let p' : PR S.A U := ⟨r', (rs (some t)).S0, p1.c, p1.T, f a1, (rs (some t)).o, (rs (some t)).w⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ := quiet_same (yy := (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v, .NOTIFY (dataLoc ma (numNat aty i + uNval ao.OFFSET)) j (numNat .I32 kk)]⟩))
    hs h rfl (quiet_len2 rfl)
  refine step_sil (a' := { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) }) h hs ht rfl rfl p' d hr' rfl rfl rfl (fun mi ho => ⟨⟨ho.1.1, ho.1.2.1, focus_own hf ho.1.2.2 ho.1.2.1 hv (by simp [ownI])⟩, ho.2⟩) q1 fun _ hQ => ⟨q2, q3, q4, q5, ?_, ?_, ?_⟩
  · refine L.back { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) } p' rfl rfl L.w1 (by show (rs (some t)).o = _; rw [L.o]; show _ = r'.own _; rw [hr']; rfl) L.wf
      (by intro b k q hq; exact L.π b k q (by have : r'.π (b, k) = some q := hq; rw [hr'] at this; exact this)) (.inr (by show r'.st = _; rw [hr']; rfl))
      (.inl ⟨hwx, hd, hgood, fun k hk => ?_⟩) t
    obtain ⟨s1, s1', g, s2, s3, s4⟩ := hG.spin k hk
    rw [hent.r] at s1 s1' s3
    subst hr'
    exact ⟨s1, fun i hi => s1' i (hsub i hi), g, s2, s3, .trans (.single ⟨f, a1, hf1, rfl⟩) s4⟩
  · exact mea_child hent rfl rfl (by show r'.hold = _; rw [hent.r, hr']; rfl) ⟨f, a1, hf1, rfl⟩
  · have hal : (c.setTop t c.st { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) }).stacks t ≠ [] := by rw [setTop_stk ht]; simp
    refine lw_step h.lw hs (fun u hu => by rw [setTop_stk ht, ite_eq_right hu]) (fun b w hb hw' => ?_) (fun _ _ hp => hp) (fun ι y cb f0 f1 hr hyl hv0 hv1 hstk hor => ?_)
      (fun ι y cb _ _ hP => .inl (pnd_step hP (qat_mem (by simp [lenRd]))))
    · rw [setTop_stk ht, ite_eq_left rfl] at hb; cases hb
      have hw'' : a.waitx = some w := hw'
      rw [hwx] at hw''; cases hw''
    · rcases hor with h11 | ⟨-, h11⟩
      · exact .inl (cont_uniq (valY_uniq hv1 fun k hk => q5 _ _ _ (hv0 k hk)) h11)
      · rcases h9 with rfl | ⟨hk1, ι0, y0, cb0, k1, k2, k3, rfl⟩
        · exact .inr (.inl ⟨hal, h11⟩)
        · by_cases hι : ι = ι0
          · subst hι
            have hreg := (hs.know (some t) ι (y0, cb0) (by show (rs (some t)).o.know ι = _; rw [L.o]; exact k1)).1
            rw [hr] at hreg; cases hreg
            have hloc : dataLoc y.a y.off = dataLoc ma (numNat aty i + uNval ao.OFFSET) := by rw [k2, k3]
            rw [hloc] at hstk ⊢
            cases j with
            | zero =>
              exfalso
              obtain ⟨u, au, w, -, u2, u3, u4⟩ := hstk
              have hA := hH.slp u au w u2 u3
              rw [u4] at hA
              exact notify_zero hQ (qthr_upd hH.thr) (if_pos rfl) (qat_len rfl rfl) hk1 (hst_upd hA)
            | succ j =>
              exact .inr (.inr ⟨n, j + 1, numNat .I32 kk, _, _, by omega, if_pos rfl, qat_len rfl rfl, by omega, fun q _ _ hq hq' => by omega⟩)
          · exact .inr (.inl ⟨hal, List.mem_filter.2 ⟨h11, by simpa using hι⟩⟩)

theorem res_notifyTrap {t : Nat} {a : Activation} {g vs vs0 x ao k l'} {aty : numtype} {i kk} {ma v : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST .I32 kk]) (hma : sharedAddr c.st g x = some ma)
    (hbad : numNat aty i + uNval ao.OFFSET + 4 > v ∨ (numNat aty i + uNval ao.OFFSET) % 4 ≠ 0) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := l' }) rs t (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨q1, q2, q3, q4, q5⟩ := quiet_same (yy := (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v]⟩)) hs h rfl (quiet_lenRd _ _)
  refine ⟨q1, fun hsc _ => ?_⟩
  exfalso
  obtain ⟨p1, -, -, f, -, g1, vs1, vs0', x', ao', k1, aty', i1, kk', b, h2, h3, h4, h5, h6, h7, -⟩ := live_notify L hwx hf
  have h2' : focus a.frame a.instrs = _ := h2
  rw [hf] at h2'; cases h2'
  rw [hv] at h3
  have e := List.append_inj' h3 rfl
  obtain ⟨rfl, e⟩ := e
  cases e
  obtain ⟨h9, -⟩ := sharedAddr_iff.1 hma
  rw [h9] at h4; cases h4
  have hl := len_is h hsc (ma := ma) (v := v) (q := []) rfl
  have h6' : _ ≤ (bytesOf (rs (some t)).S0 ma).length := h6
  rw [← (h.virt t (by rw [ht]; simp)).len, ← hl] at h6'
  rcases hbad with hb | hb
  · omega
  · exact hb h7

/-! ## 기다리기 -/

theorem res_waitTrap {t : Nat} {a : Activation} {g vs vs0 nt x ao k l'} {aty : numtype} {i cv kt} {ma v : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt]) (hma : sharedAddr c.st g x = some ma)
    (hbad : numNat aty i + uNval ao.OFFSET + «$size» (Inn.to_numtype nt) / 8 > v ∨ (numNat aty i + uNval ao.OFFSET) % («$size» (Inn.to_numtype nt) / 8) ≠ 0) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := l' }) rs t (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨q1, q2, q3, q4, q5⟩ := quiet_same (yy := (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v]⟩)) hs h rfl (quiet_lenRd _ _)
  refine ⟨q1, fun hsc _ => ?_⟩
  exfalso
  obtain ⟨p1, -, -, f, -, g1, vs1, vs0', nt', x', ao', k1, aty', i1, cv', kt', y, cb, κ, h2, h3, h4, h5, h6, h6l, h6b, h7, -⟩ := live_wait L hwx hf
  have h2' : focus a.frame a.instrs = _ := h2
  rw [hf] at h2'; cases h2'
  rw [hv] at h3
  have e := List.append_inj' h3 rfl
  obtain ⟨rfl, e⟩ := e
  cases e
  obtain ⟨h9, -⟩ := sharedAddr_iff.1 hma
  rw [h9] at h4; injection h4 with h4; subst h4
  have hl := len_is h hsc (ma := y.a) (v := v) (q := []) rfl
  have h6' : _ ≤ (bytesOf (rs (some t)).S0 y.a).length := h6b
  rw [← (h.virt t (by rw [ht]; simp)).len, ← hl] at h6'
  rw [h6l, h6] at h6' h7
  rcases hbad with hb | hb
  · omega
  · exact hb h7

theorem size_pos (nt : Inn) : 0 < «$size» (Inn.to_numtype nt) / 8 := by cases nt <;> decide

/-- 기다리는 스텝들의 공통 앞부분 -/
theorem wait_open {t : Nat} {a : Activation} {g vs vs0 nt x ao k} {aty : numtype} {i cv kt} {ma : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) {kp Φ} (L : Live M a (rs (some t)) kp Φ) (hwx : a.waitx = none)
    (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt]) (hma : sharedAddr c.st g x = some ma) :
    ∃ p1 f y cb κ, Entered (rs (some t)) p1 ∧ GS S I M.K M.busy kp Φ p1 (.«%;%» (rs (some t)).S0 a.frame) a.instrs ∧ p1.t = .node f ∧
      ma = y.a ∧ y.off = numNat aty i + uNval ao.OFFSET ∧ y.len = «$size» (Inn.to_numtype nt) / 8 ∧ p1.c = some κ ∧ W.reg κ.ι = some (y, cb) ∧
      (rs (some t)).o.know κ.ι = some (y, cb) ∧ (rs (some t)).r.kn κ.ι = some (y, cb) ∧ (rs (some t)).r.debt = [] ∧
      (∀ f, (∀ i, i < y.len → ((«$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)))[i]?).map byteVal = some (f (y.off + i))) → Cont M.busy κ.ι y f) ∧
      (∀ v, sdepth (k (vs0 ++ [.CONST .I32 v])) ≤ S.depth) ∧
      (∃ a1, Good S I M.K M.busy kp Φ (f a1) p1.c (rs (some t)).r (.«%;%» (rs (some t)).S0 a.frame) (k (vs0 ++ [.CONST .I32 (mkuN 32 1)]))) ∧
      (∃ a1, Good S I M.K M.busy kp Φ (f a1) p1.c ((rs (some t)).r.owe [κ.ι]) (.«%;%» (rs (some t)).S0 a.frame) (k (vs0 ++ [.CONST .I32 (mkuN 32 0)]))) ∧
      (0 ≤ ((«$signed_» 64 (numNat .I64 kt)).getD 0) → ∃ a1, Good S I M.K M.busy kp Φ (f a1) p1.c (rs (some t)).r (.«%;%» (rs (some t)).S0 a.frame) (k (vs0 ++ [.CONST .I32 (mkuN 32 2)]))) := by
  obtain ⟨p1, hent, hG, f, hf1, g1, vs1, vs0', nt', x', ao', k1, aty', i1, cv', kt', y, cb, κ, h2, h3, h4, h5, h6, h6l, h6b, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := live_wait L hwx hf
  have h2' : focus a.frame a.instrs = _ := h2
  rw [hf] at h2'; cases h2'
  rw [hv] at h3
  have e := List.append_inj' h3 rfl
  obtain ⟨rfl, e⟩ := e
  cases e
  obtain ⟨h16, -⟩ := sharedAddr_iff.1 hma
  rw [h16] at h4; injection h4 with h4
  rw [hent.r] at h9 h10 h13 h14 h15
  have hk : (rs (some t)).o.know κ.ι = some (y, cb) := by rw [L.o]; exact h9
  exact ⟨p1, f, y, cb, κ, hent, hG, hf1, h4, h6, h6l, h8, (hs.know (some t) κ.ι (y, cb) hk).1, hk, h9, h10, h11, h12, h13, h14, h15⟩

theorem res_waitNE {t : Nat} {a : Activation} {g vs vs0 nt x ao k} {aty : numtype} {i cv kt} {ma v : Nat} {bs : List byte}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt]) (hma : sharedAddr c.st g x = some ma)
    (hl : bs.length = «$size» (Inn.to_numtype nt) / 8) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 1)]) }) rs t
      (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v, .RD .SEQCST (dataLoc ma (numNat aty i + uNval ao.OFFSET)) (bsv bs) false]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, f, y, cb, κ, hent, hG, hf1, rfl, h6, h6l, h8, hreg, hkn, h9, h10, h11, h12, ⟨a1, h13⟩, -, -⟩ := wait_open hs L hwx hf hv hma
  let p' : PR S.A U := ⟨(rs (some t)).r, (rs (some t)).S0, p1.c, p1.T, f a1, (rs (some t)).o, (rs (some t)).w⟩
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := read_step (yy := (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd y.a v, .RD .SEQCST (dataLoc y.a (numNat aty i + uNval ao.OFFSET)) (bsv bs) false]⟩))
    (t := t) hs h.lenC h.datC rfl (y := y) (bs := bs) ⟨y.a, v, [], by rw [h6], fun _ h => by cases h⟩ (by rw [h6l, hl]) (by rw [h6l]; exact size_pos nt) hreg hkn
  refine step_sil (a' := { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 1)]) }) h hs ht rfl rfl p' _ rfl rfl rfl rfl (fun mi ho => ⟨⟨ho.1.1, ho.1.2.1, focus_own hf ho.1.2.2 ho.1.2.1 hv (by simp [ownI])⟩, ho.2⟩) q1 fun _ hQ =>
    ⟨q2, q3, q4, q5, ?_, ?_, lw_sil (a' := { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 1)]) }) (p' := p') h hs ht hwx (fun _ h => h) q5 (fun l => qat_mem (by simp [lenRd]))⟩
  · refine L.back { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 1)]) } p' rfl rfl L.w1 L.o L.wf L.π (.inr rfl) (.inl ⟨hwx, .inl (h12 _), h13, fun k hk => ?_⟩) t
    obtain ⟨s1, s1', g, s2, s3, s4⟩ := hG.spin k hk
    rw [hent.r] at s1 s1' s3
    exact ⟨s1, s1', g, s2, s3, .trans (.single ⟨f, a1, hf1, rfl⟩) s4⟩
  · exact mea_child hent rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) ⟨f, a1, hf1, rfl⟩

/-- **잠들기**: 읽은 값이 기대한 값이므로 다툼 표시가 서 있다. 누군가 쥐고 있다. -/
theorem res_waitSuspend {t : Nat} {a : Activation} {g vs vs0 nt x ao k} {aty : numtype} {i cv kt} {ma v : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = none) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt]) (hma : sharedAddr c.st g x = some ma) :
    Res1 M acts n c (c.setTop t c.st { a with waitx := some (dataLoc ma (numNat aty i + uNval ao.OFFSET), ((«$signed_» 64 (numNat .I64 kt)).getD 0), fun r => k (vs0 ++ r)) }) rs t
      (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v, .RD .SEQCST (dataLoc ma (numNat aty i + uNval ao.OFFSET))
        (bsv («$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)))) false,
        .WAIT (dataLoc ma (numNat aty i + uNval ao.OFFSET)) ((«$signed_» 64 (numNat .I64 kt)).getD 0)]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, f, y, cb, κ, hent, hG, hf1, rfl, h6, h6l, h8, hreg, hkn, h9, h10, h11, h12, -, h14, h15⟩ := wait_open hs L hwx hf hv hma
  let p' : PR S.A U := ⟨(rs (some t)).r, (rs (some t)).S0, p1.c, p1.T, p1.t, (rs (some t)).o, (rs (some t)).w⟩
  have hpos : 0 < y.len := by rw [h6l]; exact size_pos nt
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := read_step (yy := (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd y.a v, .RD .SEQCST (dataLoc y.a (numNat aty i + uNval ao.OFFSET))
        (bsv («$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)))) false,
        .WAIT (dataLoc y.a (numNat aty i + uNval ao.OFFSET)) ((«$signed_» 64 (numNat .I64 kt)).getD 0)]⟩))
    (t := t) hs h.lenC h.datC rfl (y := y) (bs := «$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)))
    ⟨y.a, v, _, by rw [h6], fun _ h => by rw [List.mem_singleton.1 h]; rfl⟩ (by rw [h6l]; exact ibytes_length _ _) hpos hreg hkn
  refine step_sil (a' := { a with waitx := some (dataLoc y.a (numNat aty i + uNval ao.OFFSET), ((«$signed_» 64 (numNat .I64 kt)).getD 0), fun r => k (vs0 ++ r)) }) h hs ht rfl rfl p' _ rfl rfl rfl rfl (fun mi ho => ⟨ho.1, fun w hw v => by cases hw; exact focus_own hf ho.1.2.2 ho.1.2.1 hv (by simp [ownI])⟩) q1 fun hsc hQ => ?_
  obtain ⟨f0, hv0, -, hbs⟩ := q6 hsc
  have hC := h11 f0 hbs
  obtain ⟨s1, s1', g', s2, s3, s4⟩ := hG.spin κ h8
  rw [hent.r] at s1 s1' s3
  refine ⟨q2, q3, q4, q5, ?_, ?_, ?_⟩
  · exact L.back { a with waitx := some (dataLoc y.a (numNat aty i + uNval ao.OFFSET), ((«$signed_» 64 (numNat .I64 kt)).getD 0), fun r => k (vs0 ++ r)) } p' rfl rfl L.w1 L.o L.wf L.π (.inr rfl)
      (.inr ⟨(dataLoc y.a (numNat aty i + uNval ao.OFFSET), ((«$signed_» 64 (numNat .I64 kt)).getD 0), fun r => k (vs0 ++ r)), rfl, κ, y, cb, f, h8, h9, hpos, by rw [h6], h10, ⟨s1, g', s2, s3, s4⟩, hf1, h12, h14, h15⟩) t
  · exact mea_back hent h8 rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) (h.bsy _ y cb f0 hreg hv0 (cont_busy hC))
  · refine lw_step h.lw hs (fun u hu => by rw [setTop_stk ht, ite_eq_right hu]) (fun b w hb hw' => ?_) (fun _ _ hp => hp) (fun ι y' cb' f0' f1 hr hyl hv0' hv1 hstk hor => ?_)
      (fun ι y cb _ _ hP => .inl (pnd_step hP (qat_mem (by simp [lenRd]))))
    · rw [setTop_stk ht, ite_eq_left rfl] at hb; cases hb; cases hw'
      exact ⟨κ, y, cb, h8, hreg, hpos, by rw [h6], fun f1 hf1 => cont_uniq (valY_uniq hf1 fun k hk => q5 _ _ _ (hv0 k hk)) hC⟩
    · rcases hor with h11 | ⟨-, h11⟩
      · exact .inl (cont_uniq (valY_uniq hv1 fun k hk => q5 _ _ _ (hv0' k hk)) h11)
      · rw [h10] at h11; cases h11

/-- 잠에서 깨는 스텝의 공통 꼴 -/
theorem res_wake {t : Nat} {a : Activation} {l tm k} {q : Act} {v : Nat} {d : Nat → List Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = some (l, tm, k)) (hq : isQueue q = true)
    (hd : ∀ ι, ∀ i ∈ d ι, i = ι)
    (hG : ∀ {kp Φ} {f : TX S.A U → Tr (TX S.A U)} {κ : Cls}, (rs (some t)).c = some κ → (rs (some t)).r.debt = [] →
      (∃ a1, Good S I M.K M.busy kp Φ (f a1) (rs (some t)).c ((rs (some t)).r.owe [κ.ι]) (.«%;%» (rs (some t)).S0 a.frame) (k [.CONST .I32 (mkuN 32 0)])) →
      (0 ≤ tm → ∃ a1, Good S I M.K M.busy kp Φ (f a1) (rs (some t)).c (rs (some t)).r (.«%;%» (rs (some t)).S0 a.frame) (k [.CONST .I32 (mkuN 32 2)])) →
      ∃ a1, Good S I M.K M.busy kp Φ (f a1) (rs (some t)).c ((rs (some t)).r.owe (d κ.ι)) (.«%;%» (rs (some t)).S0 a.frame) (k [.CONST .I32 (mkuN 32 v)]))
    (hwk : ∀ l', QAt l' ⟨none, none, pagesOf c.st, [q]⟩ (.WOKEN l') → l' = l ∧ ∀ ι, ι ∈ d ι) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := k [.CONST .I32 (mkuN 32 v)], waitx := none }) rs t (.thread t, ⟨none, none, pagesOf c.st, [q]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨κ, y, cb, f, w1, w2, w3, w4, w5, ⟨s1, g', s2, s3, s4⟩, w6, w7, w8, w9⟩ := L.pk hwx
  obtain ⟨a1, hgood⟩ := hG w1 w5 w8 w9
  let p' : PR S.A U := ⟨(rs (some t)).r.owe (d κ.ι), (rs (some t)).S0, (rs (some t)).c, (rs (some t)).T, f a1, (rs (some t)).o, (rs (some t)).w⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ := quiet_same (yy := (.thread t, ⟨none, none, pagesOf c.st, [q]⟩)) hs h rfl (fun _ h => by rw [List.mem_singleton.1 h]; exact .inr hq)
  have hreg := (hs.know (some t) κ.ι (y, cb) (by show (rs (some t)).o.know _ = _; rw [L.o]; exact w2)).1
  refine step_sil (a' := { a with instrs := k [.CONST .I32 (mkuN 32 v)], waitx := none }) h hs ht rfl rfl p' _ rfl rfl rfl rfl (fun mi ho => ⟨⟨ho.1.1, ho.1.2.1, ho.2 _ hwx _⟩, fun w hw => by cases hw⟩) q1 fun _ hQ => ⟨q2, q3, q4, q5, ?_, ?_, ?_⟩
  · refine L.back { a with instrs := k [.CONST .I32 (mkuN 32 v)], waitx := none } p' rfl rfl L.w1 L.o L.wf L.π (.inr rfl) (.inl ⟨rfl, .inl (w7 _), hgood, fun k' hk => ?_⟩) t
    have hk' : (rs (some t)).c = some k' := hk
    rw [w1] at hk'; cases hk'
    exact ⟨s1, hd _, g', s2, s3, .trans (.single ⟨f, a1, w6, rfl⟩) s4⟩
  · exact mea_child (p' := rs (some t)) ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩ rfl rfl rfl ⟨f, a1, w6, rfl⟩
  · refine lw_step h.lw hs (fun u hu => by rw [setTop_stk ht, ite_eq_right hu]) (fun b w hb hw' => ?_) (fun _ _ hp => hp) (fun ι y' cb' f0' f1 hr hyl hv0' hv1 hstk hor => ?_)
      (fun ι y' cb' hr hy' hP => ?_)
    · rw [setTop_stk ht, ite_eq_left rfl] at hb; cases hb; cases hw'
    · rcases hor with h11 | ⟨-, h11⟩
      · exact .inl (cont_uniq (valY_uniq hv1 fun k hk => q5 _ _ _ (hv0' k hk)) h11)
      · rw [w5] at h11; cases h11
    · by_cases hw : QAt (dataLoc y'.a y'.off) ⟨none, none, pagesOf c.st, [q]⟩ (.WOKEN (dataLoc y'.a y'.off))
      · obtain ⟨e, hι⟩ := hwk _ hw
        have w4' : l = dataLoc y.a y.off := w4
        rw [w4'] at e
        have ea : y'.a = y.a := by have := congrArg (fun l => l.reg.addr) e; simpa [dataLoc] using this
        have eo : y'.off = y.off := congrArg (fun l => l.off) e
        have := ps_reg_uniq h hreg hr ea ⟨y.off, ⟨Nat.le_refl _, by omega⟩, ⟨by omega, by omega⟩⟩
        subst this
        exact .inr ⟨by rw [setTop_stk ht]; simp, hι _⟩
      · exact .inl (pnd_step hP hw)

theorem res_woken {t : Nat} {a : Activation} {l tm k}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = some (l, tm, k)) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := k [.CONST .I32 (mkuN 32 0)], waitx := none }) rs t (.thread t, ⟨none, none, pagesOf c.st, [.WOKEN l]⟩) :=
  res_wake (d := fun ι => [ι]) hs h hp hh hwx rfl (fun _ _ h => List.mem_singleton.1 h) (fun _ _ h _ => h) (fun l' hq => by
    have := List.mem_singleton.1 (find_queue hq).1
    injection this with this; exact ⟨this, fun _ => .head _⟩)

theorem res_timeout {t : Nat} {a : Activation} {l tm k}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hwx : a.waitx = some (l, tm, k)) (htm : 0 ≤ tm) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := k [.CONST .I32 (mkuN 32 2)], waitx := none }) rs t (.thread t, ⟨none, none, pagesOf c.st, [.TIMEOUT l]⟩) :=
  res_wake (d := fun _ => []) hs h hp hh hwx rfl (fun _ _ h => by cases h) (fun _ hd _ h => by
    obtain ⟨a1, h⟩ := h htm
    refine ⟨a1, ?_⟩
    have e : (rs (some t)).r.owe [] = (rs (some t)).r := by unfold TR.owe; rw [← hd]
    rw [e]; exact h) (fun l' hq => by
    have := List.mem_singleton.1 (find_queue hq).1
    cases this)

end
end Jeongbon.Logic.Conc
