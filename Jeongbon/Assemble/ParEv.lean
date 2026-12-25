import Jeongbon.Assemble.ParTau

/-!
# 여러 스레드 조립: 바깥에 보이는 스텝 (무신뢰, design.md 8.6)

인스턴스화, 시작 함수의 끝(불변식을 만든다), 호출, 반환, trap, 종료.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}
  {acts : Nat → Option (Actor × WAct)} {n : Nat} {c : Cfg} {rs : Option Nat → PR S.A U} {W : Conc.World (GG S.A U)}

theorem hist_ev {yy : Actor × WAct} {ev : Ev} (h : yy.2.ev = some ev) : history (upd acts n (some yy)) (n + 1) = history acts n ++ [ev] := by
  rw [history_upd, h]; rfl

theorem setR_st {t : Nat} {p' : PR S.A U} {sts sts' : Nat → CallSt} (h : ∀ u, sts u = (rs (some u)).r.st) (h' : ∀ u, sts' u = if u = t then p'.r.st else sts u) :
    ∀ u, sts' u = (setR rs (some t) p' (some u)).r.st := by
  intro u; rw [h']; simp only [setR]
  by_cases hu : u = t
  · subst hu; simp
  · have hne : some u ≠ some t := fun e => hu (by injection e)
    simp only [hu, hne, ite_false]; exact h u

theorem nil_noq {yy : Actor × WAct} (h : yy.2.mem = []) (l : Relaxed.Loc) : ¬ QAt l yy.2 (.WOKEN l) := fun hq => by
  have := (find_queue hq).1; rw [h] at this; cases this

theorem hp_none (S : store) : hp (fun _ => none) S = (RA.unit : SHeap) := by funext c; rfl

/-- 칸을 버린다 -/
theorem upd_sub {h h' : SHeap} (H : ∀ c, h' c = h c ∨ h' c = .none) : Upd h h' := fun f hf c => by
  have hc := hf c
  show RA.valid (h' c ⊙ f c)
  rcases H c with e | e
  · rw [e]; exact hc
  · rw [e]; exact RA.valid_op_right _ _ hc

theorem hp_sub {π π' : Perm} (V : store) (H : ∀ c q, π c = some q → π' c = some q) (c : Nat × Nat) : hp π V c = hp π' V c ∨ hp π V c = .none := by
  unfold hp
  cases h : π c with
  | none => exact .inr rfl
  | some q => rw [H c q h]; exact .inl rfl

theorem last_new {yy : Actor × WAct} {t : Nat} (ho : owner yy.1 yy.2 = some t) : LastOf (upd acts n (some yy)) (n + 1) (some t) n :=
  ⟨by omega, ⟨yy, by simp [upd], ho⟩, fun p' h1 h2 => by omega⟩

/-- 앞선 바깥 사건은 새 호출에 이른다 -/
theorem hbTo_ext {x : WAct} {h0 e : Nat} (he : e < n) (hx : ∃ y, acts e = some y ∧ y.2.ev.isSome) : HbTo (upd acts n (some (.host h0, x))) (n + 1) e n := fun acts' hag _ => by
  obtain ⟨y, h1, h2⟩ := hx
  refine .single (.ext (x := y) (h := h0) (y := x) he ?_ ?_ h2)
  · rw [hag _ (by omega)]; simp only [upd, show e ≠ n by omega, ite_false]; exact h1
  · rw [hag n (by omega)]; simp [upd]

/-- 새 호출이나 새 인스턴스가 맡겨 둔 몫을 찾는다 -/
theorem siw_take {x : WAct} {h0 t : Nat} (ho : owner (.host h0) x = some t) {p0 p' : PR S.A U} {ι : Nat} (hr : W.reg ι = none)
    (hs : SIw (WSof M.K) (upd acts n (some (.host h0, x))) (n + 1) (fun u => (setR rs (some t) p0 u).o) W) (h1 : p0.o.heap = RA.unit) (h2 : p0.o.ghost = RA.unit)
    (hin : W.ri ι = RA.unit ∨ ∃ e, W.anc ι = some e) (hanc : ∀ ι e, W.anc ι = some e → e < n ∧ ∃ x, acts e = some x ∧ x.2.ev.isSome)
    (hp' : p'.o = ⟨W.ri ι, p0.o.know, W.gi ι⟩) :
    SIw (WSof M.K) (upd acts n (some (.host h0, x))) (n + 1) (fun u => (setR rs (some t) p' u).o) (W.put ι RA.unit RA.unit none) := by
  have e0 : (setR rs (some t) p0 (some t)).o = p0.o := by simp only [setR, ite_true]
  have := siw_pool hs (last_new (yy := (.host h0, x)) ho) hr (h' := W.ri ι) (ri := RA.unit) (g' := W.gi ι) (gi := RA.unit) (e' := none)
    (by show Upd (OwnR.heap (setR rs (some t) p0 (some t)).o ⊙ _) _; rw [e0, h1, RA.op_unit, RA.unit_op]; exact .refl _) (by show Upd (OwnR.ghost (setR rs (some t) p0 (some t)).o ⊙ _) _; rw [e0, h2, RA.op_unit, RA.unit_op]; exact .refl _)
    (fun a k q v h => ⟨q, .inr h⟩) (fun a k q v h => by cases h) (hin.imp id fun ⟨e, he⟩ => ⟨e, he, .inr (hbTo_ext (hanc ι e he).1 (hanc ι e he).2)⟩) (.inl rfl)
    (wsOf_put hs.ws hr)
  rw [own_setR] at this ⊢
  rw [setR_setR] at this
  simp only [setR, ite_true] at this
  rw [hp']; exact this

/-- 끝난 스레드가 제 몫을 맡긴다 -/
theorem siw_give {yy : Actor × WAct} {t : Nat} (ho : owner yy.1 yy.2 = some t) {p0 p' : PR S.A U} {ι : Nat} (hr : W.reg ι = none)
    (hs : SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p0 u).o) W) (hi : W.ri ι = RA.unit) (hg : W.gi ι = RA.unit)
    {h' ri : SHeap} {g' gi : GG S.A U} (hh : Upd p0.o.heap (h' ⊙ ri)) (hgh : Upd p0.o.ghost (g' ⊙ gi))
    (hf1 : ∀ c, h' c = p0.o.heap c ∨ h' c = .none) (hf2 : ∀ c, ri c = p0.o.heap c ∨ ri c = .none) (hp' : p'.o = ⟨h', p0.o.know, g'⟩) :
    SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) (W.put ι ri gi (some n)) := by
  have e0 : (setR rs (some t) p0 (some t)).o = p0.o := by simp only [setR, ite_true]
  have := siw_pool hs (last_new ho) hr (h' := h') (ri := ri) (g' := g') (gi := gi) (e' := some n)
    (by show Upd (OwnR.heap (setR rs (some t) p0 (some t)).o ⊙ _) _; rw [e0, hi, RA.op_unit]; exact hh) (by show Upd (OwnR.ghost (setR rs (some t) p0 (some t)).o ⊙ _) _; rw [e0, hg, RA.op_unit]; exact hgh)
    (fun a k q v h => ⟨q, .inl (by show OwnR.heap (setR rs (some t) p0 (some t)).o (a, k) = _; rw [e0]; rcases hf1 (a, k) with e | e <;> rw [e] at h; · exact h
                                   · cases h)⟩)
    (fun a k q v h => ⟨q, .inl (by show OwnR.heap (setR rs (some t) p0 (some t)).o (a, k) = _; rw [e0]; rcases hf2 (a, k) with e | e <;> rw [e] at h; · exact h
                                   · cases h)⟩) (.inl hi) (.inr rfl) (wsOf_put hs.ws hr)
  rw [own_setR] at this ⊢
  rw [setR_setR] at this
  simp only [setR, ite_true] at this
  rw [hp']; exact this

/-- 자리를 바꾼 뒤의 닻 -/
theorem anc_put {f : Nat → Option Nat} {ι : Nat} {e : Option Nat} (h : ∀ ι e, f ι = some e → e < n ∧ ∃ x, acts e = some x ∧ x.2.ev.isSome)
    (he : ∀ k, e = some k → k < n ∧ ∃ x, acts k = some x ∧ x.2.ev.isSome) : ∀ ι' k, upd f ι e ι' = some k → k < n ∧ ∃ x, acts k = some x ∧ x.2.ev.isSome := fun ι' k hk => by
  simp only [upd] at hk; split at hk
  · exact he k hk
  · exact h ι' k hk

/-- 맡긴 몫의 모양 -/
theorem kept_put {i : Nat} {mi : moduleinst} {r : TR S.A U} {V : store} (hB : M.Base mi V) (hk : Keeps S U (M.Rest mi) r V) (hsh : ∀ a k q, r.π (a, k) = some q → Shr V a) :
    ∃ ri g, Kept M (W.put (M.pl i) ri (.none, g) (some n)) i mi V ∧ (∀ c, ri c = hp r.π V c ∨ ri c = .none) ∧ Upd r.g g := by
  obtain ⟨π, g, h1, h2, h3⟩ := hk
  refine ⟨hp π V, g, ⟨hB, π, g, h1, fun a k q h => hsh a k q (h2 _ _ h), ?_, ?_, .inr ⟨n, ?_⟩⟩, hp_sub V h2, h3⟩ <;> simp [World.put, upd]

/-- 끝난 스레드가 쉬는 인스턴스의 몫을 맡긴다 -/
theorem give_back {yy : Actor × WAct} {t : Nat} (ho : owner yy.1 yy.2 = some t) {p' : PR S.A U}
    (hreg : ∀ i, W.reg (M.pl i) = none) {i : Nat} (hi : W.ri (M.pl i) = RA.unit ∧ W.gi (M.pl i) = RA.unit)
    (hs : SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) W) {mi : moduleinst} {r : TR S.A U} {V : store}
    (hro : p'.o.heap = hp r.π V ∧ p'.o.ghost = (tokG r.tok, r.g)) (hwri : ∀ ι a k q v, W.ri ι (a, k) = .own q v → Shr A a ∧ v < 256) (hwf : store.wf V)
    (hA : ∀ a, Shr V a → Shr A a) (hB : M.Base mi V) (hk : Keeps S U (M.Rest mi) r V) (hsh : ∀ a k q, r.π (a, k) = some q → Shr V a) :
    ∃ W', SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) { p' with o := ⟨RA.unit, p'.o.know, RA.unit⟩ } u).o) W' ∧
      Kept M W' i mi V ∧ W'.reg = W.reg ∧ (∀ j, j ≠ i → SameP M W W' j) ∧ (∀ ι a k q v, W'.ri ι (a, k) = .own q v → Shr A a ∧ v < 256) ∧
      (∀ ι b, (W'.gi ι).1 = .some b → (W.gi ι).1 = .some b) ∧ ∀ ι e, W'.anc ι = some e → W.anc ι = some e ∨ e = n := by
  obtain ⟨ri, g, k1, k2, k3⟩ := kept_put (W := W) (n := n) (i := i) hB hk hsh
  refine ⟨_, siw_give ho (hreg i) hs hi.1 hi.2 (h' := RA.unit) (ri := ri) (g' := RA.unit) (gi := (.none, g)) (by rw [RA.unit_op, hro.1]; exact upd_sub k2) ?_
    (fun c => .inr rfl) (by rw [hro.1]; exact k2) rfl, k1, rfl, fun j hj => same_put hj, fun ι a k q v hq => ?_, fun ι b hb => ?_, fun ι e he => ?_⟩
  · rw [RA.unit_op, hro.2]
    exact fun f hf => ⟨RA.valid_op_right _ _ hf.1, k3 f.2 hf.2⟩
  · simp only [World.put, upd] at hq; split at hq
    · rcases k2 (a, k) with e | e
      · rw [e] at hq; obtain ⟨h6, h7⟩ := hp_own hq; exact ⟨hA a (hsh a k q h6), bval_lt256 hwf h7⟩
      · rw [e] at hq; cases hq
    · exact hwri ι a k q v hq
  · simp only [World.put, upd] at hb; split at hb
    · cases hb
    · exact hb
  · simp only [World.put, upd] at he; split at he
    · cases he; exact .inr rfl
    · exact .inl he

/-- 호출이 끝났다: 스택이 비고 쉰다 -/
theorem ps_pop {yy : Actor × WAct} {t : Nat} {a : Activation} {c' : Cfg} {ev : Ev} {p' : PR S.A U} {W' : Conc.World (GG S.A U)}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hb : a.boot = none)
    (hev : yy.2.ev = some ev) (hq : QuietA yy.2.mem) (hnw : ∀ l, ¬ QAt l yy.2 (.WOKEN l))
    (h1 : c'.mdl = c.mdl) (h2 : c'.hostName = c.hostName) (h3 : c'.st = c.st) (h4 : c'.insts = c.insts) (h5 : c'.stacks = upd c.stacks t [])
    (hLC : LenC (upd acts n (some yy)) (n + 1) c.st) (hDC : DatC (upd acts n (some yy)) (n + 1) c.st)
    (hw : p'.w = (rs (some t)).w) (hreg : W'.reg = W.reg) (hwri : ∀ ι a k q v, W'.ri ι (a, k) = .own q v → Shr c.st a ∧ v < 256)
    (hgi : ∀ ι b, (W'.gi ι).1 = .some b → (W.gi ι).1 = .some b) (hanc : ∀ ι e, W'.anc ι = some e → W.anc ι = some e ∨ e = n)
    (hni : instCount [ev] = 0) (hnc : ∀ u, u ≠ t → ∀ j nm args, ev ≠ .call u j nm args)
    (hsep : M.sep → store.wf (rs (some t)).S0 ∧ (∀ j, j ≠ (rs (some t)).w.1 → SameP M W W' j) ∧
      (¬ Crashed (history acts n ++ [ev]) (rs (some t)).w.1 → Kept M W' (rs (some t)).w.1 (rs (some t)).w.2 (rs (some t)).S0))
    (hold : (rs (some t)).r.hold = []) (hdebt : (rs (some t)).r.debt = []) (ho : ∀ b, p'.o.ghost.1 = .some b → (rs (some t)).o.ghost.1 = .some b)
    (hlin : ∀ σ sts, LinRun S (history acts n) σ sts → sts t = (rs (some t)).r.st → LinRun S (history acts n ++ [ev]) σ (upd sts t p'.r.st)) :
    PS M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W' := by
  have hh := hist_ev (acts := acts) (n := n) hev
  refine ⟨h1.trans h.mdl, h2.trans h.hn, h3 ▸ h.wf, h3 ▸ hLC, h3 ▸ hDC, fun u hu => ?_, h3 ▸ hwri, ?_, fun ι y cb f hr hv hbz => ?_,
    lw_keep h.lw hs (fun u hu => by rw [h5]; simp only [upd, hu, ite_false]) (fun b w hb' _ => by rw [h5] at hb'; simp [upd] at hb') (fun _ _ hp => by rw [hreg]; exact hp)
      (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun _ ι hι => by rw [hdebt] at hι; cases hι) hnw, ?_, ?_,
    by rw [hh, h4]; have := h.cnt; unfold instCount at this hni ⊢; rw [List.countP_append, this, hni]; rfl, fun ι e he => ?_⟩
  · rw [h5] at hu; simp only [upd] at hu
    by_cases hut : u = t
    · subst hut; simp at hu
    · have hne : some u ≠ some t := fun e => hut (by injection e)
      simp only [hut, ite_false] at hu
      simp only [setR, hne, ite_false]; rw [h3, h5]; simp only [upd, hut, ite_false]; exact h.virt u hu
  · obtain ⟨σ, sts, g1, g2, g3, g4⟩ := h.lin
    refine ⟨σ, upd sts t p'.r.st, by rw [hh]; exact hlin σ sts g1 (g2 t), setR_st g2 (fun u => rfl), fun u b hu => ?_, fun ι b hb => g4 ι b (hgi ι b hb)⟩
    simp only [setR] at hu; split at hu
    · subst u; exact g3 (some t) b (ho b hu)
    · exact g3 u b hu
  · obtain ⟨u, g1, g2⟩ := quiet_busy hs h hq (by rw [← hreg]; exact hr) hv hbz
    have hut : u ≠ t := fun e => by subst e; rw [hold] at g2; cases g2
    have hne : some u ≠ some t := fun e => hut (by injection e)
    exact ⟨u, by rw [h5]; simp only [upd, hut, ite_false]; exact g1, by simp only [setR, hne, ite_false]; exact g2⟩
  · obtain ⟨L, hL⟩ := h.fin
    refine ⟨L, fun u hu => hL u ?_⟩
    rw [h5] at hu; simp only [upd] at hu; split at hu
    · simp at hu
    · exact hu
  · rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, -, -, g5, -⟩ | ⟨cb, ⟨xs, g4⟩, g6, ⟨x, g7, g7'⟩, g8, g9⟩
    · rw [g3 t] at ht; cases ht
    · have : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
      subst this; rw [ht] at g1; cases g1; rw [hb] at g2; cases g2
    · refine .ready cb ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ (by omega)
        ⟨x, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ (by rw [hreg]; exact g8) ?_
      rcases g9 with ⟨hs', k1, k2, k3⟩ | ⟨hs', k⟩
      · refine .inl ⟨hs', by rw [h4]; exact k1, fun u b hu => ?_, h3 ▸ k3⟩
        rw [h5] at hu; simp only [upd] at hu; split at hu
        · cases hu
        · exact k2 u b hu
      · obtain ⟨hn, -⟩ | ⟨-, hVs, hOw⟩ := h.virt t (by rw [ht]; simp)
        · exact absurd hs' hn
        obtain ⟨is, k4, k5, ⟨-, k6, -⟩ | ⟨k6, -⟩⟩ := k.act t a ht
        · refine .inr ⟨hs', sp_rest k ht hw hVs (hsep hs').1 (hOw a ht).1.1 (by rw [hh]; exact (hsep hs').2.2) (hsep hs').2.1 (.inr ⟨ev, hh, hnc⟩) h3 (fun u => by rw [h5]; rfl) fun i => ?_⟩
          rw [h4]; split
          · rename_i e; rw [e, k4, ← k6]; rfl
          · rfl
        · rw [hb] at k6; cases k6
  · rcases hanc ι e he with h1 | rfl
    · exact anc_step h.anc ι e h1
    · exact ⟨by omega, yy, by simp [upd], by rw [hev]; rfl⟩

theorem po_call {t : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) [a] p) (hb : a.boot = none) (hwx : a.waitx = none) :
    GS S I M.K M.busy (¬ M.sep) (RPost M p.w.2) p (.«%;%» p.S0 a.frame) a.instrs := by
  rcases hp with ⟨h, -⟩ | ⟨a0, e, -, -, -, -, h7⟩
  · cases h
  · cases e
    rcases h7 with ⟨b1, -⟩ | ⟨-, b3⟩ | ⟨-, b1, -⟩
    · rw [hb] at b1; cases b1
    · rcases b3 with ⟨-, -, b3⟩ | ⟨w, b3, -⟩
      · exact b3
      · rw [hwx] at b3; cases b3
    · rw [hb] at b1; cases b1

theorem po_boot {t i : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) [a] p) (hb : a.boot = some i) (hwx : a.waitx = none) :
    p.o = p.r.own p.S0 ∧ store.wf p.S0 ∧ (∀ b k q, p.r.π (b, k) = some q → Shr p.S0 b) ∧ p.r.st = .idle ∧
      ((i = 0 ∧ GS S I M.K M.busy False (BPost M) p (.«%;%» p.S0 a.frame) a.instrs) ∨
       (M.sep ∧ i = p.w.1 ∧ i ≠ 0 ∧ GS S I M.K M.busy False (IPost M p.w.2) p (.«%;%» p.S0 a.frame) a.instrs)) := by
  rcases hp with ⟨h, -⟩ | ⟨a0, e, -, h3, h4, h5, h7⟩
  · cases h
  · cases e
    rcases h7 with ⟨b1, b2, b3⟩ | ⟨b1, -⟩ | ⟨b0, b1, b4, b2, b3⟩
    · rw [hb] at b1; cases b1
      rcases b3 with ⟨-, -, b3⟩ | ⟨w, b3, -⟩
      · exact ⟨h3, h4, h5, b2, .inl ⟨rfl, b3⟩⟩
      · rw [hwx] at b3; cases b3
    · rw [hb] at b1; cases b1
    · rw [hb] at b1; cases b1
      rcases b3 with ⟨-, -, b3⟩ | ⟨w, b3, -⟩
      · exact ⟨h3, h4, h5, b2, .inr ⟨b0, rfl, b4, b3⟩⟩
      · rw [hwx] at b3; cases b3

/-- 결과 -/
def Res2 (M : ConcMod I m S U) (acts : Nat → Option (Actor × WAct)) (n : Nat) (c' : Cfg) (rs : Option Nat → PR S.A U) (t : Nat) (yy : Actor × WAct) : Prop :=
  NoRaceAt (upd acts n (some yy)) n ∧ (ScAt (upd acts n (some yy)) n → ∃ p' W', SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) W' ∧
    PS M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W' ∧ PO M (some t) (c'.stacks t) p')

theorem mkIdle (p : PR S.A U) : ∃ p' : PR S.A U, p'.o = p.o ∧ p'.r.st = .idle ∧ p'.r.hold = [] ∧ p'.w = p.w :=
  ⟨{ p with r := { p.r with st := .idle, hold := [] } }, rfl, rfl, rfl, rfl⟩

theorem SameP.rfl {i : Nat} : SameP M W W i := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩

/-- 도는 호출이 있으면 준비된 뒤다 -/
theorem ready_run {t : Nat} {a : Activation} (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hb : a.boot = none) :
    ∃ cb, (∀ ι p, W.reg ι = some p ↔ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, cb)) ∧ RdyC M (history acts n) c rs W := by
  rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, -, -, g5, -⟩ | ⟨cb, -, -, -, g8, g9⟩
  · rw [g3 t] at ht; cases ht
  · have : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
    subst this; rw [ht] at g1; cases g1; rw [hb] at g2; cases g2
  · exact ⟨cb, g8, g9⟩

/-- 끝난 호출이 쉬는 인스턴스의 몫을 맡긴 뒤의 자원. trap했으면 맡기지 않는다. -/
theorem pop_rest {yy : Actor × WAct} {t : Nat} {a : Activation} {ev : Ev} (hyo : owner yy.1 yy.2 = some t) (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (ht : c.stacks t = [a]) (hb : a.boot = none) (hq : QuietA yy.2.mem) (ho : (rs (some t)).o = (rs (some t)).r.own (rs (some t)).S0) (hwf : store.wf (rs (some t)).S0)
    (hsh : ∀ a k q, (rs (some t)).r.π (a, k) = some q → Shr (rs (some t)).S0 a)
    (hk : M.sep → ¬ Crashed (history acts n ++ [ev]) (rs (some t)).w.1 →
      M.Base (rs (some t)).w.2 (rs (some t)).S0 ∧ Keeps S U (M.Rest (rs (some t)).w.2) (rs (some t)).r (rs (some t)).S0) :
    ∃ (p' : PR S.A U) (W' : Conc.World (GG S.A U)), SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) W' ∧
      p'.r.st = .idle ∧ p'.r.hold = [] ∧ p'.w = (rs (some t)).w ∧ (∀ b, p'.o.ghost.1 = .some b → (rs (some t)).o.ghost.1 = .some b) ∧ W'.reg = W.reg ∧
      (∀ ι a k q v, W'.ri ι (a, k) = .own q v → Shr c.st a ∧ v < 256) ∧ (∀ ι b, (W'.gi ι).1 = .some b → (W.gi ι).1 = .some b) ∧
      (∀ ι e, W'.anc ι = some e → W.anc ι = some e ∨ e = n) ∧ (M.sep → (∀ j, j ≠ (rs (some t)).w.1 → SameP M W W' j) ∧
        (¬ Crashed (history acts n ++ [ev]) (rs (some t)).w.1 → Kept M W' (rs (some t)).w.1 (rs (some t)).w.2 (rs (some t)).S0)) := by
  obtain ⟨p', o1, o2, o3, o4⟩ := mkIdle (rs (some t))
  obtain ⟨-, h2, -, -⟩ := quiet_core hs h hyo hq p' (.inl (by rw [o1])) (by rw [o1]; exact .refl _) (fun ι p hp => .inl (by rwa [o1] at hp))
  by_cases hc : M.sep ∧ ¬ Crashed (history acts n ++ [ev]) (rs (some t)).w.1
  · obtain ⟨hs', hc⟩ := hc
    obtain ⟨cb, g8, ⟨hn, -⟩ | ⟨-, k⟩⟩ := ready_run h ht hb
    · exact absurd hs' hn
    obtain ⟨hB, hK⟩ := hk hs' hc
    have hV := h.virt t (by rw [ht]; simp)
    obtain ⟨W', k1, k2, k3, k4, k5, k6, k7⟩ := give_back (A := c.st) hyo (reg_pl g8) (k.emp t (by rw [ht]; simp)) h2 (r := (rs (some t)).r) (V := (rs (some t)).S0)
      (by rw [o1, ho]; exact ⟨rfl, rfl⟩) h.wri hwf (fun a ha => hV.shr.1 ha) hB hK hsh
    exact ⟨{ p' with o := ⟨RA.unit, p'.o.know, RA.unit⟩ }, W', k1, o2, o3, o4, fun b hb => (by cases hb), k3, k5, k6, k7, fun _ => ⟨k4, fun _ => k2⟩⟩
  · exact ⟨p', W, h2, o2, o3, o4, fun b hb => by rwa [o1] at hb, rfl, h.wri, fun _ _ h => h, fun _ _ h => .inl h, fun hs' => ⟨fun _ _ => .rfl, fun h => absurd ⟨hs', h⟩ hc⟩⟩

theorem po_own {t : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) [a] p) : p.o = p.r.own p.S0 ∧ store.wf p.S0 ∧ ∀ a k q, p.r.π (a, k) = some q → Shr p.S0 a := by
  rcases hp with ⟨h, -⟩ | ⟨_, _, -, h3, h4, h5, -⟩
  · cases h
  · exact ⟨h3, h4, h5⟩

theorem res_ret {t : Nat} {a : Activation} {vs : List val} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hp : PO M (some t) (c.stacks t) (rs (some t))) (hh : (c.stacks t).head? = some a) (hb : a.boot = none) (hwx : a.waitx = none) (hv : valsOf a.instrs = some vs)
    (hev : x.ev = some (.ret t vs)) (hx : x.mem = []) : Res2 M acts n ((c.pop t).learn vs) rs t (.thread t, x) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨-, ⟨-, hho, hdb, ws, e, hst⟩, hB⟩ := gs_vals (po_call hp hb hwx) hv
  obtain ⟨hown, hwf, hsh⟩ := po_own hp
  have e' : ws = vs := by have e1 := valsOf_map ws; rw [← e, hv] at e1; exact (Option.some.inj e1).symm
  subst e'
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  obtain ⟨h1, -, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hq => .inl hq)
  obtain ⟨p', W', h2, o2, o3, o4, o5, j1, j2, j3, j4, j5⟩ := pop_rest (yy := (.thread t, x)) (ev := .ret t ws) rfl hs h ht hb hq hown hwf hsh (fun hs _ => hB hs)
  have hstk : ((c.pop t).learn ws).stacks = upd c.stacks t [] := by simp only [Cfg.learn, Cfg.pop, ht, List.tail_cons]
  refine ⟨h1, fun _ => ⟨p', W', h2, ps_pop hs h ht hb hev hq (nil_noq hx) rfl rfl rfl rfl hstk h3 h4 o4 j1 j2 j3 j4 rfl (fun _ _ _ _ _ h => by cases h)
    (fun hs => ⟨hwf, j5 hs⟩) hho hdb o5 fun σ sts g1 g2 => ?_, .inl ⟨by rw [hstk]; simp [upd], o2, o3⟩⟩⟩
  rw [o2]
  rcases hst with hst | ⟨nm, args, hst, hok⟩
  · exact .ret g1 (g2.trans hst)
  · have h5 := LinRun.lin g1 (g2.trans hst) (hok σ).1
    rw [(hok σ).2] at h5
    have h6 := LinRun.ret h5 (t := t) (vs := ws) (by simp [upd])
    rwa [show upd (upd sts t (.done ws)) t .idle = upd sts t .idle from by funext u; simp only [upd]; split <;> rfl] at h6

theorem res_trap {t : Nat} {a : Activation} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hp : PO M (some t) (c.stacks t) (rs (some t))) (hh : (c.stacks t).head? = some a) (hb : a.boot = none) (hwx : a.waitx = none) (hv : a.instrs = [.TRAP])
    (hev : x.ev = some (.trap t ())) (hx : x.mem = []) : Res2 M acts n (c.pop t) rs t (.thread t, x) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  have hG := po_call hp hb hwx
  rw [hv] at hG
  rcases gs_trap hG with ⟨-, hho, hdb, nm, args, hst, hmt⟩ | ⟨-, ⟨-, -, -, ws, e, -⟩, -⟩
  · obtain ⟨hown, hwf, hsh⟩ := po_own hp
    have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
    obtain ⟨h1, -, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hq => .inl hq)
    have hcr : M.sep → Crashed (history acts n ++ [.trap t ()]) (rs (some t)).w.1 := fun hs' => by
      obtain ⟨cb, -, ⟨hn, -⟩ | ⟨-, k⟩⟩ := ready_run h ht hb
      · exact absurd hs' hn
      · obtain ⟨_, -, -, ⟨-, -, e⟩ | ⟨e, -⟩⟩ := k.act t a ht
        · exact e.crash ()
        · rw [hb] at e; cases e
    obtain ⟨p', W', h2, o2, o3, o4, o5, j1, j2, j3, j4, j5⟩ := pop_rest (yy := (.thread t, x)) (ev := .trap t ()) rfl hs h ht hb hq hown hwf hsh (fun hs hn => absurd (hcr hs) hn)
    have hstk : (c.pop t).stacks = upd c.stacks t [] := by simp only [Cfg.pop, ht, List.tail_cons]
    refine ⟨h1, fun _ => ⟨p', W', h2, ps_pop hs h ht hb hev hq (nil_noq hx) rfl rfl rfl rfl hstk h3 h4 o4 j1 j2 j3 j4 rfl (fun _ _ _ _ _ h => by cases h)
      (fun hs => ⟨hwf, j5 hs⟩) hho hdb o5 fun σ sts g1 g2 => ?_, .inl ⟨by rw [hstk]; simp [upd], o2, o3⟩⟩⟩
    rw [o2]; exact .trap g1 (g2.trans hst) hmt
  · have := valsOf_all (valsOf_map ws) .TRAP (by rw [← e]; exact .head _); simp [isValI] at this

/-- 바깥이 끝낸다 -/
theorem res_terminate {t : Nat} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hp : PO M (some t) (c.stacks t) (rs (some t))) (hnsu : ¬ c.suspended t) (hev : x.ev = some .terminate) (hx : x.mem = []) : Res2 M acts n c rs t (.host t, x) := by
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.host t, x)) hs h (by unfold owner; dsimp only; rw [hev]) hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hp => .inl hp)
  have e : setR rs (some t) (rs (some t)) = rs := by funext v; simp only [setR]; split <;> simp_all
  have hh := hist_ev (acts := acts) (n := n) (yy := (.host t, x)) hev
  refine ⟨h1, fun _ => ⟨rs (some t), W, h2, ?_, hp⟩⟩
  rw [e]
  refine ⟨h.mdl, h.hn, h.wf, h3, h4, h.virt, h.wri, ?_, fun ι y cb f hr hv hbz => quiet_busy (yy := (.host t, x)) hs h hq hr hv hbz, ?_, h.fin, ?_,
    by rw [hh]; have := h.cnt; unfold instCount at this ⊢; rw [List.countP_append, this]; rfl, anc_step h.anc⟩
  · obtain ⟨σ, sts, g1, g⟩ := h.lin
    exact ⟨σ, sts, by rw [hh]; exact .terminate g1, g⟩
  · have := lw_keep (yy := (.host t, x)) (t := t) (c' := c) (p' := rs (some t)) h.lw hs (fun _ _ => rfl) (fun b w hb hw => hnsu ⟨b, by rw [hb]; rfl, by rw [hw]; rfl⟩) (fun _ _ hp => hp)
      (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun ha ι hι => ⟨ha, hι⟩) (nil_noq hx)
    rwa [e] at this
  · have hni : Event.instantiated ∉ history acts n → Event.instantiated ∉ history (upd acts n (some (.host t, x))) (n + 1) := fun h1 h2 => by
      rw [hh] at h2; exact h1 (mem_snoc (by simp) h2)
    rcases h.ph with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ | ⟨t0, a0, g1, g2, g3, ⟨xs, g4⟩, g5, g6, g7, g8, g10⟩ | ⟨cb, ⟨xs, g4⟩, g6, ⟨x, g7, g7'⟩, g8, g9⟩
    · refine .pre g1 g2 g3 (fun xs hm => ?_) g5 (fun j ej hj hej => ?_) g7 (by rw [hh]; exact .terminate g8) (hni g9)
      · rw [hh] at hm; exact g4 xs (mem_snoc (by simp) hm)
      · by_cases hjn : j = n
        · subst hjn
          obtain ⟨e, he, hea⟩ := trace_new (acts := acts) (n := j) (yy := (.host t, x))
          rw [he] at hej; cases hej; rw [hea]; exact hx
        · rw [trace_upd_lt (by omega)] at hej; exact g6 j ej (by omega) hej
    · exact .boot t0 a0 g1 g2 g3 ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ g5 g6 (hni g7) g8 g10
    · exact .ready cb ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ (by omega)
        ⟨x, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ g8
        (g9.imp id fun ⟨hs', k⟩ => ⟨hs', by rw [hh]; exact k.hist fun _ _ _ _ h => by cases h⟩)

theorem kn0_mem {Ys : List (Nat × ILoc)} {cb ι : Nat} {p : ILoc × Nat} (h : kn0 Ys cb ι = some p) : (ι, p.1) ∈ Ys ∧ p.2 = cb := by
  unfold kn0 at h
  cases hf : Ys.find? (·.1 == ι) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h; cases h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    subst h2; exact ⟨h1, rfl⟩

/-- 바깥이 export를 부른다 -/
theorem res_call {h0 t i : Nat} {mi : moduleinst} {nm : String} {args : List val} {e : exportinst} {fa s' f is} {x : WAct}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hp : PO M (some t) (c.stacks t) (rs (some t))) (hrd : c.ready i mi) (hfree : c.hostFree t) (hn : nm ∈ S.names) (hreq : S.req nm args)
    (he : e ∈ mi.EXPORTS) (hen : e.NAME = ilName nm) (hea : e.ADDR = .FUNC fa) (hinv : «$invoke» c.st fa args = some (mkConfig s' f is))
    (huq : M.sep → ∀ u nm' args', Event.call u i nm' args' ∈ history acts n → u = t) (hncr : M.sep → ¬ Crashed (history acts n) i)
    (hev : x.ev = some (.call t i nm args)) (hx : x.mem = []) :
    Res2 M acts n { c with st := s', stacks := upd c.stacks t (⟨none, f, is, none, none⟩ :: c.stacks t) } rs t (.host h0, x) := by
  have ht : c.stacks t = [] := by
    rcases hp with ⟨h1, -⟩ | ⟨a, e, h1, -⟩
    · exact h1
    · have := hfree a (by rw [e]; rfl); rw [h1] at this; cases this
  have hidle : (rs (some t)).r.st = .idle ∧ (rs (some t)).r.hold = [] := by
    rcases hp with ⟨-, h1⟩ | ⟨a, e, -⟩
    · exact h1
    · rw [ht] at e; cases e
  obtain ⟨is1, r1, r2, r3⟩ := hrd
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  have hh := hist_ev (acts := acts) (n := n) (yy := (.host h0, x)) hev
  have hh' : ∀ e ∈ history acts n, e ∈ history (upd acts n (some (.host h0, x))) (n + 1) := fun e he => by rw [hh]; exact List.mem_append_left _ he
  rcases h.ph with ⟨g1, -⟩ | ⟨t0, a0, -, -, g3, -⟩ | ⟨cb, ⟨xs, g4⟩, g6, ⟨x1, g7, g7'⟩, g8, g9⟩
  · rw [g1] at r1; cases r1
  · rw [g3] at r1
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at r1; subst r1; cases r2
    | succ i => simp at r1
  · -- 부를 인스턴스의 시야
    have hno : M.sep → ∀ u, c.stacks u ≠ [] → (rs (some u)).w.1 ≠ i := fun hs' u hu e => by
      rcases g9 with ⟨hn, -⟩ | ⟨-, k⟩
      · exact hn hs'
      · obtain ⟨b, hb⟩ := k.one u hu
        obtain ⟨js, k1, -, ⟨-, -, k2⟩ | ⟨-, -, k2⟩⟩ := k.act u b hb
        · rw [e] at k2; obtain ⟨nm', args', k2⟩ := k2.mem
          exact hu (by rw [huq hs' u nm' args' k2]; exact ht)
        · rw [e, r1] at k1; cases k1; rw [r2] at k2; cases k2
    have hrg := reg_pl g8 i
    obtain ⟨V, π, g, hV, hB, hwV, hR, hsh, hW⟩ : ∃ V π g, ((¬ M.sep ∧ c.st = V ∧ mi = M.f0.MODULE) ∨ (M.sep ∧ Vs mi c.st V ∧ OwnS mi V)) ∧ M.Base mi V ∧ store.wf V ∧
        M.Rest mi V π g ∧ (∀ a k q, π (a, k) = some q → Shr V a) ∧ ((¬ M.sep ∧ Conc.hp π V = RA.unit ∧ g = RA.unit) ∨ (M.sep ∧ W.ri (M.pl i) = Conc.hp π V ∧ W.gi (M.pl i) = (.none, g) ∧
          (W.ri (M.pl i) = RA.unit ∨ ∃ e, W.anc (M.pl i) = some e))) := by
      rcases g9 with ⟨hn, ⟨is0, k1, k2, k3⟩, -, k4⟩ | ⟨hs', k⟩
      · rw [k1] at r1
        have hi : is1 = is0 := by
          cases i with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at r1; exact r1.symm
          | succ i => simp at r1
        subst hi; rw [k3] at r3; subst r3
        exact ⟨c.st, _, _, .inl ⟨hn, rfl, rfl⟩, k4, h.wf, M.rest0 hn _ _, (fun _ _ _ h => by cases h), .inl ⟨hn, hp_none _, rfl⟩⟩
      · obtain ⟨V, k1, k2, k3, k4, π, g, k5, k6, k7, k8, k9⟩ := k.idl i is1 r1 r2 (hno hs') (hncr hs')
        rw [r3] at k1 k3 k4 k5
        exact ⟨V, π, g, .inr ⟨hs', k1, k3⟩, k4, k2, k5, k6, .inr ⟨hs', k7, k8, k9⟩⟩
    obtain ⟨rfl, c3, c5, c4⟩ := M.call mi _ V nm args e fa s' f is hV hB h.wf hwV hn hreq he hen hea hinv
    obtain ⟨tr, hgood⟩ := c4 cb π g hR
    let r' : TR S.A U := callP S U M.Ys cb nm args π g
    let p' : PR S.A U := ⟨r', V, none, tr, tr, r'.own V, (i, mi)⟩
    let p0 : PR S.A U := { p' with o := ⟨RA.unit, kn0 M.Ys cb, RA.unit⟩ }
    obtain ⟨h1, h2', h3, h4⟩ := quiet_core (yy := (.host h0, x)) hs h (by unfold owner; dsimp only; rw [hev]) hq p0 (.inr rfl) (upd_unit _) (fun ι p hp => by
      obtain ⟨k1, k2⟩ := kn0_mem hp
      refine .inr ⟨(g8 ι p).2 ⟨p.1, k1, by rw [← k2]⟩, by omega, ⟨x1, by rw [k2]; exact g7, g7'⟩, h0, rfl⟩)
    obtain ⟨W', h2, w1, w2, w3, w4, w5⟩ : ∃ W', SIw (WSof M.K) (upd acts n (some (.host h0, x))) (n + 1) (fun u => (setR rs (some t) p' u).o) W' ∧ W'.reg = W.reg ∧
        (∀ ι, (W'.ri ι = W.ri ι ∨ W'.ri ι = RA.unit) ∧ (W'.gi ι = W.gi ι ∨ W'.gi ι = RA.unit)) ∧ (∀ ι e, W'.anc ι = some e → W.anc ι = some e) ∧
        (M.sep → ∀ j, j ≠ i → SameP M W W' j) ∧ (M.sep → W'.ri (M.pl i) = RA.unit ∧ W'.gi (M.pl i) = RA.unit) := by
      rcases hW with ⟨hn, e1, e2⟩ | ⟨hs', e1, e2, e3⟩
      · refine ⟨W, ?_, rfl, fun _ => ⟨.inl rfl, .inl rfl⟩, fun _ _ h => h, fun h => absurd h hn, fun h => absurd h hn⟩
        have e : p'.o = p0.o := by show (⟨Conc.hp π V, kn0 M.Ys cb, (ExR.none, g)⟩ : OwnR (GG S.A U)) = _; rw [e1, e2]; rfl
        rw [own_setR] at h2' ⊢; rw [e]; exact h2'
      · refine ⟨_, siw_take (by unfold owner; dsimp only; rw [hev]) hrg h2' rfl rfl e3 h.anc (by rw [e1, e2]; rfl), rfl, fun ι => ⟨?_, ?_⟩, fun ι e he => ?_, fun _ j hj => same_put hj, fun _ => ?_⟩
        · simp only [World.put, upd]; split
          · exact .inr rfl
          · exact .inl rfl
        · simp only [World.put, upd]; split
          · exact .inr rfl
          · exact .inl rfl
        · simp only [World.put, upd] at he; split at he
          · cases he
          · exact he
        · simp [World.put, upd]
    have alive : ∀ u, u ≠ t → upd c.stacks t (⟨none, f, is, none, none⟩ :: c.stacks t) u = c.stacks u := fun u hu => by simp only [upd, hu, ite_false]
    have stk : ∀ u, upd c.stacks t (⟨none, f, is, none, none⟩ :: c.stacks t) u = if u = t then [⟨none, f, is, none, none⟩] else c.stacks u := fun u => by
      simp only [upd, ht]
    refine ⟨h1, fun _ => ⟨p', W', h2, ⟨h.mdl, h.hn, h.wf, h3, h4, fun u hu => ?_, fun ι a k q v hq => ?_, ?_, fun ι y cb f hr hv hbz => ?_, ?_, ?_, ?_,
      by rw [hh]; have := h.cnt; unfold instCount at this ⊢; rw [List.countP_append, this]; rfl, fun ι e he => anc_step h.anc ι e (w3 ι e he)⟩, ?_⟩⟩
    · show Vw M _ c.st (upd c.stacks t _ u)
      by_cases hut : u = t
      · subst hut; rw [setR_eq, stk, if_pos rfl]
        rcases hV with ⟨hn, rfl, -⟩ | ⟨hs', k1, k2⟩
        · exact .inl ⟨hn, virt_refl _⟩
        · exact .inr ⟨hs', k1, fun b hb => by cases hb; exact ⟨⟨k2, c5 hs'⟩, fun w hw => by cases hw⟩⟩
      · rw [setR_ne hut, alive u hut]
        exact h.virt u (by rw [← alive u hut]; exact hu)
    · rcases (w2 ι).1 with e | e
      · rw [e] at hq; exact h.wri ι a k q v hq
      · rw [e] at hq; cases hq
    · obtain ⟨σ, sts, k1, k2, k3, k4⟩ := h.lin
      refine ⟨σ, upd sts t (.pend nm args), by rw [hh]; exact .call k1 ((k2 t).trans hidle.1), setR_st k2 (fun u => rfl), fun u b hu => ?_, fun ι b hb => ?_⟩
      rotate_left
      · rcases (w2 ι).2 with e | e
        · rw [e] at hb; exact k4 ι b hb
        · rw [e] at hb; cases hb
      simp only [setR] at hu; split at hu
      · cases hu
      · exact k3 u b hu
    · obtain ⟨u, k1, k2⟩ := quiet_busy (yy := (.host h0, x)) hs h hq (by rw [← w1]; exact hr) hv hbz
      have hut : u ≠ t := fun e => by subst e; exact k1 ht
      have hne : some u ≠ some t := fun e => hut (by injection e)
      exact ⟨u, by show upd _ _ _ u ≠ _; rw [alive u hut]; exact k1, by simp only [setR, hne, ite_false]; exact k2⟩
    · exact lw_keep h.lw hs alive (fun b w hb hw => by simp only [upd, ite_true, ht] at hb; cases hb; cases hw) (fun _ _ hp => by rw [w1]; exact hp)
        (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun ha => absurd ht ha) (nil_noq hx)
    · obtain ⟨L, hL⟩ := h.fin
      refine ⟨t :: L, fun u hu => ?_⟩
      by_cases hut : u = t
      · subst hut; exact .head _
      · exact .tail _ (hL u (by rw [← alive u hut]; exact hu))
    · refine .ready cb ⟨xs, hh' _ g4⟩ (by omega) ⟨x1, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ (by rw [w1]; exact g8) ?_
      rcases g9 with ⟨hn', k1, k2, k3⟩ | ⟨hs', k⟩
      · refine .inl ⟨hn', k1, fun u b hu => ?_, k3⟩
        by_cases hut : u = t
        · subst hut; simp only [upd, ite_true, ht] at hu; cases hu; rfl
        · exact k2 u b (by rw [← alive u hut]; exact hu)
      · refine .inr ⟨hs', sp_push k (a := ⟨none, f, is, none, none⟩) ht (.inr ⟨_, hh, fun u hu j nm' args' e => hu (by cases e; rfl)⟩) (.refl _) stk ⟨[], by simp⟩ (hno hs') (fun j js hj hl => ?_) ⟨is1, r1, r3, .inl ⟨rfl, r2, by rw [hh]; exact lastCall_new _ _ _ _ _⟩⟩ (w4 hs') (w5 hs')⟩
        have := (List.getElem?_eq_some_iff.mp hj).1; exact absurd this (Nat.not_lt.2 hl)
    · refine .inr ⟨⟨none, f, is, none, none⟩, by simp only [upd, ite_true, ht], rfl, rfl, hwV, hsh, .inr (.inl ⟨rfl, .inl ⟨rfl, .inl c3, hgood, fun k hk => by cases hk⟩⟩)⟩

end
end Jeongbon.Logic.Conc
