import Jeongbon.Assemble.ParStep

/-!
# 여러 스레드 조립: 원자 스텝 (무신뢰, design.md 8.6)

불변식 위치의 원자 스텝. 성공하면 자원을 맞바꾸고(그 순간 호출이 일어날 수 있다), 남이 쥐고 있어 실패하면 스핀의
머리로 되돌아간다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

theorem swap_self {G : Type} (W : Conc.World G) (ι : Nat) : W.swap ι (W.ri ι) (W.gi ι) (W.ki ι) = W := by
  have h1 : upd W.ri ι (W.ri ι) = W.ri := by funext j; simp only [upd]; split <;> simp_all
  have h2 : upd W.gi ι (W.gi ι) = W.gi := by funext j; simp only [upd]; split <;> simp_all
  have h3 : upd W.ki ι (W.ki ι) = W.ki := by funext j; simp only [upd]; split <;> simp_all
  unfold Conc.World.swap; rw [h1, h2, h3]

theorem hp_congr {π : Perm} {S S' : store} (h : ∀ a k q, π (a, k) = some q → bval S' a k = bval S a k) : hp π S' = hp π S := by
  funext ⟨a, k⟩
  rcases hp_def (π := π) (S := S') a k with h1 | ⟨q, v, h1, h2, h3⟩
  · rcases hp_def (π := π) (S := S) a k with h1' | ⟨q, v, h1', h2', h3'⟩
    · rw [h1, h1']
    · have := h a k q h1'
      rw [h2'] at this; rw [hp_some h1' this, hp_some h1' h2']
  · rw [hp_some h1 h2, hp_some h1 (by rw [← h a k q h1]; exact h2)]

theorem tokG_some {A : Type} {o : Option A} {b : A} : tokG o = .some b ↔ o = some b := by
  cases o <;> simp [tokG]

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}
  {acts : Nat → Option (Actor × WAct)} {n : Nat} {c : Cfg} {rs : Option Nat → PR S.A U} {W : Conc.World (GG S.A U)}
variable {kp : Prop} {Φ : TR S.A U → state → List instr → Prop}

theorem boot_empty (h : PS M acts n c rs W) {t : Nat} {a : Activation} (ht : c.stacks t = [a]) (hb : a.boot ≠ none) : EmptyW W := by
  rcases h.ph with ⟨-, -, h3, -⟩ | ⟨_, _, -, -, -, -, -, h3⟩ | ⟨_, _, -, -, -, -, h3, -⟩
  · rw [h3 t] at ht; cases ht
  · exact h3
  · exact absurd (h3 t a ht) hb

/-- 호출 상태와 열쇠의 이동 -/
theorem lin_next (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) {t ι : Nat} {p' : PR S.A U} {ri' : SHeap} {gi' : GG S.A U} {ki' : Know}
    (ho : (rs (some t)).o.ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g)) (ho' : p'.o.ghost = (tokG p'.r.tok, p'.r.g))
    (hL : LinT S (rs (some t)).r p'.r (W.gi ι) gi') :
    ∃ σ sts, LinRun S (history acts n) σ sts ∧ (∀ u, sts u = (setR rs (some t) p' (some u)).r.st) ∧
      (∀ u b, (setR rs (some t) p' u).o.ghost.1 = .some b → b = σ) ∧ ∀ ι' b, ((W.swap ι ri' gi' ki').gi ι').1 = .some b → b = σ := by
  obtain ⟨σ, sts, h1, h2, h3, h4⟩ := h.lin
  have ht : ∀ b, (rs (some t)).r.tok = some b → (rs (some t)).o.ghost.1 = .some b := fun b hb => by rw [ho, hb]; rfl
  have ht' : ∀ b, p'.o.ghost.1 = .some b → p'.r.tok = some b := fun b hb => by rw [ho'] at hb; exact tokG_some.1 hb
  rcases hL with ⟨e1, e2⟩ | ⟨a, nm, args, vs, e1, e2, e3, e4, e5⟩
  · have key : ∀ b, p'.r.tok = some b ∨ gi'.1 = .some b → b = σ := fun b hb => by
      rcases e2 b hb with h5 | h5
      · exact h3 _ b (ht b h5)
      · exact h4 _ b h5
    refine ⟨σ, sts, h1, fun u => ?_, fun u b hu => ?_, fun ι' b hb => ?_⟩
    · rw [h2]; simp only [setR]; split
      · rename_i e; injection e with e; subst e; exact e1.symm
      · rfl
    · simp only [setR] at hu; split at hu
      · exact key b (.inl (ht' b hu))
      · exact h3 u b hu
    · simp only [Conc.World.swap, upd] at hb; split at hb
      · exact key b (.inr hb)
      · exact h4 ι' b hb
  · have ha : a = σ := by rcases e1 with h5 | h5; exact h3 _ a (ht a h5); exact h4 _ a h5
    subst ha
    refine ⟨S.next a nm args vs, upd sts t (.done vs), .lin h1 (by rw [h2]; exact e2) e3, fun u => ?_, fun u b hu => ?_, fun ι' b hb => ?_⟩
    · simp only [setR, upd]
      by_cases hut : u = t
      · subst hut; simp only [ite_true]; exact e4.symm
      · have hne : some u ≠ some t := fun e => hut (by injection e)
        simp only [hut, hne, ite_false]; exact h2 u
    · simp only [setR] at hu; split at hu
      · exact e5 b (.inl (ht' b hu))
      · rename_i hne
        rcases e1 with h5 | h5
        · exact absurd ((tok_uniq hs (ht a h5)).1 u hu) hne
        · exact absurd hu ((tok_uniqI hs h5).1 u)
    · simp only [Conc.World.swap, upd] at hb; split at hb
      · exact e5 b (.inr hb)
      · rename_i hne
        rcases e1 with h5 | h5
        · exact absurd hb ((tok_uniq hs (ht a h5)).2 ι')
        · exact absurd ((tok_uniqI hs h5).2 ι' hb) hne

/-- **불변식 위치의 원자 스텝** -/
theorem step_atom {t : Nat} {a : Activation} {x : WAct} {s' : store} {f' : frame} {l' : List instr} {p1 : PR S.A U} {f : TX S.A U → Tr (TX S.A U)}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hev : x.ev = none)
    (hR : Real I c.st a.frame a.instrs s' f' l' x.mem)
    (hent : Entered (rs (some t)) p1) (hG : GS S I M.K M.busy kp Φ p1 (.«%;%» (rs (some t)).S0 a.frame) a.instrs)
    (ho : (rs (some t)).o = (rs (some t)).r.own (rs (some t)).S0) (hwS : store.wf (rs (some t)).S0)
    (hπ : ∀ b k q, (rs (some t)).r.π (b, k) = some q → Shr (rs (some t)).S0 b)
    (hf : p1.t = .node f)
    (hP : AStep S I M.K M.busy (fun r' z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) none r' z' l') p1.c p1.r (.«%;%» (rs (some t)).S0 a.frame) a.instrs)
    (hPO : ∀ S' (p' : PR S.A U), p'.S0 = S' → GS S I M.K M.busy kp Φ p' (.«%;%» S' f') l' → p'.o = p'.r.own p'.S0 → store.wf S' →
      (∀ b k q, p'.r.π (b, k) = some q → Shr S' b) → (sdepth l' ≤ S.depth ∨ Mt S p'.r p'.c) → a.boot = none → PO M (some t) [{ a with frame := f', instrs := l' }] p') :
    Res1 M acts n c (c.setTop t (commit c.st s' x.mem) { a with frame := f', instrs := l' }) rs t (.thread t, x) := by
  obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := (.thread t, x))
  have hV := h.virt t (by rw [ht]; simp)
  have hown : owner (Actor.thread t) x = some t := rfl
  rw [hent.r] at hP
  obtain ⟨ι, y, cb, rd, wr, k1, k2, k3, k4, k5, k6, -, k8⟩ := hP
  have hhp : (rs (some t)).o.heap = hp (rs (some t)).r.π (rs (some t)).S0 := by rw [ho]; rfl
  have hgh : (rs (some t)).o.ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g) := by rw [ho]; rfl
  have hkn : (rs (some t)).o.know = (rs (some t)).r.kn := by rw [ho]; rfl
  have hkn1 : ((fun u => (rs u).o) (some t)).know ι = some (y, cb) := by show (rs (some t)).o.know ι = _; rw [hkn]; exact k1
  have hreg := (hs.know _ _ _ hkn1).1
  have hb : a.boot = none := Classical.byContradiction fun hc => by rw [(boot_empty h ht hc ι).1] at hreg; cases hreg
  refine ⟨siw_race hs (atom_acc hs hR rfl hown he hreg hkn1 k2 ((shr_virt hV).1 k3) k4 k5), fun hsc => ?_⟩
  obtain ⟨f0, S2, S', bs, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hLC, hDC, g11, g12, g13, g14⟩ :=
    atom_step hs h.lenC h.datC hR rfl hown he hV hwS hreg hkn1
      (fun ι' y' c' h1 h2 h3 => ps_reg_uniq h hreg h1 h2 h3) k2 k3 k4 k5 k6 hsc
  have hv1 : RA.valid (hp (rs (some t)).r.π (rs (some t)).S0 ⊙ W.ri ι) := by
    have h1 := (hs.compat [some t] [ι] (by simp) (by simp)).1
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit] at h1
    rwa [hhp] at h1
  have hv2 : RA.valid (((tokG (rs (some t)).r.tok, (rs (some t)).r.g) : GG S.A U) ⊙ W.gi ι) := by
    have h1 := (hs.compat [some t] [ι] (by simp) (by simp)).2
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit] at h1
    rwa [hgh] at h1
  obtain ⟨hVS, hor⟩ := k8 f0 _ _ _ g2 hv1 hv2 S2 bs g3 g4 g5 g6 g7 S' f' l' g8
  have hwS' : store.wf S' := step_wf_virt g8 (fun hw => k6 _ hw) hVS g4
  have hVc : Virt c.st (commit c.st s' x.mem) := virt_trans (virt_trans hV (virt_trans g3 hVS)) (virt_symm g9)
  have hV0 : Virt (rs (some t)).S0 S' := virt_trans g3 hVS
  -- 남의 불변식은 그대로
  have hothers : ∀ ι' y' cb' g, ι' ≠ ι → W.reg ι' = some (y', cb') → ValY (upd acts n (some (.thread t, x))) (n + 1) y' g → Busy M.busy ι' y' g → Hold c rs ι' := by
    intro ι' y' cb' g hne h1 h2 h3
    exact busy_keep hs h h1 (fun k v hk hm => g11 _ k v hm fun ⟨h4, h5⟩ => hne (ps_reg_uniq h hreg h1 h4 ⟨k, h5, hk⟩)) h2 h3
  rcases hor with ⟨k, j1, j2, j3, j4, j5, j6⟩ | ⟨r', f1, ri', gi', ki', jd, jA, a1, jG⟩
  · -- 되돌아간다
    subst j2
    obtain ⟨hrd, hsame⟩ := g12 j5
    obtain ⟨s1, g, s2, s3, -⟩ := hG.spin k j1
    obtain ⟨a1, hgood⟩ := s3 _ _ j6
    have hhS : hp (rs (some t)).r.π S' = hp (rs (some t)).r.π (rs (some t)).S0 := hp_congr fun b k q hq => by
      have hsh := hπ b k q hq
      by_cases hy : b = y.a ∧ inY y k
      · obtain ⟨rfl, hyk⟩ := hy
        have h1 := (hs.excl _ y cb hreg k hyk).1 (some t)
        have h2 := hsame k hyk
        obtain ⟨v, hv⟩ : ∃ v, bval (rs (some t)).S0 y.a k = some v := by
          apply bval_of_lt; rw [virt_len hV0]; exact bval_lt h2
        rw [show ((fun u => (rs u).o) (some t)).heap = _ from hhp, hp_some hq hv] at h1; cases h1
      · rw [g10 b k hy hsh, g5 b k hy]
    let p' : PR S.A U := ⟨(rs (some t)).r, S', p1.c, p1.T, g a1, (rs (some t)).r.own S'⟩
    have hW := g14 (r' := p'.o) (ri' := W.ri k.ι) (gi' := W.gi k.ι) (ki' := W.ki k.ι) (f1 := f0) hsame
      (fun b k q v hq => .inl ⟨q, by show (rs (some t)).o.heap _ = _; rw [hhp, ← hhS]; exact hq⟩) (fun b k q v hq => .inr ⟨hrd, q, hq⟩)
      (fun ι' p hp => .inl (by show (rs (some t)).o.know _ = _; rw [hkn]; exact hp)) (fun ι' p hp => .inr ⟨hrd, hp⟩)
      (fun _ => ⟨fun b k q v hq => ⟨q, hq, Rat.le_refl⟩, fun _ _ hp => hp⟩) (fun hr => by rw [hrd] at hr; cases hr)
      (by show Upd ((rs (some t)).o.heap ⊙ _) (hp _ S' ⊙ _); rw [hhp, hhS]; exact .refl _)
      (by show Upd ((rs (some t)).o.ghost ⊙ _) ((tokG _, _) ⊙ _); rw [hgh]; exact .refl _) g2
    rw [swap_self] at hW
    have hS := (siw_step hs hW).2
    refine ⟨p', W, by rw [own_setR]; exact hS, ?_, ?_, fun _ => ⟨by rw [ht]; simp, by rw [setTop_stk ht]; simp,
      mea_back hent j1 rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) (h.bsy _ y cb f0 hreg g1 j4)⟩⟩
    · refine ps_next h ht hev rfl (commit_wf g9 hwS') hLC hDC (fun _ => hVc) g9 rfl (fun _ => rfl) (fun ι b k q v hq => ?_) ?_ (fun ι' y' cb' g hr hv hb => ?_)
      · obtain ⟨h1, h2⟩ := h.wri ι b k q v hq
        exact ⟨(shr_virt (virt_symm hVc)).1 h1, h2⟩
      · have := lin_next hs h (t := t) (ι := k.ι) (p' := p') (ri' := W.ri k.ι) (gi' := W.gi k.ι) (ki' := W.ki k.ι) hgh rfl (.inl ⟨rfl, fun _ hb => hb⟩)
        rwa [swap_self] at this
      · have : Hold c rs ι' := by
          by_cases hι : ι' = k.ι
          · subst hι
            rw [hreg] at hr; cases hr
            exact h.bsy _ y cb f0 hreg g1 (busy_uniq (valY_uniq (g13 f0 hsame) hv) hb)
          · exact hothers ι' y' cb' g hι hr hv hb
        obtain ⟨u, h1, h2⟩ := this
        refine ⟨u, h1, ?_⟩
        simp only [setR]; split
        · rename_i e; injection e with e; subst e; exact h2
        · exact h2
    · rw [setTop_stk ht, ite_eq_left rfl]
      refine hPO S' p' rfl ⟨by show Good S I M.K M.busy kp Φ (g a1) p1.c _ _ _; rw [j1]; rw [hent.r] at hgood; exact hgood, fun k' hk' => ?_⟩ rfl hwS'
        (fun b k q hq => (shr_virt (virt_symm hV0)).1 (hπ b k q hq)) (.inl j3) hb
      have hk'' : p1.c = some k' := hk'
      rw [j1] at hk''; cases hk''
      rw [hent.r] at s1 s3
      exact ⟨s1, g, s2, s3, by show Tr.Lt _ p1.T; rw [s2]; exact .single ⟨g, a1, rfl, rfl⟩⟩
  · -- 맞바꾼다
    have hVp : Virt S' (putR S' (W.ri ι)) := putR_virt _ _
    have hwp : store.wf (putR S' (W.ri ι)) := putR_wf hwS' fun b k q v hq => (h.wri ι b k q v hq).2
    have hhp' : ((fun u => (rs u).o) (some t)).heap = hp (rs (some t)).r.π («$sof» (.«%;%» (rs (some t)).S0 a.frame)) := hhp
    have hkn' : ((fun u => (rs u).o) (some t)).know = (rs (some t)).r.kn := hkn
    have hgh' : ((fun u => (rs u).o) (some t)).ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g) := hgh
    let p' : PR S.A U := ⟨r', putR S' (W.ri ι), none, f a1, f a1, r'.own (putR S' (W.ri ι))⟩
    have hW := g14 (r' := p'.o) (ri' := ri') (gi' := gi') (ki' := ki') (f1 := f1) jA.val
      (fun b k q v hq => by have := jA.fh b k q v hq; rwa [← hhp'] at this) (fun b k q v hq => by have := jA.fi b k q v hq; rwa [← hhp'] at this)
      (fun ι' p hp => by have := jA.kn ι' p hp; rwa [← hkn'] at this) (fun ι' p hp => by have := jA.kni ι' p hp; rwa [← hkn'] at this)
      jA.nw jA.nr (by have := jA.uh; rwa [← hhp'] at this) (by have := jA.ug; rwa [← hgh'] at this) jA.mean
    have hS := (siw_step hs hW).2
    refine ⟨p', W.swap ι ri' gi' ki', by rw [own_setR]; exact hS, ?_, ?_, fun _ => ⟨by rw [ht]; simp, by rw [setTop_stk ht]; simp, mea_leave hent hG rfl ⟨f, a1, hf, rfl⟩⟩⟩
    · refine ps_next h ht hev rfl (commit_wf g9 hwS') hLC hDC (fun _ => hVc) (virt_trans g9 hVp) rfl (fun hn => absurd hb hn) (fun ι' b k q v hq => ?_)
        (lin_next hs h hgh rfl jA.lin) (fun ι' y' cb' g hr hv hbz => ?_)
      · have old : ∀ ι0 q0, W.ri ι0 (b, k) = .own q0 v → Shr (commit c.st s' x.mem) b ∧ v < 256 := fun ι0 q0 h0 => by
          obtain ⟨h1, h2⟩ := h.wri ι0 b k q0 v h0
          exact ⟨(shr_virt (virt_symm hVc)).1 h1, h2⟩
        simp only [Conc.World.swap, upd] at hq; split at hq
        · rcases jA.fi b k q v hq with ⟨q0, h0⟩ | ⟨-, q0, h0⟩
          · obtain ⟨h1, h2⟩ := hp_own h0
            exact ⟨(shr_virt (virt_symm hVc)).1 ((shr_virt hV).1 (hπ b k q0 h1)), bval_lt256 hwS h2⟩
          · exact old ι q0 h0
        · exact old ι' q hq
      · by_cases hι : ι' = ι
        · subst hι
          rw [hreg] at hr; cases hr
          have hb1 := busy_uniq (valY_uniq (g13 f1 jA.val) hv) hbz
          rcases jA.bsy hb1 with h1 | ⟨h1, h2⟩
          · exact ⟨t, by rw [ht]; simp, by simp only [setR, ite_true]; exact h1⟩
          · obtain ⟨u, h3, h4⟩ := h.bsy _ y cb f0 hreg g1 h1
            refine ⟨u, h3, ?_⟩
            simp only [setR]; split
            · rename_i e; injection e with e; subst e; exact absurd h4 h2
            · exact h4
        · obtain ⟨u, h3, h4⟩ := hothers ι' y' cb' g hι hr hv hbz
          refine ⟨u, h3, ?_⟩
          simp only [setR]; split
          · rename_i e; injection e with e; subst e; exact jA.hld ι' hι h4
          · exact h4
    · rw [setTop_stk ht, ite_eq_left rfl]
      exact hPO _ p' rfl ⟨jG, fun k' hk' => by cases hk'⟩ rfl hwp
        (fun b k q hq => (shr_virt (virt_symm (virt_trans hV0 hVp))).1 (jA.shr b k q hq)) jd hb

end
end Jeongbon.Logic.Conc
