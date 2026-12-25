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

theorem boot_empty (h : PS M acts n c rs W) {t : Nat} {a : Activation} (ht : c.stacks t = [a]) (hb : a.boot = some 0) : EmptyW W := by
  rcases h.ph with ⟨-, -, h3, -⟩ | ⟨_, _, -, -, -, -, -, h3, -⟩ | ⟨_, -, -, -, -, h3 | ⟨-, h3⟩⟩
  · rw [h3 t] at ht; cases ht
  · exact h3
  · rw [h3.2.2.1 t a ht] at hb; cases hb
  · obtain ⟨_, -, -, ⟨h4, -⟩ | ⟨h4, h5, -⟩⟩ := h3.act t a ht
    · rw [h4] at hb; cases hb
    · rw [h4] at hb; exact absurd (Option.some.inj hb) h5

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
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hwx : a.waitx = none) (hev : x.ev = none)
    (hR : Real I c.st a.frame a.instrs s' f' l' x.mem) (hidl : a.boot ≠ none → (rs (some t)).r.st = .idle)
    (hent : Entered (rs (some t)) p1) (hG : GS S I M.K M.busy kp Φ p1 (.«%;%» (rs (some t)).S0 a.frame) a.instrs)
    (ho : (rs (some t)).o = (rs (some t)).r.own (rs (some t)).S0) (hwS : store.wf (rs (some t)).S0)
    (hπ : ∀ b k q, (rs (some t)).r.π (b, k) = some q → Shr (rs (some t)).S0 b)
    (hf : p1.t = .node f)
    (hP : AStep S I M.K M.busy (fun c' r' z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) c' r' z' l') p1.c p1.r (.«%;%» (rs (some t)).S0 a.frame) a.instrs)
    (hPO : ∀ S' (p' : PR S.A U), p'.S0 = S' → p'.w = (rs (some t)).w → GS S I M.K M.busy kp Φ p' (.«%;%» S' f') l' → p'.o = p'.r.own p'.S0 → store.wf S' →
      (∀ b k q, p'.r.π (b, k) = some q → Shr S' b) → (sdepth l' ≤ S.depth ∨ Mt S p'.r p'.c) → (a.boot = none ∨ p'.r.st = (rs (some t)).r.st) → PO M (some t) [{ a with frame := f', instrs := l' }] p') :
    Res1 M acts n c (c.setTop t (commit c.st s' x.mem) { a with frame := f', instrs := l' }) rs t (.thread t, x) := by
  obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := (.thread t, x))
  have hVw := h.virt t (by rw [ht]; simp)
  rw [ht] at hVw
  obtain ⟨B, B1, eB, hV, hRB, eC, hbr⟩ := bridge hVw h.wf hwS hwx hR
  have hLB := lenC_mems eB h.lenC
  have hDB := datC_mems eB h.datC
  have hown : owner (Actor.thread t) x = some t := rfl
  rw [hent.r] at hP
  obtain ⟨ι, y, cb, rd, wr, k1, k2, k3, k4, k5, k6, -, k8⟩ := hP
  have hhp : (rs (some t)).o.heap = hp (rs (some t)).r.π (rs (some t)).S0 := by rw [ho]; rfl
  have hgh : (rs (some t)).o.ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g) := by rw [ho]; rfl
  have hkn : (rs (some t)).o.know = (rs (some t)).r.kn := by rw [ho]; rfl
  have hkn1 : ((fun u => (rs u).o) (some t)).know ι = some (y, cb) := by show (rs (some t)).o.know ι = _; rw [hkn]; exact k1
  have hreg := (hs.know _ _ _ hkn1).1
  have hb : a.boot ≠ some 0 := fun hc => by rw [(boot_empty h ht hc ι).1] at hreg; cases hreg
  refine ⟨siw_race hs (atom_acc hs hRB rfl hown he hreg hkn1 k2 ((shr_virt hV).1 k3) k4 k5), fun hsc hqk => ?_⟩
  obtain ⟨f0, S2, S', bs, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hLC, hDC, g11, g12, g13, g14⟩ :=
    atom_step hs hLB hDB hRB rfl hown he hV hwS hreg hkn1
      (fun ι' y' c' h1 h2 h3 => ps_reg_uniq h hreg h1 h2 h3) k2 k3 k4 k5 k6 hsc
  have hv1 : RA.valid (hp (rs (some t)).r.π (rs (some t)).S0 ⊙ W.ri ι) := by
    have h1 := (hs.compat [some t] [ι] (by simp) (by simp)).1
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit] at h1
    rwa [hhp] at h1
  have hv2 : RA.valid (((tokG (rs (some t)).r.tok, (rs (some t)).r.g) : GG S.A U) ⊙ W.gi ι) := by
    have h1 := (hs.compat [some t] [ι] (by simp) (by simp)).2
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit] at h1
    rwa [hgh] at h1
  obtain ⟨hVS, r', f1, ri', gi', ki', jA, hor⟩ := k8 f0 _ _ _ g2 hv1 hv2 S2 bs g3 g4 g5 g6 g7 S' f' l' g8
  have hwS' : store.wf S' := step_wf_virt g8 (fun hw => k6 _ hw) hVS g4
  have hV0 : Virt (rs (some t)).S0 S' := virt_trans g3 hVS
  have hSc : ∀ {b}, Shr c.st b ↔ Shr (commit c.st s' x.mem) b := fun {b} => by
    rw [shr_mems eC, ← shr_virt g9, shr_virt hV0, hVw.shr]
  -- 남의 불변식은 그대로
  have hoK : ∀ ι' y' cb', ι' ≠ ι → W.reg ι' = some (y', cb') → ∀ k v, inY y' k → MemIs acts n y'.a k v → MemIs (upd acts n (some (.thread t, x))) (n + 1) y'.a k v :=
    fun ι' y' cb' hne h1 k v hk hm => g11 _ k v hm fun ⟨h4, h5⟩ => hne (ps_reg_uniq h hreg h1 h4 ⟨k, h5, hk⟩)
  have hothers : ∀ ι' y' cb' g, ι' ≠ ι → W.reg ι' = some (y', cb') → ValY (upd acts n (some (.thread t, x))) (n + 1) y' g → Busy M.busy ι' y' g → Hold c rs ι' :=
    fun ι' y' cb' g hne h1 h2 h3 => busy_keep hs h h1 (hoK ι' y' cb' hne h1) h2 h3
  have hVp : Virt S' (putR S' (W.ri ι)) := putR_virt _ _
  have hwp : store.wf (putR S' (W.ri ι)) := putR_wf hwS' fun b k q v hq => (h.wri ι b k q v hq).2
  obtain ⟨hwC, hVC, hOC⟩ := hbr _ _ _ g3 g4 g8 g9 hwS' hVp (fun _ _ => virt_trans hV0 hVp)
  have hhp' : ((fun u => (rs u).o) (some t)).heap = hp (rs (some t)).r.π («$sof» (.«%;%» (rs (some t)).S0 a.frame)) := hhp
  have hkn' : ((fun u => (rs u).o) (some t)).know = (rs (some t)).r.kn := hkn
  have hgh' : ((fun u => (rs u).o) (some t)).ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g) := hgh
  -- 맞바꾼다. 어느 갈래로 가는지는 척도와 나머지 증명에만 드러난다.
  have main : ∀ p' : PR S.A U, p'.r = r' → p'.w = (rs (some t)).w → p'.S0 = putR S' (W.ri ι) → p'.o = r'.own (putR S' (W.ri ι)) → (rs (some t)).mea.Step (Hold c rs) p'.mea →
      (sdepth l' ≤ S.depth ∨ Mt S p'.r p'.c) → GS S I M.K M.busy kp Φ p' (.«%;%» p'.S0 f') l' →
      Res1 M acts n c (c.setTop t (commit c.st s' x.mem) { a with frame := f', instrs := l' }) rs t (.thread t, x) := by
    intro p' er ew eS eo hmea hdep hGS
    refine ⟨siw_race hs (atom_acc hs hRB rfl hown he hreg hkn1 k2 ((shr_virt hV).1 k3) k4 k5), fun _ _ => ?_⟩
    have hst : a.boot = none ∨ p'.r.st = (rs (some t)).r.st := Classical.byCases .inl fun hn => .inr (by
      rcases jA.lin with ⟨e1, -⟩ | ⟨_, _, _, _, -, e2, -⟩
      · rw [er]; exact e1
      · rw [hidl hn] at e2; cases e2)
    have hW := g14 (r' := p'.o) (ri' := ri') (gi' := gi') (ki' := ki') (f1 := f1) jA.val
      (fun b k q v hq => by rw [eo] at hq; have := jA.fh b k q v hq; rwa [← hhp'] at this) (fun b k q v hq => by have := jA.fi b k q v hq; rwa [← hhp'] at this)
      (fun ι' p hp => by rw [eo] at hp; have := jA.kn ι' p hp; rwa [← hkn'] at this) (fun ι' p hp => by have := jA.kni ι' p hp; rwa [← hkn'] at this)
      jA.nw jA.nr (by rw [eo]; have := jA.uh; rwa [← hhp'] at this) (by rw [eo]; have := jA.ug; rwa [← hgh'] at this) jA.mean
    have hS := (siw_step hs hW).2
    refine ⟨p', W.swap ι ri' gi' ki', by rw [own_setR]; exact hS, ?_, ?_, fun _ => ⟨by rw [ht]; simp, by rw [setTop_stk ht]; simp, hmea⟩⟩
    · refine ps_next h ht hev rfl hwC (lenC_mems eC hLC) (datC_mems eC hDC) hOC (hVC p' ew eS) ew rfl ⟨rfl, fun ι' hn => by have hι : ι' ≠ ι := (fun e => by rw [e, hreg] at hn; cases hn); simp only [Conc.World.swap, upd, hι, ite_false, and_self]⟩ (fun hn => absurd hn hb) (fun ι' b k q v hq => ?_)
        (lin_next hs h hgh (by rw [eo, er]; rfl) (by rw [er]; exact jA.lin)) (fun ι' y' cb' g hr hv hbz => ?_) ?_
      · have old : ∀ ι0 q0, W.ri ι0 (b, k) = .own q0 v → Shr (commit c.st s' x.mem) b ∧ v < 256 := fun ι0 q0 h0 => by
          obtain ⟨h1, h2⟩ := h.wri ι0 b k q0 v h0
          exact ⟨hSc.1 h1, h2⟩
        simp only [Conc.World.swap, upd] at hq; split at hq
        · rcases jA.fi b k q v hq with ⟨q0, h0⟩ | ⟨-, q0, h0⟩
          · obtain ⟨h1, h2⟩ := hp_own h0
            exact ⟨hSc.1 (hVw.shr.1 (hπ b k q0 h1)), bval_lt256 hwS h2⟩
          · exact old ι q0 h0
        · exact old ι' q hq
      · by_cases hι : ι' = ι
        · subst hι
          rw [hreg] at hr; cases hr
          have hb1 := busy_uniq (valY_uniq (g13 f1 jA.val) hv) hbz
          rcases jA.bsy hb1 with h1 | ⟨h1, h2⟩
          · exact ⟨t, by rw [ht]; simp, by simp only [setR, ite_true]; rw [er]; exact h1⟩
          · obtain ⟨u, h3, h4⟩ := h.bsy _ y cb f0 hreg g1 h1
            refine ⟨u, h3, ?_⟩
            simp only [setR]; split
            · rename_i e; injection e with e; subst e; exact absurd h4 h2
            · exact h4
        · obtain ⟨u, h3, h4⟩ := hothers ι' y' cb' g hι hr hv hbz
          refine ⟨u, h3, ?_⟩
          simp only [setR]; split
          · rename_i e; injection e with e; subst e; rw [er]; exact jA.hld ι' hι h4
          · exact h4
      · have hal : (c.setTop t (commit c.st s' x.mem) { a with frame := f', instrs := l' }).stacks t ≠ [] := by rw [setTop_stk ht]; simp
        refine lw_step h.lw hs (fun u hu => by rw [setTop_stk ht, ite_eq_right hu]) (fun b w hb' hw => ?_) (fun _ _ hp => hp) (fun ι' y' cb' f2 f3 hr _ h2 h3 _ hor' => ?_)
          (fun ι' y' cb' _ _ hp => .inl (pnd_step hp (real_noq hR _ _)))
        · rw [setTop_stk ht, ite_eq_left rfl] at hb'; cases hb'
          have hw' : a.waitx = some w := hw
          rw [hwx] at hw'; cases hw'
        · by_cases hι : ι' = ι
          · subst hι
            rw [hreg] at hr; cases hr
            have h4 : Cont M.busy ι' y f0 ∨ ι' ∈ (rs (some t)).r.debt := hor'.imp (fun h5 => cont_uniq (valY_uniq g1 h2) h5) And.right
            rcases jA.dbt h4 with h5 | h5
            · exact .inl (cont_uniq (valY_uniq h3 (g13 f1 jA.val)) h5)
            · exact .inr (.inl ⟨hal, by rw [er]; exact h5⟩)
          · rcases hor' with h5 | ⟨-, h5⟩
            · exact .inl (cont_uniq (valY_uniq h3 fun k hk => hoK ι' y' cb' hι hr k _ hk (h2 k hk)) h5)
            · exact .inr (.inl ⟨hal, by rw [er]; exact jA.dho ι' hι h5⟩)
    · rw [setTop_stk ht, ite_eq_left rfl]
      rw [eS] at hGS
      exact hPO _ p' eS ew hGS (by rw [eo, er, eS]) hwp
        (fun b k q hq => (shr_virt (virt_symm (virt_trans hV0 hVp))).1 (jA.shr b k q (by rw [← er]; exact hq))) hdep hst
  rcases hor with ⟨k, d, j1, j2, j3, j4, j5, j6⟩ | ⟨c', hc', jd, a1, jG⟩
  · -- 되돌아간다
    obtain ⟨s1, -, g, s2, s3, -⟩ := hG.spin k j1
    obtain ⟨sd, a1, hgood⟩ := s3 _ _ _ j6
    rw [hent.r] at hgood s1 s3
    refine (main ⟨r', putR S' (W.ri ι), p1.c, p1.T, g a1, r'.own (putR S' (W.ri ι)), (rs (some t)).w⟩ rfl rfl rfl rfl
      (mea_back hent j1 rfl rfl (by show r'.hold = _; rw [hent.r, j3]; rfl) (by rw [j2]; exact h.bsy _ y cb f0 hreg g1 j5)) (.inl j4)
      ⟨by show Good S I M.K M.busy kp Φ (g a1) p1.c r' _ _; rw [j1, j3]; exact hgood, fun k' hk' => ?_⟩).2 hsc hqk
    have hk'' : p1.c = some k' := hk'
    rw [j1] at hk''; cases hk''
    subst j3
    exact ⟨s1, sd, g, s2, s3, by show Tr.Lt _ p1.T; rw [s2]; exact .single ⟨g, a1, rfl, rfl⟩⟩
  · rcases hc' with rfl | ⟨rfl, d, j3, jd'⟩
    · -- 떠난다
      exact (main ⟨r', putR S' (W.ri ι), none, f a1, f a1, r'.own (putR S' (W.ri ι)), (rs (some t)).w⟩ rfl rfl rfl rfl (mea_leave hent hG rfl ⟨f, a1, hf, rfl⟩) jd
        ⟨jG, fun k' hk' => by cases hk'⟩).2 hsc hqk
    · -- 머문다
      refine (main ⟨r', putR S' (W.ri ι), p1.c, p1.T, f a1, r'.own (putR S' (W.ri ι)), (rs (some t)).w⟩ rfl rfl rfl rfl
        (mea_child hent rfl rfl (by show r'.hold = _; rw [hent.r, j3]; rfl) ⟨f, a1, hf, rfl⟩) jd ⟨jG, fun k' hk' => ?_⟩).2 hsc hqk
      obtain ⟨s1, s1', g, s2, s3, s4⟩ := hG.spin k' hk'
      rw [hent.r] at s1 s1' s3
      subst j3
      exact ⟨s1, fun i hi => s1' i (jd' i hi), g, s2, s3, .trans (.single ⟨f, a1, hf, rfl⟩) s4⟩

end
end Jeongbon.Logic.Conc
