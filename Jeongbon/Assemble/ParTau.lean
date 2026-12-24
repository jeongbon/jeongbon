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

/-- 명령 목록만 바뀌는 조용한 내부 스텝 -/
theorem step_silent {t : Nat} {a : Activation} {x : WAct} {l' : List instr} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (ht : c.stacks t = [a]) (hev : x.ev = none) (hq : QuietA x.mem) (p' : PR S.A U) (hr : p'.r = (rs (some t)).r) (hS : p'.S0 = (rs (some t)).S0)
    (ho : p'.o = (rs (some t)).o)
    (H : ScAt (upd acts n (some (.thread t, x))) n → PO M (some t) [{ a with instrs := l' }] p' ∧ (rs (some t)).mea.Step (Hold c rs) p'.mea) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := l' }) rs t (.thread t, x) := by
  obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl hq p' (.inl (by rw [ho])) (by rw [ho]; exact .refl _) (fun ι p hp => .inl (by rwa [ho] at hp))
  refine ⟨h1, fun hsc => ⟨p', W, h2, ?_, ?_, fun _ => ⟨by rw [ht]; simp, by rw [setTop_stk ht]; simp, (H hsc).2⟩⟩⟩
  · refine ps_next h ht hev rfl h.wf h3 h4 (fun _ => virt_refl _) (by rw [hS]; exact h.virt t (by rw [ht]; simp)) rfl (fun _ => rfl) h.wri ?_ (fun ι y cb g hr' hv hb => ?_)
    · obtain ⟨σ, sts, g1, g2, g3, g4⟩ := h.lin
      refine ⟨σ, sts, g1, fun u => ?_, fun u b hu => ?_, g4⟩
      · rw [g2]; simp only [setR]; split
        · rename_i e; injection e with e; subst e; rw [hr]
        · rfl
      · simp only [setR] at hu; split at hu
        · subst u; exact g3 (some t) b (by rw [← ho]; exact hu)
        · exact g3 u b hu
    · obtain ⟨u, g1, g2⟩ := quiet_busy hs h hq hr' hv hb
      refine ⟨u, g1, ?_⟩
      simp only [setR]; split
      · rename_i e; injection e with e; subst e; rw [hr]; exact g2
      · exact g2
  · rw [setTop_stk ht, ite_eq_left rfl]; exact (H hsc).1

/-! ## 스레드가 하나의 꼴로 -/

/-- 살아 있는 스레드의 증명: 시작 함수와 호출을 한 꼴로 -/
structure Live (M : ConcMod I m S U) (a : Activation) (p : PR S.A U) (kp : Prop) (Φ : TR S.A U → state → List instr → Prop) : Prop where
  w1 : a.wait = none
  w2 : a.waitx = none
  o : p.o = p.r.own p.S0
  wf : store.wf p.S0
  π : ∀ b k q, p.r.π (b, k) = some q → Shr p.S0 b
  dep : sdepth a.instrs ≤ S.depth ∨ Mt S p.r p.c
  gs : GS S I M.K M.busy kp Φ p (.«%;%» p.S0 a.frame) a.instrs
  call : a.boot = none → kp
  vals : ∀ r z l, Φ r z l → ∃ us : List val, l = us.map val.to_instr
  back : ∀ (a' : Activation) (p' : PR S.A U), a'.boot = a.boot → a'.wait = none → a'.waitx = none → p'.o = p'.r.own p'.S0 → store.wf p'.S0 →
    (∀ b k q, p'.r.π (b, k) = some q → Shr p'.S0 b) → (sdepth a'.instrs ≤ S.depth ∨ Mt S p'.r p'.c) → (a.boot = none ∨ p'.r.st = p.r.st) →
    GS S I M.K M.busy kp Φ p' (.«%;%» p'.S0 a'.frame) a'.instrs → ∀ t, PO M (some t) [a'] p'

theorem live_of {u : Option Nat} {a : Activation} {p : PR S.A U} (h : PO M u [a] p) : ∃ kp Φ, Live M a p kp Φ := by
  rcases h with ⟨h, -⟩ | ⟨a0, e, h1, h2, h3, h4, h5, h6, h7⟩
  · cases h
  · cases e
    rcases h7 with ⟨b1, b2, b3⟩ | ⟨b1, b3⟩
    · refine ⟨_, _, h1, h2, h3, h4, h5, h6, b3, fun hn => (by rw [b1] at hn; cases hn), fun r z l hl => ⟨[], hl.2.1⟩, ?_⟩
      intro a' p' e1 e2 e3 e4 e5 e6 e7 e8 e9 t
      refine .inr ⟨a', rfl, e2, e3, e4, e5, e6, e7, .inl ⟨e1.trans b1, ?_, e9⟩⟩
      rcases e8 with e8 | e8
      · rw [b1] at e8; cases e8
      · exact e8.trans b2
    · refine ⟨_, _, h1, h2, h3, h4, h5, h6, b3, fun _ => trivial, fun r z l hl => ?_, ?_⟩
      · obtain ⟨-, -, vs, h, -⟩ := hl; exact ⟨vs, h⟩
      · intro a' p' e1 e2 e3 e4 e5 e6 e7 e8 e9 t
        exact .inr ⟨a', rfl, e2, e3, e4, e5, e6, e7, .inr ⟨e1.trans b1, e9⟩⟩

theorem alive_one {t : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) (c.stacks t) p) (hh : (c.stacks t).head? = some a) : c.stacks t = [a] := by
  rcases hp with ⟨h, -⟩ | ⟨a0, e, -⟩
  · rw [h] at hh; cases hh
  · rw [e] at hh ⊢; cases hh; rfl

variable {eb : EngineBounds}

/-- IL 스텝 -/
theorem res_tau {t : Nat} {a : Activation} {ρ : Snap} {s' f' is' g vs i k} {macts : List Act}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hst : IStep I noHost (mkConfig (withSnap c.st ρ) a.frame a.instrs) (mkConfig s' f' is'))
    (hfoc : focus a.frame a.instrs = some (g, vs, i, k)) (hm : macts = memActs (withSnap c.st ρ) s' g vs (growFailed a.frame a.instrs is') i) :
    Res1 M acts n c (c.setTop t (commit c.st s' macts) { a with frame := f', instrs := is' }) rs t
      (.thread t, ⟨none, some (flopsOf i), pagesOf (commit c.st s' macts), macts⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, hent, hG, f, hf, hsh⟩ := gs_open L.gs
  have hV := h.virt t (by rw [ht]; simp)
  have real : Fp.wild ∉ fpF a.frame a.instrs → Real I c.st a.frame a.instrs s' f' is' macts := fun hw =>
    ⟨⟨ρ, g, vs, i, k, _, hst, hfoc, hm⟩, hw⟩
  rcases hsh with ⟨-, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1
  · obtain ⟨us, e⟩ := L.vals _ _ _ h2
    rw [e] at hst; useI I, noHost
    exact (no_step_vals (valsOf_map us) hst).elim
  · rw [h1] at hst; useI I, noHost
    exact (no_step_trap hst).elim
  · refine step_plain (kp := kp) (Φ := Φ) hs h ht rfl (real fun hw => (h1.acc _ hw).elim) L.call hent hG L.o L.wf L.π hf h1 ?_
    intro S' p' e1 e2 e3 e4 e5 e6 e7
    subst e1
    exact L.back { a with frame := f', instrs := is' } p' rfl L.w1 L.w2 e4 e5 e6 e7 (.inr (by rw [e2])) e3 t
  · refine step_atom (kp := kp) (Φ := Φ) hs h ht rfl (real fun hw => ?_) hent hG L.o L.wf L.π hf h1 ?_
    · obtain ⟨_, _, _, _, _, -, -, -, -, -, h2, -⟩ := h1; exact h2 _ hw
    intro S' p' e1 e3 e4 e5 e6 e7 e8
    subst e1
    exact L.back { a with frame := f', instrs := is' } p' rfl L.w1 L.w2 e4 e5 e6 e7 (.inl e8) e3 t
  · obtain ⟨g1, vs1, vs0, x, ao, k1, aty, i1, kk, b, h2, h3, h4, h5, -⟩ := h1
    exact (notify_no_step h2 h4 (shr_snap.2 ((shr_virt hV).1 h5)) hst).elim

/-- 스택 고갈 -/
theorem res_exhaust {t : Nat} {a : Activation} {s' f' is'}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hD : S.depth < eb.minDepth)
    (hh : (c.stacks t).head? = some a) (hd : eb.minDepth ≤ depth a.instrs + (c.stacks t).length)
    (hst : IStep I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is')) (hlt : depth a.instrs < depth is') :
    Res1 M acts n c (c.setTop t c.st { a with instrs := [.TRAP] }) rs t (.thread t, ⟨none, some 0, pagesOf c.st, []⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp hd
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, hent, hG, f, hf, hsh⟩ := gs_open L.gs
  have hV := h.virt t (by rw [ht]; simp)
  obtain ⟨hfp, S', hst'⟩ := deep_step hV L.wf hst hlt
  rcases hsh with ⟨-, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1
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
    let p' : PR S.A U := ⟨(rs (some t)).r, (rs (some t)).S0, p1.c, p1.T, f a1, (rs (some t)).o⟩
    have hM' : Mt S p'.r p'.c := by rw [hent.r] at hMt; exact hMt
    refine step_silent hs h ht rfl quiet_nil p' rfl rfl rfl fun _ => ⟨?_, ?_⟩
    · refine L.back { a with instrs := [.TRAP] } p' rfl L.w1 L.w2 L.o L.wf L.π (.inr hM') (.inr rfl) ⟨?_, fun k hk => ?_⟩ t
      · show Good S I M.K M.busy kp Φ (f a1) _ _ _ _
        rw [hg]; exact .inr (.inl ⟨hM', rfl⟩)
      · have := hM'.1; rw [hk] at this; cases this
    · exact mea_child hent rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) ⟨f, a1, hf, rfl⟩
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

/-- 깨우기(경계 밖이면 trap)와 기다리기의 경우를 한데 모은 꼴 -/
theorem live_notify {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) {g vs i k} (hf : focus a.frame a.instrs = some (g, vs, i, k))
    (hw : ∀ ws, fpP g ws i = [.wild]) : ∃ p1, Entered p p1 ∧ GS S I M.K M.busy kp Φ p1 (.«%;%» p.S0 a.frame) a.instrs ∧ ∃ f, p1.t = .node f ∧
      NStep S (fun z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) p1.c p1.r z' l') p1.c p1.r (.«%;%» p.S0 a.frame) a.instrs := by
  obtain ⟨p1, hent, hG, hsh⟩ := gs_open L.gs
  obtain ⟨f, h1, h2⟩ := shape_wild (z := .«%;%» p.S0 a.frame) hf hw L.vals hsh
  exact ⟨p1, hent, hG, f, h1, h2⟩

theorem live_no_wait {a : Activation} {p : PR S.A U} (L : Live M a p kp Φ) {g vs nt x ao k}
    (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k)) : False := by
  obtain ⟨p1, -, -, f, -, g1, vs1, vs0, x', ao', k1, aty, i1, kk, b, h2, -⟩ := live_notify L hf (fun _ => rfl)
  have h2' : focus a.frame a.instrs = _ := h2
  rw [hf] at h2'; cases h2'

theorem quiet_lenRd (ma v : Nat) : QuietA [lenRd ma v] := fun x hx => by
  simp only [List.mem_singleton] at hx; exact .inl ⟨_, _, hx⟩

theorem len_is {yy : Actor × WAct} (h : PS M acts n c rs W) (hsc : ScAt (upd acts n (some yy)) n) {ma v : Nat} {q : List Act} (hy : yy.2.mem = lenRd ma v :: q) :
    v = (bytesOf c.st ma).length := by
  obtain ⟨e, he, hea⟩ := trace_new (acts := acts) (n := n) (yy := yy)
  refine read_len h.lenC hsc he (b := lenRd ma v) ?_ rfl
  unfold actAt; rw [hea, hy]
  simp [List.find?, lenRd, isQueue, loc?, lenLoc, lenReg]

theorem res_notify {t : Nat} {a : Activation} {g vs vs0 x ao k} {aty : numtype} {i kk} {ma v j : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST .I32 kk]) (hj : j ≤ numNat .I32 kk) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) }) rs t
      (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v, .NOTIFY (dataLoc ma (numNat aty i + uNval ao.OFFSET)) j (numNat .I32 kk)]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨p1, hent, hG, f, hf1, g1, vs1, vs0', x', ao', k1, aty', i1, kk', b, h2, h3, h4, h5, h6, h7, h8⟩ := live_notify L hf (fun _ => rfl)
  have h2' : focus a.frame a.instrs = _ := h2
  rw [hf] at h2'; cases h2'
  rw [hv] at h3
  have e := List.append_inj' h3 rfl
  obtain ⟨rfl, e⟩ := e
  cases e
  obtain ⟨hd, a1, hgood⟩ := h8 j hj
  let p' : PR S.A U := ⟨(rs (some t)).r, (rs (some t)).S0, p1.c, p1.T, f a1, (rs (some t)).o⟩
  refine step_silent hs h ht rfl ?_ p' rfl rfl rfl fun _ => ⟨?_, ?_⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr rfl
  · rw [hent.r] at hd hgood
    refine L.back { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) } p' rfl L.w1 L.w2 L.o L.wf L.π hd (.inr rfl) ⟨hgood, fun k hk => ?_⟩ t
    obtain ⟨s1, g, s2, s3, s4⟩ := hG.spin k hk
    rw [hent.r] at s1 s3
    exact ⟨s1, g, s2, s3, .trans (.single ⟨f, a1, hf1, rfl⟩) s4⟩
  · exact mea_child hent rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) ⟨f, a1, hf1, rfl⟩

theorem res_notifyTrap {t : Nat} {a : Activation} {g vs vs0 x ao k l'} {aty : numtype} {i kk} {ma v : Nat}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some a) (hf : focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k))
    (hv : vs = vs0 ++ [.CONST aty i, .CONST .I32 kk]) (hma : sharedAddr c.st g x = some ma)
    (hbad : numNat aty i + uNval ao.OFFSET + 4 > v ∨ (numNat aty i + uNval ao.OFFSET) % 4 ≠ 0) :
    Res1 M acts n c (c.setTop t c.st { a with instrs := l' }) rs t (.thread t, ⟨none, some 0, pagesOf c.st, [lenRd ma v]⟩) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  refine step_silent hs h ht rfl (quiet_lenRd _ _) (rs (some t)) rfl rfl rfl fun hsc => ?_
  exfalso
  obtain ⟨p1, -, -, f, -, g1, vs1, vs0', x', ao', k1, aty', i1, kk', b, h2, h3, h4, h5, h6, h7, -⟩ := live_notify L hf (fun _ => rfl)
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
  rw [← virt_len (h.virt t (by rw [ht]; simp)), ← hl] at h6'
  rcases hbad with hb | hb
  · omega
  · exact hb h7

end
end Jeongbon.Logic.Conc
