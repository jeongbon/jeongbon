import Jeongbon.Assemble.ParView

/-!
# 여러 스레드 조립: 실행 스텝 (무신뢰, design.md 8.6)

스레드의 내부 스텝(`tau`)이 상태 해석을 지키고 척도를 줄인다. 자기 것만 만지는 스텝, 불변식의 원자 스텝(호출이 일어나는
순간을 품는다), 되돌아가는 스핀, 깨우기, 스택 고갈.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

theorem own_setR {A U : Type} (rs : Option Nat → PR A U) (u : Option Nat) (p : PR A U) :
    (fun v => (setR rs u p v).o) = setR (fun v => (rs v).o) u p.o := by
  funext v; simp only [setR]; split <;> rfl

theorem bval_lt256 {S : store} (hw : store.wf S) {a k v : Nat} (h : bval S a k = some v) : v < 256 := by
  have hm : ∀ m ∈ S.MEMS, meminst.wf m := by cases hw; assumption
  unfold bval at h
  cases ha : S.MEMS[a]? with
  | none => unfold bytesOf at h; rw [ha] at h; cases h
  | some m =>
    rw [bytes_get ha] at h
    have hmw := hm m (List.mem_of_getElem? ha)
    cases hb : m.BYTES[k]? with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h
      cases hmw with
      | mk _ h2 =>
        have := h2 b (List.mem_of_getElem? hb)
        cases this; rename_i h3
        simp only [byteVal] at h; subst h
        simp at h3; omega

/-- 가상 저장소 안에서만 바꾼 스텝의 결과는 적격하다 -/
theorem step_wf_virt {I : Impl} {S S' : store} {f f' : frame} {l l' : List instr} (hst : IStep I noHost (mkConfig S f l) (mkConfig S' f' l'))
    (hwild : Fp.wild ∉ fpF f l) (hV : Virt S S') (hw : store.wf S) : store.wf S' := by
  useI I, noHost
  have hwf : frame.wf f := by have := step_src_wf hst _ _ rfl; cases this; assumption
  obtain ⟨M', hU, -⟩ := step_sloc noHost_nil hst _ _ _ _ _ _ rfl rfl S.MEMS
    ⟨rfl, fun a m1 m2 h1 h2 => by rw [h1] at h2; cases h2; rfl⟩ hw hw hwf
    (fun x _ a m1 m2 _ h1 h2 => by rw [h1] at h2; cases h2; rfl) (fun x hx => by
      cases x with
      | wild => exact absurd hx hwild
      | mem a ea n w =>
        cases a <;> cases ea <;> cases w <;> try trivial
        intro m1 m2 h1 h2 _ _; rw [h1] at h2; cases h2; rfl
      | _ => trivial)
  have hM : ∀ m ∈ S.MEMS, meminst.wf m := by cases hw; assumption
  have hM' : ∀ m ∈ S'.MEMS, meminst.wf m := by
    rcases hU with ⟨h, -⟩ | ⟨a, ea, bs, -, -, hb, h, -⟩
    · rw [h]; exact hM
    · rw [h]; exact mem_wf_wr hM hb _ _
  rw [hV.pm]
  cases hw; constructor <;> assumption

/-- IL 스텝은 대기 큐 동작을 내지 않는다 -/
theorem memActs_noq (sρ s' : store) (g : frame) (vs : List instr) (failed : Prop) (i : instr) :
    ∀ y ∈ memActs sρ s' g vs failed i, isQueue y = false := by
  have h1 : ∀ (a ea nb : Nat) (k : Kind) (nt al : Bool), ∀ y ∈ accActs sρ s' a ea nb k nt al, isQueue y = false := by
    intro a ea nb k nt al y hy
    unfold accActs at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · rfl
    · split at hy
      · have hy := List.mem_singleton.1 hy
        cases k <;> subst hy <;> rfl
      · cases hy
  have h2 : ∀ x ao pos N k int seq, ∀ y ∈ acc sρ s' g vs x ao pos N k int seq, isQueue y = false := by
    intro x ao pos N k int seq y hy
    unfold acc at hy; split at hy
    · exact h1 _ _ _ _ _ _ y hy
    · cases hy
  have h3 : ∀ x o, ∀ y ∈ lenActs sρ g x o, isQueue y = false := by
    intro x o y hy
    unfold lenActs at hy; split at hy
    · have := List.mem_singleton.1 hy; subst this; rfl
    · cases hy
  intro y hy
  unfold memActs at hy
  split at hy <;> first
    | exact h2 _ _ _ _ _ _ _ y hy
    | exact h3 _ _ y hy
    | (simp only [List.mem_singleton] at hy; subst hy; rfl; done)
    | (cases hy; done)
    | skip
  · split at hy
    · split at hy
      · have := List.mem_singleton.1 hy; subst this; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rfl
    · cases hy
  · rcases List.mem_append.1 hy with hy | hy
    · exact h3 _ _ y hy
    · split at hy
      · cases hy
      · exact h3 _ _ y hy

theorem real_noq {I : Impl} {B : store} {f f' : frame} {l l' : List instr} {s' : store} {x : WAct} (h : Real I B f l s' f' l' x.mem) (l0 : Relaxed.Loc) (a : Act) :
    ¬ QAt l0 x a := by
  intro hq
  obtain ⟨h1, h2⟩ := find_queue hq
  obtain ⟨ρ, g, vs, i, k, failed, hst, hf, hm⟩ := h.ex
  rw [hm] at h1
  rw [memActs_noq _ _ _ _ _ _ _ h1] at h2; cases h2

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}
  {acts : Nat → Option (Actor × WAct)} {n : Nat} {c : Cfg} {rs : Option Nat → PR S.A U} {W : Conc.World (GG S.A U)}

theorem setTop_stk {c : Cfg} {t u : Nat} {s : store} {a a' : Activation} (ht : c.stacks t = [a]) :
    (c.setTop t s a').stacks u = if u = t then [a'] else c.stacks u := by
  simp only [Cfg.setTop, upd, ht]; split <;> rfl

theorem ps_reg_uniq (h : PS M acts n c rs W) {ι ι' : Nat} {y y' : ILoc} {cb cb' : Nat} (h1 : W.reg ι = some (y, cb)) (h2 : W.reg ι' = some (y', cb'))
    (ha : y'.a = y.a) (hk : ∃ k, inY y k ∧ inY y' k) : ι' = ι := by
  rcases h.ph with ⟨-, -, -, -, h3, -⟩ | ⟨_, _, -, -, -, -, -, h3, -⟩ | ⟨_, -, -, -, h3, -⟩
  · rw [(h3 ι).1] at h1; cases h1
  · rw [(h3 ι).1] at h1; cases h1
  · obtain ⟨y1, h4, h5⟩ := (h3 _ _).1 h1
    obtain ⟨y2, h6, h7⟩ := (h3 _ _).1 h2
    cases h5; cases h7
    exact M.Yd _ _ _ _ h4 h6 ha hk

theorem hist_silent {yy : Actor × WAct} (h : yy.2.ev = none) : history (upd acts n (some yy)) (n + 1) = history acts n := by
  rw [history_upd, h]; simp

/-- 맡긴 몫의 닻은 스텝이 늘어도 그대로다 -/
theorem anc_step {f : Nat → Option Nat} (h : ∀ ι e, f ι = some e → e < n ∧ ∃ x, acts e = some x ∧ x.2.ev.isSome) {y : Option (Actor × WAct)} :
    ∀ ι e, f ι = some e → e < n + 1 ∧ ∃ x, upd acts n y e = some x ∧ x.2.ev.isSome := fun ι e he => by
  obtain ⟨h1, x, h2, h3⟩ := h ι e he
  exact ⟨by omega, x, by simp only [upd, show e ≠ n by omega, ite_false]; exact h2, h3⟩

/-- 내부 스텝 뒤의 상태 해석 -/
theorem ps_next {yy : Actor × WAct} {t : Nat} {a a' : Activation} {B' : store} {p' : PR S.A U} {W' : Conc.World (GG S.A U)}
    (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hev : yy.2.ev = none) (hb : a'.boot = a.boot) (hwf : store.wf B')
    (hLC : LenC (upd acts n (some yy)) (n + 1) B') (hDC : DatC (upd acts n (some yy)) (n + 1) B')
    (hO : Ot M (rs (some t)).w.2 c.st B' (a.boot = none)) (hV : Vw M p' B' [a']) (hw : p'.w = (rs (some t)).w) (hreg : W'.reg = W.reg)
    (hpl : W'.anc = W.anc ∧ ∀ ι, W.reg ι = none → W'.ri ι = W.ri ι ∧ W'.gi ι = W.gi ι) (hW : a.boot = some 0 → W' = W)
    (hwri : ∀ ι b k q v, W'.ri ι (b, k) = .own q v → Shr B' b ∧ v < 256)
    (hlin : ∃ σ sts, LinRun S (history acts n) σ sts ∧ (∀ u, sts u = (setR rs (some t) p' (some u)).r.st) ∧
      (∀ u b, (setR rs (some t) p' u).o.ghost.1 = .some b → b = σ) ∧ ∀ ι b, (W'.gi ι).1 = .some b → b = σ)
    (hbsy : ∀ ι y cb f, W.reg ι = some (y, cb) → ValY (upd acts n (some yy)) (n + 1) y f → Busy M.busy ι y f →
      ∃ u, c.stacks u ≠ [] ∧ ι ∈ (setR rs (some t) p' (some u)).r.hold)
    (hlw : Lw M (upd acts n (some yy)) (n + 1) (c.setTop t B' a') (setR rs (some t) p') W') :
    PS M (upd acts n (some yy)) (n + 1) (c.setTop t B' a') (setR rs (some t) p') W' := by
  have alive : ∀ u, (c.setTop t B' a').stacks u ≠ [] ↔ c.stacks u ≠ [] := by
    intro u; rw [setTop_stk ht]; split
    · subst u; simp [ht]
    · rfl
  have hh := hist_silent (acts := acts) (n := n) hev
  refine ⟨h.mdl, h.hn, hwf, hLC, hDC, fun u hu => ?_, hwri, by rw [hh]; exact hlin, fun ι y cb f h1 h2 h3 => ?_, ?_, ?_, ?_, by rw [hh]; exact h.cnt, by rw [hpl.1]; exact anc_step h.anc⟩
  · by_cases hut : u = t
    · subst hut; rw [setR_eq, setTop_stk ht, ite_eq_left rfl]; exact hV
    · have hu' := (alive u).1 hu
      rw [setR_ne hut, setTop_stk ht, ite_eq_right hut]
      rcases h.ph with ⟨-, -, h3, -⟩ | ⟨t0, a0, h3, -, -, -, h4, -⟩ | ⟨_, -, -, -, -, h3 | ⟨hs, h3⟩⟩
      · exact absurd (h3 u) hu'
      · have e1 : t = t0 := Classical.byContradiction fun hc => by rw [h4 t hc] at ht; cases ht
        have e2 : u = t0 := Classical.byContradiction fun hc => hu' (h4 u hc)
        exact absurd (e2.trans e1.symm) hut
      · exact vw_other (h.virt u hu') hO (fun _ => h3.2.2.1 t a ht) fun hs => absurd hs h3.1
      · obtain ⟨b, hb'⟩ := h3.one u hu'
        exact vw_other (h.virt u hu') hO (fun hn => absurd hs hn) fun _ => h3.djt ht hb' hut
  · rw [hreg] at h1
    obtain ⟨u, h4, h5⟩ := hbsy ι y cb f h1 h2 h3
    exact ⟨u, (alive u).2 h4, h5⟩
  · exact hlw
  · obtain ⟨L, hL⟩ := h.fin; exact ⟨L, fun u hu => hL u ((alive u).1 hu)⟩
  · rcases h.ph with ⟨-, -, h3, -⟩ | ⟨t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨cb, h4, h6, h7, h8, h9⟩
    · rw [h3 t] at ht; cases ht
    · have e1 : t = t0 := Classical.byContradiction fun hc => by rw [h5 t hc] at ht; cases ht
      subst e1
      rw [ht] at h1; cases h1
      refine .boot t a' (by rw [setTop_stk ht, ite_eq_left rfl]) (hb.trans h2) h3 (by rw [hh]; exact h4) (fun u hu => ?_)
        (by rw [hW h2]; exact h6) (by rw [hh]; exact h7) (by rw [setR_w hw]; exact h8) (fun hs => ?_)
      · rw [setTop_stk ht, ite_eq_right hu]; exact h5 u hu
      · rcases hO with ⟨hn, -⟩ | ⟨-, k1, k2⟩
        · exact absurd hs hn
        · exact ⟨(h9 hs).1.trans k2, (h9 hs).2.frm k1⟩
    · refine .ready cb (by rw [hh]; exact h4) (by omega) ?_ (by rw [hreg]; exact h8) ?_
      · obtain ⟨x, h10, h11⟩ := h7
        exact ⟨x, by simp only [upd, show cb ≠ n by omega, ite_false]; exact h10, h11⟩
      · rw [hh]
        rcases h9 with ⟨hs, k1, k2, k3⟩ | ⟨hs, k⟩
        · refine .inl ⟨hs, k1, fun u b hu => ?_, ?_⟩
          · rw [setTop_stk ht] at hu; split at hu
            · cases hu; exact hb.trans (k2 t a ht)
            · exact k2 u b hu
          · rcases hO with ⟨-, k4⟩ | ⟨hn, -⟩
            · exact M.baseV _ _ _ k3 (k4 (k2 t a ht))
            · exact absurd hn hs
        · rcases hO with ⟨hn, -⟩ | ⟨-, k1, k2⟩
          · exact absurd hs hn
          · exact .inr ⟨hs, sp_int k ht hb hw k1 k2 rfl rfl (fun u => setTop_stk ht) fun i => ⟨(hpl.2 _ (reg_pl h8 i)).1, (hpl.2 _ (reg_pl h8 i)).2, by rw [hpl.1]⟩⟩

/-- 다른 위치의 값은 그대로라면 빌려 간 이도 그대로다 -/
theorem busy_keep {yy : Actor × WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) {ι : Nat} {y : ILoc} {cb : Nat} {f : Nat → Nat}
    (hreg : W.reg ι = some (y, cb)) (hkeep : ∀ k v, inY y k → MemIs acts n y.a k v → MemIs (upd acts n (some yy)) (n + 1) y.a k v)
    (hv : ValY (upd acts n (some yy)) (n + 1) y f) (hb : Busy M.busy ι y f) : ∃ t, c.stacks t ≠ [] ∧ ι ∈ (rs (some t)).r.hold := by
  obtain ⟨f0, h0, -⟩ := hs.ws ι y cb hreg
  have h1 : ValY (upd acts n (some yy)) (n + 1) y f0 := fun k hk => hkeep k _ hk (h0 k hk)
  exact h.bsy ι y cb f0 hreg h0 (busy_uniq (valY_uniq h1 hv) hb)

/-- 열쇠는 한 곳에만 있다 -/
theorem tok_uniq (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) {u : Option Nat} {b b' : S.A} (hu : (rs u).o.ghost.1 = .some b) :
    (∀ v, (rs v).o.ghost.1 = .some b' → v = u) ∧ ∀ ι, (W.gi ι).1 ≠ .some b' := by
  constructor
  · intro v hv
    refine Classical.byContradiction fun hne => ?_
    have h1 := (hs.compat [v, u] [] (by simp [hne]) (by simp)).2
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit] at h1
    have h2 : RA.valid ((rs v).o.ghost.1 ⊙ (rs u).o.ghost.1) := h1.1
    rw [hv, hu] at h2; exact ExR.not_both h2
  · intro ι hι
    have h1 := (hs.compat [u] [ι] (by simp) (by simp)).2
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit] at h1
    have h2 : RA.valid ((rs u).o.ghost.1 ⊙ (W.gi ι).1) := h1.1
    rw [hu, hι] at h2; exact ExR.not_both h2

theorem tok_uniqI (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) {ι : Nat} {b b' : S.A} (hu : (W.gi ι).1 = .some b) :
    (∀ v, (rs v).o.ghost.1 ≠ .some b') ∧ ∀ ι', (W.gi ι').1 = .some b' → ι' = ι := by
  constructor
  · intro v hv; exact (tok_uniq (b' := b) hs hv).2 ι hu
  · intro ι' hι
    refine Classical.byContradiction fun hne => ?_
    have h1 := (hs.compat [] [ι', ι] (by simp) (by simp [hne])).2
    simp only [List.map_cons, List.map_nil, RA.big, RA.op_unit, RA.unit_op] at h1
    have h2 : RA.valid ((W.gi ι').1 ⊙ (W.gi ι).1) := h1.1
    rw [hu, hι] at h2; exact ExR.not_both h2

/-- 알고 있는 이름의 저장소 상태 -/
def Hold (c : Cfg) (rs : Option Nat → PR S.A U) (ι : Nat) : Prop := ∃ v, c.stacks v ≠ [] ∧ ι ∈ (rs (some v)).r.hold

/-- 한 스텝의 결과 -/
def Res1 (M : ConcMod I m S U) (acts : Nat → Option (Actor × WAct)) (n : Nat) (c c' : Cfg) (rs : Option Nat → PR S.A U) (t : Nat) (yy : Actor × WAct) : Prop :=
  NoRaceAt (upd acts n (some yy)) n ∧ (ScAt (upd acts n (some yy)) n → QueuesOk (upd acts n (some yy)) (n + 1) → ∃ p' W', SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) W' ∧
    PS M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W' ∧ PO M (some t) (c'.stacks t) p' ∧
    (yy.2.ev = none → c.stacks t ≠ [] ∧ c'.stacks t ≠ [] ∧ (rs (some t)).mea.Step (Hold c rs) p'.mea))

variable {kp : Prop} {Φ : TR S.A U → state → List instr → Prop}

/-- **자기 것만 만지는 스텝** -/
theorem step_plain {t : Nat} {a : Activation} {x : WAct} {s' : store} {f' : frame} {l' : List instr} {p1 : PR S.A U} {f : TX S.A U → Tr (TX S.A U)}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hwx : a.waitx = none) (hev : x.ev = none)
    (hR : Real I c.st a.frame a.instrs s' f' l' x.mem)
    (hkp : ¬ M.sep → a.boot = none → kp) (hent : Entered (rs (some t)) p1) (hG : GS S I M.K M.busy kp Φ p1 (.«%;%» (rs (some t)).S0 a.frame) a.instrs)
    (ho : (rs (some t)).o = (rs (some t)).r.own (rs (some t)).S0) (hwS : store.wf (rs (some t)).S0)
    (hπ : ∀ b k q, (rs (some t)).r.π (b, k) = some q → Shr (rs (some t)).S0 b)
    (hf : p1.t = .node f)
    (hP : PStep S I kp (fun z' l' => ∃ a, Good S I M.K M.busy kp Φ (f a) p1.c p1.r z' l') p1.c p1.r (.«%;%» (rs (some t)).S0 a.frame) a.instrs)
    (hPO : ∀ S' (p' : PR S.A U), p'.S0 = S' → p'.w = (rs (some t)).w → p'.r = (rs (some t)).r → GS S I M.K M.busy kp Φ p' (.«%;%» S' f') l' → p'.o = p'.r.own p'.S0 → store.wf S' →
      (∀ b k q, p'.r.π (b, k) = some q → Shr S' b) → (sdepth l' ≤ S.depth ∨ Mt S p'.r p'.c) → PO M (some t) [{ a with frame := f', instrs := l' }] p') :
    Res1 M acts n c (c.setTop t (commit c.st s' x.mem) { a with frame := f', instrs := l' }) rs t (.thread t, x) := by
  obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := (.thread t, x))
  have hVw := h.virt t (by rw [ht]; simp)
  rw [ht] at hVw
  obtain ⟨B, B1, eB, hV, hRB, eC, hbr⟩ := bridge hVw h.wf hwS hwx hR
  have hLB := lenC_mems eB h.lenC
  have hDB := datC_mems eB h.datC
  have hacc : ∀ y ∈ fpF a.frame a.instrs, AccP (rs (some t)).r.π (rs (some t)).S0 y := by
    intro y hy; have := hP.acc y hy; rwa [hent.r] at this
  have hh : ((fun u => (rs u).o) (some t)).heap = hp (rs (some t)).r.π (rs (some t)).S0 := by show (rs (some t)).o.heap = _; rw [ho]; rfl
  have hown : owner (Actor.thread t) x = some t := rfl
  refine ⟨siw_race hs (plain_acc hs hDB hRB rfl hown he hV hh hacc), fun hsc _ => ?_⟩
  obtain ⟨S', hst, hV', hlen, hshr, hLC, hDC, hW⟩ := plain_step hs hLB hDB hRB rfl hown he hV hwS hh hπ hacc hsc
  obtain ⟨hwz, hkr, hdep, a1, hgood⟩ := hP.next _ _ hst
  have hwS' : store.wf S' := store_wf_of hwz
  let p' : PR S.A U := ⟨(rs (some t)).r, S', p1.c, p1.T, f a1, (rs (some t)).r.own S', (rs (some t)).w⟩
  obtain ⟨hwC, hVC, hOC⟩ := hbr _ _ _ (virt_refl _) hwS hst hV' hwS' (virt_refl _) (fun hs hb => hkr.virt (hkp hs hb))
  have hS := (siw_step hs hW).2
  have hoe : ({ ((fun u => (rs u).o) (some t)) with heap := hp (rs (some t)).r.π S' } : OwnR (GG S.A U)) = p'.o := by
    show ({ (rs (some t)).o with heap := _ } : OwnR (GG S.A U)) = _; rw [ho]; rfl
  rw [hoe] at hS
  have hnY := plain_noY hs (plain_acc hs hDB hRB rfl hown he hV hh hacc) hDB hRB rfl hV hh hacc
  have hG' : GS S I M.K M.busy kp Φ p' (.«%;%» S' f') l' := by
    refine ⟨by rw [hent.r] at hgood; exact hgood, fun k hk => ?_⟩
    obtain ⟨h1, h1', g, h2, h3, h4⟩ := hG.spin k hk
    rw [hent.r] at h1 h1' h3
    exact ⟨h1, h1', g, h2, h3, .trans (.single ⟨f, a1, hf, rfl⟩) h4⟩
  refine ⟨p', W, by rw [own_setR]; exact hS, ?_, ?_, fun _ => ⟨by rw [ht]; simp, by rw [setTop_stk ht]; simp, mea_child hent rfl rfl (by show (rs (some t)).r.hold = _; rw [hent.r]) ⟨f, a1, hf, rfl⟩⟩⟩
  · refine ps_next h ht hev rfl hwC (lenC_mems eC hLC) (datC_mems eC hDC) hOC (hVC p' rfl rfl) rfl rfl ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩ (fun _ => rfl) (fun ι b k q v hq => ?_) ?_ (fun ι y cb g hreg hv hb => ?_) ?_
    · obtain ⟨h1, h2⟩ := h.wri ι b k q v hq
      exact ⟨(shr_mems eC).2 ((shr_virt hV').1 ((hshr b).2 (hVw.shr.2 h1))), h2⟩
    · obtain ⟨σ, sts, h1, h2, h3, h4⟩ := h.lin
      refine ⟨σ, sts, h1, fun u => ?_, fun u b hu => ?_, h4⟩
      · rw [h2]; simp only [setR]; split
        · rename_i e; injection e with e; subst e; rfl
        · rfl
      · simp only [setR] at hu; split at hu
        · subst u; exact h3 (some t) b (by rw [ho]; exact hu)
        · exact h3 u b hu
    · obtain ⟨u, h1, h2⟩ := busy_keep hs h hreg (fun k v hk hm => by
        apply memIs_keep hm
        rintro ⟨e', he', x', hx', -, hkx⟩
        rw [he] at he'; cases he'
        exact hnY ι y cb hreg x' k hx' hkx hk) hv hb
      refine ⟨u, h1, ?_⟩
      simp only [setR]; split
      · rename_i e; injection e with e; subst e; exact h2
      · exact h2
    · refine lw_keep h.lw hs (fun u hu => by rw [setTop_stk ht, ite_eq_right hu]) (fun b w hb hw => ?_) (fun _ _ hp => hp) (fun ι y cb hreg k v hk hm => ?_)
        (fun _ ι hι => ⟨by rw [setTop_stk ht]; simp, hι⟩) (fun l => real_noq hR l _)
      · rw [setTop_stk ht, ite_eq_left rfl] at hb; cases hb
        have hw' : a.waitx = some w := hw
        rw [hwx] at hw'; cases hw'
      · apply memIs_keep hm
        rintro ⟨e', he', x', hx', -, hkx⟩
        rw [he] at he'; cases he'
        exact hnY ι y cb hreg x' k hx' hkx hk
  · rw [setTop_stk ht, ite_eq_left rfl]
    exact hPO S' p' rfl rfl rfl hG' rfl hwS' (fun b k q hq => (hshr b).2 (hπ b k q hq)) (by rw [hent.r] at hdep; exact hdep)

end
end Jeongbon.Logic.Conc
