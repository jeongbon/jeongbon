import Jeongbon.Logic.Resolve
import Jeongbon.Assemble.ParEv

/-!
# 여러 스레드 조립: 인스턴스화와 시작 함수의 끝 (무신뢰, design.md 8.6)
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}
  {acts : Nat → Option (Actor × WAct)} {n : Nat} {c : Cfg} {rs : Option Nat → PR S.A U} {W : Conc.World (GG S.A U)}

theorem empty_no_reg {W : Conc.World (GG S.A U)} (h : EmptyW W) {ι : Nat} {p} (hr : W.reg ι = some p) : False := by
  rw [(h ι).1] at hr; cases hr

/-- 바깥이 지키는 것 (두 명세의 공통) -/
def HostM (M : ConcMod I m S U) (w : Jeongbon.World Ev) : Prop := ∀ h ev, w.allows h ev →
  (ev = .instantiate M.xs0 ∧ ∀ ys, Event.instantiate ys ∉ h) ∨ (M.sep ∧ ev = .instantiate xs1 ∧ Event.instantiated ∈ h ∧ ∀ n, M.cap = some n → instCount h < n) ∨
  (∃ t i nm args, ev = .call t i nm args ∧ nm ∈ S.names ∧ pending h t = none ∧ S.req nm args ∧ (M.sep → ∀ u nm' args', Event.call u i nm' args' ∈ h → u = t) ∧ (M.sep → ¬ Crashed h i)) ∨
  ev = .terminate

theorem res_inst {t : Nat} {xs : List HostExtern} {s1 hn axs s2 f il} {x : WAct}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hal : xs = M.xs0 ∧ ∀ ys, Event.instantiate ys ∉ history acts n)
    (h1 : allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, axs)) (h2 : IInstantiate I s1 c.mdl axs = some (mkConfig s2 f il))
    (hev : x.ev = some (.instantiate xs)) (hx : x.mem = initActs c.st s2) :
    Res2 M acts n { c with st := s2, insts := c.insts ++ [⟨t, .booting, f.MODULE⟩], hostName := hn, stacks := upd c.stacks t (⟨some c.insts.length, f, il, none, none⟩ :: c.stacks t) } rs t (.host t, x) := by
  obtain ⟨rfl, hno⟩ := hal
  have hh := hist_ev (acts := acts) (n := n) (yy := (.host t, x)) hev
  rcases h.ph with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ | ⟨_, _, -, -, -, ⟨xs, g4⟩, -⟩ | ⟨_, ⟨xs, g4⟩, -⟩
  · rw [g2] at h1 hx
    rw [h.hn, h.mdl, M.alloc0] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    rw [h.mdl, M.link] at h2
    simp only [mkConfig, Option.some.injEq, config.«%;%».injEq, state.«%;%».injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := (.host t, x))
    have ho : owner (Actor.host t) x = some t := by unfold owner; dsimp only; rw [hev]
    have hgv : RA.valid ((ExR.some S.init, M.g0) : GG S.A U) := ⟨trivial, M.g0v⟩
    obtain ⟨hA, hW⟩ := stepW_init (K := M.K) (rs := fun u => (rs u).o) (W := W) (yy := (.host t, x)) hx ho he g6 (fun v _ => g7 v)
      (fun ι => ⟨(g5 ι).2.1, (g5 ι).2.2.1⟩) (fun ι => (g5 ι).1) (fun ι => (g5 ι).2.2.2.1) hgv
    obtain ⟨hLC, hDC⟩ := init_lenC (yy := (.host t, x)) hx he g6
    obtain ⟨tr, hgood⟩ := M.boot
    let r' : TR S.A U := ⟨πall M.s0, fun _ => none, some S.init, M.g0, .idle, [], []⟩
    let p' : PR S.A U := ⟨r', M.s0, none, tr, tr, r'.own M.s0, (0, M.f0.MODULE)⟩
    have alive : ∀ u, u ≠ t → upd c.stacks t (⟨some c.insts.length, M.f0, M.is0, none, none⟩ :: c.stacks t) u = [] := fun u hu => by
      simp only [upd, hu, ite_false]; exact g3 u
    have hstk : upd c.stacks t (⟨some c.insts.length, M.f0, M.is0, none, none⟩ :: c.stacks t) t = [⟨some 0, M.f0, M.is0, none, none⟩] := by
      simp only [upd, ite_true, g3 t, g1]; rfl
    refine ⟨siw_race hs hA, fun _ => ⟨p', W, by rw [own_setR]; exact (siw_step hs hW).2, ⟨h.mdl, rfl, M.s0wf, hLC, hDC, fun u hu => ?_, fun ι b k q v hq => ?_, ?_,
      fun ι y cb f hr => (empty_no_reg g5 hr).elim, fun u b w hb hw => ?_, ⟨[t], fun u hu => ?_⟩, ?_,
      by rw [hh]; have := h.cnt; unfold instCount at this ⊢; rw [List.countP_append, this]; simp, fun ι e he => by rw [(g5 ι).2.2.2.2] at he; cases he⟩, ?_⟩⟩
    · have hut : u = t := Classical.byContradiction fun hc => hu (alive u hc)
      subst hut; rw [setR_eq]; show Vw M p' M.s0 (upd c.stacks u _ u); rw [hstk]
      by_cases hsp : M.sep
      · refine .inr ⟨hsp, .of_virt (virt_refl _) (M.sh0 hsp), fun a ha => ?_⟩
        cases ha; exact ⟨M.own0 hsp, fun w hw => by cases hw⟩
      · exact .inl ⟨hsp, virt_refl _⟩
    · rw [(g5 ι).2.1] at hq; cases hq
    · refine ⟨S.init, fun _ => .idle, by rw [hh]; exact .instantiate g8, fun u => ?_, fun u b hu => ?_, fun ι b hb => ?_⟩
      · obtain ⟨σ, sts, k1, k2, -⟩ := h.lin
        simp only [setR]; split
        · rfl
        · rw [← k2 u]
          have hst := (linRun_pending k1 u).1 ((linRun_pending g8 u).2 rfl)
          exact hst.symm
      · simp only [setR] at hu; split at hu
        · have hu' : (ExR.some S.init : ExR S.A) = .some b := hu
          cases hu'; rfl
        · rw [(g7 u).2] at hu; cases hu
      · rw [(g5 ι).2.2.1] at hb; cases hb
    · have hb' : upd c.stacks t (⟨some c.insts.length, M.f0, M.is0, none, none⟩ :: c.stacks t) u = [b] := hb
      by_cases hut : u = t
      · subst hut; rw [hstk] at hb'; cases hb'; cases hw
      · rw [alive u hut] at hb'; cases hb'
    · have hut : u = t := Classical.byContradiction fun hc => hu (alive u hc)
      rw [hut]; exact .head _
    · exact .boot t ⟨some 0, M.f0, M.is0, none, none⟩ hstk rfl (by show c.insts ++ _ = _; rw [g1]; rfl) ⟨M.xs0, by rw [hh]; exact List.mem_append_right _ (.head _)⟩ alive g5
        (fun hm => by rw [hh] at hm; exact g9 (mem_snoc (by simp) hm)) (by rw [setR_eq]) (fun hsp => ⟨.refl _, M.rng0 hsp⟩)
    · show PO M (some t) (upd c.stacks t _ t) p'
      rw [hstk]
      refine .inr ⟨_, rfl, rfl, rfl, M.s0wf, fun b k q hq => ?_, .inl ⟨rfl, rfl, .inl ⟨rfl, .inl M.bootD, hgood, fun k hk => by cases hk⟩⟩⟩
      have hq' : πall M.s0 (b, k) = some q := hq
      unfold πall at hq'; split at hq'
      · assumption
      · cases hq'
  · exact absurd g4 (hno xs)
  · exact absurd g4 (hno xs)

/-- 인스턴스화는 실패하지 않는다 -/
theorem no_linkFail {xs : List HostExtern} (h : PS M acts n c rs W) (hal : xs = M.xs0 ∧ ∀ ys, Event.instantiate ys ∉ history acts n)
    (hf : ∀ s1 hn axs, allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, axs) → IInstantiate I s1 c.mdl axs = none) : False := by
  obtain ⟨rfl, hno⟩ := hal
  rcases h.ph with ⟨g1, g2, -⟩ | ⟨_, _, -, -, -, ⟨xs, g4⟩, -⟩ | ⟨_, ⟨xs, g4⟩, -⟩
  · rw [g2, h.hn, h.mdl] at hf
    have := hf _ _ _ M.alloc0
    rw [M.link] at this; cases this
  · exact hno xs g4
  · exact hno xs g4

/-- 첫 인스턴스가 준비된 뒤 -/
theorem ready_of (h : PS M acts n c rs W) (hsp : M.sep) (hi : Event.instantiated ∈ history acts n) :
    ∃ cb, (∃ xs, Event.instantiate xs ∈ history acts n) ∧ cb < n ∧ (∃ x, acts cb = some x ∧ x.2.ev.isSome) ∧
      (∀ ι p, W.reg ι = some p ↔ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, cb)) ∧ Sp M (history acts n) c rs W := by
  rcases h.ph with ⟨-, -, -, -, -, -, -, -, g⟩ | ⟨_, _, -, -, -, -, -, -, g, -⟩ | ⟨cb, g4, g6, g7, g8, ⟨g9, -⟩ | ⟨-, k⟩⟩
  · exact absurd hi g
  · exact absurd hi g
  · exact absurd hsp g9
  · exact ⟨cb, g4, g6, g7, g8, k⟩

theorem no_linkFail2 {xs : List HostExtern} (h : PS M acts n c rs W) (hsp : M.sep) (hal : xs = xs1 ∧ Event.instantiated ∈ history acts n)
    (hf : ∀ s1 hn axs, allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, axs) → IInstantiate I s1 c.mdl axs = none) : False := by
  obtain ⟨rfl, hi⟩ := hal
  obtain ⟨_, -, -, -, -, k⟩ := ready_of h hsp hi
  obtain ⟨as, A', f, is, h1, h2, -⟩ := M.boot1 hsp c.st h.wf k.mv
  rw [h.hn, h.mdl] at hf
  have := hf _ _ _ h1
  rw [h2] at this; cases this

theorem initActs_mems {s s' : store} (h : s'.MEMS = s.MEMS) : initActs s s' = [] := by
  unfold initActs
  rw [h, List.drop_eq_nil_of_le (by simp)]; rfl

/-- **나중에 만드는 인스턴스** -/
theorem res_inst2 {t : Nat} {xs : List HostExtern} {s1 hn axs s2 f il} {x : WAct}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hfr : c.hostFree t) (hsp : M.sep) (hal : xs = xs1 ∧ Event.instantiated ∈ history acts n)
    (hcap : ∀ n0, M.cap = some n0 → instCount (history acts n) < n0)
    (h1 : allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, axs)) (h2 : IInstantiate I s1 c.mdl axs = some (mkConfig s2 f il))
    (hev : x.ev = some (.instantiate xs)) (hx : x.mem = initActs c.st s2) :
    Res2 M acts n { c with st := s2, insts := c.insts ++ [⟨t, .booting, f.MODULE⟩], hostName := hn, stacks := upd c.stacks t (⟨some c.insts.length, f, il, none, none⟩ :: c.stacks t) } rs t (.host t, x) := by
  obtain ⟨rfl, hi⟩ := hal
  obtain ⟨cb, ⟨xs, g4⟩, g6, ⟨x1, g7, g7'⟩, g8, k⟩ := ready_of h hsp hi
  obtain ⟨as, A', f', is', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := M.boot1 hsp c.st h.wf k.mv
  rw [h.hn, h.mdl, b1] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  rw [h.mdl, b2] at h2
  simp only [mkConfig, Option.some.injEq, config.«%;%».injEq, state.«%;%».injEq] at h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
  rw [initActs_mems b4.mems] at hx
  have ht : c.stacks t = [] := by
    rcases hp with ⟨e, -⟩ | ⟨a, e, hw, -⟩
    · exact e
    · have := hfr a (by rw [e]; rfl); rw [hw] at this; cases this
  have hidle : (rs (some t)).r.st = .idle := by
    rcases hp with ⟨-, e, -⟩ | ⟨a, e, -⟩
    · exact e
    · rw [ht] at e; cases e
  have hh := hist_ev (acts := acts) (n := n) (yy := (.host t, x)) hev
  have hh' : ∀ e ∈ history acts n, e ∈ history (upd acts n (some (.host t, x))) (n + 1) := fun e he => by rw [hh]; exact List.mem_append_left _ he
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  have hi0 : 0 < c.insts.length := Nat.pos_of_ne_zero fun e => k.ne (List.length_eq_zero_iff.1 e)
  obtain ⟨tr, hgood⟩ := b9 cb c.insts.length hi0 (by rw [← h.cnt]; exact hcap)
  let r' : TR S.A U := instP S U M.Ys cb (M.tk c.insts.length)
  let p' : PR S.A U := ⟨r', A', none, tr, tr, r'.own A', (c.insts.length, f'.MODULE)⟩
  let p0 : PR S.A U := { p' with o := ⟨RA.unit, kn0 M.Ys cb, RA.unit⟩ }
  obtain ⟨h1, h2', h3, h4⟩ := quiet_core (yy := (.host t, x)) hs h (by unfold owner; dsimp only; rw [hev]) hq p0 (.inr rfl) (upd_unit _) (fun ι p hp => by
    obtain ⟨k1, k2⟩ := kn0_mem hp
    refine .inr ⟨(g8 ι p).2 ⟨p.1, k1, by rw [← k2]⟩, by omega, ⟨x1, by rw [k2]; exact g7, g7'⟩, t, rfl⟩)
  obtain ⟨e1, e2⟩ := k.pol _ (Nat.le_refl _)
  have h2 := siw_take (p' := p') (by unfold owner; dsimp only; rw [hev]) (reg_pl g8 c.insts.length) h2' rfl rfl (.inl e1) h.anc (by
    rw [e1, e2]; show (⟨Conc.hp (fun _ => none) A', kn0 M.Ys cb, (ExR.none, M.tk c.insts.length)⟩ : OwnR (GG S.A U)) = _; rw [hp_none])
  have alive : ∀ u, u ≠ t → upd c.stacks t (⟨some c.insts.length, f', is', none, none⟩ :: c.stacks t) u = c.stacks u := fun u hu => by simp only [upd, hu, ite_false]
  have stk : ∀ u, upd c.stacks t (⟨some c.insts.length, f', is', none, none⟩ :: c.stacks t) u = if u = t then [⟨some c.insts.length, f', is', none, none⟩] else c.stacks u := fun u => by
    simp only [upd, ht]
  refine ⟨h1, fun _ => ⟨p', _, h2, ⟨h.mdl, rfl, b3, lenC_mems b4.mems h3, datC_mems b4.mems h4, fun u hu => ?_, fun ι a k' q v hq => ?_, ?_, fun ι y cb f hr hv hbz => ?_, ?_, ?_, ?_,
    by rw [hh]; have := h.cnt; unfold instCount at this ⊢; rw [List.countP_append, this]; simp, anc_step (anc_put h.anc fun _ h => by cases h)⟩, ?_⟩⟩
  · show Vw M _ A' (upd c.stacks t _ u)
    by_cases hut : u = t
    · subst hut; rw [setR_eq, stk, if_pos rfl]
      exact .inr ⟨hsp, .of_virt (virt_refl _) ((M.sh0 hsp).mv (b4.mems ▸ k.mv)), fun b hb => by cases hb; exact ⟨b7, fun w hw => by cases hw⟩⟩
    · rw [setR_ne hut, alive u hut]
      have hu' : c.stacks u ≠ [] := by rw [← alive u hut]; exact hu
      rcases h.virt u hu' with ⟨hn, -⟩ | ⟨-, k1, k2⟩
      · exact absurd hsp hn
      · obtain ⟨b, hb⟩ := k.one u hu'
        obtain ⟨is, k3, k4, -⟩ := k.act u b hb
        exact .inr ⟨hsp, vs_app k1 (k4 ▸ k.rng _ is k3) b4, k2⟩
  · obtain ⟨k1, k2⟩ := h.wri ι a k' q v (by
      simp only [World.put, upd] at hq; split at hq
      · cases hq
      · exact hq)
    exact ⟨(shr_mems b4.mems).2 k1, k2⟩
  · obtain ⟨σ, sts, k1, k2, k3, k4⟩ := h.lin
    refine ⟨σ, sts, by rw [hh]; exact .instantiate k1, fun u => ?_, fun u b hu => ?_, fun ι b hb => k4 ι b (by
      simp only [World.put, upd] at hb; split at hb
      · cases hb
      · exact hb)⟩
    · by_cases hut : u = t
      · subst hut; rw [setR_eq, k2]; exact hidle
      · rw [setR_ne hut]; exact k2 u
    · simp only [setR] at hu; split at hu
      · cases hu
      · exact k3 u b hu
  · obtain ⟨u, k1, k2⟩ := quiet_busy (yy := (.host t, x)) hs h hq hr hv hbz
    have hut : u ≠ t := fun e => by subst e; exact k1 ht
    exact ⟨u, by show upd _ _ _ u ≠ _; rw [alive u hut]; exact k1, by rw [setR_ne hut]; exact k2⟩
  · exact lw_keep h.lw hs alive (fun b w hb hw => by simp only [upd, ite_true, ht] at hb; cases hb; cases hw) (fun _ _ hp => hp)
      (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun ha => absurd ht ha) (nil_noq hx)
  · obtain ⟨L, hL⟩ := h.fin
    refine ⟨t :: L, fun u hu => ?_⟩
    by_cases hut : u = t
    · subst hut; exact .head _
    · exact .tail _ (hL u (by rw [← alive u hut]; exact hu))
  · refine .ready cb ⟨xs, hh' _ g4⟩ (by omega) ⟨x1, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ g8 (.inr ⟨hsp, ?_⟩)
    have hlen : ∀ {is : InstSt}, (c.insts ++ [⟨t, .booting, f'.MODULE⟩])[c.insts.length]? = some is → is = ⟨t, .booting, f'.MODULE⟩ := fun h => by simp at h; exact h.symm
    refine sp_push k (a := ⟨some c.insts.length, f', is', none, none⟩) ht (.inr ⟨_, hh, fun _ _ _ _ _ h => by cases h⟩) b4 stk ⟨_, rfl⟩ (fun u hu e => ?_) (fun j js hj hl => ?_)
      ⟨⟨t, .booting, f'.MODULE⟩, by show (c.insts ++ _)[c.insts.length]? = _; simp, rfl, .inr ⟨rfl, ?_, rfl⟩⟩ (fun j hj => same_put hj) (by simp [World.put, upd, p'])
    · obtain ⟨b, hb⟩ := k.one u hu
      obtain ⟨is, k3, -⟩ := k.act u b hb
      have := (List.getElem?_eq_some_iff.mp k3).1
      rw [e] at this; exact Nat.lt_irrefl _ this
    · have hj' : (c.insts ++ [⟨t, .booting, f'.MODULE⟩])[j]? = some js := hj
      have h5 := (List.getElem?_eq_some_iff.mp hj').1
      simp at h5
      have e : j = c.insts.length := by omega
      subst e; obtain rfl := hlen hj'
      exact ⟨rfl, rfl, b5, b6⟩
    · exact fun e => k.ne (List.length_eq_zero_iff.1 e)
  · refine .inr ⟨⟨some c.insts.length, f', is', none, none⟩, by simp only [upd, ite_true, ht], rfl, rfl, b3, (fun _ _ _ hq => by cases hq), .inr (.inr ⟨hsp, rfl, ?_, rfl, .inl ⟨rfl, .inl b8, hgood, fun k hk => by cases hk⟩⟩)⟩
    exact fun e => k.ne (List.length_eq_zero_iff.1 e)

theorem no_linkFailed {i : Nat} {is : InstSt} (h : PS M acts n c rs W) (h1 : c.insts[i]? = some is) (h2 : is.phase = .linkFailed) : False := by
  have one : ∀ {j : InstSt}, c.insts = [j] → is = j := fun e => by
    rw [e] at h1
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; exact h1.symm
    | succ i => simp at h1
  rcases h.ph with ⟨g1, -⟩ | ⟨_, _, -, -, g1, -⟩ | ⟨_, -, -, -, -, ⟨-, ⟨is0, g1, g2, -⟩, -⟩ | ⟨-, k⟩⟩
  · rw [g1] at h1; cases h1
  · rw [one g1] at h2; cases h2
  · rw [one g1, g2] at h2; cases h2
  · rcases k.ph i is h1 with e | e <;> rw [e] at h2 <;> cases h2

theorem no_bootFailed {t i : Nat} {f : frame} {is : List instr} (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some ⟨some i, f, is, none, none⟩) (hor : is = [.TRAP] ∨ ∃ a, is = [.«REF.EXN_ADDR» a, .THROW_REF]) : False := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨-, -, -, h5, ⟨-, h6⟩ | ⟨-, -, -, h6⟩⟩ := po_boot hp rfl rfl
  all_goals
    rcases hor with rfl | ⟨a, rfl⟩
    · rcases gs_trap h6 with ⟨-, -, -, nm, args, h7, -⟩ | ⟨-, -, h7, -⟩
      · rw [h5] at h7; cases h7
      · cases h7
    · obtain ⟨-, h7, -⟩ := gs_exn h6; cases h7

/-- 나중에 만든 인스턴스의 시작 함수가 끝났다 -/
theorem res_booted2 {t i : Nat} {f : frame} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (ht : c.stacks t = [⟨some i, f, [], none, none⟩]) (hsp : M.sep) (hiw : i = (rs (some t)).w.1) (hi0 : i ≠ 0) (hown : (rs (some t)).o = (rs (some t)).r.own (rs (some t)).S0)
    (hsh : ∀ a k q, (rs (some t)).r.π (a, k) = some q → Shr (rs (some t)).S0 a) (hwf : store.wf (rs (some t)).S0)
    (hst : (rs (some t)).r.st = .idle) (hG : GS S I M.K M.busy False (IPost M (rs (some t)).w.2) (rs (some t)) (.«%;%» (rs (some t)).S0 f) [])
    (hev : x.ev = some .instantiated) (hx : x.mem = []) : Res2 M acts n ((c.pop t).setPhase i .ready) rs t (.thread t, x) := by
  obtain ⟨-, -, -, hB, hho, hdb, hkp⟩ := gs_vals hG (vs := []) rfl
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  have hh := hist_ev (acts := acts) (n := n) (yy := (.thread t, x)) hev
  have hh' : ∀ e ∈ history acts n, e ∈ history (upd acts n (some (.thread t, x))) (n + 1) := fun e he => by rw [hh]; exact List.mem_append_left _ he
  obtain ⟨h1, h2', h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hq => .inl hq)
  obtain ⟨cb0, g80, k0⟩ : ∃ cb, (∀ ι p, W.reg ι = some p ↔ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, cb)) ∧ Sp M (history acts n) c rs W := by
    rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, -, -, g5, -⟩ | ⟨cb, -, -, -, g8, ⟨hn, -⟩ | ⟨-, k⟩⟩
    · rw [g3 t] at ht; cases ht
    · have : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
      subst this; rw [ht] at g1; cases g1; exact absurd (Option.some.inj g2) hi0
    · exact absurd hsp hn
    · exact ⟨cb, g8, k⟩
  have hV0 := h.virt t (by rw [ht]; simp)
  obtain ⟨W', h2, j1, j2, j3, j4, j5, j6⟩ := give_back (yy := (.thread t, x)) (A := c.st) rfl (reg_pl g80) (k0.emp t (by rw [ht]; simp)) h2' (r := (rs (some t)).r) (V := (rs (some t)).S0)
    (by rw [hown]; exact ⟨rfl, rfl⟩) h.wri hwf (fun a ha => hV0.shr.1 ha) hB hkp hsh
  let p' : PR S.A U := { rs (some t) with o := ⟨RA.unit, (rs (some t)).o.know, RA.unit⟩ }
  have hstk : ∀ u, ((c.pop t).setPhase i .ready).stacks u = if u = t then [] else c.stacks u := fun u => by
    show upd c.stacks t (c.stacks t).tail u = _
    simp only [upd, ht, List.tail_cons]
  have alive : ∀ u, u ≠ t → ((c.pop t).setPhase i .ready).stacks u = c.stacks u := fun u hu => by rw [hstk, if_neg hu]
  refine ⟨h1, fun _ => ⟨p', W', h2, ⟨h.mdl, h.hn, h.wf, h3, h4, fun u hu => ?_, j4, ?_, fun ι y cb g hr hv hbz => ?_, ?_, ?_, ?_,
    by rw [hh]; have := h.cnt; unfold instCount at this ⊢; rw [List.countP_append, this]; simp [Cfg.setPhase, Cfg.pop],
    fun ι e he => (j6 ι e he).elim (fun h1 => anc_step h.anc ι e h1) fun h1 => by subst h1; exact ⟨by omega, _, by simp [upd]; rfl, by rw [show (Actor.thread t, x).2.ev = _ from hev]; rfl⟩⟩, .inl ⟨by rw [hstk, if_pos rfl], hst, hho⟩⟩⟩
  · by_cases hut : u = t
    · subst hut; rw [hstk, if_pos rfl] at hu; exact absurd rfl hu
    · rw [setR_ne hut, alive u hut]; exact h.virt u (by rw [← alive u hut]; exact hu)
  · obtain ⟨σ, sts, c1, c2, c3, c4⟩ := h.lin
    refine ⟨σ, sts, by rw [hh]; exact .instantiated c1, fun u => ?_, fun u b hu => ?_, fun ι b hb => c4 ι b (j5 ι b hb)⟩
    · by_cases hut : u = t
      · subst hut; rw [setR_eq]; exact c2 u
      · rw [setR_ne hut]; exact c2 u
    · simp only [setR] at hu; split at hu
      · cases hu
      · exact c3 u b hu
  · obtain ⟨u, k1, k2⟩ := quiet_busy (yy := (.thread t, x)) hs h hq (by rw [← j2]; exact hr) hv hbz
    have hut : u ≠ t := fun e => by subst e; rw [hho] at k2; cases k2
    exact ⟨u, by rw [alive u hut]; exact k1, by rw [setR_ne hut]; exact k2⟩
  · exact lw_keep h.lw hs alive (fun b w hb _ => by rw [hstk, if_pos rfl] at hb; cases hb) (fun _ _ hp => by rw [j2]; exact hp)
      (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun _ ι hι => by rw [hdb] at hι; cases hι) (nil_noq hx)
  · obtain ⟨L, hL⟩ := h.fin
    refine ⟨L, fun u hu => hL u ?_⟩
    by_cases hut : u = t
    · subst hut; rw [ht]; simp
    · rw [← alive u hut]; exact hu
  · obtain ⟨hn, -⟩ | ⟨-, hVs, hOw⟩ := h.virt t (by rw [ht]; simp)
    · exact absurd hsp hn
    rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, -, -, g5, -⟩ | ⟨cb, ⟨xs, g4⟩, g6, ⟨x, g7, g7'⟩, g8, ⟨hn, -⟩ | ⟨-, k⟩⟩
    · rw [g3 t] at ht; cases ht
    · have : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
      subst this; rw [ht] at g1; cases g1; exact absurd (Option.some.inj g2) hi0
    · exact absurd hsp hn
    · refine .ready cb ⟨xs, hh' _ g4⟩ (by omega) ⟨x, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ (by rw [j2]; exact g8)
        (.inr ⟨hsp, sp_rest k (p' := p') ht rfl hVs hwf (hOw _ ht).1.1 (fun _ => j1) j3 (.inr ⟨_, hh, fun _ _ _ _ _ h => by cases h⟩) rfl hstk fun j => ?_⟩)
      show (c.insts.modify i _)[j]? = _
      rw [List.getElem?_modify, hiw]
      by_cases e : j = (rs (some t)).w.1
      · subst e; simp
      · rw [if_neg e]; have e' : ¬ (rs (some t)).w.1 = j := fun h => e h.symm
        simp [e']

/-- 나중 인스턴스들의 표를 맡긴다 -/
theorem put_tick {t p : Nat} (hL : LastOf acts n (some t) p) : ∀ (L : List U) (k : Nat) {rs : Option Nat → OwnR (GG S.A U)} {W : Conc.World (GG S.A U)} {x : ExR S.A} {g : U},
    SIw (WSof M.K) acts n rs W → (rs (some t)).ghost = (x, g ⊙ RA.all L) → (∀ j, W.reg (M.pl (k + j)) = none ∧ W.ri (M.pl (k + j)) = RA.unit ∧ W.gi (M.pl (k + j)) = RA.unit) →
    ∃ W', SIw (WSof M.K) acts n (setR rs (some t) ⟨(rs (some t)).heap, (rs (some t)).know, (x, g)⟩) W' ∧ W'.reg = W.reg ∧ W'.ri = W.ri ∧ W'.anc = W.anc ∧
      (∀ ι, (∀ j, ι ≠ M.pl (k + j)) → W'.gi ι = W.gi ι) ∧ ∀ j, W'.gi (M.pl (k + j)) = (.none, L[j]?.getD RA.unit)
  | [], k, rs, W, x, g, hs, hg, hW => by
    refine ⟨W, ?_, rfl, rfl, rfl, fun _ _ => rfl, fun j => (hW j).2.2⟩
    have e : (⟨(rs (some t)).heap, (rs (some t)).know, (x, g)⟩ : OwnR (GG S.A U)) = rs (some t) := by
      have : (x, g) = (rs (some t)).ghost := by rw [hg]; show _ = (x, g ⊙ RA.unit); rw [RA.op_unit]
      rw [this]
    rw [e, show setR rs (some t) (rs (some t)) = rs from funext fun v => by simp only [setR]; split <;> simp_all]
    exact hs
  | a :: L, k, rs, W, x, g, hs, hg, hW => by
    obtain ⟨w1, w2, w3⟩ := hW 0
    have h1 := siw_pool hs hL w1 (h' := (rs (some t)).heap) (ri := RA.unit) (g' := (x, g ⊙ RA.all L)) (gi := (.none, a)) (e' := W.anc (M.pl (k + 0)))
      (by rw [w2]; exact .refl _) (by
        rw [w3, RA.op_unit, hg]
        have e : ((x, g ⊙ RA.all (a :: L)) : GG S.A U) = (x, g ⊙ RA.all L) ⊙ ((.none, a) : GG S.A U) := by
          show (x, g ⊙ (a ⊙ RA.all L)) = (x ⊙ (RA.unit : ExR S.A), (g ⊙ RA.all L) ⊙ a)
          rw [RA.op_unit, RA.op_assoc, RA.op_comm a]
        rw [e]; exact .refl _)
      (fun _ _ q _ h => ⟨q, .inl h⟩) (fun _ _ _ _ h => by cases h) (.inl w2) (.inl rfl) (wsOf_put hs.ws w1)
    have ri1 : (W.put (M.pl (k + 0)) RA.unit (.none, a) (W.anc (M.pl (k + 0)))).ri = W.ri := by
      show upd W.ri _ _ = _; rw [← w2]; exact upd_self _ _
    have an1 : (W.put (M.pl (k + 0)) RA.unit (.none, a) (W.anc (M.pl (k + 0)))).anc = W.anc := upd_self _ _
    have gi1 : ∀ ι, ι ≠ M.pl (k + 0) → (W.put (M.pl (k + 0)) RA.unit (.none, a) (W.anc (M.pl (k + 0)))).gi ι = W.gi ι := fun ι hι => by
      simp only [World.put, upd, hι, ite_false]
    obtain ⟨W', k1, k2, k3, k4, k5, k6⟩ := put_tick hL L (k + 1) (x := x) (g := g) h1 (by simp only [setR, ite_true]) (fun j => by
      obtain ⟨c1, c2, c3⟩ := hW (1 + j)
      rw [show k + 1 + j = k + (1 + j) by omega]
      exact ⟨c1, by rw [ri1]; exact c2, by rw [gi1 _ (fun e => by have := pl_inj e; omega)]; exact c3⟩)
    rw [setR_setR] at k1
    simp only [setR, ite_true] at k1
    refine ⟨W', k1, k2, k3.trans ri1, k4.trans an1, fun ι hι => ?_, fun j => ?_⟩
    · rw [k5 ι fun j e => hι (1 + j) (by rw [e]; congr 1; omega)]; exact gi1 ι (hι 0)
    · cases j with
      | zero =>
        rw [k5 _ fun j e => by have := pl_inj e; omega]
        simp [World.put, upd]
      | succ j => rw [show k + (j + 1) = k + 1 + j by omega, k6 j]; simp

/-- **시작 함수가 끝난 순간 불변식들을 만든다** -/
theorem res_booted {t i : Nat} {f : frame} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hpo : PO M (some t) (c.stacks t) (rs (some t))) (hh : (c.stacks t).head? = some ⟨some i, f, [], none, none⟩)
    (hev : x.ev = some .instantiated) (hx : x.mem = []) : Res2 M acts n ((c.pop t).setPhase i .ready) rs t (.thread t, x) := by
  have ht := alive_one hpo hh
  rw [ht] at hpo
  obtain ⟨k1, k2, k3, k4, ⟨rfl, k5⟩ | ⟨hsp, hiw, hi0, k5⟩⟩ := po_boot hpo rfl rfl
  case inr => exact res_booted2 hs h ht hsp hiw hi0 k1 k3 k2 k4 k5 hev hx
  obtain ⟨-, -, -, hbase, hho, -, π0, π1, gA, gB, hR0, hπ, hgg, hspl⟩ := gs_vals k5 (vs := []) rfl
  have hV := h.virt t (by rw [ht]; simp)
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  have hhi := hist_ev (acts := acts) (n := n) (yy := (.thread t, x)) hev
  rw [ht] at hV
  have hE : EmptyW W := boot_empty h ht rfl
  rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, g3, ⟨xs, g4⟩, g5, -, -, -, g10⟩ | ⟨_, -, -, -, -, g9⟩
  · rw [g3 t] at ht; cases ht
  · have htt : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
    subst htt
    obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hq => .inl hq)
    refine ⟨h1, fun _ => ?_⟩
    have hL : LastOf (upd acts n (some (.thread t, x))) (n + 1) (some t) n := last_new (yy := (.thread t, x)) rfl
    have hoh : (rs (some t)).o.heap = hp (rs (some t)).r.π (rs (some t)).S0 := by rw [k1]; rfl
    have hog : (rs (some t)).o.ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g) := by rw [k1]; rfl
    have hc0 : ∀ c, (hp π1 (rs (some t)).S0 c = .none ∧ hp π0 (rs (some t)).S0 c = (rs (some t)).o.heap c) ∨ (hp π0 (rs (some t)).S0 c = .none ∧ hp π1 (rs (some t)).S0 c = (rs (some t)).o.heap c) := fun c => by
      rw [hoh]; unfold hp
      rcases hπ c with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    -- 첫 인스턴스의 구역을 맡긴다
    let p1 : PR S.A U := { rs (some t) with o := ⟨hp π1 (rs (some t)).S0, (rs (some t)).o.know, (tokG (rs (some t)).r.tok, gB ⊙ RA.all M.tick)⟩ }
    have s1 := siw_give (yy := (.thread t, x)) (p' := p1) (ι := M.pl 0) (ri := hp π0 (rs (some t)).S0) (gi := (.none, gA)) rfl (hE _).1 h2 (hE _).2.1 (hE _).2.2.1 (by
        have e : (rs (some t)).o.heap = hp π1 (rs (some t)).S0 ⊙ hp π0 (rs (some t)).S0 := by
          funext c; show _ = hp π1 (rs (some t)).S0 c ⊙ hp π0 (rs (some t)).S0 c
          rcases hc0 c with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
          · exact (RA.unit_op (α := CellR Nat) _).symm
          · exact (RA.op_unit (α := CellR Nat) _).symm
        rw [← e]; exact .refl _)
      (by
        rw [hog]; intro f hf
        refine ⟨?_, hgg f.2 hf.2⟩
        have := hf.1
        show RA.valid ((tokG (rs (some t)).r.tok ⊙ (RA.unit : ExR S.A)) ⊙ f.1); rw [RA.op_unit]; exact this)
      (fun c => (hc0 c).elim (fun h => .inr h.1) fun h => .inl h.2) (fun c => (hc0 c).elim (fun h => .inl h.2) fun h => .inr h.1) rfl
    have npl : ∀ i ι, ι ≠ M.pl i → (W.put (M.pl i) (hp π0 (rs (some t)).S0) (.none, gA) (some n)).ri ι = W.ri ι ∧ (W.put (M.pl i) (hp π0 (rs (some t)).S0) (.none, gA) (some n)).gi ι = W.gi ι ∧
        (W.put (M.pl i) (hp π0 (rs (some t)).S0) (.none, gA) (some n)).anc ι = W.anc ι := fun i ι hι => by simp only [World.put, upd, hι, ite_false, and_self]
    -- 나중 인스턴스들의 표를 맡긴다
    obtain ⟨W2, s2, r1, r2, r3, r4, r5⟩ := put_tick hL M.tick 1 s1 (x := tokG (rs (some t)).r.tok) (g := gB) (by simp only [setR, ite_true]; rfl) (fun j => by
      have hne : M.pl (1 + j) ≠ M.pl 0 := fun e => by have := pl_inj e; omega
      obtain ⟨c1, c2, -⟩ := npl 0 _ hne
      exact ⟨(hE _).1, by rw [c1]; exact (hE _).2.1, by rw [c2]; exact (hE _).2.2.1⟩)
    have W2ri : ∀ ι, ι ≠ M.pl 0 → W2.ri ι = RA.unit := fun ι hι => by rw [r2, (npl 0 ι hι).1]; exact (hE ι).2.1
    have W2r0 : W2.ri (M.pl 0) = hp π0 (rs (some t)).S0 := by rw [r2]; simp [World.put, upd]
    have W2g0 : W2.gi (M.pl 0) = (.none, gA) := by rw [r4 _ fun j e => by have := pl_inj e; omega]; simp [World.put, upd]
    have W2a : ∀ ι e, W2.anc ι = some e → e = n := fun ι e he => by
      rw [r3] at he; simp only [World.put, upd] at he; split at he
      · cases he; rfl
      · rw [(hE ι).2.2.2.2] at he; cases he
    have W2t : ∀ ι b, (W2.gi ι).1 ≠ .some b := fun ι b hb => by
      by_cases h5 : ∃ j, ι = M.pl (1 + j)
      · obtain ⟨j, rfl⟩ := h5; rw [r5 j] at hb; cases hb
      · rw [r4 ι fun j e => h5 ⟨j, e⟩] at hb
        by_cases h6 : ι = M.pl 0
        · subst h6; simp [World.put, upd] at hb
        · rw [(npl 0 ι h6).2.1, (hE ι).2.2.1] at hb; cases hb
    obtain ⟨o', W', b1, b2, b3, b4, b5, b6, b7, b8⟩ := create_all (busy := M.busy) hL M.Ys s2 M.Yn (fun ι hι => by
        have hne : ∀ j, ι ≠ M.pl j := fun j e => pl_notin j (e ▸ hι)
        refine ⟨by rw [r1]; exact (hE ι).1, W2ri ι (hne 0), ?_, ?_⟩
        · rw [r4 ι fun j => hne _, (npl 0 ι (hne 0)).2.1]; exact (hE ι).2.2.1
        · rw [r3, (npl 0 ι (hne 0)).2.2]; exact (hE ι).2.2.2.2)
      (by simp only [setR, ite_true]; exact hspl)
    rw [setR_setR] at b1
    simp only [setR, ite_true] at b3 b4 b5
    have b1 : SIw (WSof M.K) (upd acts n (some (.thread t, x))) (n + 1) (setR (fun u => (rs u).o) (some t) o') W' := by
      rw [own_setR, setR_setR] at b1; exact b1
    have hb2 : ∀ ι p, W'.reg ι = some p ↔ W.reg ι = some p ∨ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, n) := fun ι p => by rw [b2, r1]; rfl
    let p' : PR S.A U := { rs (some t) with o := o' }
    have hstk : ((c.pop t).setPhase 0 .ready).stacks = fun _ => [] := by
      funext u; show upd c.stacks t (c.stacks t).tail u = []
      simp only [upd]; split
      · rw [ht]; rfl
      · rename_i hu; exact g5 u hu
    refine ⟨p', W', by rw [own_setR]; exact b1, ⟨h.mdl, h.hn, h.wf, h3, h4, fun u hu => absurd (by rw [hstk]) hu, fun ι b k q v hq => ?_, ?_, fun ι y cb g hr hv hbz => ?_,
      fun u b w hb _ => (by rw [hstk] at hb; cases hb), ⟨[], fun u hu => absurd (by rw [hstk]) hu⟩, ?_,
      by rw [hhi]; have := h.cnt; unfold instCount at this ⊢; rw [List.countP_append, this]; simp [Cfg.setPhase, Cfg.pop],
      fun ι e he => by rw [b7] at he; rw [W2a ι e he]; exact ⟨by omega, _, by simp [upd]; rfl, by rw [show (Actor.thread t, x).2.ev = _ from hev]; rfl⟩⟩, .inl ⟨by rw [hstk], k4, hho⟩⟩
    · have fin : ∀ q0, (rs (some t)).o.heap (b, k) = .own q0 v → Shr c.st b ∧ v < 256 := fun q0 h5' => by
        rw [hoh] at h5'
        obtain ⟨h6, h7⟩ := hp_own h5'
        exact ⟨hV.shr.1 (k3 b k q0 h6), bval_lt256 k2 h7⟩
      rcases b3 ι b k q v hq with h5 | ⟨q0, h5⟩
      · by_cases h6 : ι = M.pl 0
        · subst h6; rw [W2r0] at h5
          rcases hc0 (b, k) with ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e] at h5
          · exact fin _ h5
          · cases h5
        · rw [W2ri ι h6] at h5; cases h5
      · have h5' : hp π1 (rs (some t)).S0 (b, k) = .own q0 v := h5
        rcases hc0 (b, k) with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e] at h5'
        · cases h5'
        · exact fin _ h5'
    · obtain ⟨σ, sts, c1, c2, c3, c4⟩ := h.lin
      refine ⟨σ, sts, by rw [hhi]; exact .instantiated c1, fun u => ?_, fun u b hu => ?_, fun ι b hb => ?_⟩
      · rw [c2]; simp only [setR]; split
        · rename_i e; injection e with e; subst e; rfl
        · rfl
      · simp only [setR] at hu; split at hu
        · exact c3 (some t) b (by rw [hog]; exact b4 b hu)
        · exact c3 u b hu
      · rcases b5 ι b hb with h5 | h5
        · exact absurd h5 (W2t ι b)
        · exact c3 (some t) b (by rw [hog]; exact h5)
    · obtain ⟨y', h5, h6⟩ := ((hb2 ι _).1 hr).resolve_left fun h5 => empty_no_reg hE h5
      cases h6; exact absurd hbz (b6 ι y g h5 hv)
    · refine .ready n ⟨xs, by rw [hhi]; exact List.mem_append_left _ g4⟩ (by omega)
        ⟨(.thread t, x), by simp [upd], by rw [show (Actor.thread t, x).2.ev = some .instantiated from hev]; rfl⟩ (fun ι p => ?_) ?_
      · rw [hb2]; exact ⟨fun h5 => h5.resolve_left fun h5 => empty_no_reg hE h5, .inr⟩
      · have hin : ((c.pop t).setPhase 0 .ready).insts = [⟨t, .ready, M.f0.MODULE⟩] := by show c.insts.modify 0 _ = _; rw [g3]; rfl
        rcases hV with ⟨hsp, hV⟩ | ⟨hsp, hV, hO⟩
        · exact .inl ⟨hsp, ⟨_, hin, rfl, rfl⟩, fun u b hu => (by rw [hstk] at hu; cases hu), M.baseV _ _ _ hbase (virt_symm hV)⟩
        · have hw0 : (rs (some t)).w.2 = M.f0.MODULE := by
            rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, -, -, -, -, g5, -, -, e, -⟩ | ⟨_, -, -, -, -, ⟨hn, -⟩ | ⟨-, k⟩⟩
            · rw [g3 t] at ht; cases ht
            · have : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
              subst this; rw [e]
            · exact absurd hsp hn
            · obtain ⟨_, -, -, ⟨e, -⟩ | ⟨e, e', -⟩⟩ := k.act t _ ht
              · cases e
              · exact absurd (Option.some.inj e).symm e'
          rw [hw0] at hV hO
          obtain ⟨d1, d2⟩ := b8 _ (pl_notin (M := M) 0)
          refine .inr ⟨hsp, sp_first hin (fun u => by rw [hstk]) hV k2 (hO _ rfl).1.1 ⟨hbase, π0, gA, hR0, fun a k q hq => ?_, d1.trans W2r0, d2.trans W2g0, .inr ⟨n, ?_⟩⟩ (g10 hsp).2 (g10 hsp).1 fun i hi => ?_⟩
          · rcases hπ (a, k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hq
            · cases hq
            · exact k3 a k q hq
          · rw [b7, r3]; simp [World.put, upd]
          · obtain ⟨d1, d2⟩ := b8 _ (pl_notin (M := M) i)
            obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
            rw [d1, d2, W2ri _ (fun e => by have := pl_inj e; omega), r5 j]
            exact ⟨rfl, by unfold ConcMod.tk; rw [show 1 + j - 1 = j by omega]⟩
  · rcases g9 with ⟨-, -, g5, -⟩ | ⟨-, k⟩
    · have := g5 t _ ht; cases this
    · obtain ⟨_, -, -, ⟨e, -⟩ | ⟨e, e', -⟩⟩ := k.act t _ ht
      · cases e
      · exact absurd (Option.some.inj e).symm e'

/-! ## 모든 스텝 -/

/-- 어떤 스텝이든 상태 해석을 지키고, 조용한 스텝은 척도를 줄인다 -/
theorem step_all {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) {c' : Cfg} {α : Actor} {x : WAct}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (hH : Hst acts n c) (hst : WStep I e.engine c α x c')
    (hho : HostOk e acts n α x) : ∃ t, owner α x = some t ∧ (PO M (some t) (c.stacks t) (rs (some t)) → Res1 M acts n c c' rs t (α, x)) := by
  have lift : ∀ {t yy c'}, (∃ ev, yy.2.ev = some ev) → Res2 M acts n c' rs t yy → Res1 M acts n c c' rs t yy := by
    intro t yy c' ⟨ev, hev⟩ h
    exact ⟨h.1, fun hsc _ => by
      obtain ⟨p', W', h1, h2, h3⟩ := h.2 hsc
      exact ⟨p', W', h1, h2, h3, fun hn => by rw [hev] at hn; cases hn⟩⟩
  cases hst
  -- 바깥이 내지 않는 사건
  all_goals first
    | (exfalso
       obtain ⟨ev, hev, hal⟩ := hho _ rfl
       simp only [Option.some.injEq] at hev
       subst hev
       rcases hw _ _ hal with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | h1 <;> simp at h1
       done)
    | skip
  case instantiate h1 h2 h3 h4 =>
    obtain ⟨ev, hev, hal⟩ := hho _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    rcases hw _ _ hal with ⟨h5, h6⟩ | ⟨hsp, h5, h6, hcap⟩ | ⟨_, _, _, _, h1, -⟩ | h1
    · exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_inst hs h ⟨by injection h5, h6⟩ h3 h4 rfl rfl)⟩
    · exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_inst2 hs h hp h2 hsp ⟨by injection h5, h6⟩ hcap h3 h4 rfl rfl)⟩
    · cases h1
    · cases h1
  case linkFail h1 h2 h3 =>
    exfalso
    obtain ⟨ev, hev, hal⟩ := hho _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    rcases hw _ _ hal with ⟨h5, h6⟩ | ⟨hsp, h5, h6, -⟩ | ⟨_, _, _, _, h1, -⟩ | h1
    · exact no_linkFail h ⟨by injection h5, h6⟩ h3
    · exact no_linkFail2 h hsp ⟨by injection h5, h6⟩ h3
    · cases h1
    · cases h1
  case linkFailed h1 h2 => exact (no_linkFailed h h1 h2).elim
  case booted h1 => exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_booted hs h hp h1 rfl rfl)⟩
  case bootFailed h1 h2 => exact ⟨_, rfl, fun hp => (no_bootFailed hp h1 h2).elim⟩
  case call h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨ev, hev, hal⟩ := hho _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    rcases hw _ _ hal with ⟨h8, -⟩ | ⟨-, h8, -⟩ | ⟨_, _, _, _, h8, h9, -, h10, h11, h12⟩ | h8
    · cases h8
    · cases h8
    · cases h8; exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_call hs h hp h1 h3 h9 h10 h4 h5 h6 h7 h11 h12 rfl rfl)⟩
    · cases h8
  case tau h1 h2 h3 h4 h5 h6 h7 => exact ⟨_, rfl, fun hp => res_tau hs h hp h1 h3 h4 h6 h7⟩
  case exhaust h1 h2 h3 h4 h5 h6 => exact ⟨_, rfl, fun hp => res_exhaust hs h hp hD h1 h3 h4 h5 h6⟩
  case notifyTrap h1 h2 h3 h4 h5 h6 h7 => exact ⟨_, rfl, fun hp => res_notifyTrap hs h hp h1 h3 h4 h5 h6 h7⟩
  case notify h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact ⟨_, rfl, fun hp => res_notify hs h hH hp h1 h3 h4 h5 h6 h9⟩
  case ret h1 h2 h3 h4 h5 => exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_ret hs h hp h1 h2 h4 h5 rfl rfl)⟩
  case trap h1 h2 h3 h4 h5 => exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_trap hs h hp h1 h2 h4 h5 rfl rfl)⟩
  case exn h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, rfl, fun hp => ?_⟩
    rw [alive_one hp h1] at hp
    have hG := po_call hp h2 h4
    rw [h5] at hG
    obtain ⟨⟨-, -, -, ws, e, -⟩, -⟩ := gs_exn hG
    have := valsOf_all (valsOf_map ws) .THROW_REF (by rw [← e]; simp); simp [isValI] at this
  case importCall h1 h2 h3 h4 h5 => rw [h.hn] at h5; cases h5
  case terminate h1 => exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_terminate hs h hp h1 rfl rfl)⟩
  case waitTrap h1 h2 h3 h4 h5 h6 h7 => exact ⟨_, rfl, fun hp => res_waitTrap hs h hp h1 h3 h4 h5 h6 h7⟩
  case waitSuspend h1 h2 h3 h4 h5 h6 h7 h8 => exact ⟨_, rfl, fun hp => res_waitSuspend hs h hp h1 h3 h4 h5 h6⟩
  case waitNotEqual h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact ⟨_, rfl, fun hp => res_waitNE hs h hp h1 h3 h4 h5 h6 h9⟩
  case woken h1 h2 => exact ⟨_, rfl, fun hp => res_woken hs h hp h1 h2⟩
  case timeout h1 h2 h3 => exact ⟨_, rfl, fun hp => res_timeout hs h hp h1 h2 h3⟩

theorem thr_ne {t u : Nat} (h : u ≠ t) : (some t : Option Nat) ≠ some u := fun e => h (by injection e with e; exact e.symm)

/-- 큐 동작과 잠든 스레드의 기록 -/
theorem hst_step {e : Env (sem I)} (hw : HostM M e.world) {c' : Cfg} {α : Actor} {x : WAct} (h : PS M acts n c rs W) (hH : Hst acts n c)
    (hst : WStep I e.engine c α x c') (hho : HostOk e acts n α x) (hp : ∀ t, owner α x = some t → PO M (some t) (c.stacks t) (rs (some t))) :
    Hst (upd acts n (some (α, x))) (n + 1) c' := by
  have key : ((∃ a ∈ x.mem, isQueue a = true) → (∃ t, α = .thread t) ∧ x.ev = none) ∧
      ∀ t a w, owner α x = some t → c'.stacks t = [a] → a.waitx = some w → (c.stacks t = [a] ∧ α ≠ .thread t) ∨
        (α = .thread t ∧ x.ev = none ∧ ∃ s, QAt w.1 x (.WAIT w.1 s)) := by
    have nilq : (∃ a ∈ ([] : List Act), isQueue a = true) → False := by rintro ⟨a, h, -⟩; cases h
    have top : ∀ {t : Nat} {a a' b : Activation} {s : store}, PO M (some t) (c.stacks t) (rs (some t)) → (c.stacks t).head? = some a →
        (c.setTop t s a').stacks t = [b] → b = a' := fun hp h1 h2 => by
      rw [setTop_stk (alive_one hp h1), ite_eq_left rfl] at h2; cases h2; rfl
    have pop : ∀ {t : Nat} {a b : Activation}, PO M (some t) (c.stacks t) (rs (some t)) → (c.stacks t).head? = some a →
        upd c.stacks t (c.stacks t).tail t = [b] → False := fun hp h1 h2 => by
      simp only [upd, ite_true] at h2; rw [alive_one hp h1] at h2; cases h2
    cases hst
    all_goals first
      | (exfalso
         obtain ⟨ev, hev, hal⟩ := hho _ rfl
         simp only [Option.some.injEq] at hev
         subst hev
         rcases hw _ _ hal with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | h1 <;> simp at h1
         done)
      | skip
    case instantiate h1 h2 h3 h4 =>
      refine ⟨fun h => (init_noq h).elim, fun t a w ho hs hw => ?_⟩
      cases ho
      simp only [upd, ite_true] at hs; have e := (List.cons.inj hs).1; subst e; cases hw
    case linkFail h1 h2 h3 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => .inl ⟨hs, fun h => by cases h⟩⟩
    case linkFailed h1 h2 => exact (no_linkFailed h h1 h2).elim
    case booted h1 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => by cases ho; exact (pop (hp _ rfl) h1 hs).elim⟩
    case bootFailed h1 h2 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => by cases ho; exact (pop (hp _ rfl) h1 hs).elim⟩
    case call h1 h2 h3 h4 h5 h6 h7 =>
      refine ⟨fun h => (nilq h).elim, fun t a w ho hs hw => ?_⟩
      cases ho
      simp only [upd, ite_true] at hs; have e := (List.cons.inj hs).1; subst e; cases hw
    case tau h1 h2 h3 h4 h5 h6 h7 =>
      subst h7
      refine ⟨fun ⟨a, h, hq⟩ => (by rw [memActs_noq _ _ _ _ _ _ a h] at hq; cases hq), fun t a w ho hs hw => ?_⟩
      cases ho; cases top (hp _ rfl) h1 hs; have hw' : _ = some w := hw; rw [h3] at hw'; cases hw'
    case waitSuspend h1 h2 h3 h4 h5 h6 h7 h8 =>
      refine ⟨fun _ => ⟨⟨_, rfl⟩, rfl⟩, fun t a w ho hs hw => ?_⟩
      cases ho; cases top (hp _ rfl) h1 hs; cases hw
      exact .inr ⟨rfl, rfl, _, by
        unfold QAt
        rw [List.find?_cons_of_neg (by simp [lenRd, isQueue]), List.find?_cons_of_neg (by simp [isQueue]), List.find?_cons_of_pos (by simp [isQueue, loc?])]⟩
    case terminate h1 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => .inl ⟨hs, fun h => by cases h⟩⟩
    case importCall h1 h2 h3 h4 h5 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => by cases ho; cases top (s := c.st) (hp _ rfl) h1 hs; have hw' : _ = some w := hw; rw [h3] at hw'; cases hw'⟩
    case ret h1 h2 h3 h4 h5 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => by cases ho; exact (pop (hp _ rfl) h1 hs).elim⟩
    case trap h1 h2 h3 h4 h5 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => by cases ho; exact (pop (hp _ rfl) h1 hs).elim⟩
    case exn h1 h2 h3 h4 h5 h6 => exact ⟨fun h => (nilq h).elim, fun t a w ho hs hw => by cases ho; exact (pop (hp _ rfl) h1 hs).elim⟩
    case woken h1 h2 => exact ⟨fun _ => ⟨⟨_, rfl⟩, rfl⟩, fun t a w ho hs hw => by cases ho; cases top (hp _ rfl) h1 hs; cases hw⟩
    case timeout h1 h2 h3 => exact ⟨fun _ => ⟨⟨_, rfl⟩, rfl⟩, fun t a w ho hs hw => by cases ho; cases top (hp _ rfl) h1 hs; cases hw⟩
    all_goals (
      rename_i h1 h2 h3 _
      refine ⟨fun _ => ⟨⟨_, rfl⟩, rfl⟩, fun t a w ho hs hw => ?_⟩
      cases ho
      cases top (hp _ rfl) ‹(c.stacks _).head? = some _› hs
      have hw' : _ = some w := hw
      simp_all)
  refine ⟨qthr_step hH.thr key.1, fun t a w hs hw => ?_⟩
  by_cases ho : owner α x = some t
  · rcases key.2 t a w ho hs hw with ⟨h1, h2⟩ | ⟨rfl, h2, s, h3⟩
    · exact asleep_step (hH.slp t a w h1 hw) h2
    · exact ⟨n, s, x, by omega, if_pos rfl, h2, h3, fun q x' h4 h5 => by omega⟩
  · have h1 : c'.stacks t = c.stacks t := stk_local hst (some t) ho
    refine asleep_step (hH.slp t a w (by rw [← h1]; exact hs) hw) fun h2 => ho ?_
    subst h2; rfl

end
end Jeongbon.Logic.Conc
