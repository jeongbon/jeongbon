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

/-- 호출이 끝났다: 스택이 비고 쉰다 -/
theorem ps_pop {yy : Actor × WAct} {t : Nat} {a : Activation} {c' : Cfg} {ev : Ev} {p' : PR S.A U}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) (ht : c.stacks t = [a]) (hb : a.boot = none)
    (hev : yy.2.ev = some ev) (hq : QuietA yy.2.mem) (hnw : ∀ l, ¬ QAt l yy.2 (.WOKEN l))
    (h1 : c'.mdl = c.mdl) (h2 : c'.hostName = c.hostName) (h3 : c'.st = c.st) (h4 : c'.insts = c.insts) (h5 : c'.stacks = upd c.stacks t [])
    (hLC : LenC (upd acts n (some yy)) (n + 1) c.st) (hDC : DatC (upd acts n (some yy)) (n + 1) c.st)
    (hold : (rs (some t)).r.hold = []) (hdebt : (rs (some t)).r.debt = []) (ho : p'.o = (rs (some t)).o)
    (hlin : ∀ σ sts, LinRun S (history acts n) σ sts → sts t = (rs (some t)).r.st → LinRun S (history acts n ++ [ev]) σ (upd sts t p'.r.st)) :
    PS M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W := by
  have hh := hist_ev (acts := acts) (n := n) hev
  refine ⟨h1.trans h.mdl, h2.trans h.hn, h3 ▸ h.wf, h3 ▸ hLC, h3 ▸ hDC, fun u hu => ?_, h3 ▸ h.wri, ?_, fun ι y cb f hr hv hbz => ?_,
    lw_keep h.lw hs (fun u hu => by rw [h5]; simp only [upd, hu, ite_false]) (fun b w hb' _ => by rw [h5] at hb'; simp [upd] at hb') (fun _ _ hp => hp)
      (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun _ ι hι => by rw [hdebt] at hι; cases hι) hnw, ?_, ?_⟩
  · rw [h5] at hu; simp only [upd] at hu
    by_cases hut : u = t
    · subst hut; simp at hu
    · have hne : some u ≠ some t := fun e => hut (by injection e)
      simp only [hut, ite_false] at hu
      simp only [setR, hne, ite_false]; rw [h3]; exact h.virt u hu
  · obtain ⟨σ, sts, g1, g2, g3, g4⟩ := h.lin
    refine ⟨σ, upd sts t p'.r.st, by rw [hh]; exact hlin σ sts g1 (g2 t), setR_st g2 (fun u => rfl), fun u b hu => ?_, g4⟩
    simp only [setR] at hu; split at hu
    · subst u; exact g3 (some t) b (by rw [← ho]; exact hu)
    · exact g3 u b hu
  · obtain ⟨u, g1, g2⟩ := quiet_busy hs h hq hr hv hbz
    have hut : u ≠ t := fun e => by subst e; rw [hold] at g2; cases g2
    have hne : some u ≠ some t := fun e => hut (by injection e)
    exact ⟨u, by rw [h5]; simp only [upd, hut, ite_false]; exact g1, by simp only [setR, hne, ite_false]; exact g2⟩
  · obtain ⟨L, hL⟩ := h.fin
    refine ⟨L, fun u hu => hL u ?_⟩
    rw [h5] at hu; simp only [upd] at hu; split at hu
    · simp at hu
    · exact hu
  · rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, -, -, g5, -⟩ | ⟨is, cb, g1, g2, g3, ⟨xs, g4⟩, g5, g6, ⟨x, g7, g7'⟩, g8, g9⟩
    · rw [g3 t] at ht; cases ht
    · have : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
      subst this; rw [ht] at g1; cases g1; rw [hb] at g2; cases g2
    · refine .ready is cb (h4.trans g1) g2 g3 ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ (fun u b hu => ?_) (by omega)
        ⟨x, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ g8 (h3 ▸ g9)
      rw [h5] at hu; simp only [upd] at hu; split at hu
      · cases hu
      · exact g5 u b hu

theorem po_call {t : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) [a] p) (hb : a.boot = none) (hwx : a.waitx = none) :
    GS S I M.K M.busy True (CPost S U) p (.«%;%» p.S0 a.frame) a.instrs := by
  rcases hp with ⟨h, -⟩ | ⟨a0, e, -, -, -, -, h7⟩
  · cases h
  · cases e
    rcases h7 with ⟨b1, -⟩ | ⟨-, b3⟩
    · rw [hb] at b1; cases b1
    · rcases b3 with ⟨-, -, b3⟩ | ⟨w, b3, -⟩
      · exact b3
      · rw [hwx] at b3; cases b3

theorem po_boot {t i : Nat} {a : Activation} {p : PR S.A U} (hp : PO M (some t) [a] p) (hb : a.boot = some i) (hwx : a.waitx = none) :
    i = 0 ∧ p.o = p.r.own p.S0 ∧ store.wf p.S0 ∧ (∀ b k q, p.r.π (b, k) = some q → Shr p.S0 b) ∧ p.r.st = .idle ∧
      GS S I M.K M.busy False (BPost M) p (.«%;%» p.S0 a.frame) a.instrs := by
  rcases hp with ⟨h, -⟩ | ⟨a0, e, -, h3, h4, h5, h7⟩
  · cases h
  · cases e
    rcases h7 with ⟨b1, b2, b3⟩ | ⟨b1, -⟩
    · rw [hb] at b1; cases b1
      rcases b3 with ⟨-, -, b3⟩ | ⟨w, b3, -⟩
      · exact ⟨rfl, h3, h4, h5, b2, b3⟩
      · rw [hwx] at b3; cases b3
    · rw [hb] at b1; cases b1

/-- 결과 -/
def Res2 (M : ConcMod I m S U) (acts : Nat → Option (Actor × WAct)) (n : Nat) (c' : Cfg) (rs : Option Nat → PR S.A U) (t : Nat) (yy : Actor × WAct) : Prop :=
  NoRaceAt (upd acts n (some yy)) n ∧ (ScAt (upd acts n (some yy)) n → ∃ p' W', SIw (WSof M.K) (upd acts n (some yy)) (n + 1) (fun u => (setR rs (some t) p' u).o) W' ∧
    PS M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W' ∧ PO M (some t) (c'.stacks t) p')

theorem mkIdle (p : PR S.A U) : ∃ p' : PR S.A U, p'.o = p.o ∧ p'.r.st = .idle ∧ p'.r.hold = [] :=
  ⟨{ p with r := { p.r with st := .idle, hold := [] } }, rfl, rfl, rfl⟩

theorem res_ret {t : Nat} {a : Activation} {vs : List val} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hp : PO M (some t) (c.stacks t) (rs (some t))) (hh : (c.stacks t).head? = some a) (hb : a.boot = none) (hwx : a.waitx = none) (hv : valsOf a.instrs = some vs)
    (hev : x.ev = some (.ret t vs)) (hx : x.mem = []) : Res2 M acts n ((c.pop t).learn vs) rs t (.thread t, x) := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨-, -, hho, hdb, ws, e, hst⟩ := gs_vals (po_call hp hb hwx) hv
  have e' : ws = vs := by have e1 := valsOf_map ws; rw [← e, hv] at e1; exact (Option.some.inj e1).symm
  subst e'
  obtain ⟨p', o1, o2, o3⟩ := mkIdle (rs (some t))
  obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl (by show QuietA x.mem; rw [hx]; exact quiet_nil) p' (.inl (by rw [o1])) (by rw [o1]; exact .refl _) (fun ι p hp => .inl (by rwa [o1] at hp))
  have hstk : ((c.pop t).learn ws).stacks = upd c.stacks t [] := by simp only [Cfg.learn, Cfg.pop, ht, List.tail_cons]
  refine ⟨h1, fun _ => ⟨p', W, h2, ps_pop hs h ht hb hev (by show QuietA x.mem; rw [hx]; exact quiet_nil) (nil_noq hx) rfl rfl rfl rfl hstk h3 h4 hho hdb o1 fun σ sts g1 g2 => ?_, .inl ⟨by rw [hstk]; simp [upd], o2, o3⟩⟩⟩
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
  rcases gs_trap hG with ⟨-, hho, hdb, nm, args, hst, hmt⟩ | ⟨-, -, -, -, ws, e, -⟩
  · obtain ⟨p', o1, o2, o3⟩ := mkIdle (rs (some t))
    obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl (by show QuietA x.mem; rw [hx]; exact quiet_nil) p' (.inl (by rw [o1])) (by rw [o1]; exact .refl _) (fun ι p hp => .inl (by rwa [o1] at hp))
    have hstk : (c.pop t).stacks = upd c.stacks t [] := by simp only [Cfg.pop, ht, List.tail_cons]
    refine ⟨h1, fun _ => ⟨p', W, h2, ps_pop hs h ht hb hev (by show QuietA x.mem; rw [hx]; exact quiet_nil) (nil_noq hx) rfl rfl rfl rfl hstk h3 h4 hho hdb o1 fun σ sts g1 g2 => ?_, .inl ⟨by rw [hstk]; simp [upd], o2, o3⟩⟩⟩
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
  refine ⟨h.mdl, h.hn, h.wf, h3, h4, h.virt, h.wri, ?_, fun ι y cb f hr hv hbz => quiet_busy (yy := (.host t, x)) hs h hq hr hv hbz, ?_, h.fin, ?_⟩
  · obtain ⟨σ, sts, g1, g⟩ := h.lin
    exact ⟨σ, sts, by rw [hh]; exact .terminate g1, g⟩
  · have := lw_keep (yy := (.host t, x)) (t := t) (c' := c) (p' := rs (some t)) h.lw hs (fun _ _ => rfl) (fun b w hb hw => hnsu ⟨b, by rw [hb]; rfl, by rw [hw]; rfl⟩) (fun _ _ hp => hp)
      (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun ha ι hι => ⟨ha, hι⟩) (nil_noq hx)
    rwa [e] at this
  · rcases h.ph with ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ | ⟨t0, a0, g1, g2, g3, ⟨xs, g4⟩, g5, g6⟩ | ⟨is, cb, g1, g2, g3, ⟨xs, g4⟩, g5, g6, ⟨x, g7, g7'⟩, g8, g9⟩
    · refine .pre g1 g2 g3 (fun xs hm => ?_) g5 (fun j ej hj hej => ?_) g7 (by rw [hh]; exact .terminate g8)
      · rw [hh] at hm; exact g4 xs (mem_snoc (by simp) hm)
      · by_cases hjn : j = n
        · subst hjn
          obtain ⟨e, he, hea⟩ := trace_new (acts := acts) (n := j) (yy := (.host t, x))
          rw [he] at hej; cases hej; rw [hea]; exact hx
        · rw [trace_upd_lt (by omega)] at hej; exact g6 j ej (by omega) hej
    · exact .boot t0 a0 g1 g2 g3 ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ g5 g6
    · exact .ready is cb g1 g2 g3 ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ g5 (by omega)
        ⟨x, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ g8 g9

theorem hp_none (S : store) : hp (fun _ => none) S = (RA.unit : SHeap) := by funext c; rfl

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
  rcases h.ph with ⟨g1, -⟩ | ⟨t0, a0, -, -, g3, -⟩ | ⟨is0, cb, g1, g2, g3, ⟨xs, g4⟩, g5, g6, ⟨x1, g7, g7'⟩, g8, g9⟩
  · rw [g1] at r1; cases r1
  · rw [g3] at r1
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at r1; subst r1; cases r2
    | succ i => simp at r1
  · rw [g1] at r1
    have hi : is1 = is0 := by
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at r1; exact r1.symm
      | succ i => simp at r1
    subst hi
    rw [g3] at r3; subst r3
    obtain ⟨c1, c2, c3, c4⟩ := M.call _ nm args e fa s' f is g9 h.wf hn hreq he hen hea hinv
    obtain ⟨tr, hgood⟩ := c4 cb
    let r' : TR S.A U := callR S U M.Ys cb nm args
    let p' : PR S.A U := ⟨r', s', none, tr, tr, r'.own s'⟩
    have hoh : p'.o.heap = RA.unit := hp_none s'
    obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.host h0, x)) hs h (by unfold owner; dsimp only; rw [hev]) hq p' (.inr hoh) (upd_unit _) (fun ι p hp => by
      obtain ⟨k1, k2⟩ := kn0_mem hp
      refine .inr ⟨(g8 ι p).2 ⟨p.1, k1, by rw [← k2]⟩, by omega, ⟨x1, by rw [k2]; exact g7, g7'⟩, h0, rfl⟩)
    have alive : ∀ u, u ≠ t → upd c.stacks t (⟨none, f, is, none, none⟩ :: c.stacks t) u = c.stacks u := fun u hu => by simp only [upd, hu, ite_false]
    refine ⟨h1, fun _ => ⟨p', W, h2, ⟨h.mdl, h.hn, c1, ?_, ?_, fun u hu => ?_, fun ι b k q v hq => ?_, ?_, fun ι y cb f hr hv hbz => ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · exact fun j ej a x hj he hx v hv => (h3 j ej a x hj he hx v hv).trans (virt_len c2 a)
    · exact fun j ej a x hj he hx v hv => by have := h4 j ej a x hj he hx v hv; rwa [virt_len c2 a] at this
    · by_cases hut : u = t
      · subst hut; simp only [setR, ite_true]; exact virt_refl _
      · have hne : some u ≠ some t := fun e => hut (by injection e)
        simp only [setR, hne, ite_false]
        exact virt_trans (virt_symm c2) (h.virt u (by rw [← alive u hut]; exact hu))
    · obtain ⟨k1, k2⟩ := h.wri ι b k q v hq
      exact ⟨(shr_virt c2).2 k1, k2⟩
    · obtain ⟨σ, sts, k1, k2, k3, k4⟩ := h.lin
      refine ⟨σ, upd sts t (.pend nm args), by rw [hh]; exact .call k1 ((k2 t).trans hidle.1), setR_st k2 (fun u => rfl), fun u b hu => ?_, k4⟩
      simp only [setR] at hu; split at hu
      · cases hu
      · exact k3 u b hu
    · obtain ⟨u, k1, k2⟩ := quiet_busy (yy := (.host h0, x)) hs h hq hr hv hbz
      have hut : u ≠ t := fun e => by subst e; exact k1 ht
      have hne : some u ≠ some t := fun e => hut (by injection e)
      exact ⟨u, by show upd _ _ _ u ≠ _; rw [alive u hut]; exact k1, by simp only [setR, hne, ite_false]; exact k2⟩
    · exact lw_keep h.lw hs alive (fun b w hb hw => by simp only [upd, ite_true, ht] at hb; cases hb; cases hw) (fun _ _ hp => hp)
        (fun _ _ _ _ k v _ hm => quiet_mem hq hm) (fun ha => absurd ht ha) (nil_noq hx)
    · obtain ⟨L, hL⟩ := h.fin
      refine ⟨t :: L, fun u hu => ?_⟩
      by_cases hut : u = t
      · subst hut; exact .head _
      · exact .tail _ (hL u (by rw [← alive u hut]; exact hu))
    · refine .ready is1 cb g1 g2 g3 ⟨xs, by rw [hh]; exact List.mem_append_left _ g4⟩ (fun u b hu => ?_) (by omega)
        ⟨x1, by simp only [upd, show cb ≠ n by omega, ite_false]; exact g7, g7'⟩ g8 (M.baseV _ _ g9 c2)
      by_cases hut : u = t
      · subst hut; simp only [upd, ite_true, ht] at hu; cases hu; rfl
      · exact g5 u b (by rw [← alive u hut]; exact hu)
    · refine .inr ⟨⟨none, f, is, none, none⟩, by simp only [upd, ite_true, ht], rfl, rfl, c1, (fun _ _ _ hq => by cases hq), .inr ⟨rfl, .inl ⟨rfl, .inl c3, hgood, fun k hk => by cases hk⟩⟩⟩

end
end Jeongbon.Logic.Conc
