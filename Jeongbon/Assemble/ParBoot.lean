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

theorem res_inst {t : Nat} {xs : List HostExtern} {s1 hn axs s2 f il} {x : WAct}
    (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hal : xs = [] ∧ ∀ ys, Event.instantiate ys ∉ history acts n)
    (h1 : allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, axs)) (h2 : IInstantiate I s1 c.mdl axs = some (mkConfig s2 f il))
    (hev : x.ev = some (.instantiate xs)) (hx : x.mem = initActs c.st s2) :
    Res2 M acts n { c with st := s2, insts := c.insts ++ [⟨t, .booting, f.MODULE⟩], hostName := hn, stacks := upd c.stacks t (⟨some c.insts.length, f, il, none, none⟩ :: c.stacks t) } rs t (.host t, x) := by
  obtain ⟨rfl, hno⟩ := hal
  have hh := hist_ev (acts := acts) (n := n) (yy := (.host t, x)) hev
  rcases h.ph with ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ | ⟨_, _, -, -, -, ⟨xs, g4⟩, -⟩ | ⟨_, _, -, -, -, ⟨xs, g4⟩, -⟩
  · rw [g2] at h1 hx
    simp only [resolve_nil, allocExterns, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    rw [h.mdl, M.link] at h2
    simp only [mkConfig, Option.some.injEq, config.«%;%».injEq, state.«%;%».injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := (.host t, x))
    have ho : owner (Actor.host t) x = some t := by unfold owner; dsimp only; rw [hev]
    have hgv : RA.valid ((ExR.some S.init, M.g0) : GG S.A U) := ⟨trivial, M.g0v⟩
    obtain ⟨hA, hW⟩ := stepW_init (K := M.K) (rs := fun u => (rs u).o) (W := W) (yy := (.host t, x)) hx ho he g6 (fun v _ => g7 v)
      (fun ι => ⟨(g5 ι).2.1, (g5 ι).2.2.1⟩) (fun ι => (g5 ι).1) (fun ι => (g5 ι).2.2.2) hgv
    obtain ⟨hLC, hDC⟩ := init_lenC (yy := (.host t, x)) hx he g6
    obtain ⟨tr, hgood⟩ := M.boot
    let r' : TR S.A U := ⟨πall M.s0, fun _ => none, some S.init, M.g0, .idle, [], []⟩
    let p' : PR S.A U := ⟨r', M.s0, none, tr, tr, r'.own M.s0⟩
    have alive : ∀ u, u ≠ t → upd c.stacks t (⟨some c.insts.length, M.f0, M.is0, none, none⟩ :: c.stacks t) u = [] := fun u hu => by
      simp only [upd, hu, ite_false]; exact g3 u
    have hstk : upd c.stacks t (⟨some c.insts.length, M.f0, M.is0, none, none⟩ :: c.stacks t) t = [⟨some 0, M.f0, M.is0, none, none⟩] := by
      simp only [upd, ite_true, g3 t, g1]; rfl
    refine ⟨siw_race hs hA, fun _ => ⟨p', W, by rw [own_setR]; exact (siw_step hs hW).2, ⟨h.mdl, h.hn, M.s0wf, hLC, hDC, fun u hu => ?_, fun ι b k q v hq => ?_, ?_,
      fun ι y cb f hr => (empty_no_reg g5 hr).elim, fun u b w hb hw => ?_, ⟨[t], fun u hu => ?_⟩, ?_⟩, ?_⟩⟩
    · have hut : u = t := Classical.byContradiction fun hc => hu (alive u hc)
      subst hut; simp only [setR, ite_true]; exact virt_refl _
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
    · exact .boot t ⟨some 0, M.f0, M.is0, none, none⟩ hstk rfl (by show c.insts ++ _ = _; rw [g1]; rfl) ⟨[], by rw [hh]; simp⟩ alive g5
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
theorem no_linkFail {xs : List HostExtern} (h : PS M acts n c rs W) (hal : xs = [] ∧ ∀ ys, Event.instantiate ys ∉ history acts n)
    (hf : ∀ s1 hn axs, allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, axs) → IInstantiate I s1 c.mdl axs = none) : False := by
  obtain ⟨rfl, hno⟩ := hal
  rcases h.ph with ⟨g1, g2, -⟩ | ⟨_, _, -, -, -, ⟨xs, g4⟩, -⟩ | ⟨_, _, -, -, -, ⟨xs, g4⟩, -⟩
  · have := hf c.st c.hostName [] (by rw [resolve_nil]; rfl)
    rw [g2, h.mdl, M.link] at this; cases this
  · exact hno xs g4
  · exact hno xs g4

theorem no_linkFailed {i : Nat} {is : InstSt} (h : PS M acts n c rs W) (h1 : c.insts[i]? = some is) (h2 : is.phase = .linkFailed) : False := by
  have one : ∀ {j : InstSt}, c.insts = [j] → is = j := fun e => by
    rw [e] at h1
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; exact h1.symm
    | succ i => simp at h1
  rcases h.ph with ⟨g1, -⟩ | ⟨_, _, -, -, g1, -⟩ | ⟨_, _, g1, g2, -⟩
  · rw [g1] at h1; cases h1
  · rw [one g1] at h2; cases h2
  · rw [one g1, g2] at h2; cases h2

theorem no_bootFailed {t i : Nat} {f : frame} {is : List instr} (hp : PO M (some t) (c.stacks t) (rs (some t)))
    (hh : (c.stacks t).head? = some ⟨some i, f, is, none, none⟩) (hor : is = [.TRAP] ∨ ∃ a, is = [.«REF.EXN_ADDR» a, .THROW_REF]) : False := by
  have ht := alive_one hp hh
  rw [ht] at hp
  obtain ⟨-, -, -, -, h5, h6⟩ := po_boot hp rfl rfl
  rcases hor with rfl | ⟨a, rfl⟩
  · rcases gs_trap h6 with ⟨-, -, -, nm, args, h7, -⟩ | ⟨-, -, h7, -⟩
    · rw [h5] at h7; cases h7
    · cases h7
  · obtain ⟨-, h7, -⟩ := gs_exn h6; cases h7

/-- **시작 함수가 끝난 순간 불변식들을 만든다** -/
theorem res_booted {t i : Nat} {f : frame} {x : WAct} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W)
    (hpo : PO M (some t) (c.stacks t) (rs (some t))) (hh : (c.stacks t).head? = some ⟨some i, f, [], none, none⟩)
    (hev : x.ev = some .instantiated) (hx : x.mem = []) : Res2 M acts n ((c.pop t).setPhase i .ready) rs t (.thread t, x) := by
  have ht := alive_one hpo hh
  rw [ht] at hpo
  obtain ⟨rfl, k1, k2, k3, k4, k5⟩ := po_boot hpo rfl rfl
  obtain ⟨-, -, -, hbase, hho, -, hspl⟩ := gs_vals k5 (vs := []) rfl
  have hV := h.virt t (by rw [ht]; simp)
  have hq : QuietA x.mem := by rw [hx]; exact quiet_nil
  have hhi := hist_ev (acts := acts) (n := n) (yy := (.thread t, x)) hev
  have hE : EmptyW W := boot_empty h ht (by simp)
  rcases h.ph with ⟨-, -, g3, -⟩ | ⟨t0, a0, g1, g2, g3, ⟨xs, g4⟩, g5, -⟩ | ⟨_, _, -, -, -, -, g5, -⟩
  · rw [g3 t] at ht; cases ht
  · have htt : t = t0 := Classical.byContradiction fun hc => by rw [g5 t hc] at ht; cases ht
    subst htt
    obtain ⟨h1, h2, h3, h4⟩ := quiet_core (yy := (.thread t, x)) hs h rfl hq (rs (some t)) (.inl rfl) (.refl _) (fun ι p hq => .inl hq)
    have e : setR rs (some t) (rs (some t)) = rs := by funext v; simp only [setR]; split <;> simp_all
    rw [e] at h2
    refine ⟨h1, fun _ => ?_⟩
    have hL : LastOf (upd acts n (some (.thread t, x))) (n + 1) (some t) n :=
      ⟨by omega, ⟨(.thread t, x), by simp [upd], rfl⟩, fun p' h1 h2 => by omega⟩
    have hoh : (rs (some t)).o.heap = hp (rs (some t)).r.π (rs (some t)).S0 := by rw [k1]; rfl
    have hog : (rs (some t)).o.ghost = (tokG (rs (some t)).r.tok, (rs (some t)).r.g) := by rw [k1]; rfl
    obtain ⟨o', W', b1, b2, b3, b4, b5, b6⟩ := create_all (busy := M.busy) hL M.Ys h2 M.Yn (fun ι _ => ⟨(hE ι).1, (hE ι).2.1, (hE ι).2.2.1⟩)
      (by show Splits M.K M.busy M.Ys (rs (some t)).o.heap (rs (some t)).o.ghost; rw [hoh, hog]; exact hspl)
    let p' : PR S.A U := { rs (some t) with o := o' }
    have hstk : ((c.pop t).setPhase 0 .ready).stacks = fun _ => [] := by
      funext u; show upd c.stacks t (c.stacks t).tail u = []
      simp only [upd]; split
      · rw [ht]; rfl
      · rename_i hu; exact g5 u hu
    refine ⟨p', W', by rw [own_setR]; exact b1, ⟨h.mdl, h.hn, h.wf, h3, h4, fun u hu => absurd (by rw [hstk]) hu, fun ι b k q v hq => ?_, ?_, fun ι y cb g hr hv hbz => ?_,
      fun u b w hb _ => (by rw [hstk] at hb; cases hb), ⟨[], fun u hu => absurd (by rw [hstk]) hu⟩, ?_⟩, .inl ⟨by rw [hstk], k4, hho⟩⟩
    · rcases b3 ι b k q v hq with h5 | ⟨q0, h5⟩
      · rw [(hE ι).2.1] at h5; cases h5
      · have h5' : (rs (some t)).o.heap (b, k) = .own q0 v := h5
        rw [hoh] at h5'
        obtain ⟨h6, h7⟩ := hp_own h5'
        exact ⟨(shr_virt hV).1 (k3 b k q0 h6), bval_lt256 k2 h7⟩
    · obtain ⟨σ, sts, c1, c2, c3, c4⟩ := h.lin
      refine ⟨σ, sts, by rw [hhi]; exact .instantiated c1, fun u => ?_, fun u b hu => ?_, fun ι b hb => ?_⟩
      · rw [c2]; simp only [setR]; split
        · rename_i e; injection e with e; subst e; rfl
        · rfl
      · simp only [setR] at hu; split at hu
        · exact c3 (some t) b (b4 b hu)
        · exact c3 u b hu
      · rcases b5 ι b hb with h5 | h5
        · exact c4 ι b h5
        · exact c3 (some t) b h5
    · obtain ⟨y', h5, h6⟩ := ((b2 ι _).1 hr).resolve_left fun h5 => empty_no_reg hE h5
      cases h6; exact absurd hbz (b6 ι y g h5 hv)
    · refine .ready ⟨t, .ready, M.f0.MODULE⟩ n ?_ rfl rfl ⟨xs, by rw [hhi]; exact List.mem_append_left _ g4⟩ (fun u b hu => by rw [hstk] at hu; cases hu) (by omega)
        ⟨(.thread t, x), by simp [upd], by rw [show (Actor.thread t, x).2.ev = some .instantiated from hev]; rfl⟩ (fun ι p => ?_) (M.baseV _ _ hbase (virt_symm hV))
      · show c.insts.modify 0 _ = _; rw [g3]; rfl
      · rw [b2]; exact ⟨fun h5 => h5.resolve_left fun h5 => empty_no_reg hE h5, .inr⟩
  · have := g5 t _ ht; cases this

/-! ## 모든 스텝 -/

/-- 어떤 스텝이든 상태 해석을 지키고, 조용한 스텝은 척도를 줄인다 -/
theorem step_all {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) {c' : Cfg} {α : Actor} {x : WAct}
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
       rcases hw _ _ hal with ⟨h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | h1 <;> simp at h1
       done)
    | skip
  case instantiate h1 h2 h3 h4 =>
    obtain ⟨ev, hev, hal⟩ := hho _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    refine ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_inst hs h ?_ h3 h4 rfl rfl)⟩
    rcases hw _ _ hal with ⟨h1, h2⟩ | ⟨_, _, _, _, h1, -⟩ | h1
    · cases h1; exact ⟨rfl, h2⟩
    · cases h1
    · cases h1
  case linkFail h1 h2 h3 =>
    exfalso
    obtain ⟨ev, hev, hal⟩ := hho _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    refine no_linkFail h ?_ h3
    rcases hw _ _ hal with ⟨h1, h2⟩ | ⟨_, _, _, _, h1, -⟩ | h1
    · cases h1; exact ⟨rfl, h2⟩
    · cases h1
    · cases h1
  case linkFailed h1 h2 => exact (no_linkFailed h h1 h2).elim
  case booted h1 => exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_booted hs h hp h1 rfl rfl)⟩
  case bootFailed h1 h2 => exact ⟨_, rfl, fun hp => (no_bootFailed hp h1 h2).elim⟩
  case call h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨ev, hev, hal⟩ := hho _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    rcases hw _ _ hal with ⟨h8, -⟩ | ⟨_, _, _, _, h8, h9, -, h10⟩ | h8
    · cases h8
    · cases h8; exact ⟨_, rfl, fun hp => lift ⟨_, rfl⟩ (res_call hs h hp h1 h3 h9 h10 h4 h5 h6 h7 rfl rfl)⟩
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
    obtain ⟨-, -, -, ws, e, -⟩ := gs_exn hG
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
theorem hst_step {e : Env (sem I)} (hw : ConcHost S e.world) {c' : Cfg} {α : Actor} {x : WAct} (h : PS M acts n c rs W) (hH : Hst acts n c)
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
         rcases hw _ _ hal with ⟨h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | h1 <;> simp at h1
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
