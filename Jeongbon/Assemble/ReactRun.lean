import Jeongbon.Assemble.React

/-!
# 바깥과 주고받는 컴포넌트의 최종 정리 (무신뢰, design.md 8.12.1의 2)

`GW`에서 `RSpec`의 주장(`Ok`)과 발산 없음을 끌어낸다. 불변식은 "이 기록을 읽어 이를 수 있는 읽기마다 `GW`"이다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode

structure RMod (E : Env0) (m : module) where
  s1 : store
  axs : List externaddr
  alloc : allocExterns emptyStore (fun _ => none) (resolve m E.C.provided) = some (s1, E.names, axs)
  link : IInstantiate E.I s1 m axs ≠ none
  tysOk : tysAux E.F E.tys = true
  boot : ∀ s2 f is, IInstantiate E.I s1 m axs = some (mkConfig s2 f is) →
    store.wf s2 ∧ NoShared s2 ∧ sdepth is ≤ E.C.depth ∧
      WPA E.I (Ft False E.C.depth) (BootPost fun s => NoShared s → f.MODULE = E.mi ∧ s.FUNCS = E.F ∧
        ∀ x, E.C.Run ⟨.up E.C.init, initMach E.C.deterministic⟩ [] x → GW E x s (fun _ => [])) (.«%;%» s2 f) is

section
variable {E : Env0} {m : module}

theorem init_step {q : RSpec.Ph E.C.W} {d : Bool} {y : E.C.Rd} {oe : Option Ev} (hs : E.C.CStep ⟨q, initMach d⟩ oe y) :
    (oe = some .terminate ∧ y = ⟨q, initMach d⟩) ∨ (oe = some (.instantiate E.C.provided) ∧ q = .fresh ∧ y = ⟨.boot, initMach d⟩) ∨
    (oe = some .instantiated ∧ y = ⟨E.C.step q .instantiated, initMach d⟩) ∨ (∃ k, oe = some (.instantiateFailed k)) ∨ ∃ w, q = .up w := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq⟩ := hs
  cases q with
  | up w => exact .inr (.inr (.inr (.inr ⟨w, rfl⟩)))
  | _ =>
    all_goals
      generalize hmx : (⟨_, initMach d⟩ : E.C.Rd).m = m0 at *
      generalize hmy : y.m = m' at *
      have h1 : m0.active = none := by rw [← hmx]; rfl
      have h2 : ∀ o, m0.slot o = {} := by rw [← hmx]; intro o; rfl
      have h3 : m0.hs.objs = [] := by rw [← hmx]; rfl
      have h9 : ∀ th, m0.hs.threadReady th = false := by rw [← hmx]; intro th; rfl
      cases hm
      all_goals first
        | (exfalso; have e := ‹m0.active = some _›; rw [h1] at e; cases e; done)
        | (left; refine ⟨rfl, ?_⟩; cases y; simp_all [RSpec.step]; done)
        | (right; left; have h4 := hxs _ rfl; have h5 := ha.1 rfl; simp at h5; subst h4; cases y; simp_all [RSpec.step]; done)
        | (right; right; left; cases y; simp_all [RSpec.step]; done)
        | (right; right; right; left; exact ⟨_, rfl⟩)
        | (exfalso; have h6 := ha.2.2 (by rfl); simp at h6; done)
        | (exfalso; have h7 := h9 _; simp_all; done)
        | (exfalso; simp_all [HState.obj, HState.task?, HState.thread?]; done)

/-- 설정과 기록의 관계 -/
def PhR (E : Env0) (m : module) (c : Cfg) (h : List Ev) : Prop :=
  (c.insts = [] ∧ c.st = emptyStore ∧ c.hostName = (fun _ => none) ∧ (∀ t, c.stacks t = []) ∧ ∀ x, E.C.Run E.C.start h x → x = E.C.start) ∨
  (∃ is t a, c.insts = [is] ∧ is.phase = .booting ∧ c.hostName = E.names ∧ c.stacks t = [a] ∧ (∀ u, u ≠ t → c.stacks u = []) ∧
    a.waitx = none ∧ a.boot = some 0 ∧ a.wait = none ∧ sdepth a.instrs ≤ E.C.depth ∧
    (E.C.Run E.C.start h ⟨.boot, initMach E.C.deterministic⟩ ∧ ∀ x, E.C.Run E.C.start h x → x = ⟨.boot, initMach E.C.deterministic⟩) ∧
    WPA E.I (Ft False E.C.depth) (BootPost fun s => NoShared s → is.inst = E.mi ∧ s.FUNCS = E.F ∧
        ∀ x, E.C.Run ⟨.up E.C.init, initMach E.C.deterministic⟩ [] x → GW E x s (fun _ => [])) (.«%;%» c.st a.frame) a.instrs) ∨
  (∃ is, c.insts = [is] ∧ is.phase = .ready ∧ is.inst = E.mi ∧ c.hostName = E.names ∧ (∃ x, E.C.Run E.C.start h x) ∧
    ∀ x, E.C.Run E.C.start h x → GW E x c.st c.stacks)

structure GoodR (E : Env0) (m : module) (c : Cfg) (h : List Ev) : Prop where
  mdl : c.mdl = m
  ns : NoShared c.st
  wf : store.wf c.st
  ph : PhR E m c h
  ok : E.C.Ok h

theorem run_term {x y : E.C.Rd} {h : List Ev} (hr : E.C.Run x (h ++ [.terminate]) y) : E.C.Run x h y := by
  obtain ⟨u, w, h1, h2, h3⟩ := run_snoc_inv hr
  obtain rfl := term_same h2
  simpa using run_append h1 h3

theorem init_sil {q : RSpec.Ph E.C.W} {d : Bool} (hq : ∀ w, q ≠ .up w) {y : E.C.Rd} (hr : E.C.Run ⟨q, initMach d⟩ [] y) : y = ⟨q, initMach d⟩ := by
  refine sil_ind (P := fun z => z = ⟨q, initMach d⟩) ?_ hr rfl
  rintro u v rfl hs
  rcases init_step hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨w, h⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · exact (hq w h).elim

/-- 도는 스레드가 있으면 그 자리에서 풀린다 -/
theorem top_of {x : E.C.Rd} {s : store} {st : Nat → List Activation} (h : GW E x s st) {t : Nat} {a : Activation} (ha : (st t).head? = some a)
    (hw : a.wait = none) : ∃ l x', st t = a :: l ∧ (∀ u b, u ≠ t → (st u).head? = some b → b.wait.isSome) ∧ At E.C x x' t ∧ CoreRun E (GW E) x' t a l st s := by
  obtain ⟨-, -, -, -, -, ⟨h1, -⟩ | ⟨t', a', l, x', h1, h2, h3, h4, h5⟩⟩ := h.unfold
  · have := h1 t a ha; rw [hw] at this; cases this
  · by_cases e : t = t'
    · subst e; rw [h1] at ha; simp at ha; subst ha; exact ⟨l, x', h1, h3, h4, h5⟩
    · have := h3 t a e ha; rw [hw] at this; cases this

/-- 바깥이 움직일 때는 쉰다 -/
theorem rest_of {x : E.C.Rd} {s : store} {st : Nat → List Activation} (h : GW E x s st) (hi : ∀ t a, (st t).head? = some a → a.wait.isSome ∨ a.waitx.isSome) :
    Resting st := by
  intro t a ha
  rcases hi t a ha with h1 | h1
  · exact h1
  · have := (h.unfold.2.2.2.2.1 t a (List.mem_of_mem_head? ha)).1
    rw [this] at h1; cases h1

theorem ok_snoc {h : List Ev} {ev : Ev} (h1 : ∀ x, E.C.Run E.C.start (h ++ [ev]) x → x.q ≠ .bad)
    (h2 : RSpec.fromCore ev → ∀ x, E.C.Run E.C.start h x → ∃ y, E.C.Run x [ev] y) : E.C.Ok (h ++ [ev]) := by
  refine ⟨h1, fun h' ev' e hf x hx => ?_⟩
  obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
  cases e'; exact h2 hf x hx

/-- 게스트가 사건을 내면 읽기마다 그 자리에서 읽힌다 -/
theorem at_read {x x' : E.C.Rd} {t : Nat} (hA : At E.C x x' t) (hq : Up E.C x.q) {ev : Ev} (hk : ∃ y, E.C.CStep x' (some ev) y)
    (hc : (∃ vs, ev = .ret t vs) ∨ (∃ k, ev = .trap t k) ∨ (∃ a b, ev = .importCall t a b)) :
    (∃ y, E.C.Run x [ev] y) ∧ ∀ z, E.C.Run x [ev] z → ∃ y, E.C.CStep x' (some ev) y ∧ E.C.Run y [] z := by
  constructor
  · obtain ⟨y, hy⟩ := hk
    exact ⟨y, by simpa using run_append hA.sil (run_one hy)⟩
  · intro z hz
    obtain ⟨u, w, h1, h2, h3⟩ := run_snoc_inv (h := []) hz
    obtain ⟨h4, h5⟩ := hA.uniq hq h1
    rcases h4.step (h5 ▸ hq) h2 with ⟨-, -, h | h | h⟩ | ⟨rfl, -⟩ | ⟨_, h⟩
    · cases h
    · cases h; rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    · cases h; rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    · exact ⟨w, h2, h3⟩
    · cases h; rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem run_snoc_split {x z : E.C.Rd} {h : List Ev} {e : Ev} (hr : E.C.Run x (h ++ [e]) z) : ∃ y, E.C.Run x h y ∧ E.C.Run y [e] z := by
  obtain ⟨y, w, h1, h2, h3⟩ := run_snoc_inv hr
  exact ⟨y, h1, by simpa using run_append (run_one h2) h3⟩

theorem upd_top {c : Cfg} {t : Nat} {s : store} {b : Activation} (l : List Activation) : upd (c.setTop t s b).stacks t l = upd c.stacks t l := by
  funext u; by_cases hu : u = t <;> simp [Cfg.setTop, upd, hu]

theorem pop_stk {c : Cfg} {t : Nat} {a : Activation} {l : List Activation} (h : c.stacks t = a :: l) : (c.pop t).stacks = upd c.stacks t l := by
  simp [Cfg.pop, h]

/-! 바깥의 사건마다의 단계 -/

theorem inst_q {x y : E.C.Rd} {xs : List HostExtern} (hs : E.C.CStep x (some (.instantiate xs)) y) : xs = E.C.provided ∧ x.q = .fresh := by
  obtain ⟨oc, hm, ⟨h1, h2⟩, -⟩ := hs
  refine ⟨h1 _ rfl, ?_⟩
  generalize hmy : y.m = m' at hm
  generalize he : some (Event.instantiate xs) = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case instantiate => have := h2.1 rfl; cases hx : x.q <;> simp [hx] at this; rfl
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem exn_no {x y : E.C.Rd} {t a vs} (hs : E.C.CStep x (some (.importExn t a vs)) y) : False := by
  obtain ⟨oc, hm, -⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some (Event.importExn t a vs) = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

set_option maxHeartbeats 4000000 in
theorem goodR_step (M : RMod E m) {e : Env (sem E.I)} (hw : E.C.Host e.world) (hD : E.C.depth < e.engine.minDepth) {c c' : Cfg} {h : List Ev} {α : Actor}
    {x : WAct} (hg : GoodR E m c h) (hs : WStep E.I e.engine c α x c')
    (hh : ∀ hh, α = .host hh → ∃ ev, x.ev = some ev ∧ e.world.allows h ev) :
    (∀ a ∈ x.mem, Relaxed.loc? a = none) ∧ GoodR E m c' (h ++ x.ev.toList) := by
  obtain ⟨hmdl, hns, hwf, hph, hq⟩ := hg
  have req : ∀ {hh' ev}, α = .host hh' → x.ev = some ev → ∃ y w z, E.C.Run E.C.start h y ∧ E.C.CStep y (some ev) w ∧ E.C.Run w [] z := by
    intro hh' ev h1 h2
    obtain ⟨ev', h3, h4⟩ := hh _ h1
    rw [h2] at h3; cases h3
    obtain ⟨z, hz⟩ := hw _ _ h4
    obtain ⟨y, w, h5, h6, h7⟩ := run_snoc_inv hz
    exact ⟨y, w, z, h5, h6, h7⟩
  -- 바깥의 사건: 도는 단계에서 읽기마다 이어진다
  have out : ∀ {ev : Ev} {c' : Cfg}, ¬ RSpec.fromCore ev → c'.mdl = m → NoShared c'.st → store.wf c'.st →
      (∃ is, c'.insts = [is] ∧ is.phase = .ready ∧ is.inst = E.mi ∧ c'.hostName = E.names) →
      (∃ y w, E.C.Run E.C.start h y ∧ E.C.CStep y (some ev) w) →
      (∀ y w, E.C.Run E.C.start h y → E.C.CStep y (some ev) w → GW E w c'.st c'.stacks) → GoodR E m c' (h ++ (some ev).toList) := by
    intro ev c' h1 h2 h3 h4 ⟨is, h5, h6, h7, h8⟩ ⟨y, w, h9, h10⟩ h11
    have key : ∀ x, E.C.Run E.C.start (h ++ [ev]) x → GW E x c'.st c'.stacks := by
      intro x hx
      obtain ⟨y, w, k1, k2, k3⟩ := run_snoc_inv hx
      exact (h11 y w k1 k2).sil k3
    exact ⟨h2, h3, h4, .inr (.inr ⟨is, h5, h6, h7, h8, ⟨w, run_append h9 (run_one h10)⟩, key⟩), ok_snoc (fun x hx => (key x hx).up.1) fun hf => (h1 hf).elim⟩
  -- 코어의 사건
  have core : ∀ {ev : Ev} {c' : Cfg} {t : Nat}, (∃ vs, ev = .ret t vs) ∨ (∃ k, ev = .trap t k) ∨ (∃ a b, ev = .importCall t a b) →
      c'.mdl = m → NoShared c'.st → store.wf c'.st →
      (∃ is, c'.insts = [is] ∧ is.phase = .ready ∧ is.inst = E.mi ∧ c'.hostName = E.names) → (∃ x, E.C.Run E.C.start h x) →
      (∀ y, E.C.Run E.C.start h y → ∃ y', At E.C y y' t ∧ Up E.C y.q ∧ (∃ w, E.C.CStep y' (some ev) w) ∧ ∀ w, E.C.CStep y' (some ev) w → GW E w c'.st c'.stacks) →
      GoodR E m c' (h ++ (some ev).toList) := by
    intro ev c' t hc h2 h3 h4 ⟨is, h5, h6, h7, h8⟩ ⟨x0, hx0⟩ h9
    have rd : ∀ x, E.C.Run E.C.start h x → ∃ y, E.C.Run x [ev] y := by
      intro x hx
      obtain ⟨y', k1, k2, k3, -⟩ := h9 x hx
      exact (at_read k1 k2 k3 hc).1
    have key : ∀ x, E.C.Run E.C.start (h ++ [ev]) x → GW E x c'.st c'.stacks := by
      intro x hx
      obtain ⟨y, k1, k2⟩ := run_snoc_split hx
      obtain ⟨y', k3, k4, k5, k6⟩ := h9 y k1
      obtain ⟨w, k7, k8⟩ := (at_read k3 k4 k5 hc).2 x k2
      exact (k6 w k7).sil k8
    obtain ⟨y0, hy0⟩ := rd x0 hx0
    exact ⟨h2, h3, h4, .inr (.inr ⟨is, h5, h6, h7, h8, ⟨y0, run_append hx0 hy0⟩, key⟩), ok_snoc (fun x hx => (key x hx).up.1) fun _ => rd⟩
  cases hs
  -- 공유 메모리가 없다
  all_goals first
    | (exfalso; revert ‹sharedAddr _ _ _ = some _›; rw [sharedAddr_of hns]; simp)
    | skip
  -- 도는 기록: 부팅이거나 게스트
  case woken t _ _ _ _ _ _ | timeout t _ _ _ _ _ _ _ =>
    exfalso
    have hh1 := ‹(c.stacks _).head? = some _›
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, -, -, -, h1, h2, h3, -⟩ | ⟨is, -, -, -, -, ⟨x0, hx0⟩, h1⟩
    · rw [h1] at hh1; cases hh1
    · by_cases e : t = t0
      · subst e; rw [h1] at hh1; cases hh1; simp_all
      · rw [h2 _ e] at hh1; cases hh1
    · have := ((h1 _ hx0).unfold.2.2.2.2.1 _ _ (List.mem_of_mem_head? hh1)).1; simp_all
  case accessShared => exact (sharedAccess_false hns ‹_›).elim
  case terminate =>
    refine ⟨by simp, hmdl, hns, hwf, ?_, ok_snoc (fun x hx => hq.1 x (run_term hx)) fun h => h.elim⟩
    have ex : ∀ x, E.C.Run E.C.start h x → E.C.Run E.C.start (h ++ [.terminate]) x := by
      intro x hx
      have h0 : E.C.CStep x (some .terminate) x := ⟨some .terminate, MStep.terminate, ⟨by simp, by simp [CEvent.outer]⟩, by simp [RSpec.step]⟩
      exact run_append hx (run_one h0)
    rcases hph with ⟨h1, h2, h3, h4, h5⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, h5⟩
    · exact .inl ⟨h1, h2, h3, h4, fun x hx => h5 x (run_term hx)⟩
    · exact .inr (.inl ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨ex _ h0', fun x hx => h10 x (run_term hx)⟩, h11⟩)
    · exact .inr (.inr ⟨is, h1, h2, h3, h4, ⟨x0, ex _ hx0⟩, fun x hx => h5 x (run_term hx)⟩)
  case tau t a ρ s' f' is' g vs i k acts hh1 hwt hwx hst hgrow hfoc hacts =>
    rw [withSnap_of hns] at hst hacts
    have hns' := istep_noShared hns hst
    refine ⟨by rw [hacts]; exact memActs_of hns _ _ _ _, ?_⟩
    rw [commit_of hns']
    simp only [Option.toList_none, List.append_nil]
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, h5⟩
    · rw [h1] at hh1; cases hh1
    · have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1
      obtain ⟨hd, hw'⟩ := wpa_step bootPost_end h11 hst
      have hd' : sdepth is' ≤ E.C.depth := by
        rcases hd with hd | hd
        · exact hd.elim
        · have : (Ft False E.C.depth).dep = E.C.depth := rfl
          rw [this] at hd; omega
      refine ⟨hmdl, hns', store_wf_of (wpa_wf bootPost_wf hw'), .inr (.inl ⟨is, t, { a with frame := f', instrs := is' }, h1, h2, h3, by simp [Cfg.setTop, upd, h4],
        fun u hu => by simp [Cfg.setTop, upd, hu, h5 u hu], h6, h7, h8, hd', ⟨h0', h10⟩, hw'⟩), hq⟩
    · have step : ∀ x, E.C.Run E.C.start h x → GW E x s' (c.setTop t s' { a with frame := f', instrs := is' }).stacks ∧ store.wf s' := by
        intro x hx
        have hG := h5 x hx
        obtain ⟨l, x', k1, k2, k3, T, D, k4, k5, k6, k7⟩ := top_of hG hh1 hwt
        obtain ⟨g1, g2, g3, g4, g5, -⟩ := hG.unfold
        obtain ⟨hd, hw'⟩ := stop_step coreRun_stop k7 hst
        have hwf' := store_wf_of (stop_wf coreRun_stop hw')
        have hfun : s'.FUNCS = E.F := by
          rw [← g3]; exact istep_funcs hst
        refine ⟨.fold ⟨hwf', hns', hfun, g4, ?_, .inr ⟨t, { a with frame := f', instrs := is' }, l, x', by simp [Cfg.setTop, upd, k1], hwt, ?_, k3, T, D, k4, ?_, ?_, ?_⟩⟩, hwf'⟩
        · intro u b hb
          by_cases hu : u = t
          · subst hu; simp [Cfg.setTop, upd, k1] at hb
            rcases hb with rfl | hb
            · exact g5 u a (List.mem_of_mem_head? hh1)
            · exact g5 u b (by rw [k1]; exact .tail _ hb)
          · simp [Cfg.setTop, upd, hu] at hb; exact g5 u b hb
        · intro u b hu hb; simp [Cfg.setTop, upd, hu] at hb; exact k2 u b hu hb
        · rcases hd with hd | hd
          · exact .inl hd
          · rcases k5 with k5 | k5
            · exact .inl k5
            · right; have : (Ft T D).dep = D := rfl
              rw [this] at hd; show sdepth is' ≤ D; omega
        · rw [upd_top]; exact k6
        · simp only [upd_top]; exact hw'
      exact ⟨hmdl, hns', (step x0 hx0).2, .inr (.inr ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, fun x hx => (step x hx).1⟩), hq⟩
  case exhaust t a s' f' is' hh1 hwt hwx hdep hst hdd =>
    refine ⟨by simp, ?_⟩
    simp only [Option.toList_none, List.append_nil]
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, h5⟩
    · rw [h1] at hh1; cases hh1
    · exfalso
      have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1
      obtain ⟨hd, hw'⟩ := wpa_step bootPost_end h11 hst
      rcases hd with hd | hd
      · exact hd
      · rw [h4] at hdep
        exact no_exhaust hD h9 hd hdep hdd
    · have step : ∀ x, E.C.Run E.C.start h x → GW E x c.st (c.setTop t c.st { a with instrs := [.TRAP] }).stacks := by
        intro x hx
        have hG := h5 x hx
        obtain ⟨l, x', k1, k2, k3, T, D, k4, k5, k6, k7⟩ := top_of hG hh1 hwt
        obtain ⟨g1, g2, g3, g4, g5, -⟩ := hG.unfold
        obtain ⟨hd, -⟩ := stop_step coreRun_stop k7 hst
        have ht : T := by
          rcases k5 with k5 | k5
          · exact k5
          · rcases hd with hd | hd
            · exact hd
            · exfalso
              have e1 : (Ft T D).dep = D := rfl
              rw [e1] at hd
              have h6 := depth_le_sdepth is'
              rw [k1] at hdep; simp only [List.length_cons] at hdep
              omega
        refine .fold ⟨g1, g2, g3, g4, ?_, .inr ⟨t, { a with instrs := [.TRAP] }, l, x', by simp [Cfg.setTop, upd, k1], hwt, ?_, k3, T, D, k4, .inl ht, ?_, ?_⟩⟩
        · intro u b hb
          by_cases hu : u = t
          · subst hu; simp [Cfg.setTop, upd, k1] at hb
            rcases hb with rfl | hb
            · exact g5 u a (List.mem_of_mem_head? hh1)
            · exact g5 u b (by rw [k1]; exact .tail _ hb)
          · simp [Cfg.setTop, upd, hu] at hb; exact g5 u b hb
        · intro u b hu hb; simp [Cfg.setTop, upd, hu] at hb; exact k2 u b hu hb
        · rw [upd_top]; exact k6
        · have hz := stop_wf coreRun_stop k7
          unfold WPA
          useI E.I, noHost
          exact .trap ht hz (by simp [WfL]; exact instr.wf.TRAP) ⟨[], [], by simp, rfl⟩
      exact ⟨hmdl, hns, hwf, .inr (.inr ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, step⟩), hq⟩
  case ret t a vs hh1 hbt hwt hwx hv =>
    refine ⟨by simp, ?_⟩
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · rw [h1] at hh1; cases hh1
    · exfalso
      have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1; rw [h7] at hbt; cases hbt
    · refine core (t := t) (.inl ⟨vs, rfl⟩) hmdl hns hwf ⟨is, h1, h2, h3, h4⟩ hx0 fun y hy => ?_
      have hG := h5 y hy
      obtain ⟨l, x', k1, k2, k3, T, D, k4, k5, k6, k7⟩ := top_of hG hh1 hwt
      obtain ⟨s', f', e, k8, k9, ⟨vs', k10, k11, k12⟩ | ⟨fa, fi, t1, t2, args, K, nm, im, xs, A, k10, -⟩⟩ := stop_vals k7 hv
      · cases e
        rw [k10, valsOf_map] at hv; cases hv
        refine ⟨x', k3, hG.up, guest_ret k3.1 k11, fun w hw => ?_⟩
        have := k12 w hw
        show GW E w c.st (c.pop t).stacks
        rw [pop_stk k1]; exact this
      · exfalso
        cases e
        have h1 := A.act E.I (store_wf_of k8) (by rw [k9]; exact k10)
        obtain ⟨ws, j, r, h2, -, hj, -⟩ := h1
        have := valsOf_all hv j (by rw [h2]; simp); simp_all
  case trap t a hh1 hbt hwt hwx hi =>
    refine ⟨by simp, ?_⟩
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · rw [h1] at hh1; cases hh1
    · exfalso
      have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1; rw [h7] at hbt; cases hbt
    · refine core (t := t) (.inr (.inl ⟨_, rfl⟩)) hmdl hns hwf ⟨is, h1, h2, h3, h4⟩ hx0 fun y hy => ?_
      have hG := h5 y hy
      obtain ⟨l, x', k1, k2, k3, T, D, k4, k5, k6, k7⟩ := top_of hG hh1 hwt
      rw [hi] at k7
      have ht : T := stop_trap coreRun_stop k7
      refine ⟨x', k3, hG.up, guest_trap k3.1 _, fun w hw => ?_⟩
      have := k6 ht c.st hwf hns hG.unfold.2.2.1 _ w hw
      rw [pop_stk k1]; exact this
  case exn t a ea xx hh1 hbt hwt hwx hins hex =>
    exfalso
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, h5⟩
    · rw [h1] at hh1; cases hh1
    · have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1; rw [h7] at hbt; cases hbt
    · obtain ⟨l, x', k1, k2, k3, T, D, k4, k5, k6, k7⟩ := top_of (h5 x0 hx0) hh1 hwt
      rw [hins] at k7; exact stop_not_exn coreRun_stop k7
  case bootFailed t i f is1 hh1 his =>
    exfalso
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, h5⟩
    · rw [h1] at hh1; cases hh1
    · have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1
      rcases his with rfl | ⟨a, rfl⟩
      · exact wpa_trap bootPost_end h11
      · exact wpa_not_exn bootPost_end h11 rfl
    · have := ((h5 _ hx0).unfold.2.2.2.2.1 _ _ (List.mem_of_mem_head? hh1)).2; cases this
  case booted t i f hh1 =>
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, ⟨x0, hx0⟩, h5⟩
    · rw [h1] at hh1; cases hh1
    · have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1; cases h7
      obtain ⟨k1, k2, k3⟩ := wpa_boot_done h11 hns
      have e0 : E.C.CStep ⟨.boot, initMach E.C.deterministic⟩ (some .instantiated) ⟨.up E.C.init, initMach E.C.deterministic⟩ :=
        ⟨some .instantiated, MStep.instantiated, ⟨by simp, by simp [CEvent.outer]⟩, rfl⟩
      have key : ∀ x, E.C.Run E.C.start (h ++ [.instantiated]) x → GW E x c.st (fun _ => []) := by
        intro x hx
        obtain ⟨y, w, g1, g2, g3⟩ := run_snoc_inv hx
        obtain rfl := h10 y g1
        rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | (cases h; done) | exact k3 x g3
      have e1 : (fun _ => []) = (c.pop t).stacks := by
        funext u; by_cases hu : u = t
        · subst hu; simp [Cfg.pop, upd, h4]
        · simp [Cfg.pop, upd, hu, h5 u hu]
      refine ⟨by simp, hmdl, hns, hwf, .inr (.inr ⟨{ is with phase := .ready }, by simp [Cfg.pop, Cfg.setPhase, h1], rfl, k1, h3, ⟨_, run_append h0' (run_one e0)⟩, ?_⟩), ?_⟩
      · intro x hx; have := key x hx; rw [e1] at this; exact this
      · exact ok_snoc (fun x hx => (key x hx).up.1) fun _ x hx => by obtain rfl := h10 x hx; exact ⟨_, by simpa using run_one e0⟩
    · exfalso; have := ((h5 _ hx0).unfold.2.2.2.2.1 _ _ (List.mem_of_mem_head? hh1)).2; cases this
  case linkFailed i is hi hpf =>
    exfalso
    have key : ∀ is0 : InstSt, c.insts = [is0] → is0.phase = .linkFailed := by
      intro is0 h1; rw [h1] at hi
      cases i with
      | zero => simp at hi; subst hi; exact hpf
      | succ j => simp at hi
    rcases hph with ⟨h1, -⟩ | ⟨is0, t0, a0, h1, h2, -⟩ | ⟨is0, h1, h2, -⟩
    · rw [h1] at hi; simp at hi
    · have := key _ h1; rw [h2] at this; cases this
    · have := key _ h1; rw [h2] at this; cases this
  case linkFail h0 xs hsus hfree hnone =>
    exfalso
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    obtain ⟨rfl, hf⟩ := inst_q g2
    rcases hph with ⟨h1, h2, h3, h4, h5⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · rw [h2, h3, hmdl] at hnone
      exact M.link (hnone _ _ _ M.alloc)
    · rw [h10 y g1] at hf; cases hf
    · exact (h5 y g1).up.2.1 hf
  case instantiate h0 xs s1 hn as s2 f code hsus hfree halloc hins =>
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    obtain ⟨rfl, hf⟩ := inst_q g2
    rcases hph with ⟨h1, h2, h3, h4, h5⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    rotate_left
    · rw [h10 y g1] at hf; cases hf
    · exact ((h5 y g1).up.2.1 hf).elim
    rw [h2, h3, hmdl, M.alloc] at halloc
    simp only [Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    rw [hmdl] at hins
    obtain ⟨hw2, hns2, hdp, hgo⟩ := M.boot _ _ _ hins
    have e0 : E.C.CStep E.C.start (some (.instantiate E.C.provided)) ⟨.boot, initMach E.C.deterministic⟩ :=
      ⟨some .instantiate, MStep.instantiate, ⟨by simp, by simp [CEvent.outer, RSpec.start]⟩, rfl⟩
    have key : ∀ x, E.C.Run E.C.start (h ++ [.instantiate E.C.provided]) x → x = ⟨.boot, initMach E.C.deterministic⟩ := by
      intro x hx
      obtain ⟨y, w, k1, k2, k3⟩ := run_snoc_inv hx
      obtain rfl := h5 y k1
      rcases init_step k2 with ⟨h, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | (cases h; done) | exact init_sil (by simp) k3
    refine ⟨by rw [initActs_of hns2]; simp, hmdl, hns2, hw2, .inr (.inl ⟨⟨h0, .booting, f.MODULE⟩, h0, ⟨some c.insts.length, f, code, none, none⟩,
      by simp [h1], rfl, rfl, by simp [upd, h4], ?_, rfl, by simp [h1], rfl, hdp, ⟨run_append (h5 y g1 ▸ g1 : E.C.Run E.C.start h E.C.start) (run_one e0), key⟩, hgo⟩), ok_snoc (fun x hx => by rw [key x hx]; simp) fun h => h.elim⟩
    intro u hu; simp [upd, hu, h4]
  case call h0 t i mi name args ex fa s' f code hready hsus hfree hemem hname haddr hinv =>
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    rcases hph with ⟨h1, h2, h3, h4, h5⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · obtain rfl := h5 y g1
      rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · obtain rfl := h10 y g1
      rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    obtain ⟨is0, hi, hph0, rfl⟩ := hready
    rw [h1] at hi
    have hi0 : i = 0 := by
      cases i with
      | zero => rfl
      | succ j => simp at hi
    subst hi0
    simp at hi; subst hi
    rw [h3] at hemem
    -- 어느 읽기에서나 이 호출이 이어진다
    have go : ∀ y w, E.C.Run E.C.start h y → E.C.CStep y (some (.call t 0 name args)) w →
        s' = c.st ∧ ∃ fi, f = ⟨[], emptyInst⟩ ∧ code = args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF fi.TYPE.to_typeuse] ∧ GW E w c.st (upd c.stacks t (entry args fa fi :: c.stacks t)) := by
      intro y w k1 k2
      have hG := h5 y k1
      obtain ⟨m1, m2, m3, m4, m5, ⟨n1, n2, n3, n4, n5, n6⟩ | ⟨t', a', l, x', n1, n2, n3, n4, -⟩⟩ := hG.unfold
      · obtain ⟨fa', fi, t1, t2, p1, p2, p3, p4⟩ := n4 _ _ _ _ _ k2
        obtain rfl := expB_sound p1 hemem hname haddr
        obtain ⟨fi', p5, hexp, -, -⟩ := tysAux_get M.tysOk p3
        rw [p2] at p5; cases p5
        obtain ⟨rfl, rfl, hlen, hty, rfl⟩ := invoke_gen (by rw [m3]; exact p2) hexp hinv
        exact ⟨rfl, fi, rfl, rfl, p4 (argsOk_of hlen hty)⟩
      · exfalso
        rcases n4.step m4 k2 with ⟨-, -, h | h | h⟩ | ⟨-, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ | ⟨_, h⟩ <;> cases h
    obtain ⟨rfl, -⟩ := go y w g1 g2
    refine ⟨by simp, out (by simp [RSpec.fromCore]) hmdl hns hwf ⟨is, h1, h2, h3, h4⟩ ⟨y, w, g1, g2⟩ fun y w k1 k2 => ?_⟩
    obtain ⟨-, fi, rfl, rfl, h⟩ := go y w k1 k2
    exact h
  case callRef h0 t fa args ts s' f code hsus hfree hheld hpar hwt hinv =>
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    rcases hph with ⟨h1, h2, h3, h4, h5⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · obtain rfl := h5 y g1
      rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · obtain rfl := h10 y g1
      rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have go : ∀ y w, E.C.Run E.C.start h y → E.C.CStep y (some (.callRef t fa args)) w →
        s' = c.st ∧ ∃ fi, f = ⟨[], emptyInst⟩ ∧ code = args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF fi.TYPE.to_typeuse] ∧ GW E w c.st (upd c.stacks t (entry args fa fi :: c.stacks t)) := by
      intro y w k1 k2
      have hG := h5 y k1
      obtain ⟨m1, m2, m3, m4, m5, ⟨n1, n2, n3, n4, n5, n6⟩ | ⟨t', a', l, x', n1, n2, n3, n4, -⟩⟩ := hG.unfold
      · obtain ⟨fi, t1, t2, p2, p3, p4⟩ := n5 _ _ _ _ k2
        obtain ⟨fi', p5, hexp, -, -⟩ := tysAux_get M.tysOk p3
        rw [p2] at p5; cases p5
        obtain ⟨rfl, rfl, hlen, hty, rfl⟩ := invoke_gen (by rw [m3]; exact p2) hexp hinv
        exact ⟨rfl, fi, rfl, rfl, p4 (argsOk_of hlen hty)⟩
      · exfalso
        rcases n4.step m4 k2 with ⟨-, -, h | h | h⟩ | ⟨-, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ | ⟨_, h⟩ <;> cases h
    obtain ⟨rfl, -⟩ := go y w g1 g2
    refine ⟨by simp, out (by simp [RSpec.fromCore]) hmdl hns hwf ⟨is, h1, h2, h3, h4⟩ ⟨y, w, g1, g2⟩ fun y w k1 k2 => ?_⟩
    obtain ⟨-, fi, rfl, rfl, h⟩ := go y w k1 k2
    exact h
  case importExn =>
    exfalso
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    exact exn_no g2
  case access h0 acc s' hsus hidl hacc =>
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    rcases hph with ⟨h1, h2, h3, h4, h5⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · obtain rfl := h5 y g1
      rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · obtain rfl := h10 y g1
      rcases init_step g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have go : ∀ y w, E.C.Run E.C.start h y → E.C.CStep y (some (.access h0 acc)) w → GW E w s' c.stacks := by
      intro y w k1 k2
      obtain ⟨m1, m2, m3, m4, m5, ⟨n1, n2, n3, n4, n5, n6⟩ | ⟨t', a', l, x', n1, n2, n3, n4, -⟩⟩ := (h5 y k1).unfold
      · exact n3 _ _ _ _ k2 hacc
      · exfalso
        rcases n4.step m4 k2 with ⟨-, -, h | h | h⟩ | ⟨-, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ | ⟨_, h⟩ <;> cases h
    have hG := (go y w g1 g2).unfold
    exact ⟨by simp, out (by simp [RSpec.fromCore]) hmdl hG.2.1 hG.1 ⟨is, h1, h2, h3, h4⟩ ⟨y, w, g1, g2⟩ go⟩
  case importCall t a fa args name hh1 hwt hwx hcall hname =>
    refine ⟨by simp, ?_⟩
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · rw [h1] at hh1; cases hh1
    · exfalso
      have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1
      obtain ⟨-, hl, -⟩ := stop_calling h11 hcall
      rw [hl] at hcall
      obtain ⟨-, s', r, c', hst⟩ := hcall
      cases c' with | «%;%» z' l' => cases z' with | «%;%» s1 f1 => exact no_step_end (.inl ⟨[], rfl⟩) hst
    · refine core (t := t) (.inr (.inr ⟨_, _, rfl⟩)) hmdl hns hwf ⟨is, h1, h2, h3, h4⟩ hx0 fun y hy => ?_
      have hG := h5 y hy
      obtain ⟨l, x', k1, k2, k3, T, D, k4, k5, k6, k7⟩ := top_of hG hh1 hwt
      obtain ⟨s', f', e, k8, k9, ⟨vs', k10, k11, k12⟩ | ⟨fa', fi, t1, t2, args', K, nm, im, xs, A, k10, k11, k12, k13, k14⟩⟩ := stop_calling k7 hcall
      · exfalso
        rw [k10] at hcall
        obtain ⟨-, s', r, c', hst⟩ := hcall
        cases c' with | «%;%» z' l' => cases z' with | «%;%» s1 f1 => exact no_step_end (.inl ⟨_, rfl⟩) hst
      · cases e
        obtain ⟨rfl, rfl⟩ := A.calling E.I hwf (by rw [k9]; exact k10) hcall
        have : nm = name := by rw [h4] at hname; exact Option.some.inj (k11.symm.trans hname)
        subst this
        refine ⟨x', k3, hG.up, guest_call k3.1 k13 k12, fun w hw => ?_⟩
        have := k14 w hw
        have e1 : ({ a with wait := some (fa, args) } : Activation) = ⟨none, a.frame, a.instrs, some (fa, args), none⟩ := by
          have h6 := hG.unfold.2.2.2.2.1 t a (List.mem_of_mem_head? hh1)
          cases a; simp only at h6; simp [h6.1, h6.2]
        simpa [Cfg.setTop, Cfg.learn, k1, e1] using this
  case importRet h0 t a fa args vs ts s' f' is' hsus hh1 hwt hrt hty hst =>
    obtain ⟨y, w, z, g1, g2, g3⟩ := req rfl rfl
    rcases hph with ⟨-, -, -, h1, -⟩ | ⟨is, t0, a0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h0', h10⟩, h11⟩ | ⟨is, h1, h2, h3, h4, hx0, h5⟩
    · rw [h1] at hh1; cases hh1
    · exfalso
      have e : t = t0 := by
        refine Classical.byContradiction fun e => ?_
        rw [h5 _ e] at hh1; cases hh1
      subst e; rw [h4] at hh1; cases hh1; rw [h8] at hwt; cases hwt
    have go : ∀ y w, E.C.Run E.C.start h y → E.C.CStep y (some (.importRet t vs)) w → s' = c.st ∧ GW E w c.st (c.setTop t s' { a with frame := f', instrs := is', wait := none }).stacks := by
      intro y w k1 k2
      have hG := h5 y k1
      obtain ⟨m1, m2, m3, m4, m5, ⟨n1, n2, n3, n4, n5, n6⟩ | ⟨t', a', l, x', n1, n2, n3, n4, -⟩⟩ := hG.unfold
      · obtain ⟨l, hl⟩ : ∃ l, c.stacks t = a :: l := by
          cases hc : c.stacks t with
          | nil => rw [hc] at hh1; cases hh1
          | cons b l => rw [hc] at hh1; cases hh1; exact ⟨l, rfl⟩
        obtain ⟨fa', fi, t1, t2, args', K, p1, A, p2, p3⟩ := n6 _ _ _ _ _ k2 hl
        rw [hwt] at p1; cases p1
        rw [← m3] at p2
        have ets : ts = t2 := by
          obtain ⟨fi', ts1, h5, h6⟩ := hrt
          rw [p2] at h5; cases h5
          have := expand_det A.exp h6
          simp only [comptype.«FUNC%->%».injEq, list.«%».injEq] at this
          exact this.2.symm
        subst ets
        obtain ⟨rfl, rfl, rfl⟩ := A.ret E.I hwf p2 hst
        have e1 : ({ a with frame := a.frame, instrs := K (vs.map val.to_instr), wait := none } : Activation) = ⟨none, a.frame, K (vs.map val.to_instr), none, none⟩ := by
          have h6 := m5 t a (List.mem_of_mem_head? hh1)
          cases a; simp only at h6; simp [h6.1, h6.2]
        exact ⟨rfl, by simpa [Cfg.setTop, hl, e1] using p3 hty⟩
      · exfalso
        rcases n4.step m4 k2 with ⟨-, -, h | h | h⟩ | ⟨-, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ | ⟨_, h⟩ <;> cases h
    obtain ⟨rfl, -⟩ := go y w g1 g2
    exact ⟨by simp, out (by simp [RSpec.fromCore]) hmdl hns hwf ⟨is, h1, h2, h3, h4⟩ ⟨y, w, g1, g2⟩ fun y w k1 k2 => (go y w k1 k2).2⟩

end
end Jeongbon.Assemble.React
