import Jeongbon.Assemble.ReactRun
import Jeongbon.Assemble.ImpVerify

/-!
# 바깥과 주고받는 컴포넌트의 검증 (무신뢰, design.md 8.12.1의 2)

`GoodR`에서 `Always`와 `NoDiverge`를 얻고, 모듈마다의 재료 `RProof`에서 `Verified b (reactSpec C build)`를 만든다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

section
variable {E : Env0} {m : module}

theorem goodR_init : GoodR E m (Cfg.init m) [] := by
  have h0 : ∀ x, E.C.Run E.C.start [] x → x = E.C.start := fun x hx => init_sil (q := .fresh) (fun w h => by cases h) hx
  refine ⟨rfl, by simp [NoShared, Cfg.init, emptyStore], ?_, .inl ⟨rfl, rfl, rfl, fun _ => rfl, h0⟩, fun x hx => ?_, fun h' ev h => by simp at h⟩
  · exact store.wf.mk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  · rw [h0 x hx]; simp [RSpec.start]

theorem always_react (M : RMod E m) {e : Env (sem E.I)} (hw : E.C.Host e.world) (hD : E.C.depth < e.engine.minDepth) :
    Always (S := sem E.I) E.C.Ok (observe (sem E.I) m e) := by
  suffices h : Always (S := sem E.I) (fun h => ∀ t, t <+: h → E.C.Ok t) (observe (sem E.I) m e) from
    fun o ho t ht => h o ho t ht t (List.prefix_refl t)
  refine always_of_set (Res := Unit) (SI := fun acts cfg n _ => GoodR E m (cfg n) (history acts n) ∧ ∀ t, t <+: history acts n → E.C.Ok t)
    (P := fun _ _ _ => True) (rs0 := fun _ => ()) ?_ ?_ (fun _ => trivial) ?_ ?_
  · intro u ws r _ acts cfg n rs hsi _ _ α x c' hst _ hho
    obtain ⟨hloc, hg'⟩ := goodR_step M hw hD hsi.1 hst hho
    refine ⟨noRace_noLoc hloc, fun _ _ => ⟨(), ?_, trivial⟩⟩
    show GoodR E m (upd cfg (n + 1) c' (n + 1)) (history (upd acts n (some (α, x))) (n + 1)) ∧ _
    rw [history_upd]
    refine ⟨by simpa [upd] using hg', fun t ht => ?_⟩
    cases hx : x.ev with
    | none => rw [hx] at ht; exact hsi.2 t (by simpa using ht)
    | some ev =>
      rw [hx] at ht hg'
      rcases List.prefix_concat_iff.mp ht with rfl | h
      · exact hg'.ok
      · exact hsi.2 t h
  · intro cfg h0
    show GoodR E m (cfg 0) (history (fun _ => none) 0) ∧ _
    rw [h0]
    refine ⟨goodR_init, fun t ht => ?_⟩
    obtain rfl : t = [] := by simpa [history] using ht
    exact (goodR_init (E := E) (m := m)).ok
  · intro acts cfg n rs hsi; exact hsi.2
  · intro l t hq hp u hu; exact hq u (hu.trans hp)

/-! ## 끝남 -/

/-- 도는 스레드는 하나이고, 그 코드는 끝나는 WP 안에 있다 -/
theorem one_of {c : Cfg} {h : List Ev} (hg : GoodR E m c h) {t : Nat} {a : Activation} (ha : (c.stacks t).head? = some a) :
    a.waitx = none ∧ (a.wait = none → ∃ l, c.stacks t = a :: l ∧ (∀ u b, u ≠ t → (c.stacks u).head? = some b → b.wait.isSome) ∧
      ∃ (R : Foot) (Φ : state → List instr → Prop), (∀ z l, Φ z l → Stop z l) ∧ WPA E.I R Φ (.«%;%» c.st a.frame) a.instrs) := by
  rcases hg.ph with ⟨-, -, -, h1, -⟩ | ⟨is, t', a', -, -, -, h1, h2, h3, h4, h5, h6, -, h7⟩ | ⟨is, -, -, -, -, ⟨x, h1⟩, h2⟩
  · rw [h1] at ha; cases ha
  · have e : t = t' := Classical.byContradiction fun e => by rw [h2 t e] at ha; cases ha
    subst e
    rw [h1] at ha; simp at ha; subst ha
    refine ⟨h3, fun _ => ⟨[], h1, fun u b hu hb => ?_, _, _, ?_, h7⟩⟩
    · rw [h2 u hu] at hb; cases hb
    · rintro z l ⟨h8, h9, -⟩
      exact ⟨h8, .inl ⟨[], by simpa using h9⟩⟩
  · have hG := h2 x h1
    refine ⟨(hG.unfold.2.2.2.2.1 t a (List.mem_of_mem_head? ha)).1, fun hw => ?_⟩
    obtain ⟨l, x', k1, k2, k3, T, D, -, -, -, k4⟩ := top_of hG ha hw
    exact ⟨l, k1, k2, _, _, coreRun_stop, k4⟩

theorem quietR_step {eb : EngineBounds} {c c' : Cfg} {h : List Ev} {α : Actor} {x : WAct} (hg : GoodR E m c h)
    (hs : WStep E.I eb c α x c') (hx : x.ev = none) :
    ∃ t a a' l, c.stacks t = a :: l ∧ a.wait = none ∧ c'.stacks t = a' :: l ∧ a'.wait = none ∧ ∃ s' f' is',
      IStep E.I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is') ∧
      ((c'.st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
  have hns := hg.ns
  cases hs
  all_goals first
    | (simp at hx; done)
    | skip
  all_goals first
    | (exfalso; revert ‹sharedAddr _ _ _ = some _›; rw [sharedAddr_of hns]; simp)
    | skip
  case woken | timeout =>
    exfalso
    have := (one_of hg ‹(c.stacks _).head? = some _›).1; simp_all
  case tau t a ρ s' f' is' g vs i k acts hh1 hwt hwx hst hgrow hfoc hacts =>
    rw [withSnap_of hns] at hst hacts
    obtain ⟨l, ht, -⟩ := (one_of hg hh1).2 hwt
    have hns' := istep_noShared hns hst
    exact ⟨t, a, { a with frame := f', instrs := is' }, l, ht, hwt, by simp [Cfg.setTop, upd, ht], hwt, s', f', is', hst,
      .inl ⟨by simp [Cfg.setTop, commit_of hns'], rfl, rfl⟩⟩
  case exhaust t a s' f' is' hh1 hwt hwx hdep hst hdd =>
    obtain ⟨l, ht, -⟩ := (one_of hg hh1).2 hwt
    exact ⟨t, a, { a with instrs := [.TRAP] }, l, ht, hwt, by simp [Cfg.setTop, upd, ht], hwt, s', f', is', hst, .inr rfl⟩

theorem react_quiet {eb : EngineBounds} (r : Run (sem E.I)) (N : Nat)
    (hstep : ∀ i α x, r.act i = some (α, x) → WStep E.I eb (r.cfg i) α x (r.cfg (i + 1)))
    (hgood : ∀ k, ∃ h, GoodR E m (r.cfg k) h) (hall : ∀ i, (r.act i).isSome)
    (hq : ∀ i, N ≤ i → r.ext i = none) : False := by
  have key : ∀ i, N ≤ i → ∃ t a a' l, (r.cfg i).stacks t = a :: l ∧ a.wait = none ∧ (r.cfg (i + 1)).stacks t = a' :: l ∧ a'.wait = none ∧ ∃ s' f' is',
      IStep E.I noHost (mkConfig (r.cfg i).st a.frame a.instrs) (mkConfig s' f' is') ∧
      (((r.cfg (i + 1)).st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
    intro i hi
    obtain ⟨⟨α, x⟩, hx⟩ := Option.isSome_iff_exists.mp (hall i)
    obtain ⟨h, hg⟩ := hgood i
    refine quietR_step hg (hstep i α x hx) ?_
    have := hq i hi; simpa [Run.ext, hx, sem] using this
  -- 시각 `i`에 도는 기록 `a`의 스텝
  have go : ∀ i t a l, N ≤ i → (r.cfg i).stacks t = a :: l → a.wait = none → ∃ a', (r.cfg (i + 1)).stacks t = a' :: l ∧ a'.wait = none ∧ ∃ s' f' is',
      IStep E.I noHost (mkConfig (r.cfg i).st a.frame a.instrs) (mkConfig s' f' is') ∧
      (((r.cfg (i + 1)).st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
    intro i t a l hi h1 h2
    obtain ⟨u, b, a', l', k1, k2, k3, k4, k5⟩ := key i hi
    obtain ⟨h, hg⟩ := hgood i
    obtain ⟨-, -, hot, -⟩ := (one_of hg (t := t) (a := a) (by rw [h1]; rfl)).2 h2
    have e : u = t := Classical.byContradiction fun e => by
      have := hot u b e (by rw [k1]; rfl); rw [k2] at this; cases this
    subst e
    rw [h1] at k1; cases k1
    exact ⟨a', k3, k4, k5⟩
  have trapped : ∀ n i t a l, N ≤ i → (r.cfg i).stacks t = a :: l → a.wait = none → Trapped a.instrs → a.instrs.length ≤ n → False := by
    intro n
    induction n with
    | zero =>
      intro i t a l _ _ _ ⟨ws, r, _, h⟩ hl
      rw [h] at hl; simp at hl
    | succ n ih =>
      intro i t a l hi ht hw htr hl
      obtain ⟨a', ha', hw', s', f', is', hst, hc⟩ := go i t a l hi ht hw
      have hlt : Trapped is' ∧ is'.length < a.instrs.length := by
        useI E.I, noHost
        obtain ⟨-, h1, h2, -⟩ := step_trap hst htr; exact ⟨h1, h2⟩
      have hpos : 1 ≤ is'.length := by obtain ⟨ws, r, _, h⟩ := hlt.1; rw [h]; simp only [List.length_append, List.length_cons]; omega
      rcases hc with ⟨-, -, e⟩ | e
      · exact ih (i + 1) t a' l (by omega) ha' hw' (e ▸ hlt.1) (by rw [e]; omega)
      · exact ih (i + 1) t a' l (by omega) ha' hw' (e ▸ ⟨[], [], by simp, rfl⟩) (by rw [e]; simp; omega)
  have run : ∀ (R : Foot) (Φ : state → List instr → Prop), (∀ z l, Φ z l → Stop z l) → ∀ z l, WPA E.I R Φ z l →
      ∀ i t a k, N ≤ i → (r.cfg i).stacks t = a :: k → a.wait = none → z = .«%;%» (r.cfg i).st a.frame → l = a.instrs → False := by
    intro R Φ hΦ z l h
    induction h with
    | done h =>
      intro i t a k hi ht hw hz hl
      obtain ⟨a', ha', hw', s', f', is', hst, hc⟩ := go i t a k hi ht hw
      subst hz; subst hl
      exact (hΦ _ _ h).nostep hst
    | trap _ _ _ h =>
      intro i t a k hi ht hw hz hl
      exact trapped _ i t a k hi ht hw (hl ▸ h) (Nat.le_refl _)
    | step _ _ _ _ _ _ _ ih =>
      intro i t a k hi ht hw hz hl
      obtain ⟨a', ha', hw', s', f', is', hst, hc⟩ := go i t a k hi ht hw
      subst hz; subst hl
      rcases hc with ⟨e1, e2, e3⟩ | e
      · exact ih _ _ hst (i + 1) t a' k (by omega) ha' hw' (by rw [e1, e2]) e3.symm
      · exact trapped 1 (i + 1) t a' k (by omega) ha' hw' (e ▸ ⟨[], [], by simp, rfl⟩) (by rw [e]; simp)
  obtain ⟨t, a, a', l, ht, hw, -⟩ := key N (Nat.le_refl N)
  obtain ⟨h, hg⟩ := hgood N
  obtain ⟨-, -, -, R, Φ, h1, h2⟩ := (one_of hg (t := t) (a := a) (by rw [ht]; rfl)).2 hw
  exact run R Φ h1 _ _ h2 N t a l (Nat.le_refl N) ht hw rfl rfl

theorem noDiverge_react (M : RMod E m) {e : Env (sem E.I)} (hw : E.C.Host e.world) (hD : E.C.depth < e.engine.minDepth) :
    NoDiverge (S := sem E.I) (observe (sem E.I) m e) := by
  refine noDiverge_of_set (Res := Unit) (SI := fun acts cfg n _ => GoodR E m (cfg n) (history acts n))
    (P := fun _ _ _ => True) (rs0 := fun _ => ()) ?_ ?_ (fun _ => trivial) ?_
  · intro u ws r _ acts cfg n rs hsi _ _ α x c' hst _ hho
    obtain ⟨hloc, hg'⟩ := goodR_step M hw hD hsi hst hho
    refine ⟨noRace_noLoc hloc, fun _ _ => ⟨(), ?_, trivial⟩⟩
    show GoodR E m (upd cfg (n + 1) c' (n + 1)) (history (upd acts n (some (α, x))) (n + 1))
    rw [history_upd]; simpa [upd] using hg'
  · intro cfg h0
    show GoodR E m (cfg 0) (history (fun _ => none) 0)
    rw [h0]; exact goodR_init
  · intro r hst hho hsi hall ⟨N, hN⟩
    refine react_quiet (E := E) (m := m) r N hst (fun k => ?_) hall hN
    obtain ⟨acts, rs, h⟩ := hsi k
    exact ⟨_, h⟩

end

/-! ## 모듈마다의 재료 -/

/-- 모듈의 고정된 것 -/
noncomputable def envOf (I : Impl) (m : module) (C : RSpec) (tys : List (List valtype × List valtype)) (names : Nat → Option String) : Env0 :=
  ⟨I, C, (cS m).FUNCS, tys, names, cM m⟩

structure RProof (I : Impl) (m : module) (C : RSpec) where
  tys : List (List valtype × List valtype)
  /-- import 이름들 -/
  ims : List String
  prov : resolve m C.provided = hostList ims (hostTys m)
  imsLen : ims.length = (hostTys m).length
  inst : (cinst (S0 m) (ixOf m) m).isSome = true
  code : cI m = (itemsOf m).flatMap Item.code ++ startInstrs (startOf m)
  bootOk : bootB m = true
  tysOk : tysB m tys = true
  startWf : WfL (startInstrs (startOf m))
  start : ∀ names, NamesOk ims names → state.wf (bootZ m) →
    WPA I (Ft False C.depth) (BootPost fun s => NoShared s → s.FUNCS = (cS m).FUNCS ∧
      ∀ x, C.Run ⟨.up C.init, initMach C.deterministic⟩ [] x → GW (envOf I m C tys names) x s (fun _ => [])) (bootZ m) (startInstrs (startOf m))

theorem RProof.toMod {I : Impl} {m : module} {C : RSpec} (P : RProof I m C) (hl : IInstantiate I (S0 m) m (xsOf m) ≠ none) :
    ∃ names, Nonempty (RMod (envOf I m C P.tys names) m) := by
  obtain ⟨names, h1, h2, -⟩ := alloc_hosts P.ims (hostTys m) emptyStore (fun _ => none) P.imsLen
  have hN : NamesOk P.ims names := fun i hi => by have := h2 i hi; simpa [emptyStore] using this
  have hs := cshape P.inst
  refine ⟨names, ⟨{
    s1 := S0 m
    axs := xsOf m
    alloc := by show allocExterns emptyStore (fun _ => none) (resolve m C.provided) = _; rw [P.prov, h1]; simp [S0, xsOf, nI, emptyStore, List.range_eq_range', envOf]
    link := hl
    tysOk := P.tysOk
    boot := ?_ }⟩⟩
  intro s2 f is h
  have h : IInstantiate I (S0 m) m (xsOf m) = some (mkConfig s2 f is) := h
  unfold IInstantiate at h
  useI I, noHost
  have hc := cinst_sound (xaOf m) hs.hsome h
  obtain ⟨s', f', is', he, hw, hfw⟩ := instantiate_wf h
  simp only [mkConfig, config.«%;%».injEq, state.«%;%».injEq] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  have e1 : s2 = cS m := by unfold cS; rw [← hc]; rfl
  have e2 : f = cF m := by unfold cF; rw [← hc]; rfl
  have e3 : is = cI m := by unfold cI; rw [← hc]; rfl
  subst e1; subst e2; subst e3
  have hb := P.bootOk
  simp only [bootB, Bool.and_eq_true] at hb
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
  refine ⟨hw, fun mi hm => ?_, ?_, ?_⟩
  · have := List.all_eq_true.mp hb3 mi hm; simpa using this
  · rw [P.code, boot_flat]; exact Nat.zero_le _
  rw [P.code]
  refine wp_items (R := Ft False C.depth) (z := cZ m)
    (rest := startInstrs (startOf m)) (fun _ _ => trivial) (fun _ => trivial) P.startWf (itemsOf m) (.«%;%» hw hfw)
    ⟨hs.datas, hs.elems⟩ (fun i hi => okB_sound hs (List.all_eq_true.mp hb1 i hi)) (pairB_sound hb2)
    (fun hz => ?_)
  refine wpa_mono ?_ (P.start names hN hz)
  rintro z l ⟨k1, k2, k3⟩
  exact ⟨k1, k2, fun hns => ⟨rfl, k3 hns⟩⟩

/-- **바깥과 주고받는 컴포넌트의 최종 정리** -/
theorem reactVerified {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {C : RSpec} {build : Build}
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt) (hl : linkTB mt m = true)
    (hM : ∀ I, Nonempty (RProof I m C)) : Wasm.Verified b (reactSpec C build) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P⟩ := hM I
  obtain ⟨names, ⟨M⟩⟩ := P.toMod (linkT_of hv.2 hl)
  refine ⟨⟨m, hB⟩, fun m' hm => ?_⟩
  obtain rfl := hu m' hm
  refine ⟨⟨_, hv.2⟩, ⟨⟨⟨0, C.depth + 1, .none⟩, quietWorld⟩, ?_, observe_idle _ _⟩, ?_⟩
  · intro a ha
    simp only [reactSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro h ev hal; exact hal.elim
    · exact Nat.lt_succ_self C.depth
  · intro e he c hc
    have h1 := he _ (List.mem_cons_self ..)
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [reactSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact always_react M h1 h2
    · exact noDiverge_react M h1 h2

end Jeongbon.Assemble.React
