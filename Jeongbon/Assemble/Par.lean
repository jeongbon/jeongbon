import Jeongbon.Assemble.ParBoot
import Jeongbon.Assemble.Verify

/-!
# 여러 스레드 조립: 최종 정리 (무신뢰, design.md 8.6·8.7)

`ConcMod`에서 `concSpec`의 세 주장을 낸다: 한 줄로 세울 수 있다, 혼자 영원히 돌지 않는다, 교착이 없다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon Jeongbon.Decode Jeongbon.Valid Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] (M : ConcMod I m S U)

def P0 (_ : ConcMod I m S U) : PR S.A U := ⟨⟨fun _ => none, fun _ => none, none, RA.unit, .idle, []⟩, emptyStore, none, .leaf, .leaf, ⟨RA.unit, fun _ => none, RA.unit⟩⟩

theorem si_init {cfg : Nat → Cfg} (h0 : cfg 0 = Cfg.init m) : SI M (fun _ => none) cfg 0 (fun _ => P0 M) := by
  refine ⟨⟨fun _ => none, fun _ => RA.unit, fun _ _ => none, fun _ => RA.unit⟩, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun j _ hj => by omega, fun L Ms _ _ => ⟨?_, ?_⟩, ?_, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun j _ _ _ _ hj => by omega, fun _ _ _ h => (by cases h)⟩
    · rw [big_unit (f := fun u => ((fun _ => P0 M) u).o.heap) fun _ => rfl, big_unit (f := fun _ => (RA.unit : SHeap)) fun _ => rfl, op_unit]; exact RA.valid_unit
    · rw [big_unit (f := fun u => ((fun _ => P0 M) u).o.ghost) fun _ => rfl, big_unit (f := fun _ => (RA.unit : GG S.A U)) fun _ => rfl, op_unit]; exact RA.valid_unit
    · intro t a k q v hh; cases hh
  · rw [h0]
    refine ⟨rfl, rfl, ?_, fun j _ _ _ hj => by omega, fun j _ _ _ hj => by omega, fun t ht => absurd rfl ht, fun _ _ _ _ _ h => (by cases h),
      ⟨S.init, fun _ => .idle, .nil, fun _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ _ _ _ h => (by cases h), ⟨[], fun t ht => absurd rfl ht⟩,
      .pre rfl rfl (fun _ => rfl) (fun _ h => by cases h) (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩) (fun j _ hj => by omega) (fun _ => ⟨rfl, rfl⟩) .nil⟩
    constructor <;> intro _ h <;> cases h

theorem po_init (u : Option Nat) : PO M u (stk u (Cfg.init m)) (P0 M) := by
  cases u <;> exact .inl ⟨rfl, rfl, rfl⟩

theorem safeSet {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) : SafeSet e (SI M) (PO M) := by
  intro u ws r hp acts cfg n rs ⟨W, hs, h⟩ hr hws α x c' hst ho hho
  obtain ⟨t, h1, h2⟩ := step_all hw hD hs h hst hho
  rw [h1] at ho; subst ho; subst hr; subst hws
  obtain ⟨h3, h4⟩ := h2 hp
  refine ⟨h3, fun hsc _ => ?_⟩
  obtain ⟨p', W', h5, h6, h7, -⟩ := h4 hsc
  exact ⟨p', ⟨W', h5, by simpa [upd] using h6⟩, h7⟩

/-- **실행을 따라가는 자원 열**: 조용한 스텝마다 척도가 준다 -/
theorem run_mea {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) {r : Run (sem I)} {w : Relaxed.HB}
    (hv : r.Valid m e w) (hsc : SC r.act) (hall : ∀ i, (r.act i).isSome) :
    ∃ rsq : Nat → Option Nat → PR S.A U, ∀ k, (∃ acts, SI M acts r.cfg k (rsq k)) ∧ (∀ u, PO M u (stk u (r.cfg k)) (rsq k u)) ∧
      ∀ α x, r.act k = some (α, x) → (∀ u, u ≠ owner α x → rsq (k + 1) u = rsq k u) ∧
        (x.ev = none → ∃ t, owner α x = some t ∧ α = .thread t ∧ (r.cfg k).stacks t ≠ [] ∧ (r.cfg (k + 1)).stacks t ≠ [] ∧
          (rsq k (some t)).mea.Step (Hold (r.cfg k) (rsq k)) (rsq (k + 1) (some t)).mea) := by
  let Good : Nat → (Option Nat → PR S.A U) → Prop := fun k rs => SI M (trunc r.act k) r.cfg k rs ∧ ∀ u, PO M u (stk u (r.cfg k)) (rs u)
  have next : ∀ k rs, Good k rs → ∃ rs', Good (k + 1) rs' ∧ ∀ α x, r.act k = some (α, x) → (∀ u, u ≠ owner α x → rs' u = rs u) ∧
        (x.ev = none → ∃ t, owner α x = some t ∧ α = .thread t ∧ (r.cfg k).stacks t ≠ [] ∧ (r.cfg (k + 1)).stacks t ≠ [] ∧
          (rs (some t)).mea.Step (Hold (r.cfg k) rs) (rs' (some t)).mea) := by
    intro k rs ⟨⟨W, hs, h⟩, hp⟩
    obtain ⟨⟨α, x⟩, hak⟩ : ∃ y : Actor × WAct, r.act k = some y := Option.isSome_iff_exists.mp (hall k)
    have hst : WStep I e.engine (r.cfg k) α x (r.cfg (k + 1)) := hv.steps k α x hak
    have hhost : HostOk e (trunc r.act k) k α x := by
      intro h hh; subst hh
      obtain ⟨ev, hev, hal⟩ := hv.host k h x hak
      exact ⟨ev, hev, by rw [history_trunc (acts := r.act) (Nat.le_refl k)]; exact hal⟩
    obtain ⟨t, ho, hres⟩ := step_all hw hD hs h hst hhost
    obtain ⟨-, hcont⟩ := hres (hp (some t))
    rw [trunc_snoc (acts := r.act) hak] at hcont
    obtain ⟨p', W', h1, h2, h3, h4⟩ := hcont (scAt_trunc (hsc k))
    refine ⟨setR rs (some t) p', ⟨⟨W', h1, h2⟩, fun u => ?_⟩, fun α' x' hak' => ?_⟩
    · by_cases hu : u = some t
      · subst hu; simp only [setR, ite_true]; exact h3
      · simp only [setR, hu, ite_false]
        rw [stk_local hst u (by rw [ho]; exact fun e => hu e.symm)]
        exact hp u
    · rw [hak] at hak'; cases hak'
      refine ⟨fun u hu => by rw [ho] at hu; simp only [setR, hu, ite_false], fun hn => ?_⟩
      obtain ⟨g1, g2, g3⟩ := h4 hn
      refine ⟨t, ho, ?_, g1, g2, by simpa only [setR, ite_true] using g3⟩
      cases α with
      | thread t' => cases ho; rfl
      | host h' => obtain ⟨ev, hev, -⟩ := hhost h' rfl; rw [hn] at hev; cases hev
  let g : (k : Nat) → { rs // Good k rs } := fun k =>
    Nat.rec ⟨fun _ => P0 M, by
      refine ⟨by rw [trunc_zero (acts := r.act)]; exact si_init M hv.start, fun u => by rw [hv.start]; exact po_init M u⟩⟩
      (fun k p => ⟨Classical.choose (next k p.1 p.2), (Classical.choose_spec (next k p.1 p.2)).1⟩) k
  exact ⟨fun k => (g k).1, fun k => ⟨⟨_, (g k).2.1⟩, (g k).2.2, (Classical.choose_spec (next k (g k).1 (g k).2)).2⟩⟩

/-! ## 살아 있는 스레드는 늘 나아갈 수 있다 -/

variable {M}
variable {acts : Nat → Option (Actor × WAct)} {n : Nat} {c : Cfg} {rs : Option Nat → PR S.A U} {W : Conc.World (GG S.A U)}

theorem valsOf_of_allVal {l : List instr} (h : AllVal l) : ∃ vs, valsOf l = some vs := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i r ih =>
    obtain ⟨ws, hw⟩ := ih fun j hj => h j (.tail _ hj)
    have hi := h i (.head _)
    have : ∃ v, instrVal? i = some v := by cases i <;> simp [isValI] at hi <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := this
    refine ⟨v :: ws, ?_⟩
    unfold valsOf at hw ⊢
    simp [hv, hw]

theorem focus_of_step {s : state} {l l' : List instr} {z' : state} (h : IStep I noHost (.«%;%» s l) (.«%;%» z' l')) (F : frame) :
    ∃ g vs i k, focus F l = some (g, vs, i, k) := by
  cases hf : focus F l with
  | some x => obtain ⟨g, vs, i, k⟩ := x; exact ⟨g, vs, i, k, rfl⟩
  | none =>
    have hA := focus_none hf
    obtain ⟨vs, hv⟩ := valsOf_of_allVal hA
    useI I, noHost
    exact (no_step_vals hv h).elim

theorem enabled_of {eb : EngineBounds} (h : PS M acts n c rs W) {t : Nat} (hp : PO M (some t) (c.stacks t) (rs (some t))) (hne : c.stacks t ≠ []) :
    (sem I).enabled eb c t := by
  obtain ⟨a, ht⟩ : ∃ a, c.stacks t = [a] := by
    rcases hp with ⟨h1, -⟩ | ⟨a, h1, -⟩
    · exact absurd h1 hne
    · exact ⟨a, h1⟩
  have hh : (c.stacks t).head? = some a := by rw [ht]; rfl
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  show ¬ c.suspended t ∧ ∃ x c', WStep I eb c (.thread t) x c'
  refine ⟨fun ⟨b, h1, h2⟩ => (by rw [hh] at h1; cases h1; rw [L.w2] at h2; cases h2), ?_⟩
  obtain ⟨p1, hent, hG, f, hf, hsh⟩ := gs_open L.gs
  have hV := h.virt t (by rw [ht]; simp)
  have atau : ∀ {z' l'}, IStep I noHost (.«%;%» (.«%;%» (rs (some t)).S0 a.frame) a.instrs) (.«%;%» z' l') → Fp.wild ∉ fpF a.frame a.instrs → ∃ x c', WStep I eb c (.thread t) x c' := by
    intro z' l' hst hw
    obtain ⟨g, vs, i, k, hfoc⟩ := focus_of_step hst a.frame
    obtain ⟨s', f'⟩ := z'
    refine ⟨_, _, .tau (ρ := bytesOf (rs (some t)).S0) hh L.w1 L.w2 (by rw [snap_self hV]; exact hst) (fun hg => ?_) hfoc rfl⟩
    exfalso
    obtain ⟨g1, vs1, x, k1, _, _, h1, -⟩ := hg
    obtain ⟨V, ws, h2, -⟩ := foc_focus _ h1 []
    exact hw (by unfold fpF; rw [h2]; exact .head _)
  have hvals : ∀ us : List val, a.instrs = us.map val.to_instr → ∃ x c', WStep I eb c (.thread t) x c' := by
    intro us hus
    cases hb : a.boot with
    | none => exact ⟨_, _, .ret hh hb L.w1 L.w2 (by rw [hus]; exact valsOf_map us)⟩
    | some i =>
      have h6 := (po_boot hp hb).2.2.2.2.2
      obtain ⟨-, -, h7, -⟩ := gs_vals h6 (vs := us) (by rw [hus]; exact valsOf_map us)
      obtain ⟨b, fr, l, w, wx⟩ := a
      have e1 := L.w1; have e2 := L.w2
      simp only at hb h7 e1 e2; subst hb h7 e1 e2
      exact ⟨_, _, .booted hh⟩
  rcases hsh with ⟨-, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1
  · obtain ⟨us, e⟩ := L.vals _ _ _ h2; exact hvals us e
  · cases hb : a.boot with
    | none => exact ⟨_, _, .trap hh hb L.w1 L.w2 h1⟩
    | some i =>
      obtain ⟨b, fr, l, w, wx⟩ := a
      have e1 := L.w1; have e2 := L.w2
      simp only at hb h1 e1 e2; subst hb h1 e1 e2
      exact ⟨_, _, .bootFailed hh (.inl rfl)⟩
  · obtain ⟨z', l', hst⟩ := h1.prog
    exact atau hst fun hw => (h1.acc _ hw).elim
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, h2, ⟨z', l', hst⟩, -⟩ := h1
    exact atau hst fun hw => (h2 _ hw).elim
  · obtain ⟨g1, vs1, vs0, x, ao, k1, aty, i1, kk, b, h2, h3, h4, h5, h6, h7, -⟩ := h1
    exact ⟨_, _, .notify (n := (bytesOf (rs (some t)).S0 b).length) (j := 0) hh L.w1 L.w2 h2 h3 (sharedAddr_iff.2 ⟨h4, (shr_virt hV).1 h5⟩) h6 h7 (Nat.zero_le _)⟩

variable (M)
include M

/-! ## 세 주장 -/

theorem always_conc {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) :
    Always (S := sem I) (ConcOk S) (observe (sem I) m e) := by
  refine always_of_set (safeSet M hw hD) (fun cfg h0 => si_init M h0) (po_init M) ?_ ?_
  · rintro acts cfg n rs ⟨W, -, h⟩
    obtain ⟨σ, sts, h1, -⟩ := h.lin; exact ⟨σ, sts, h1⟩
  · rintro l t ⟨a, st, h⟩ ht; exact concOk_prefix h t ht

theorem raceFree {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) :
    ∀ acts cfg n, ScPrefix acts I m e cfg n → RaceFree acts := by
  intro acts cfg n hp
  exact (adequacy (fun cfg h0 => si_init M h0) (fun u => safe_of_set (safeSet M hw hD) n u _ _ (po_init M u)) hp (Nat.le_refl n)).1

theorem mea_lt {u : Option Nat} {ws : List Activation} {p : PR S.A U} (hp : PO M u ws p) :
    ∀ ι, p.mea.c = some ι → ∀ j ∈ p.mea.hold, j < ι := by
  intro ι hc j hj
  rcases hp with ⟨-, -, h1⟩ | ⟨a, -, -, -, -, -, -, -, h7⟩
  · simp only [PR.mea, h1] at hj; cases hj
  · simp only [PR.mea, Option.map_eq_some_iff] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    rcases h7 with ⟨-, -, h8⟩ | ⟨-, h8⟩ <;> exact (h8.spin k hk).1 j hj

theorem noDiverge_conc {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) (hF : e.engine.fairness ≠ .none) :
    NoDiverge (S := sem I) (observe (sem I) m e) := by
  classical
  intro o ⟨r, w, hv, ho⟩ t ht
  subst ho
  obtain ⟨r', w', hv', hsc, hobs⟩ := scDrf I m e (raceFree M hw hD) r w hv
  rw [← hobs] at ht
  change r'.behavior = _ at ht
  unfold Run.behavior at ht
  split at ht
  · cases ht
  · rename_i hE
    have hall : ∀ j, (r'.act j).isSome := by
      intro j; cases hh : r'.act j
      · exact absurd ⟨j, hh⟩ hE
      · rfl
    split at ht
    · rename_i hS
      obtain ⟨N, hN⟩ := hS
      obtain ⟨rsq, hq⟩ := run_mea M hw hD hv' hsc hall
      -- 시각 `N + i`의 스텝
      have key : ∀ i, ∃ t, (∃ x, r'.act (N + i) = some (.thread t, x)) ∧ (∀ u, u ≠ some t → rsq (N + i + 1) u = rsq (N + i) u) ∧
          (∀ u, u ≠ t → (r'.cfg (N + i + 1)).stacks u = (r'.cfg (N + i)).stacks u) ∧
          (r'.cfg (N + i)).stacks t ≠ [] ∧ (r'.cfg (N + i + 1)).stacks t ≠ [] ∧
          (rsq (N + i) (some t)).mea.Step (Hold (r'.cfg (N + i)) (rsq (N + i))) (rsq (N + i + 1) (some t)).mea := by
        intro i
        obtain ⟨⟨α, x⟩, hak⟩ := Option.isSome_iff_exists.mp (hall (N + i))
        obtain ⟨-, -, h3⟩ := hq (N + i)
        obtain ⟨h4, h5⟩ := h3 α x hak
        have hn : x.ev = none := by have := hN (N + i) (by omega); simpa [Run.ext, hak, sem] using this
        obtain ⟨t, h6, h7, h8, h9, h10⟩ := h5 hn
        rw [h6] at h4
        subst h7
        exact ⟨t, ⟨x, hak⟩, h4, fun u hu => stk_local (hv'.steps _ _ _ hak) (some u) (by rw [h6]; exact fun e => hu (by injection e with e; exact e.symm)), h8, h9, h10⟩
      let o : Nat → Nat := fun i => Classical.choose (key i)
      have ho := fun i => Classical.choose_spec (key i)
      change ∀ i, (∃ x, r'.act (N + i) = some (.thread (o i), x)) ∧ _ at ho
      have alive : ∀ i u, (r'.cfg (N + i)).stacks u ≠ [] ↔ (r'.cfg N).stacks u ≠ [] := by
        intro i u
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [← ih]
          obtain ⟨-, -, h1, h2, h3, -⟩ := ho i
          by_cases hu : u = o i
          · subst hu; exact ⟨fun _ => h2, fun _ => h3⟩
          · rw [show N + (i + 1) = N + i + 1 from rfl, h1 u hu]
      obtain ⟨⟨_, W, -, hps⟩, -⟩ := hq N
      obtain ⟨L, hL⟩ := hps.fin
      let A := L.filter fun u => decide ((r'.cfg N).stacks u ≠ [])
      have hA : ∀ u, u ∈ A ↔ (r'.cfg N).stacks u ≠ [] := fun u => by
        simp only [A, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hL u h, h⟩⟩
      refine no_spin_forever A (fun h => ?_) (fun i t => (rsq (N + i) (some t)).mea) o (fun i => ?_) (fun i t ht => ?_) (fun t ht K => ?_) (fun i t => ?_)
      · have := (hA (o 0)).2 (ho 0).2.2.2.1; rw [h] at this; cases this
      · have h1 := (ho i).2.2.2.2.2
        have h2 : (fun ι => ∃ v ∈ A, ι ∈ ((rsq (N + i) (some v)).mea).hold) = Hold (r'.cfg (N + i)) (rsq (N + i)) := by
          funext ι; apply propext
          exact ⟨fun ⟨v, h3, h4⟩ => ⟨v, (alive i v).2 ((hA v).1 h3), h4⟩, fun ⟨v, h3, h4⟩ => ⟨v, (hA v).2 ((alive i v).1 h3), h4⟩⟩
        rw [h2]; exact h1
      · show (rsq (N + i + 1) (some t)).mea = _
        rw [(ho i).2.1 (some t) fun e => ht (by injection e)]
      · have hen : ∀ j, N ≤ j → (sem I).enabled e.engine (r'.cfg j) t := by
          intro j hj
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
          obtain ⟨⟨_, W, -, h1⟩, h2, -⟩ := hq (N + i)
          exact enabled_of h1 (h2 (some t)) ((alive i t).2 ((hA t).1 ht))
        have hfair := hv'.fair hE
        have : ∃ j x, N + K ≤ j ∧ r'.act j = some (.thread t, x) := by
          unfold Run.Fair at hfair
          split at hfair
          · exact absurd (by assumption) hF
          · exact hfair t (N + K) fun j hj => hen j (by omega)
          · exact hfair t (fun k => ⟨max k N, Nat.le_max_left _ _, hen _ (Nat.le_max_right _ _)⟩) (N + K)
        obtain ⟨j, x, h1, h2⟩ := this
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
        refine ⟨i, by omega, ?_⟩
        obtain ⟨x', h3⟩ := (ho i).1
        rw [h2] at h3; cases h3; rfl
      · exact mea_lt M ((hq (N + i)).2.1 (some t))
    · cases ht

theorem answered_conc {e : Env (sem I)} (hw : ConcHost S e.world) (hD : S.depth < e.engine.minDepth) :
    Answered I (observe (sem I) m e) := by
  classical
  intro o h ⟨r, w, hv, ho⟩ hb
  subst ho
  obtain ⟨r', w', hv', hsc, hobs⟩ := scDrf I m e (raceFree M hw hD) r w hv
  rw [← hobs] at hb
  change r'.behavior = _ at hb
  unfold Run.behavior at hb
  split at hb
  · rename_i hE
    obtain ⟨k0, hk0, hmin⟩ := exists_least (P := fun n => r'.act n = none) hE
    have hle : k0 ≤ Classical.choose hE := Nat.le_of_not_lt fun hlt => hmin _ hlt (Classical.choose_spec hE)
    injection hb with hb
    rw [history_stable r' hv'.closed hk0 hle] at hb
    subst hb
    have hsome : ∀ j, j < k0 → (r'.act j).isSome := fun j hj => by
      have := hmin j hj; cases hh : r'.act j
      · exact absurd hh this
      · rfl
    rcases hv'.finish k0 hk0 (fun k hk => hmin k hk) with h1 | ⟨x, h1, h2, h3⟩
    · right; intro t
      obtain ⟨rs, ⟨W, -, hps⟩, hp⟩ := valid_si (safeSet M hw hD) (fun cfg h0 => si_init M h0) (po_init M) hv' hsc k0 hsome
      obtain ⟨σ, sts, g1, g2, -⟩ := hps.lin
      rw [history_trunc (acts := r'.act) (Nat.le_refl k0), history_run] at g1
      rw [linRun_pending g1 t, g2]
      have hpt := hp (some t)
      by_cases hne : (r'.cfg k0).stacks t = []
      · rcases hpt with ⟨-, h4, -⟩ | ⟨a, h4, -⟩
        · exact h4
        · have h4' : (r'.cfg k0).stacks t = [a] := h4
          rw [hne] at h4'; cases h4'
      · exact absurd (enabled_of hps hpt hne) (h1 t)
    · left
      have h4 : r'.ext (k0 - 1) = some .terminate := by unfold Run.ext; rw [h2]; exact h3
      have h5 := history_succ r' (k0 - 1)
      rw [show k0 - 1 + 1 = k0 by omega, h4] at h5
      rw [h5]; simp
  · split at hb <;> cases hb

end

/-- **여러 스레드 표준 명세의 최종 정리** -/
theorem verified_conc {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {S : ConcSpec} {build : Build} {U : Type} [RA U]
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt)
    (hM : ∀ I, Nonempty (ConcMod I m S U)) : Wasm.Verified b (concSpec S build) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P⟩ := hM I
  refine ⟨⟨m, hB⟩, fun m' hm => ?_⟩
  obtain rfl := hu m' hm
  refine ⟨⟨_, hv.2⟩, ⟨⟨⟨0, S.depth + 1, .weak⟩, quietWorld⟩, ?_, observe_idle _ _⟩, ?_⟩
  · intro a ha
    simp only [concSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · intro h ev hal; exact hal.elim
    · exact Nat.lt_succ_self S.depth
    · intro h; cases h
  · intro e he c hc
    have h1 := he _ (List.mem_cons_self ..)
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := he _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [concSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact always_conc P h1 h2
    · exact noDiverge_conc P h1 h2 h3
    · exact answered_conc P h1 h2

end Jeongbon.Logic.Conc
