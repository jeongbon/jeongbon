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

def P0 (_ : ConcMod I m S U) : PR S.A U := ⟨⟨fun _ => none, fun _ => none, none, RA.unit, .idle, [], []⟩, emptyStore, none, .leaf, .leaf, ⟨RA.unit, fun _ => none, RA.unit⟩, (0, emptyInst)⟩

theorem si_init {cfg : Nat → Cfg} (h0 : cfg 0 = Cfg.init m) : SI M (fun _ => none) cfg 0 (fun _ => P0 M) := by
  refine ⟨⟨fun _ => none, fun _ => RA.unit, fun _ _ => none, fun _ => RA.unit, fun _ => none⟩, ?_, ?_, ⟨fun q _ _ hq => by omega, fun t a w h => by rw [h0] at h; cases h⟩⟩
  · refine ⟨fun _ _ => rfl, fun j _ hj => by omega, fun L Ms _ _ => ⟨?_, ?_⟩, ?_, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun j _ _ _ _ hj => by omega, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · rw [big_unit (f := fun u => ((fun _ => P0 M) u).o.heap) fun _ => rfl, big_unit (f := fun _ => (RA.unit : SHeap)) fun _ => rfl, op_unit]; exact RA.valid_unit
    · rw [big_unit (f := fun u => ((fun _ => P0 M) u).o.ghost) fun _ => rfl, big_unit (f := fun _ => (RA.unit : GG S.A U)) fun _ => rfl, op_unit]; exact RA.valid_unit
    · intro t a k q v hh; cases hh
  · rw [h0]
    refine ⟨rfl, rfl, ?_, fun j _ _ _ hj => by omega, fun j _ _ _ hj => by omega, fun t ht => absurd rfl ht, fun _ _ _ _ _ h => (by cases h),
      ⟨S.init, fun _ => .idle, .nil, fun _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), ⟨[], fun t ht => absurd rfl ht⟩,
      .pre rfl rfl (fun _ => rfl) (fun _ h => by cases h) (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩) (fun j _ hj => by omega) (fun _ => ⟨rfl, rfl⟩) .nil (fun h => by cases h), rfl, fun _ _ h => (by cases h)⟩
    constructor <;> intro _ h <;> cases h

theorem po_init (u : Option Nat) : PO M u (stk u (Cfg.init m)) (P0 M) := by
  cases u <;> exact .inl ⟨rfl, rfl, rfl⟩

theorem safeSet {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) : SafeSet e (SI M) (PO M) := by
  intro u ws r hp acts cfg n rs ⟨W, hs, h, hH⟩ hr hws α x c' hst ho hho
  obtain ⟨t, h1, h2⟩ := step_all hw hD hs h hH hst hho
  have hO := ho
  rw [h1] at ho; subst ho; subst hr; subst hws
  obtain ⟨h3, h4⟩ := h2 hp
  refine ⟨h3, fun hsc hqk => ?_⟩
  obtain ⟨p', W', h5, h6, h7, -⟩ := h4 hsc hqk
  exact ⟨p', ⟨W', h5, by simpa [upd] using h6, by simpa [upd] using hst_step hw h hH hst hho fun t' h' => by rw [h1] at h'; cases h'; exact hp⟩, h7⟩

/-- **실행을 따라가는 자원 열**: 조용한 스텝마다 척도가 준다 -/
theorem run_mea {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) {r : Run (sem I)} {w : Relaxed.HB}
    (hv : r.Valid m e w) (hsc : SC r.act) (hall : ∀ i, (r.act i).isSome) :
    ∃ rsq : Nat → Option Nat → PR S.A U, ∀ k, SI M (trunc r.act k) r.cfg k (rsq k) ∧ (∀ u, PO M u (stk u (r.cfg k)) (rsq k u)) ∧
      ∀ α x, r.act k = some (α, x) → (∀ u, u ≠ owner α x → rsq (k + 1) u = rsq k u) ∧
        (x.ev = none → ∃ t, owner α x = some t ∧ α = .thread t ∧ (r.cfg k).stacks t ≠ [] ∧ (r.cfg (k + 1)).stacks t ≠ [] ∧
          (rsq k (some t)).mea.Step (Hold (r.cfg k) (rsq k)) (rsq (k + 1) (some t)).mea) := by
  let Good : Nat → (Option Nat → PR S.A U) → Prop := fun k rs => SI M (trunc r.act k) r.cfg k rs ∧ ∀ u, PO M u (stk u (r.cfg k)) (rs u)
  have next : ∀ k rs, Good k rs → ∃ rs', Good (k + 1) rs' ∧ ∀ α x, r.act k = some (α, x) → (∀ u, u ≠ owner α x → rs' u = rs u) ∧
        (x.ev = none → ∃ t, owner α x = some t ∧ α = .thread t ∧ (r.cfg k).stacks t ≠ [] ∧ (r.cfg (k + 1)).stacks t ≠ [] ∧
          (rs (some t)).mea.Step (Hold (r.cfg k) rs) (rs' (some t)).mea) := by
    intro k rs ⟨⟨W, hs, h, hH⟩, hp⟩
    obtain ⟨⟨α, x⟩, hak⟩ : ∃ y : Actor × WAct, r.act k = some y := Option.isSome_iff_exists.mp (hall k)
    have hst : WStep I e.engine (r.cfg k) α x (r.cfg (k + 1)) := hv.steps k α x hak
    have hhost : HostOk e (trunc r.act k) k α x := by
      intro h hh; subst hh
      obtain ⟨ev, hev, hal⟩ := hv.host k h x hak
      exact ⟨ev, hev, by rw [history_trunc (acts := r.act) (Nat.le_refl k)]; exact hal⟩
    obtain ⟨t, ho, hres⟩ := step_all hw hD hs h hH hst hhost
    obtain ⟨-, hcont⟩ := hres (hp (some t))
    have hH' := hst_step hw h hH hst hhost fun t' _ => hp (some t')
    rw [trunc_snoc (acts := r.act) hak] at hcont hH'
    obtain ⟨p', W', h1, h2, h3, h4⟩ := hcont (scAt_trunc (hsc k)) (queues_of_valid hv (k + 1))
    refine ⟨setR rs (some t) p', ⟨⟨W', h1, h2, hH'⟩, fun u => ?_⟩, fun α' x' hak' => ?_⟩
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
  exact ⟨fun k => (g k).1, fun k => ⟨(g k).2.1, (g k).2.2, (Classical.choose_spec (next k (g k).1 (g k).2)).2⟩⟩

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

theorem enabled_of {eb : EngineBounds} (h : PS M acts n c rs W) {t : Nat} (hp : PO M (some t) (c.stacks t) (rs (some t))) (hne : c.stacks t ≠ []) (hsu : ¬ c.suspended t) :
    (sem I).enabled eb c t := by
  obtain ⟨a, ht⟩ : ∃ a, c.stacks t = [a] := by
    rcases hp with ⟨h1, -⟩ | ⟨a, h1, -⟩
    · exact absurd h1 hne
    · exact ⟨a, h1⟩
  have hh : (c.stacks t).head? = some a := by rw [ht]; rfl
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  show ¬ c.suspended t ∧ ∃ x c', WStep I eb c (.thread t) x c'
  have hwx : a.waitx = none := by
    cases h1 : a.waitx with
    | none => rfl
    | some w => exact absurd ⟨a, hh, by rw [h1]; rfl⟩ hsu
  refine ⟨hsu, ?_⟩
  obtain ⟨p1, hent, hG, f, hf, hsh⟩ := gs_open (L.gs hwx)
  have hV := h.virt t (by rw [ht]; simp)
  rw [ht] at hV
  have hwS : store.wf (rs (some t)).S0 := L.wf
  have atau : ∀ {z' l'}, IStep I noHost (.«%;%» (.«%;%» (rs (some t)).S0 a.frame) a.instrs) (.«%;%» z' l') → Fp.wild ∉ fpF a.frame a.instrs → ∃ x c', WStep I eb c (.thread t) x c' := by
    intro z' l' hst hw
    obtain ⟨g, vs, i, k, hfoc⟩ := focus_of_step hst a.frame
    obtain ⟨s0', f'⟩ := z'
    obtain ⟨s', hst⟩ := vw_prog hV h.wf hwS hst
    refine ⟨_, _, .tau (ρ := bytesOf (rs (some t)).S0) hh L.w1 hwx hst (fun hg => ?_) hfoc rfl⟩
    exfalso
    obtain ⟨g1, vs1, x, k1, _, _, h1, -⟩ := hg
    obtain ⟨V, ws, h2, -⟩ := foc_focus _ h1 []
    exact hw (by unfold fpF; rw [h2]; exact .head _)
  have hvals : ∀ us : List val, a.instrs = us.map val.to_instr → ∃ x c', WStep I eb c (.thread t) x c' := by
    intro us hus
    cases hb : a.boot with
    | none => exact ⟨_, _, .ret hh hb L.w1 hwx (by rw [hus]; exact valsOf_map us)⟩
    | some i =>
      have h7 : a.instrs = [] := by
        rcases (po_boot hp hb hwx).2.2.2.2 with ⟨-, h6⟩ | ⟨-, -, -, h6⟩
        · exact (gs_vals h6 (vs := us) (by rw [hus]; exact valsOf_map us)).2.2.1
        · exact (gs_vals h6 (vs := us) (by rw [hus]; exact valsOf_map us)).2.2.1
      obtain ⟨b, fr, l, w, wx⟩ := a
      have e1 := L.w1; have e2 := hwx
      simp only at hb h7 e1 e2; subst hb h7 e1 e2
      exact ⟨_, _, .booted hh⟩
  rcases hsh with ⟨-, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1
  · obtain ⟨us, e⟩ := L.vals _ _ _ h2; exact hvals us e
  · cases hb : a.boot with
    | none => exact ⟨_, _, .trap hh hb L.w1 hwx h1⟩
    | some i =>
      obtain ⟨b, fr, l, w, wx⟩ := a
      have e1 := L.w1; have e2 := hwx
      simp only at hb h1 e1 e2; subst hb h1 e1 e2
      exact ⟨_, _, .bootFailed hh (.inl rfl)⟩
  · obtain ⟨z', l', hst⟩ := h1.prog
    exact atau hst fun hw => (h1.acc _ hw).elim
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, h2, ⟨z', l', hst⟩, -⟩ := h1
    exact atau hst fun hw => (h2 _ hw).elim
  · obtain ⟨g1, vs1, vs0, x, ao, k1, aty, i1, kk, b, h2, h3, h4, h5, h6, h7, -⟩ := h1
    exact ⟨_, _, .notify (n := (bytesOf (rs (some t)).S0 b).length) (j := 0) hh L.w1 hwx h2 h3 (sharedAddr_iff.2 ⟨h4, hV.shr.1 h5⟩) h6 h7 (Nat.zero_le _)⟩
  · obtain ⟨g1, vs1, vs0, nt, x, ao, k1, aty, i1, cv, kt, y, cb, κ, h2, h3, h4, h5, h6, h6l, h6b, h7, -⟩ := h1
    rw [h6l, h6] at h6b h7
    exact ⟨_, _, .waitSuspend (n := (bytesOf (rs (some t)).S0 y.a).length) hh L.w1 hwx h2 h3 (sharedAddr_iff.2 ⟨h4, hV.shr.1 h5⟩) h6b h7⟩

/-! ## 잠든 스레드 -/

theorem alive_sus {t : Nat} (hp : PO M (some t) (c.stacks t) (rs (some t))) (h : c.suspended t) :
    ∃ a w kp Φ, c.stacks t = [a] ∧ a.waitx = some w ∧ Pk M kp Φ (rs (some t)) a.frame w := by
  obtain ⟨a, h1, h2⟩ := h
  have ht := alive_one hp h1
  rw [ht] at hp
  obtain ⟨kp, Φ, L⟩ := live_of hp
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2
  exact ⟨a, w, kp, Φ, ht, hw, L.pk hw⟩

/-- 깨움 빚을 진 스레드는 깨어 있고, 기다린다면 그 이름을 기다린다 -/
theorem debt_awake {t ι : Nat} (hp : PO M (some t) (c.stacks t) (rs (some t))) (hne : c.stacks t ≠ []) (hd : ι ∈ (rs (some t)).r.debt) :
    ¬ c.suspended t ∧ ∀ κ, (rs (some t)).mea.c = some κ → κ = ι := by
  have h0 : ¬ c.suspended t := fun h => by
    obtain ⟨a, w, kp, Φ, -, -, κ, y, cb, f, -, -, -, -, h5, -⟩ := alive_sus hp h
    rw [h5] at hd; cases hd
  refine ⟨h0, fun κ hκ => ?_⟩
  rcases hp with ⟨h1, -⟩ | ⟨a, ht, -, -, -, -, h7⟩
  · exact absurd h1 hne
  · simp only [PR.mea, Option.map_eq_some_iff] at hκ
    obtain ⟨k, hk, rfl⟩ := hκ
    have hg : ∀ {kp Φ}, GP M kp Φ (rs (some t)) a → k.ι = ι := by
      rintro kp Φ (⟨-, -, h8⟩ | ⟨w, hw, -⟩)
      · exact ((h8.spin k hk).2.1 ι hd).symm
      · exact absurd ⟨a, by rw [ht]; rfl, by rw [hw]; rfl⟩ h0
    rcases h7 with ⟨-, -, h8⟩ | ⟨-, h8⟩ | ⟨-, -, -, -, h8⟩ <;> exact hg h8

/-- 잠든 스레드가 기다리는 이름은 누군가 쥐고 있거나, 누군가 깨움 빚을 졌거나, 보낸 깨움이 오는 중이다 -/
theorem sus_why {t : Nat} (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) (h : PS M acts n c rs W) {a : Activation} {w : Wx}
    (ht : c.stacks t = [a]) (hw : a.waitx = some w) : ∃ κ, (rs (some t)).c = some κ ∧
      (Hold c rs κ.ι ∨ (∃ u, c.stacks u ≠ [] ∧ κ.ι ∈ (rs (some u)).r.debt) ∨ Pnd acts n w.1) := by
  obtain ⟨κ, y, cb, h1, h2, h3, h4, h5⟩ := h.lw t a w ht hw
  obtain ⟨f, hf, -⟩ := hs.ws κ.ι y cb h2
  refine ⟨κ, h1, ?_⟩
  rcases h5 f hf with h6 | h6 | h6
  · exact .inl (h.bsy _ y cb f h2 hf (cont_busy h6))
  · exact .inr (.inl h6)
  · exact .inr (.inr (by rw [h4]; exact h6))

theorem queues_inf {e : Env (sem I)} {r : Run (sem I)} {w : Relaxed.HB} (hv : r.Valid m e w) (l : Relaxed.Loc) :
    ∀ N, ∃ k, N ≤ k ∧ suspensionsconsistentwith l.reg l.off (suspensions (trace r.act) l.reg l.off k) [] :=
  ((hv.consistent.1 l.reg).1 l.off).1

theorem pnd_untrunc {A : Nat → Option (Actor × WAct)} {k : Nat} {l : Relaxed.Loc} (h : Pnd (trunc A k) k l) : Pnd A k l := by
  obtain ⟨p, j, i, α, x, h1, h2, h3, h4, h5⟩ := h
  have e : ∀ q, q < k → trunc A k q = A q := fun q hq => by simp only [trunc, hq, ite_true]
  exact ⟨p, j, i, α, x, h1, by rw [← e p h1]; exact h2, h3, h4, fun q α' x' hq hq' ha => h5 q α' x' hq hq' (by rw [e q hq']; exact ha)⟩

/-- 보낸 깨움은 언젠가 닿는다 -/
theorem pnd_ends {e : Env (sem I)} {r : Run (sem I)} {w : Relaxed.HB} (hv : r.Valid m e w) {l : Relaxed.Loc} {k : Nat}
    (h : ∀ i, k ≤ i → Pnd (trunc r.act i) i l) : False := by
  obtain ⟨q, α, x, hq, ha, hx⟩ := woken_after (queues_inf hv l) (pnd_untrunc (h k (Nat.le_refl k)))
  obtain ⟨p, j, i, β, y, h1, h2, h3, h4, h5⟩ := pnd_untrunc (h (q + 1) (by omega))
  by_cases hp : p = q
  · subst hp; rw [ha] at h2; cases h2; unfold QAt at hx h3; rw [hx] at h3; cases h3
  · exact h5 q α x (by omega) (by omega) ha hx

variable (M)
include M

/-! ## 세 주장 -/

theorem always_conc {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) :
    Always (S := sem I) (ConcOk S) (observe (sem I) m e) := by
  refine always_of_set (safeSet M hw hD) (fun cfg h0 => si_init M h0) (po_init M) ?_ ?_
  · rintro acts cfg n rs ⟨W, -, h, -⟩
    obtain ⟨σ, sts, h1, -⟩ := h.lin; exact ⟨σ, sts, h1⟩
  · rintro l t ⟨a, st, h⟩ ht; exact concOk_prefix h t ht

theorem raceFree {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) :
    ∀ acts cfg n, ScPrefix acts I m e cfg n → RaceFree acts := by
  intro acts cfg n hp
  exact (adequacy (fun cfg h0 => si_init M h0) (fun u => safe_of_set (safeSet M hw hD) n u _ _ (po_init M u)) hp (Nat.le_refl n)).1

theorem mea_lt {u : Option Nat} {ws : List Activation} {p : PR S.A U} (hp : PO M u ws p) :
    ∀ ι, p.mea.c = some ι → ∀ j ∈ p.mea.hold, j < ι := by
  intro ι hc j hj
  rcases hp with ⟨-, -, h1⟩ | ⟨a, -, -, -, -, -, h7⟩
  · simp only [PR.mea, h1] at hj; cases hj
  · simp only [PR.mea, Option.map_eq_some_iff] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    have hg : ∀ {kp Φ}, GP M kp Φ p a → j < k.ι := by
      rintro kp Φ (⟨-, -, h8⟩ | ⟨w, -, κ, y, cb, f, h8, -, -, -, -, ⟨h9, -⟩, -⟩)
      · exact (h8.spin k hk).1 j hj
      · rw [hk] at h8; cases h8; exact h9 j hj
    rcases h7 with ⟨-, -, h8⟩ | ⟨-, h8⟩ | ⟨-, -, -, -, h8⟩ <;> exact hg h8

theorem noDiverge_conc {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) (hF : e.engine.fairness ≠ .none) :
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
      obtain ⟨⟨W, -, hps, -⟩, -⟩ := hq N
      obtain ⟨L, hL⟩ := hps.fin
      let A := L.filter fun u => decide ((r'.cfg N).stacks u ≠ [])
      have hA : ∀ u, u ∈ A ↔ (r'.cfg N).stacks u ≠ [] := fun u => by
        simp only [A, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hL u h, h⟩⟩
      refine no_spin_forever A (fun h => ?_) (fun i t => (rsq (N + i) (some t)).mea) o (fun i t => (r'.cfg (N + i)).suspended t) (fun i => ?_) (fun i t ht => ?_) (fun t ht => ?_) (fun t ht K hK => ?_) (fun i t => ?_)
      · have := (hA (o 0)).2 (ho 0).2.2.2.1; rw [h] at this; cases this
      · have h1 := (ho i).2.2.2.2.2
        have h2 : (fun ι => ∃ v ∈ A, ι ∈ ((rsq (N + i) (some v)).mea).hold) = Hold (r'.cfg (N + i)) (rsq (N + i)) := by
          funext ι; apply propext
          exact ⟨fun ⟨v, h3, h4⟩ => ⟨v, (alive i v).2 ((hA v).1 h3), h4⟩, fun ⟨v, h3, h4⟩ => ⟨v, (hA v).2 ((alive i v).1 h3), h4⟩⟩
        rw [h2]; exact h1
      · show (rsq (N + i + 1) (some t)).mea = _
        rw [(ho i).2.1 (some t) fun e => ht (by injection e)]
      · by_cases hf : ∀ K, ∃ i, K ≤ i ∧ o i = t
        · exact .inl hf
        right
        simp only [Classical.not_forall, not_exists, not_and] at hf
        obtain ⟨K, hK⟩ := hf
        have same : ∀ i, K ≤ i → (r'.cfg (N + i)).stacks t = (r'.cfg (N + K)).stacks t := by
          intro i hi
          induction hi with
          | refl => rfl
          | @step k hk ih => rw [← ih]; exact (ho k).2.2.1 t fun e => hK k hk e.symm
        have ssame : ∀ i, K ≤ i → ((r'.cfg (N + i)).suspended t ↔ (r'.cfg (N + K)).suspended t) := fun i hi => by
          unfold Cfg.suspended; rw [same i hi]
        refine ⟨K, fun i hi => ⟨(ssame i hi).2 (Classical.byContradiction fun hns => ?_), hK i hi⟩⟩
        have hen : ∀ j, N + K ≤ j → (sem I).enabled e.engine (r'.cfg j) t := by
          intro j hj
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
          obtain ⟨⟨W, -, h1, -⟩, h2, -⟩ := hq (N + i)
          exact enabled_of h1 (h2 (some t)) ((alive i t).2 ((hA t).1 ht)) fun h => hns ((ssame i (by omega)).1 h)
        have hfair := hv'.fair hE
        have : ∃ j x, N + K ≤ j ∧ r'.act j = some (.thread t, x) := by
          unfold Run.Fair at hfair
          split at hfair
          · exact absurd (by assumption) hF
          · exact hfair t (N + K) fun j hj => hen j (by omega)
          · exact hfair t (fun k => ⟨max k (N + K), Nat.le_max_left _ _, hen _ (Nat.le_max_right _ _)⟩) (N + K)
        obtain ⟨j, x, h1, h2⟩ := this
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
        refine hK i (by omega) ?_
        obtain ⟨x', h3⟩ := (ho i).1
        rw [h2] at h3; cases h3; rfl
      · obtain ⟨a, w', kp, Φ, h1, h2, κ, -, -, -, h3, -⟩ := alive_sus ((hq (N + K)).2.1 (some t)) (hK K (Nat.le_refl K)).1
        have same : ∀ i, K ≤ i → rsq (N + i) (some t) = rsq (N + K) (some t) ∧ (r'.cfg (N + i)).stacks t = [a] := by
          intro i hi
          induction hi with
          | refl => exact ⟨rfl, h1⟩
          | @step k hk ih =>
            have hne := (hK k hk).2
            exact ⟨((ho k).2.1 (some t) fun e => hne (by injection e with e; exact e.symm)).trans ih.1, ((ho k).2.2.1 t fun e => hne e.symm).trans ih.2⟩
        refine ⟨κ.ι, fun i hi => ?_, ?_⟩
        · show ((rsq (N + i) (some t)).c).map _ = _; rw [(same i hi).1, h3]; rfl
        · refine Classical.byContradiction fun hno => pnd_ends hv' (l := w'.1) (k := N + K) fun j hj => ?_
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
          obtain ⟨⟨W, hs, h4, -⟩, h5, -⟩ := hq (N + i)
          obtain ⟨κ', h6, h7⟩ := sus_why hs h4 (same i (by omega)).2 h2
          rw [(same i (by omega)).1, h3] at h6; cases h6
          rcases h7 with ⟨v, h7, h8⟩ | ⟨u, h7, h8⟩ | h7
          · exact absurd ⟨i, by omega, .inl ⟨v, (hA v).2 ((alive i v).1 h7), h8⟩⟩ hno
          · exact absurd ⟨i, by omega, .inr ⟨u, (hA u).2 ((alive i u).1 h7), debt_awake (h5 (some u)) h7 h8⟩⟩ hno
          · exact h7
      · exact mea_lt M ((hq (N + i)).2.1 (some t))
    · cases ht

theorem answered_conc {e : Env (sem I)} (hw : HostM M e.world) (hD : S.depth < e.engine.minDepth) :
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
      obtain ⟨rs, ⟨W, hsi, hps, -⟩, hp⟩ := valid_si (safeSet M hw hD) (fun cfg h0 => si_init M h0) (po_init M) hv' hsc k0 hsome
      obtain ⟨σ, sts, g1, g2, -⟩ := hps.lin
      rw [history_trunc (acts := r'.act) (Nat.le_refl k0), history_run] at g1
      rw [linRun_pending g1 t, g2]
      have hpt := hp (some t)
      by_cases hne : (r'.cfg k0).stacks t = []
      · rcases hpt with ⟨-, h4, -⟩ | ⟨a, h4, -⟩
        · exact h4
        · have h4' : (r'.cfg k0).stacks t = [a] := h4
          rw [hne] at h4'; cases h4'
      · exfalso
        -- 남은 스레드는 모두 잠들었다. 가장 큰 이름을 기다리는 이가 모순이다.
        have hsus : ∀ u, (r'.cfg k0).stacks u ≠ [] → (r'.cfg k0).suspended u := fun u hu =>
          Classical.byContradiction fun hns => absurd (enabled_of hps (hp (some u)) hu hns) (h1 u)
        obtain ⟨L, hL⟩ := hps.fin
        let A := L.filter fun u => decide ((r'.cfg k0).stacks u ≠ [])
        have hA : ∀ u, u ∈ A ↔ (r'.cfg k0).stacks u ≠ [] := fun u => by
          simp only [A, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hL u h, h⟩⟩
        obtain ⟨u, hu, hmax⟩ := max_bound (fun u => ((rs (some u)).mea.c).getD 0) A (fun h => by have := (hA t).2 hne; rw [h] at this; cases this)
        obtain ⟨a, w', kp, Φ, g3, g4, -⟩ := alive_sus (hp (some u)) (hsus u ((hA u).1 hu))
        obtain ⟨κ, g5, g6⟩ := sus_why hsi hps g3 g4
        rcases g6 with ⟨v, g6, g7⟩ | ⟨v, g6, g7⟩ | g6
        · obtain ⟨a', w1, kp', Φ', -, -, κ', -, -, -, g8, -⟩ := alive_sus (hp (some v)) (hsus v g6)
          have g9 : (rs (some v)).mea.c = some κ'.ι := by show ((rs (some v)).c).map _ = _; rw [g8]; rfl
          have g10 : (rs (some u)).mea.c = some κ.ι := by show ((rs (some u)).c).map _ = _; rw [g5]; rfl
          have g11 := mea_lt M (hp (some v)) _ g9 _ g7
          have g12 := hmax v ((hA v).2 g6)
          simp only [g9, g10, Option.getD_some] at g12; omega
        · exact (debt_awake (hp (some v)) g6 g7).1 (hsus v g6)
        · obtain ⟨q, α, x, g7, g8, -⟩ := woken_after (queues_inf hv' _) (pnd_untrunc g6)
          have hcl : ∀ q, k0 ≤ q → r'.act q = none := by
            intro q h; induction h with
            | refl => exact hk0
            | step _ ih => exact hv'.closed _ ih
          rw [hcl q g7] at g8; cases g8
    · left
      have h4 : r'.ext (k0 - 1) = some .terminate := by unfold Run.ext; rw [h2]; exact h3
      have h5 := history_succ r' (k0 - 1)
      rw [show k0 - 1 + 1 = k0 by omega, h4] at h5
      rw [h5]; simp
  · split at hb <;> cases hb

/-- 인스턴스 하나를 함께 쓸 때의 바깥 -/
theorem hostM_conc (hx : M.xs0 = []) (hs : ¬ M.sep) {w : Jeongbon.World Ev} (h : ConcHost S w) : HostM M w := by
  intro hi ev hal
  rcases h hi ev hal with ⟨h1, h2⟩ | ⟨t, i, nm, args, h1, h2, h3, h4⟩ | h1
  · exact .inl ⟨by rw [hx]; exact h1, h2⟩
  · exact .inr (.inr (.inl ⟨t, i, nm, args, h1, h2, h3, h4, fun h => absurd h hs, fun h => absurd h hs⟩))
  · exact .inr (.inr (.inr h1))

theorem hostM_inst {mt : memtype} (hx : M.xs0 = [.mem mt]) (hs : M.sep) {w : Jeongbon.World Ev} (h : InstHost S mt M.cap w) : HostM M w := by
  intro hi ev hal
  rcases h hi ev hal with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨t, i, nm, args, h1, h2, h3, h4, h5, h6⟩ | h1
  · exact .inl ⟨by rw [hx]; exact h1, h2⟩
  · exact .inr (.inl ⟨hs, h1, h2, h3⟩)
  · exact .inr (.inr (.inl ⟨t, i, nm, args, h1, h2, h3, h4, fun _ => h5, fun _ => h6⟩))
  · exact .inr (.inr (.inr h1))

end

/-- **여러 스레드 표준 명세의 최종 정리** -/
theorem verified_conc {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {S : ConcSpec} {build : Build} {U : Type} [RA U]
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt)
    (hM : ∀ I, ∃ M : ConcMod I m S U, M.xs0 = [] ∧ ¬ M.sep) : Wasm.Verified b (concSpec S build) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P, hx0, hns⟩ := hM I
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
    have h1 := hostM_conc P hx0 hns (he _ (List.mem_cons_self ..))
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := he _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [concSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact always_conc P h1 h2
    · exact noDiverge_conc P h1 h2 h3
    · exact answered_conc P h1 h2

/-- **스레드마다 인스턴스를 만드는 모듈의 최종 정리** -/
theorem verified_inst {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {S : ConcSpec} {mm : memtype} {build : Build} {cap : Option Nat} {U : Type} [RA U]
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt)
    (hM : ∀ I, ∃ M : ConcMod I m S U, M.xs0 = [.mem mm] ∧ M.sep ∧ M.cap = cap) : Wasm.Verified b (instSpec S mm build cap) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P, hx0, hns, rfl⟩ := hM I
  refine ⟨⟨m, hB⟩, fun m' hm => ?_⟩
  obtain rfl := hu m' hm
  refine ⟨⟨_, hv.2⟩, ⟨⟨⟨0, S.depth + 1, .weak⟩, quietWorld⟩, ?_, observe_idle _ _⟩, ?_⟩
  · intro a ha
    simp only [instSpec, concSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · intro h ev hal; exact hal.elim
    · exact Nat.lt_succ_self S.depth
    · intro h; cases h
  · intro e he c hc
    have h1 := hostM_inst P hx0 hns (he _ (List.mem_cons_self ..))
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := he _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [instSpec, concSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact always_conc P h1 h2
    · exact noDiverge_conc P h1 h2 h3
    · exact answered_conc P h1 h2

end Jeongbon.Logic.Conc
