import Jeongbon.Logic.Run
import Jeongbon.Trusted.Vocab

/-!
# 조립: 스레드 안전에서 명세의 안전성 주장으로 (무신뢰, design.md 8.6, 뼈대 1단계)

- `beh_prefix`: 결말의 유한한 앞부분은 어떤 시각까지의 기록의 앞부분이다(그 시각까지 스텝이 모두 있다).
- `valid_si`: 올바른 SC 실행에서는 시각마다(끝난 뒤 포함) 상태 해석이 선다.
- `always_of_set`: 스텝에 닫힌 집합으로 모든 주인이 안전하고, 상태 해석에서 기록의 술어 `Q`를 읽을 수 있으면
  `Always Q`가 성립한다. SC-DRF 정리로 레이스 없음을 SC 실행으로 옮긴다.
- `observe_idle`: 아무것도 허락하지 않는 바깥에서도 관측이 하나 있다(`Verified`의 "관측이 비지 않음").
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-! ## 실행의 기록 -/

/-- 가장 작은 증인 -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hc : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hpm⟩ := hc; exact ih m hm hpm
    · exact ⟨n, hn, fun m hm hpm => hc ⟨m, hm, hpm⟩⟩

section hist

variable {S : Sem} (r : Run S)

theorem history_succ (i : Nat) : r.history (i + 1) = r.history i ++ (r.ext i).toList := by
  simp only [Run.history, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  cases r.ext i <;> simp

theorem history_mono {i j : Nat} (h : i ≤ j) : r.history i <+: r.history j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [history_succ]; exact ih.trans (List.prefix_append _ _)

theorem history_len_succ (i : Nat) :
    (r.history (i + 1)).length = (r.history i).length + (if (r.ext i).isSome then 1 else 0) := by
  rw [history_succ]; cases r.ext i <;> simp

theorem history_stable (hc : ∀ i, r.act i = none → r.act (i + 1) = none) {k n : Nat}
    (hk : r.act k = none) (hkn : k ≤ n) : r.history n = r.history k := by
  induction hkn with
  | refl => rfl
  | @step n hle ih =>
    have hn : r.act n = none := by
      clear ih
      induction hle with
      | refl => exact hk
      | step _ ih => exact hc _ ih
    rw [history_succ, ih]
    simp [Run.ext, hn]

/-- 기록이 끝없이 길어지면 길이 `k`인 자리마다 사건이 있다 -/
theorem exists_pos (hne : ¬ ∃ N, ∀ i, N ≤ i → r.ext i = none) (k : Nat) :
    ∃ q, (r.ext q).isSome ∧ (r.history q).length = k := by
  have unb : ∀ k, ∃ q, k < (r.history q).length := by
    intro k
    induction k with
    | zero =>
      obtain ⟨i, -, hi⟩ : ∃ i, 0 ≤ i ∧ r.ext i ≠ none := by
        refine Classical.byContradiction fun hc => hne ⟨0, fun i h => ?_⟩
        exact Classical.byContradiction fun hi => hc ⟨i, h, hi⟩
      refine ⟨i + 1, ?_⟩
      rw [history_len_succ]; cases h : r.ext i <;> simp_all
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨i, hiq, hi⟩ : ∃ i, q ≤ i ∧ r.ext i ≠ none := by
        refine Classical.byContradiction fun hc => hne ⟨q, fun i h => ?_⟩
        exact Classical.byContradiction fun hi => hc ⟨i, h, hi⟩
      refine ⟨i + 1, ?_⟩
      rw [history_len_succ]
      have := (history_mono r hiq).length_le
      cases h : r.ext i <;> simp_all; omega
  obtain ⟨q1, h1, hmin'⟩ := exists_least (unb k)
  have hq1 : q1 ≠ 0 := by
    intro h0; rw [h0] at h1; simp [Run.history] at h1
  have hmin : ¬ k < (r.history (q1 - 1)).length := hmin' _ (by omega)
  have hs := history_len_succ r (q1 - 1)
  rw [show q1 - 1 + 1 = q1 by omega] at hs
  refine ⟨q1 - 1, ?_, ?_⟩
  · cases h : r.ext (q1 - 1) <;> simp_all <;> omega
  · cases h : r.ext (q1 - 1) <;> simp_all <;> omega

/-- 결말의 유한한 앞부분은 스텝이 모두 있는 어떤 시각까지의 기록의 앞부분이다. -/
theorem beh_prefix (hc : ∀ i, r.act i = none → r.act (i + 1) = none) {t : List S.Ev}
    (h : r.behavior.Prefix t) : ∃ k, (∀ j, j < k → (r.act j).isSome) ∧ t <+: r.history k := by
  classical
  unfold Run.behavior at h
  split at h
  · rename_i hE
    have hex : ∃ n, r.act n = none := hE
    obtain ⟨k0, hk0, hmin⟩ := exists_least hex
    have hle : k0 ≤ Classical.choose hE :=
      Nat.le_of_not_lt fun hlt => hmin _ hlt (Classical.choose_spec hE)
    refine ⟨k0, fun j hj => ?_, ?_⟩
    · have := hmin j hj
      cases hh : r.act j <;> simp_all
    · simp only [Behavior.Prefix] at h
      rwa [history_stable r hc hk0 hle] at h
  · rename_i hE
    have hall : ∀ j, (r.act j).isSome := by
      intro j; cases hh : r.act j
      · exact absurd ⟨j, hh⟩ hE
      · rfl
    split at h
    · rename_i hS
      exact ⟨_, fun j _ => hall j, h⟩
    · rename_i hS
      obtain ⟨n, rfl⟩ := h
      have hp : ∀ k, ∃ q, (r.ext q).isSome ∧ (r.history q).length = k := exists_pos r hS
      have hpos : ∀ k, (r.ext (r.pos k)).isSome ∧ (r.history (r.pos k)).length = k := by
        intro k
        have := hp k
        simp only [Run.pos, this, dite_true]
        exact Classical.choose_spec this
      have hlt : ∀ k l, k < l → r.pos k < r.pos l := by
        intro k l hkl
        refine Classical.byContradiction fun hc => ?_
        have := (history_mono r (Nat.le_of_not_lt hc)).length_le
        rw [(hpos k).2, (hpos l).2] at this; omega
      refine ⟨r.pos n, fun j _ => hall j, ?_⟩
      have heq : (List.range n).map (fun k => (r.ext (r.pos k)).getD default) = r.history (r.pos n) := by
        apply List.ext_getElem
        · simp [(hpos n).2]
        · intro k hk1 hk2
          simp only [List.length_map, List.length_range] at hk1
          have hpre := history_mono r (hlt k n hk1)
          have hs := history_succ r (r.pos k)
          obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp (hpos k).1
          rw [hev] at hs
          have hk3 : k < (r.history (r.pos k + 1)).length := by
            rw [hs]; simp [(hpos k).2]
          rw [List.getElem_map, List.getElem_range, ← hpre.getElem hk3]
          simp only [hs, Option.toList_some, hev, Option.getD_some]
          rw [List.getElem_append_right (by simp [(hpos k).2])]
          simp [(hpos k).2]
      rw [heq]
      exact List.prefix_refl _

end hist

/-! ## 올바른 SC 실행의 상태 해석 -/

section

variable {I : Impl} {e : Env (sem I)} {Res : Type}
  {SI : (Nat → Option (Actor × WAct)) → (Nat → Cfg) → Nat → (Option Nat → Res) → Prop}

theorem queues_of_valid {m : module} {r : Run (sem I)} {w : Relaxed.HB} (hv : r.Valid m e w) (n : Nat) :
    QueuesOk (trunc r.act n) n := by
  intro rg k
  obtain ⟨hcons, _⟩ := hv.consistent
  obtain ⟨mm, hmm, hpass⟩ := ((hcons rg).1 k).1 n
  obtain ⟨rest, hrest⟩ := prefix_add (trace r.act) n (mm - n)
  refine ⟨(rest.filter fun e => ((suspAt rg e).bind (suspension k)).isSome), ?_⟩
  unfold suspensions at hpass ⊢
  rw [prefix_trunc, ← List.filter_append, ← hrest, show n + (mm - n) = mm by omega]
  exact hpass

theorem history_run (r : Run (sem I)) (k : Nat) : history r.act k = r.history k := rfl

/-- 올바른 SC 실행에서는 스텝이 모두 있는 시각마다(끝난 뒤 포함) 상태 해석이 선다. -/
theorem valid_si {m : module} {rs0 : Option Nat → Res} {P : Option Nat → List Activation → Res → Prop}
    (hP : SafeSet e SI P)
    (h0 : ∀ cfg : Nat → Cfg, cfg 0 = Cfg.init m → SI (fun _ => none) cfg 0 rs0)
    (hi : ∀ u, P u (stk u (Cfg.init m)) (rs0 u))
    {r : Run (sem I)} {w : Relaxed.HB} (hv : r.Valid m e w) (hsc : SC r.act) :
    ∀ k, (∀ j, j < k → (r.act j).isSome) →
      ∃ rs, SI (trunc r.act k) r.cfg k rs ∧ ∀ u, P u (stk u (r.cfg k)) (rs u) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rs0, by rw [trunc_zero (acts := r.act)]; exact h0 r.cfg hv.start, fun u => by rw [hv.start]; exact hi u⟩
  | succ k ih =>
    intro hall
    obtain ⟨rs, hsi, hp⟩ := ih (fun j hj => hall j (by omega))
    obtain ⟨⟨α, x⟩, hak⟩ : ∃ y : Actor × WAct, r.act k = some y :=
      Option.isSome_iff_exists.mp (hall k (by omega))
    have hst : WStep I e.engine (r.cfg k) α x (r.cfg (k + 1)) := hv.steps k α x hak
    have hhost : HostOk e (trunc r.act k) k α x := by
      intro h hh; subst hh
      obtain ⟨ev, hev, hal⟩ := hv.host k h x hak
      exact ⟨ev, hev, by rw [history_trunc (acts := r.act) (Nat.le_refl k)]; exact hal⟩
    obtain ⟨-, hcont⟩ := hP _ _ _ (hp (owner α x)) (trunc r.act k) r.cfg k rs hsi rfl rfl α x
      (r.cfg (k + 1)) hst rfl hhost
    rw [trunc_snoc (acts := r.act) hak] at hcont
    obtain ⟨r', hsi', hp'⟩ := hcont (scAt_trunc (hsc k)) (queues_of_valid hv (k + 1))
    rw [show @upd Cfg r.cfg (k + 1) (r.cfg (k + 1)) = r.cfg from upd_self (α := Cfg) r.cfg (k + 1)] at hsi'
    refine ⟨setR rs (owner α x) r', hsi', fun u => ?_⟩
    by_cases hu : u = owner α x
    · subst hu; simp only [setR, ite_true]; exact hp'
    · simp only [setR, hu, ite_false]
      rw [stk_local hst u (Ne.symm hu)]
      exact hp u

/-- **조립 정리(안전성)**: 스텝에 닫힌 집합으로 모든 주인이 안전하고, 상태 해석에서 기록의 술어 `Q`(앞부분에
닫힘)를 읽을 수 있으면, 가능한 모든 관측에서 `Q`가 성립한다. -/
theorem always_of_set {m : module} {rs0 : Option Nat → Res} {P : Option Nat → List Activation → Res → Prop}
    {Q : List Ev → Prop}
    (hP : SafeSet e SI P)
    (h0 : ∀ cfg : Nat → Cfg, cfg 0 = Cfg.init m → SI (fun _ => none) cfg 0 rs0)
    (hi : ∀ u, P u (stk u (Cfg.init m)) (rs0 u))
    (hQ : ∀ acts cfg n rs, SI acts cfg n rs → Q (history acts n))
    (hpre : ∀ l t, Q l → t <+: l → Q t) :
    Always (S := sem I) Q (observe (sem I) m e) := by
  have hrf : ∀ acts cfg n, ScPrefix acts I m e cfg n → RaceFree acts := by
    intro acts cfg n hp
    exact (adequacy h0 (fun u => safe_of_set hP n u _ _ (hi u)) hp (Nat.le_refl n)).1
  intro o ⟨r, w, hv, ho⟩ t ht
  subst ho
  obtain ⟨r', w', hv', hsc, hobs⟩ := scDrf I m e hrf r w hv
  rw [← hobs] at ht
  obtain ⟨k, hk, hpk⟩ := beh_prefix r' hv'.closed ht
  obtain ⟨rs, hsi, -⟩ := valid_si hP h0 hi hv' hsc k hk
  have hq := hQ _ _ _ _ hsi
  rw [history_trunc (acts := r'.act) (Nat.le_refl k), history_run] at hq
  exact hpre _ _ hq hpk

/-- **조립 정리(끝남)**: 상태 해석이 시각마다 서는 끝없는 실행에서 외부 사건이 끊이지 않으면, 어떤 관측도 혼자 영원히 돌지 않는다. -/
theorem noDiverge_of_set {m : module} {rs0 : Option Nat → Res} {P : Option Nat → List Activation → Res → Prop}
    (hP : SafeSet e SI P)
    (h0 : ∀ cfg : Nat → Cfg, cfg 0 = Cfg.init m → SI (fun _ => none) cfg 0 rs0)
    (hi : ∀ u, P u (stk u (Cfg.init m)) (rs0 u))
    (hD : ∀ r : Run (sem I),
      (∀ i α x, r.act i = some (α, x) → WStep I e.engine (r.cfg i) α x (r.cfg (i + 1))) →
      (∀ i h x, r.act i = some (.host h, x) → ∃ ev, x.ev = some ev) →
      (∀ k, ∃ acts rs, SI acts r.cfg k rs) → (∀ i, (r.act i).isSome) →
      ¬ ∃ N, ∀ i, N ≤ i → r.ext i = none) :
    NoDiverge (S := sem I) (observe (sem I) m e) := by
  have hrf : ∀ acts cfg n, ScPrefix acts I m e cfg n → RaceFree acts := by
    intro acts cfg n hp
    exact (adequacy h0 (fun u => safe_of_set hP n u _ _ (hi u)) hp (Nat.le_refl n)).1
  intro o ⟨r, w, hv, ho⟩ t ht
  subst ho
  obtain ⟨r', w', hv', hsc, hobs⟩ := scDrf I m e hrf r w hv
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
      refine hD r' (fun i α x h => hv'.steps i α x h) (fun i h x hx => ?_) (fun k => ?_) hall hS
      · obtain ⟨ev, hev, -⟩ := hv'.host i h x hx; exact ⟨ev, hev⟩
      · obtain ⟨rs, hsi, -⟩ := valid_si hP h0 hi hv' hsc k (fun j _ => hall j)
        exact ⟨_, rs, hsi⟩
    · cases ht

end

/-! ## 관측이 비지 않음 -/

/-- 아무것도 허락하지 않는 바깥 -/
def quietWorld : World Ev := ⟨fun _ _ => False, fun _ => True⟩

def emptyHB : Relaxed.HB := ⟨fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h⟩

theorem init_no_thread_step {I : Impl} {eb : EngineBounds} (m : module) (t : Nat) (x : WAct) (c' : Cfg) :
    ¬ WStep I eb (Cfg.init m) (.thread t) x c' := by
  intro h
  cases h <;> simp_all [Cfg.init]

/-- 아무 스텝도 없는 실행 -/
def idleRun (I : Impl) (m : module) : Run (sem I) := ⟨fun _ => Cfg.init m, fun _ => none⟩

/-- 아무것도 허락하지 않는 바깥에서 모듈은 아무 스텝 없이 끝나는 관측 하나를 갖는다. -/
theorem observe_idle {I : Impl} (m : module) (eb : EngineBounds) :
    ∃ o, observe (sem I) m ⟨eb, quietWorld⟩ o := by
  have hact : ∀ n, (idleRun I m).act n = none := fun _ => rfl
  have htr : trace (idleRun I m).act = fun _ => none := by funext n; rfl
  refine ⟨(idleRun I m).obs emptyHB, idleRun I m, emptyHB, ?_, rfl⟩
  refine ⟨rfl, (fun _ _ => rfl), (fun _ _ _ h => by simp [hact] at h), (fun _ _ _ h => by simp [hact] at h),
    ?_, ?_, (fun _ _ h => by simp [hact] at h), ?_, (fun h => absurd ⟨0, rfl⟩ h), trivial⟩
  · refine ⟨fun rg => ⟨fun i => ⟨fun n => ⟨n, Nat.le_refl n, ?_⟩, fun n e e' he _ _ => ?_⟩, ?_, ?_⟩,
      (fun _ _ _ _ _ h => by simp [hact] at h), (fun _ _ h => ?_), (fun _ _ _ _ _ _ h => by simp [hact] at h)⟩
    · have : suspensions (trace (idleRun I m).act) rg i n = [] := by simp [suspensions, Trace.prefix, htr]
      rw [this]; exact .nil []
    · simp [suspensions, Trace.prefix, htr] at he
    · intro eR h; obtain ⟨⟨n, hn⟩, _⟩ := h; rw [htr] at hn; cases hn
    · intro eI _ h; obtain ⟨n, hn⟩ := h; rw [htr] at hn; cases hn
    · obtain ⟨⟨n, hn⟩, _⟩ := h; rw [htr] at hn; cases hn
  · intro i j h
    have hn : ∀ a b, ¬ ((sem I).mem.hb (idleRun I m).act emptyHB a b ∨ (sem I).mem.sc (idleRun I m).act emptyHB a b) := by
      rintro a b (⟨h, -⟩ | ⟨-, ⟨_, h, -⟩, -⟩) <;> (rw [hact] at h; cases h)
    cases h with
    | single h => exact absurd h (hn _ _)
    | tail _ h => exact absurd h (hn _ _)
  · intro n _ hk
    left
    intro t ⟨_, x, c', hs⟩
    cases n with
    | zero => exact init_no_thread_step m t x c' hs
    | succ n => exact absurd (hact 0) (hk 0 (by omega))

end Jeongbon.Logic.Conc
