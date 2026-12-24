import Jeongbon.Logic.Conc

/-!
# 실행 하나를 따라가는 자원 열 (무신뢰, design.md 8.6·8.7)

`Safe u k`는 단계 수마다 따로 자원을 고르므로, 끝없는 실행 하나를 따라 시각마다 이어지는 자원을
얻으려면 불변식꼴 안전이 필요하다.

- `SafeSet P`: 주인·스택·자원의 집합 `P`가 스텝에 닫혀 있다(`Safe`의 스텝 조건을 `P`로 되돌림).
- `safe_of_set`: `P`에 들면 모든 `k`에 대해 `Safe`다(그래서 조립 정리도 그대로 쓴다).
- `run_res`: 끝없는 SC 실행(`ScRun`)에서, 시각마다 자원 `rsq k`가 있어 `SI`가 서고 모든 주인이 `P`에
  들며, 스텝 `k`는 그 주인의 자원만 바꾼다. 8.7의 관측(`hold`, `pend`, 척도)은 이 열에서 읽는다.
  다른 주인의 자원이 그대로라는 것이 8.7의 `holdStab`(쥔 의무는 쥔 스레드의 스텝으로만 옮겨짐)이다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-- 끝없는 SC 실행 -/
structure ScRun (acts : Nat → Option (Actor × WAct)) (I : Impl) (m : module) (e : Env (sem I))
    (cfg : Nat → Cfg) : Prop where
  start : cfg 0 = Cfg.init m
  steps : ∀ i, ∃ a x, acts i = some (a, x) ∧ WStep I e.engine (cfg i) a x (cfg (i + 1))
  host : ∀ i h x, acts i = some (.host h, x) →
    ∃ ev, x.ev = some ev ∧ e.world.allows ((List.range i).filterMap fun j => (acts j).bind (·.2.ev)) ev
  sc : ∀ i, ScAt acts i
  queues : ∀ N, QueuesOk acts N

section

variable {I : Impl} (e : Env (sem I)) {Res : Type}
  (SI : (Nat → Option (Actor × WAct)) → (Nat → Cfg) → Nat → (Option Nat → Res) → Prop)

/-- 스텝에 닫힌 집합 -/
def SafeSet (P : Option Nat → List Activation → Res → Prop) : Prop :=
  ∀ u ws r, P u ws r → ∀ acts cfg n rs, SI acts cfg n rs → rs u = r → stk u (cfg n) = ws →
    ∀ α x c', WStep I e.engine (cfg n) α x c' → owner α x = u → HostOk e acts n α x →
      NoRaceAt (upd acts n (some (α, x))) n ∧
      (ScAt (upd acts n (some (α, x))) n → QueuesOk (upd acts n (some (α, x))) (n + 1) →
        ∃ r', SI (upd acts n (some (α, x))) (upd cfg (n + 1) c') (n + 1) (setR rs u r') ∧
          P u (stk u c') r')

variable {e SI}

theorem safe_of_set {P : Option Nat → List Activation → Res → Prop} (hP : SafeSet e SI P) :
    ∀ k u ws r, P u ws r → Safe e SI u k ws r := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro u ws r hp acts cfg n rs hs hr hw α x c' hst ho hh
    obtain ⟨h1, h2⟩ := hP u ws r hp acts cfg n rs hs hr hw α x c' hst ho hh
    refine ⟨h1, fun hsc hq => ?_⟩
    obtain ⟨r', h3, h4⟩ := h2 hsc hq
    exact ⟨r', h3, ih u _ r' h4⟩

/-- **실행을 따라가는 자원 열** -/
theorem run_res {m : module} {rs0 : Option Nat → Res} {P : Option Nat → List Activation → Res → Prop}
    (hP : SafeSet e SI P)
    (h0 : ∀ cfg : Nat → Cfg, cfg 0 = Cfg.init m → SI (fun _ => none) cfg 0 rs0)
    (hi : ∀ u, P u (stk u (Cfg.init m)) (rs0 u))
    {acts : Nat → Option (Actor × WAct)} {cfg : Nat → Cfg} (hr : ScRun acts I m e cfg) :
    ∃ rsq : Nat → Option Nat → Res, rsq 0 = rs0 ∧ ∀ k,
      SI (trunc acts k) cfg k (rsq k) ∧ (∀ u, P u (stk u (cfg k)) (rsq k u)) ∧
      ∀ α x, acts k = some (α, x) → ∀ u, u ≠ owner α x → rsq (k + 1) u = rsq k u := by
  let Good : Nat → (Option Nat → Res) → Prop := fun k rs =>
    SI (trunc acts k) cfg k rs ∧ ∀ u, P u (stk u (cfg k)) (rs u)
  have next : ∀ k rs, Good k rs → ∃ rs', Good (k + 1) rs' ∧
      ∀ α x, acts k = some (α, x) → ∀ u, u ≠ owner α x → rs' u = rs u := by
    intro k rs ⟨hsi, hp⟩
    obtain ⟨α, x, hak, hst⟩ := hr.steps k
    have hhost : HostOk e (trunc acts k) k α x := by
      intro h hh; subst hh
      obtain ⟨ev, hev, hal⟩ := hr.host k h x hak
      exact ⟨ev, hev, by rw [history_trunc (Nat.le_refl k)]; exact hal⟩
    obtain ⟨-, hcont⟩ := hP _ _ _ (hp (owner α x)) (trunc acts k) cfg k rs hsi rfl rfl α x (cfg (k + 1))
      hst rfl hhost
    rw [trunc_snoc hak] at hcont
    obtain ⟨r', hsi', hp'⟩ := hcont (scAt_trunc (hr.sc k)) (queues_trunc (hr.queues (k + 1)) (Nat.le_refl _))
    rw [upd_self] at hsi'
    refine ⟨setR rs (owner α x) r', ⟨hsi', fun u => ?_⟩, fun α' x' hak' u hu => ?_⟩
    · by_cases hu : u = owner α x
      · subst hu; simp only [setR, ite_true]; exact hp'
      · simp only [setR, hu, ite_false]
        rw [stk_local hst u (Ne.symm hu)]
        exact hp u
    · rw [hak] at hak'; cases hak'
      simp only [setR, hu, ite_false]
  let st : (k : Nat) → { rs // Good k rs } → { rs // Good (k + 1) rs } :=
    fun k p => ⟨Classical.choose (next k p.1 p.2), (Classical.choose_spec (next k p.1 p.2)).1⟩
  let g : (k : Nat) → { rs // Good k rs } := fun k =>
    Nat.rec ⟨rs0, by
      refine ⟨by rw [show trunc acts 0 = fun _ => none from funext fun _ => rfl]; exact h0 cfg hr.start,
        fun u => by rw [hr.start]; exact hi u⟩⟩ (fun k p => st k p) k
  refine ⟨fun k => (g k).1, rfl, fun k => ⟨(g k).2.1, (g k).2.2, ?_⟩⟩
  exact (Classical.choose_spec (next k (g k).1 (g k).2)).2

end

end Jeongbon.Logic.Conc
