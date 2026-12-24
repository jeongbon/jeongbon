import Jeongbon.Logic.Shape

/-!
# 분해 정리 (무신뢰, design.md 8.8)

명령 목록 `A ++ B`에서 첫 값 아닌 명령이 `A` 안에 있고 trap이나 `throw_ref`가 아니면,
`A ++ B`의 스텝은 `A`의 스텝 뒤에 `B`를 그대로 붙인 것이다. 순차 규칙의 바탕이다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 모든 원소가 값 -/
def AllVal (l : List instr) : Prop := ∀ v ∈ l, isValI v = true

theorem allVal_append {a b : List instr} : AllVal (a ++ b) ↔ AllVal a ∧ AllVal b := by
  simp [AllVal, or_imp, forall_and]

theorem allVal_map (vs : List val) : AllVal (vs.map val.to_instr) := by
  simp [AllVal]

/-- 값이 아닌 명령이 있다 -/
def HasNV (l : List instr) : Prop :=
  ∃ vs i r, l = vs ++ i :: r ∧ AllVal vs ∧ isValI i = false

/-- 첫 값 아닌 명령이 바깥으로 퍼지는 것(trap, `throw_ref`)이 아니다 -/
def Active (A : List instr) : Prop :=
  ∃ vs j r, A = vs ++ j :: r ∧ AllVal vs ∧ isValI j = false ∧ j ≠ .TRAP ∧ j ≠ .THROW_REF

/-- 첫 값 아닌 명령의 자리는 하나다. -/
theorem first_nv {vs ws : List instr} {i j : instr} {t u : List instr}
    (hv : AllVal vs) (hw : AllVal ws) (hi : isValI i = false) (hj : isValI j = false)
    (h : vs ++ i :: t = ws ++ j :: u) : vs = ws ∧ i = j ∧ t = u := by
  induction vs generalizing ws with
  | nil =>
    cases ws with
    | nil => simp at h; exact ⟨rfl, h.1, h.2⟩
    | cons w ws =>
      simp at h; obtain ⟨h1, -⟩ := h; subst h1
      simp_all [AllVal]
  | cons v vs ih =>
    cases ws with
    | nil =>
      simp at h; obtain ⟨h1, -⟩ := h; subst h1
      simp_all [AllVal]
    | cons w ws =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (fun x hx => hv x (by simp [hx])) (fun x hx => hw x (by simp [hx])) h
      exact ⟨by rw [this.1], this.2⟩

theorem hasNV_of_shape {l : List instr} (h : RedexShape l) : HasNV l := by
  rcases h with ⟨vs, i, rfl, hv, hi⟩ | ⟨vs, r, rfl, hv, ⟨r', rfl⟩ | ⟨a, r', rfl⟩⟩
  · exact ⟨vs, i, [], rfl, hv, hi⟩
  · exact ⟨vs, .TRAP, r', rfl, hv, rfl⟩
  · refine ⟨vs ++ [.«REF.EXN_ADDR» a], .THROW_REF, r', by simp, ?_, rfl⟩
    exact allVal_append.mpr ⟨hv, by simp [AllVal, isValI]⟩

/-- 기본 규칙의 왼쪽이 `A ++ B`이고 `A`가 활성이면 `B`는 비어 있다. -/
theorem base_app {A B : List instr} (hs : RedexShape (A ++ B)) (ha : Active A) : B = [] := by
  obtain ⟨ws, j, r, rfl, hw, hj, hT, hR⟩ := ha
  rcases hs with ⟨vs, i, h, hv, hi⟩ | ⟨vs, r0, h, hv, ⟨r', rfl⟩ | ⟨a, r', rfl⟩⟩
  · have h' : ws ++ j :: (r ++ B) = vs ++ i :: [] := by simpa using h
    obtain ⟨-, -, h3⟩ := first_nv hw hv hj hi h'
    exact (List.append_eq_nil_iff.mp h3).2
  · have h' : ws ++ j :: (r ++ B) = vs ++ .TRAP :: r' := by simpa using h
    obtain ⟨-, h2, -⟩ := first_nv hw hv hj rfl h'
    exact absurd h2 hT
  · have h' : ws ++ j :: (r ++ B) = (vs ++ [.«REF.EXN_ADDR» a]) ++ .THROW_REF :: r' := by
      simpa using h
    have hv' : AllVal (vs ++ [.«REF.EXN_ADDR» a]) :=
      allVal_append.mpr ⟨hv, by simp [AllVal, isValI]⟩
    obtain ⟨-, h2, -⟩ := first_nv hw hv' hj rfl h'
    exact absurd h2 hR

theorem shape_vals2 (vs : List val) (a i : instr) (ha : isValI a = true) (hi : isValI i = false) :
    RedexShape (List.append (vs.map val.to_instr) [a, i]) :=
  Or.inl ⟨vs.map val.to_instr ++ [a], i, by simp, by
    intro v hv; simp at hv; rcases hv with ⟨b, -, rfl⟩ | rfl
    · simp
    · exact ha, hi⟩

theorem wf_sub {l a b : List instr} (h : ∀ v ∈ l, instr.wf v) (e : l = a ++ b) :
    (∀ v ∈ a, instr.wf v) ∧ (∀ v ∈ b, instr.wf v) := by
  subst e; exact ⟨fun v hv => h v (by simp [hv]), fun v hv => h v (by simp [hv])⟩

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 명령 목록 문맥 규칙 하나를 벗긴 것 -/
inductive CtxtInstrs (z z' : state) (l l' : List instr) : Prop where
  | mk (vals : List val) (is is1 is' : List instr)
    (hl : l = vals.map val.to_instr ++ (is ++ is1))
    (hl' : l' = vals.map val.to_instr ++ (is' ++ is1))
    (ne : vals ≠ [] ∨ is1 ≠ [])
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (his : ∀ v ∈ is, instr.wf v)
    (his1 : ∀ v ∈ is1, instr.wf v) (hz' : state.wf z') (his' : ∀ v ∈ is', instr.wf v)
    (step : Step (.«%;%» z is) (.«%;%» z' is'))

set_option maxHeartbeats 8000000 in
/-- 스텝 하나는 왼쪽이 redex 모양인 규칙이거나, 명령 목록 문맥 규칙이다. -/
theorem step_cls {c c' : config} (h : Step c c') :
    ∀ z l z' l', c = .«%;%» z l → c' = .«%;%» z' l' →
      RedexShape l ∨ CtxtInstrs z z' l l' := by
  cases h <;> intro z l z' l' hc hc' <;> (injection hc with h1 h2) <;> (try injection hc' with h3 h4) <;>
    (try subst h1) <;> (try subst h2) <;> (try subst h3) <;> (try subst h4)
  case «ctxt-instrs» hz hv his his1 hz' his' hs hne =>
    right
    exact ⟨_, _, _, _, rfl, rfl, by simpa using hne, hz, hv, his, his1, hz', his', hs⟩
  all_goals left
  all_goals first
    | exact pure_shape ‹_›
    | exact read_shape ‹_›
    | skip
  all_goals
    (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def,
      ite_some_none_eq_some] at *) <;>
    (try subst_vars) <;> first
    | exact shape_one _ rfl
    | exact shape2 _ _ (by first | rfl | simp) rfl
    | exact shape3 _ _ _ (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape4 _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape5 _ _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp)
        (by first | rfl | simp) rfl
    | exact shape6 _ _ _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp)
        (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape_snoc _ _ (by simp) rfl
    | exact shape_vals2 _ _ _ rfl rfl
    | exact Or.inr ⟨_, _, rfl, by simp, Or.inl ⟨_, rfl⟩⟩
    | exact Or.inr ⟨_, _, rfl, by simp, Or.inr ⟨_, _, rfl⟩⟩
    | skip

theorem ctxt_len {vals : List val} {is is1 l : List instr}
    (hl : l = vals.map val.to_instr ++ (is ++ is1)) (ne : vals ≠ [] ∨ is1 ≠ []) :
    is.length < l.length := by
  subst hl
  simp only [List.length_append, List.length_map]
  rcases ne with h | h
  · have : 0 < vals.length := by cases vals <;> simp_all
    omega
  · have : 0 < is1.length := by cases is1 <;> simp_all
    omega

/-- 스텝을 밟는 명령 목록에는 값 아닌 명령이 있다. -/
theorem hasNV_of_step {z z' : state} {l l' : List instr}
    (h : Step (.«%;%» z l) (.«%;%» z' l')) : HasNV l := by
  rcases step_cls h z l z' l' rfl rfl with hs | ⟨vals, is, is1, is', hl, -, ne, -, -, -, -, -, -, hst⟩
  · exact hasNV_of_shape hs
  · have := ctxt_len hl ne
    obtain ⟨P, i, R, rfl, hP, hi⟩ := hasNV_of_step hst
    exact ⟨vals.map val.to_instr ++ P, i, R ++ is1, by subst hl; simp,
      allVal_append.mpr ⟨allVal_map _, hP⟩, hi⟩
termination_by l.length

/-- 값들을 앞에 붙인 문맥에서의 스텝 (값이 없으면 그대로) -/
theorem step_ctxt {z z' : state} {vals : List val} {is is1 is' : List instr}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (his : ∀ v ∈ is, instr.wf v)
    (his1 : ∀ v ∈ is1, instr.wf v) (hz' : state.wf z') (his' : ∀ v ∈ is', instr.wf v)
    (h : Step (.«%;%» z is) (.«%;%» z' is')) :
    Step (.«%;%» z (vals.map val.to_instr ++ (is ++ is1)))
      (.«%;%» z' (vals.map val.to_instr ++ (is' ++ is1))) := by
  by_cases hn : vals = [] ∧ is1 = []
  · obtain ⟨rfl, rfl⟩ := hn; simpa using h
  · have hne : (decide (vals ≠ []) || decide (is1 ≠ [])) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases Classical.em (vals = []) with h1 | h1
      · exact Or.inr (fun h2 => hn ⟨h1, h2⟩)
      · exact Or.inl h1
    exact Step.«ctxt-instrs» hz hvals his his1 hz' his' h hne

theorem step_app_n (n : Nat) : ∀ {z z' : state} {A B l' : List instr},
    A.length + B.length ≤ n → Step (.«%;%» z (A ++ B)) (.«%;%» z' l') → Active A →
    ∃ A', Step (.«%;%» z A) (.«%;%» z' A') ∧ l' = A' ++ B := by
  induction n with
  | zero =>
    intro z z' A B l' hn h ha
    obtain ⟨ws, j, r, rfl, -⟩ := ha
    simp at hn
  | succ n ih =>
  intro z z' A B l' hn h ha
  rcases step_cls h z (A ++ B) z' l' rfl rfl with hs |
    ⟨vals, is, is1, is', hl, hl', ne, hz, hvals, his, his1, hz', his', hst⟩
  · have := base_app hs ha
    subst this
    exact ⟨l', by simpa using h, by simp⟩
  · have hlt := ctxt_len hl ne
    obtain ⟨P, i, R, rfl, hP, hi⟩ := hasNV_of_step hst
    obtain ⟨ws, j, r, rfl, hw, hj, hT, hR⟩ := ha
    have e : ws ++ j :: (r ++ B) = (vals.map val.to_instr ++ P) ++ i :: (R ++ is1) := by
      simpa using hl
    obtain ⟨rfl, rfl, e2⟩ := first_nv hw (allVal_append.mpr ⟨allVal_map _, hP⟩) hj hi e
    subst hl'
    rcases List.append_eq_append_iff.mp e2 with ⟨X, rfl, rfl⟩ | ⟨X, rfl, rfl⟩
    · -- 경계가 안쪽 목록 안에 있다
      have hst2 : Step (.«%;%» z ((P ++ j :: r) ++ X)) (.«%;%» z' is') := by simpa using hst
      have hb : (P ++ j :: r).length + X.length ≤ n := by
        simp only [List.length_append, List.length_cons, List.length_map] at hlt hn ⊢; omega
      obtain ⟨A0', h0, rfl⟩ := ih hb hst2 ⟨P, j, r, rfl, hP, hj, hT, hR⟩
      have hw1 := wf_sub his (show P ++ j :: (r ++ X) = (P ++ j :: r) ++ X by simp)
      have hw2 := wf_sub his' rfl
      refine ⟨vals.map val.to_instr ++ A0', ?_, by simp⟩
      have := step_ctxt (is1 := []) hz hvals hw1.1 (by simp) hz' hw2.1 h0
      simpa using this
    · -- 경계가 안쪽 목록 뒤에 있다
      have hw1 := wf_sub his1 rfl
      refine ⟨vals.map val.to_instr ++ (is' ++ X), ?_, by simp⟩
      have := step_ctxt hz hvals his hw1.1 hz' his' hst
      simpa using this

/-- 분해 정리: 활성인 앞부분 `A`만 한 스텝 가고 뒷부분 `B`는 그대로다. -/
theorem step_app {z z' : state} {A B l' : List instr}
    (h : Step (.«%;%» z (A ++ B)) (.«%;%» z' l')) (ha : Active A) :
    ∃ A', Step (.«%;%» z A) (.«%;%» z' A') ∧ l' = A' ++ B :=
  step_app_n _ (Nat.le_refl _) h ha

end

end Jeongbon.Logic
