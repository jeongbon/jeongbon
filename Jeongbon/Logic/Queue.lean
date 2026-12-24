import Jeongbon.Logic.Assemble

/-!
# 대기 큐 (무신뢰, design.md 8.7)

공식 규칙(`suspensionsconsistentwith`)에서 뽑는 세 가지.
- `notify_zero`: 하나 이상 깨우려 한 `notify`가 0을 돌려줬으면, 앞서 기다리기 시작한 스레드는 이미 깨어났거나 시간이 지났다.
- `woken_after`: 하나 이상 깨운 `notify` 뒤에는 반드시 깨어나는 스텝이 온다.
- `Hst`: 멈춘 스레드는 기다리기 시작한 뒤로 스텝이 없다. 큐 사건은 스레드만 낸다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed
set_option linter.unusedSectionVars false

section
variable {r : Reg} {i : Nat}

theorem sc_adv {L : List Relaxed.Event} {ts : List Time} (h : suspensionsconsistentwith r i L ts) {e : Relaxed.Event} {C : List Relaxed.Event}
    (hw : suspAt r e ≠ some (.WOKEN ⟨r, i⟩)) : ∀ {A}, L = A ++ e :: C → ∃ ts', suspensionsconsistentwith r i (e :: C) ts' := by
  induction h with
  | nil => intro A hL; simp at hL
  | wait e' tr' ts s hs h ih =>
    intro A hL
    cases A with
    | nil => simp only [List.nil_append, List.cons.injEq] at hL; obtain ⟨rfl, rfl⟩ := hL; exact ⟨_, .wait _ _ _ _ hs h⟩
    | cons a A => simp only [List.cons_append, List.cons.injEq] at hL; exact ih hL.2
  | timeout e' tr' ts ts' hs h ih =>
    intro A hL
    cases A with
    | nil => simp only [List.nil_append, List.cons.injEq] at hL; obtain ⟨rfl, rfl⟩ := hL; exact ⟨_, .timeout _ _ _ _ hs h⟩
    | cons a A => simp only [List.cons_append, List.cons.injEq] at hL; exact ih hL.2
  | notify eN es tr' ts n k h1 h2 h3 h4 h ih =>
    intro A hL
    cases A with
    | nil => rw [List.nil_append] at hL; rw [← hL]; exact ⟨_, .notify _ _ _ _ _ _ h1 h2 h3 h4 h⟩
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at hL
      rcases List.append_eq_append_iff.1 hL.2 with ⟨as, -, e1⟩ | ⟨bs, e1, e2⟩
      · exact ih e1
      · cases bs with
        | nil => rw [List.nil_append] at e2; exact ih (A := []) e2.symm
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at e2
          obtain ⟨rfl, -⟩ := e2
          exact absurd (h2 e (by rw [e1]; simp)) hw

theorem sc_pop {L : List Relaxed.Event} {ts : List Time} (h : suspensionsconsistentwith r i L ts) {eN : Relaxed.Event} {C : List Relaxed.Event} {k : Nat} {tm : Time}
    (hN : suspAt r eN = some (.NOTIFY ⟨r, i⟩ 0 k)) (hk : 1 ≤ k) :
    ∀ {B}, L = B ++ eN :: C → tm ∈ ts → ∃ e ∈ B, time_p e = tm ∧ (suspAt r e = some (.WOKEN ⟨r, i⟩) ∨ suspAt r e = some (.TIMEOUT ⟨r, i⟩)) := by
  induction h with
  | nil => intro B hL; simp at hL
  | wait e' tr' ts s hs h ih =>
    intro B hL ht
    cases B with
    | nil => simp only [List.nil_append, List.cons.injEq] at hL; obtain ⟨rfl, rfl⟩ := hL; rw [hs] at hN; cases hN
    | cons b B =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨e, h1, h2⟩ := ih hL.2 (.tail _ ht); exact ⟨e, .tail _ h1, h2⟩
  | timeout e' tr' ts ts' hs h ih =>
    intro B hL ht
    cases B with
    | nil => simp only [List.nil_append, List.cons.injEq] at hL; obtain ⟨rfl, rfl⟩ := hL; rw [hs] at hN; cases hN
    | cons b B =>
      simp only [List.cons_append, List.cons.injEq] at hL
      by_cases hm : tm = time_p e'
      · exact ⟨e', by rw [hL.1]; exact .head _, hm.symm, .inr hs⟩
      · obtain ⟨e, h1, h2⟩ := ih hL.2 (by
          simp only [List.mem_append, List.mem_cons] at ht ⊢
          rcases ht with h | h | h
          · exact .inl h
          · exact absurd h hm
          · exact .inr h)
        exact ⟨e, .tail _ h1, h2⟩
  | notify eN' es tr' ts n k' h1 h2 h3 h4 h ih =>
    intro B hL ht
    cases B with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hL
      rw [hL.1, hN] at h3; cases h3
      rw [h4 (by omega), List.length_eq_zero_iff.1 h1] at ht; cases ht
    | cons b B =>
      simp only [List.cons_append, List.cons.injEq] at hL
      rcases List.append_eq_append_iff.1 hL.2 with ⟨as, e0, e1⟩ | ⟨bs, e1, e2⟩
      · rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨e, h5, h6⟩ := ih e1 ht
          exact ⟨e, .tail _ (by rw [e0]; exact List.mem_append_right _ h5), h6⟩
        · obtain ⟨e, h5, h6⟩ := List.mem_map.1 ht
          exact ⟨e, .tail _ (by rw [e0]; exact List.mem_append_left _ h5), h6, .inl (h2 e h5)⟩
      · cases bs with
        | nil =>
          rw [List.nil_append] at e2; rw [List.append_nil] at e1
          rcases List.mem_append.1 ht with ht | ht
          · obtain ⟨e, h5, -⟩ := ih (B := []) e2.symm ht; cases h5
          · obtain ⟨e, h5, h6⟩ := List.mem_map.1 ht
            exact ⟨e, .tail _ (by rw [← e1]; exact h5), h6, .inl (h2 e h5)⟩
        | cons b' bs =>
          simp only [List.cons_append, List.cons.injEq] at e2
          have := h2 eN (by rw [e1, e2.1]; simp)
          rw [hN] at this; cases this

theorem sc_wait {e : Relaxed.Event} {C : List Relaxed.Event} {ts : List Time} {s : Int} (h : suspensionsconsistentwith r i (e :: C) ts)
    (hs : suspAt r e = some (.WAIT ⟨r, i⟩ s)) : suspensionsconsistentwith r i C (time e :: ts) := by
  generalize hL : e :: C = L at h
  cases h with
  | nil => cases hL
  | wait _ _ _ _ _ h => cases hL; exact h
  | timeout _ _ _ _ h1 h => cases hL; rw [hs] at h1; cases h1
  | notify _ _ _ _ _ _ _ _ h1 => simp only [List.cons_append, List.cons.injEq] at hL; rw [← hL.1, hs] at h1; cases h1

theorem sc_woken {eN : Relaxed.Event} {C : List Relaxed.Event} {ts : List Time} {j k : Nat} (h : suspensionsconsistentwith r i (eN :: C) ts)
    (hN : suspAt r eN = some (.NOTIFY ⟨r, i⟩ j k)) (hj : 1 ≤ j) : ∃ e ∈ C, suspAt r e = some (.WOKEN ⟨r, i⟩) := by
  generalize hL : eN :: C = L at h
  cases h with
  | nil => cases hL
  | wait _ _ _ _ h1 h => cases hL; rw [hN] at h1; cases h1
  | timeout _ _ _ _ h1 h => cases hL; rw [hN] at h1; cases h1
  | notify _ es _ _ _ _ h0 h2 h1 =>
    simp only [List.cons_append, List.cons.injEq] at hL
    rw [← hL.1, hN] at h1; cases h1
    cases es with
    | nil => simp at h0; omega
    | cons e es => exact ⟨e, by rw [hL.2]; simp, h2 e (.head _)⟩

end

theorem prefix_split {tr : Trace} {p : Nat} {e : Relaxed.Event} (he : tr p = some e) : ∀ {m}, p < m →
    ∃ B, tr.prefix m = tr.prefix p ++ e :: B ∧ ∀ e' ∈ B, ∃ q, p < q ∧ q < m ∧ tr q = some e' := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    have hs : tr.prefix (m + 1) = tr.prefix m ++ (tr m).toList := by
      unfold Trace.prefix; rw [List.range_succ, List.filterMap_append]
      cases h : tr m <;> simp [h]
    by_cases h : p = m
    · subst h; exact ⟨[], by rw [hs, he]; rfl, fun _ h => by cases h⟩
    · obtain ⟨B, h1, h2⟩ := ih (by omega)
      refine ⟨B ++ (tr m).toList, by rw [hs, h1]; simp, fun e' he' => ?_⟩
      rcases List.mem_append.1 he' with h3 | h3
      · obtain ⟨q, h4, h5, h6⟩ := h2 e' h3; exact ⟨q, h4, by omega, h6⟩
      · exact ⟨m, by omega, by omega, by cases hh : tr m <;> simp [hh] at h3 ⊢; exact h3.symm⟩

/-! ## 실행의 큐 사건 -/

/-- 스텝의 큐 동작 -/
def QAt (l : Loc) (x : WAct) (a : Act) : Prop := x.mem.find? (fun b => isQueue b && (loc? b).map (·.reg) == some l.reg) = some a

variable {acts : Nat → Option (Actor × WAct)}

theorem qat_trace {q : Nat} {α : Actor} {x : WAct} (h : acts q = some (α, x)) (l : Loc) :
    ∃ e, trace acts q = some e ∧ suspAt l.reg e = x.mem.find? (fun b => isQueue b && (loc? b).map (·.reg) == some l.reg) :=
  ⟨_, by unfold trace; rw [h]; rfl, rfl⟩

theorem trace_acts' {q : Nat} {e : Relaxed.Event} (h : trace acts q = some e) : ∃ α x, acts q = some (α, x) ∧ e.acts = x.mem ∧
    time_p e = ((prevStep acts q).map (· + 1)).getD 0 ∧ time e = q + 1 := by
  unfold trace at h
  cases hh : acts q with
  | none => rw [hh] at h; cases h
  | some y => rw [hh] at h; cases h; exact ⟨y.1, y.2, rfl, rfl, rfl, rfl⟩

theorem susp_mem {l : Loc} {e : Relaxed.Event} {a : Act} (h : suspAt l.reg e = some a) (hl : loc? a = some l) (hq : isQueue a = true) :
    ((suspAt l.reg e).bind (suspension l.off)).isSome = true := by
  rw [h]; cases a <;> simp [isQueue] at hq <;> simp only [loc?, Option.some.injEq] at hl <;> subst hl <;> simp [suspension]

theorem filt_cons {l : Loc} {e : Relaxed.Event} {a : Act} (B : List Relaxed.Event) (h : suspAt l.reg e = some a) (hl : loc? a = some l) (hq : isQueue a = true) :
    List.filter (fun e => ((suspAt l.reg e).bind (suspension l.off)).isSome) (e :: B) =
      e :: List.filter (fun e => ((suspAt l.reg e).bind (suspension l.off)).isSome) B :=
  List.filter_cons_of_pos (p := fun e => ((suspAt l.reg e).bind (suspension l.off)).isSome) (susp_mem h hl hq)

/-- 큐 사건은 스레드만 낸다 -/
def QThr (acts : Nat → Option (Actor × WAct)) (n : Nat) : Prop :=
  ∀ q α x, q < n → acts q = some (α, x) → (∃ a ∈ x.mem, isQueue a = true) → (∃ t, α = .thread t) ∧ x.ev = none

/-- `l`에서 기다리기 시작한 스텝 `i` 뒤로 스레드 `t`의 스텝이 없다 -/
def Asleep (acts : Nat → Option (Actor × WAct)) (n t : Nat) (l : Loc) : Prop :=
  ∃ i s x, i < n ∧ acts i = some (.thread t, x) ∧ x.ev = none ∧ QAt l x (.WAIT l s) ∧ ∀ q x', i < q → q < n → acts q ≠ some (.thread t, x')

/-- `l`에서 하나 이상 깨운 `notify` 뒤로 아직 아무도 깨어나지 않았다 -/
def Pnd (acts : Nat → Option (Actor × WAct)) (n : Nat) (l : Loc) : Prop :=
  ∃ p j k α x, p < n ∧ acts p = some (α, x) ∧ QAt l x (.NOTIFY l j k) ∧ 1 ≤ j ∧ ∀ q α' x', p < q → q < n → acts q = some (α', x') → ¬ QAt l x' (.WOKEN l)

theorem find_queue {l : Loc} {x : WAct} {a : Act} (h : QAt l x a) : a ∈ x.mem ∧ isQueue a = true := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true] at h2; exact ⟨h1, h2.1⟩

/-- **0을 돌려준 깨우기 앞에는 잠든 스레드가 없다** -/
theorem notify_zero {n t k : Nat} {l : Loc} {α : Actor} {x : WAct} (hQ : QueuesOk acts (n + 1)) (hT : QThr acts n) (hn : acts n = some (α, x))
    (hx : QAt l x (.NOTIFY l 0 k)) (hk : 1 ≤ k) (hA : Asleep acts n t l) : False := by
  obtain ⟨i, s, xw, hi, h1, h2, h3, h4⟩ := hA
  obtain ⟨eW, w1, w2⟩ := qat_trace h1 l
  obtain ⟨eN, n1, n2⟩ := qat_trace hn l
  replace w2 := w2.trans h3; replace n2 := n2.trans hx
  obtain ⟨B, b1, b2⟩ := prefix_split w1 (show i < n from hi)
  obtain ⟨B', c1, c2⟩ := prefix_split n1 (show n < n + 1 by omega)
  have hB' : B' = [] := by
    cases B' with
    | nil => rfl
    | cons e B' => obtain ⟨q, _, _, -⟩ := c2 e (.head _); omega
  subst hB'
  obtain ⟨rest, hr⟩ := hQ l.reg l.off
  unfold suspensions at hr
  rw [c1, b1] at hr
  simp only [List.filter_append, List.append_assoc] at hr
  rw [filt_cons _ w2 rfl rfl, filt_cons _ n2 rfl rfl, List.cons_append] at hr
  obtain ⟨ts, h5⟩ := sc_adv hr (by rw [w2]; intro h; cases h) rfl
  have h6 := sc_wait h5 w2
  obtain ⟨e, h7, h8, h9⟩ := sc_pop h6 n2 hk (by simp only [List.append_assoc, List.cons_append]; rfl) (.head _)
  obtain ⟨q, h10, h11, h12⟩ := b2 e (List.mem_filter.1 h7).1
  obtain ⟨α', x', k1, k2, k3, -⟩ := trace_acts' h12
  have hqu : ∃ a ∈ x'.mem, isQueue a = true := by
    rcases h9 with h9 | h9
    · have h13 : QAt l x' (.WOKEN l) := by unfold QAt; rw [← k2]; exact h9
      exact ⟨_, (find_queue h13).1, rfl⟩
    · have h13 : QAt l x' (.TIMEOUT l) := by unfold QAt; rw [← k2]; exact h9
      exact ⟨_, (find_queue h13).1, rfl⟩
  obtain ⟨⟨t', rfl⟩, hev⟩ := hT q α' x' h11 k1 hqu
  have hte : time eW = i + 1 := by obtain ⟨_, _, _, _, _, h⟩ := trace_acts' w1; exact h
  rw [k3, hte] at h8
  cases hp : prevStep acts q with
  | none => rw [hp] at h8; simp at h8
  | some p =>
    rw [hp] at h8; simp at h8; subst h8
    unfold prevStep at hp
    have := List.find?_some hp
    simp only [decide_eq_true_eq] at this
    obtain ⟨x1, y1, e1, e2, m, m1, m2⟩ := this
    rw [h1] at e1; rw [k1] at e2; cases e1; cases e2
    simp only [agents, h2, hev, actorNum, Option.bind_none, Option.toList_none, List.mem_singleton] at m1 m2
    subst m1; subst m2
    exact h4 q x' h10 h11 k1

/-- **깨운 뒤에는 깨어난다** -/
theorem woken_after {n : Nat} {l : Loc} (hC : ∀ N, ∃ m, N ≤ m ∧ suspensionsconsistentwith l.reg l.off (suspensions (trace acts) l.reg l.off m) [])
    (hP : Pnd acts n l) : ∃ q α x, n ≤ q ∧ acts q = some (α, x) ∧ QAt l x (.WOKEN l) := by
  obtain ⟨p, j, k, α, x, h1, h2, h3, h4, h5⟩ := hP
  obtain ⟨eN, n1, n2⟩ := qat_trace h2 l
  replace n2 := n2.trans h3
  obtain ⟨m, hm, hr⟩ := hC n
  obtain ⟨B, b1, b2⟩ := prefix_split n1 (show p < m by omega)
  unfold suspensions at hr
  rw [b1, List.filter_append, filt_cons _ n2 rfl rfl] at hr
  obtain ⟨ts, h6⟩ := sc_adv hr (by rw [n2]; intro h; cases h) rfl
  obtain ⟨e, h7, h8⟩ := sc_woken h6 n2 h4
  obtain ⟨q, h9, -, h10⟩ := b2 e (List.mem_filter.1 h7).1
  obtain ⟨α', x', k1, k2, -⟩ := trace_acts' h10
  have h11 : QAt l x' (.WOKEN l) := by unfold QAt; rw [← k2]; exact h8
  exact ⟨q, α', x', Nat.le_of_not_lt fun h => h5 q α' x' h9 h k1 h11, k1, h11⟩

/-! ## 스텝이 지키는 것 -/

/-- 멈춘 스레드는 기다리기 시작한 뒤로 스텝이 없고, 큐 사건은 스레드만 냈다 -/
structure Hst (acts : Nat → Option (Actor × WAct)) (n : Nat) (c : Cfg) : Prop where
  thr : QThr acts n
  slp : ∀ t a w, c.stacks t = [a] → a.waitx = some w → Asleep acts n t w.1

theorem qthr_step {n : Nat} {α : Actor} {x : WAct} (h : QThr acts n) (hx : (∃ a ∈ x.mem, isQueue a = true) → (∃ t, α = .thread t) ∧ x.ev = none) :
    QThr (upd acts n (some (α, x))) (n + 1) := by
  intro q β y hq ha hm
  by_cases e : q = n
  · subst e; simp only [upd, ite_true, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha; exact hx hm
  · simp only [upd, e, ite_false] at ha; exact h q β y (by omega) ha hm

theorem asleep_step {n t : Nat} {l : Loc} {α : Actor} {x : WAct} (h : Asleep acts n t l) (hα : α ≠ .thread t) :
    Asleep (upd acts n (some (α, x))) (n + 1) t l := by
  obtain ⟨i, s, y, h1, h2, h3, h4, h5⟩ := h
  refine ⟨i, s, y, by omega, by simp only [upd, show i ≠ n by omega, ite_false]; exact h2, h3, h4, fun q x' hq hq' he => ?_⟩
  by_cases e : q = n
  · subst e; simp only [upd, ite_true, Option.some.injEq, Prod.mk.injEq] at he; exact hα he.1
  · simp only [upd, e, ite_false] at he; exact h5 q x' hq (by omega) he

theorem pnd_step {n : Nat} {l : Loc} {α : Actor} {x : WAct} (h : Pnd acts n l) (hx : ¬ QAt l x (.WOKEN l)) : Pnd (upd acts n (some (α, x))) (n + 1) l := by
  obtain ⟨p, j, k, β, y, h1, h2, h3, h4, h5⟩ := h
  refine ⟨p, j, k, β, y, by omega, by simp only [upd, show p ≠ n by omega, ite_false]; exact h2, h3, h4, fun q α' x' hq hq' he => ?_⟩
  by_cases e : q = n
  · subst e; simp only [upd, ite_true, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he; exact hx
  · simp only [upd, e, ite_false] at he; exact h5 q α' x' hq (by omega) he

theorem init_noq {s s' : store} : ¬ ∃ a ∈ initActs s s', isQueue a = true := by
  rintro ⟨x, hx, hq⟩
  simp only [initActs, List.mem_flatMap] at hx
  obtain ⟨a, -, hx⟩ := hx
  split at hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> cases hq
    · cases hx
  · cases hx

end Jeongbon.Logic.Conc
