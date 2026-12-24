import Jeongbon.Logic.MemMono

/-!
# 인스턴스화와 호출은 메모리를 줄이지 않는다 (무신뢰, design.md 8.6 `memory.grow` 근거 G2)

할당 함수는 메모리 목록 뒤에 붙이기만 하고, 초기값 계산(`Eval_expr`)은 IL 스텝이라 `step_memLe`를 따른다.
그래서 `$instantiate`의 결과 저장소는 입력 저장소보다 메모리가 줄지 않는다.
-/

namespace Jeongbon.Logic

open Jeongbon.Wasm

/-- 메모리 목록 뒤에 붙이기만 했다 -/
def MemExt (s s' : store) : Prop := ∃ xs, s'.MEMS = s.MEMS ++ xs

theorem memExt_refl (s : store) : MemExt s s := ⟨[], by simp⟩

theorem memExt_trans {s1 s2 s3 : store} (h1 : MemExt s1 s2) (h2 : MemExt s2 s3) : MemExt s1 s3 := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩

theorem memLe_of_ext {s s' : store} (h : MemExt s s') : MemLe s s' := by
  obtain ⟨xs, hx⟩ := h
  refine ⟨by simp [hx], fun a mi ha => ⟨mi, ?_, Nat.le_refl _⟩⟩
  rw [hx, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha

theorem ite_some {α : Type} {c : Prop} {i : Decidable c} {a : Option α} {b : α}
    (h : @ite _ c i a none = some b) : c ∧ a = some b := by
  cases i with
  | isTrue hc => exact ⟨hc, h⟩
  | isFalse _ => cases h

theorem opt_match {β R : Type} {x : Option β} {F : β → Option (Option R)} {r : R}
    (h : (match x with | none => some none | some v => F v) = some (some r)) :
    ∃ v, x = some v ∧ F v = some (some r) := by
  cases x with
  | none => cases h
  | some v => exact ⟨v, rfl, h⟩

theorem guessC_some {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} {r : R}
    (h : guessC ok k = some (some r)) : ∃ g, ok g ∧ k g = some (some r) := by
  unfold guessC at h
  split at h
  · rename_i hex
    have hs := Classical.choose_spec hex
    simp only [Option.some.injEq] at h
    rw [h] at hs
    exact hs
  · split at h <;> simp at h

macro "alloc1" d:ident : tactic => `(tactic| (
  intro h; unfold $d:ident at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  try (split at h <;> try (simp at h; done))
  all_goals (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
             destr; subst_vars; exact ⟨_, rfl⟩)))

theorem ext_alloctag {s s' : store} {t a} : «$alloctag» s t = some (s', a) → MemExt s s' := by alloc1 «$alloctag»
theorem ext_allocglobal {s s' : store} {t v a} : «$allocglobal» s t v = some (s', a) → MemExt s s' := by
  alloc1 «$allocglobal»
theorem ext_allocmem {s s' : store} {t a} : «$allocmem» s t = some (s', a) → MemExt s s' := by alloc1 «$allocmem»
theorem ext_alloctable {s s' : store} {t r a} : «$alloctable» s t r = some (s', a) → MemExt s s' := by
  alloc1 «$alloctable»
theorem ext_allocfunc {s s' : store} {t c m a} : «$allocfunc» s t c m = some (s', a) → MemExt s s' := by
  alloc1 «$allocfunc»
theorem ext_allocdata {s s' : store} {t b a} : «$allocdata» s t b = some (s', a) → MemExt s s' := by
  alloc1 «$allocdata»
theorem ext_allocelem {s s' : store} {t r a} : «$allocelem» s t r = some (s', a) → MemExt s s' := by
  alloc1 «$allocelem»

macro "allocs" one:ident : tactic => `(tactic| (
  intro f ih s0 ts0 r hr
  simp only at hr
  repeat' (first | (simp at hr; done) | split at hr)
  all_goals (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr)
  all_goals (destr; (try simp only [Prod.mk.injEq] at *); destr; subst_vars)
  all_goals first
    | exact memExt_refl _
    | exact memExt_trans ($one ‹_›) (ih _ _ _ ‹_›)))

theorem ext_allocmems {s s' : store} {ts as} (h : «$allocmems» s ts = some (s', as)) : MemExt s s' :=
  «$allocmems».partial_correctness (fun s _ r => MemExt s r.1) (by allocs ext_allocmem) _ _ _ h

theorem ext_alloctags {s s' : store} {ts as} (h : «$alloctags» s ts = some (s', as)) : MemExt s s' :=
  «$alloctags».partial_correctness (fun s _ r => MemExt s r.1) (by allocs ext_alloctag) _ _ _ h
theorem ext_allocglobals {s s' : store} {ts vs as} (h : «$allocglobals» s ts vs = some (s', as)) :
    MemExt s s' :=
  «$allocglobals».partial_correctness (fun s _ _ r => MemExt s r.1) (by
    intro f ih s0 ts0 vs0 r hr
    simp only at hr
    repeat' (first | (simp at hr; done) | split at hr)
    all_goals (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr)
    all_goals (destr; (try simp only [Prod.mk.injEq] at *); destr; subst_vars)
    all_goals first
      | exact memExt_refl _
      | exact memExt_trans (ext_allocglobal ‹_›) (ih _ _ _ _ ‹_›)) _ _ _ _ h

macro "allocs3" one:ident : tactic => `(tactic| (
  intro f ih s0 ts0 vs0 r hr
  simp only at hr
  repeat' (first | (simp at hr; done) | split at hr)
  all_goals (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr)
  all_goals (destr; (try simp only [Prod.mk.injEq] at *); destr; subst_vars)
  all_goals first
    | exact memExt_refl _
    | exact memExt_trans ($one ‹_›) (ih _ _ _ _ ‹_›)))

theorem ext_alloctables {s s' : store} {ts vs as} (h : «$alloctables» s ts vs = some (s', as)) : MemExt s s' :=
  «$alloctables».partial_correctness (fun s _ _ r => MemExt s r.1) (by allocs3 ext_alloctable) _ _ _ _ h
theorem ext_allocdatas {s s' : store} {ts vs as} (h : «$allocdatas» s ts vs = some (s', as)) : MemExt s s' :=
  «$allocdatas».partial_correctness (fun s _ _ r => MemExt s r.1) (by allocs3 ext_allocdata) _ _ _ _ h
theorem ext_allocelems {s s' : store} {ts vs as} (h : «$allocelems» s ts vs = some (s', as)) : MemExt s s' :=
  «$allocelems».partial_correctness (fun s _ _ r => MemExt s r.1) (by allocs3 ext_allocelem) _ _ _ _ h
theorem ext_allocfuncs {s s' : store} {ts cs ms as} (h : «$allocfuncs» s ts cs ms = some (s', as)) :
    MemExt s s' :=
  «$allocfuncs».partial_correctness (fun s _ _ _ r => MemExt s r.1) (by
    intro f ih s0 ts0 cs0 ms0 r hr
    simp only at hr
    repeat' (first | (simp at hr; done) | split at hr)
    all_goals (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr)
    all_goals (destr; (try simp only [Prod.mk.injEq] at *); destr; subst_vars)
    all_goals first
      | exact memExt_refl _
      | exact memExt_trans (ext_allocfunc ‹_›) (ih _ _ _ _ _ ‹_›)) _ _ _ _ _ h

/-- `h : (if … else none) = some _`나 `h : (match … with | none => some none | …) = some _`를
가장 안쪽 결과까지 벗긴다. 조건마다 가정 하나가 생긴다. -/
syntax "peel " ident : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| peel $h:ident) => do
    let rec loop : Nat → TacticM Unit
      | 0 => pure ()
      | fuel+1 => do
        let g ← getMainGoal
        let t ← g.withContext do
          let d ← getLocalDeclFromUserName h.getId
          instantiateMVars d.type
        let some (_, lhs, _) := t.consumeMData.eq? | return
        if lhs.isAppOfArity ``ite 5 then
          evalTactic (← `(tactic| obtain ⟨_, $h:ident⟩ := ite_some $h:ident))
          loop fuel
        else if let .const n _ := lhs.getAppFn then
          if ← isMatcher n then
            evalTactic (← `(tactic| (split at $h:ident; · simp at $h:ident)))
            loop fuel
    loop 200

set_option maxHeartbeats 4000000 in
theorem ext_allocmodule {s s' : store} {m xs vs rs rss mi}
    (h : «$allocmodule» s m xs vs rs rss = some (s', mi)) : MemExt s s' := by
  unfold «$allocmodule» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, -, hk⟩ := guessC_some hv
    destr
    try simp only at hk
    peel hk
    clear hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    destr; subst_vars
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
    destr; undec; subst_vars
    simp only [Prod.mk.injEq] at *
    destr; subst_vars
    exact memExt_trans (ext_alloctags ‹_›) <| memExt_trans (ext_allocglobals ‹_›) <|
      memExt_trans (ext_allocmems ‹_›) <| memExt_trans (ext_alloctables ‹_›) <|
      memExt_trans (ext_allocdatas ‹_›) <| memExt_trans (ext_allocelems ‹_›) (ext_allocfuncs ‹_›)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem evalexprs_memLe (hH : HostMemLe) {es : List expr} :
    ∀ {z z' : state} {rs}, «$evalexprs» z es = some (z', rs) → MemLe («$sof» z) («$sof» z') := by
  induction es with
  | nil =>
    intro z z' rs h
    unfold «$evalexprs» at h
    simp at h; rw [h.1]; exact memLe_refl _
  | cons e es ih =>
    intro z z' rs h
    unfold «$evalexprs» at h
    simp only at h
    split at h
    · simp at h
    · rename_i v hv
      subst h
      obtain ⟨g, -, hk⟩ := guessC_some hv
      clear hv
      destr
      try simp only at hk
      peel hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      destr; subst_vars
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
      destr; undec; (try simp only [Prod.mk.injEq] at *); destr; subst_vars
      exact memLe_trans (eval_memLe hH ‹_›) (ih ‹_›)

theorem evalexprss_memLe (hH : HostMemLe) {es : List (List expr)} :
    ∀ {z z' : state} {rs}, «$evalexprss» z es = some (z', rs) → MemLe («$sof» z) («$sof» z') := by
  induction es with
  | nil =>
    intro z z' rs h
    unfold «$evalexprss» at h
    simp at h; rw [h.1]; exact memLe_refl _
  | cons e es ih =>
    intro z z' rs h
    unfold «$evalexprss» at h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, List.map_id'] at h
    destr; (try simp only [Prod.mk.injEq] at *); destr; subst_vars
    exact memLe_trans (evalexprs_memLe hH ‹_›) (ih ‹_›)

theorem evalglobals_memLe (hH : HostMemLe) {gs : List globaltype} :
    ∀ {es : List expr} {z z' : state} {vs}, «$evalglobals» z gs es = some (z', vs) →
      MemLe («$sof» z) («$sof» z') := by
  induction gs with
  | nil =>
    intro es z z' vs h
    unfold «$evalglobals» at h
    simp only at h
    split at h
    · simp at h; rw [h.1]; exact memLe_refl _
    · simp at h
  | cons gt gs ih =>
    intro es z z' vs h
    unfold «$evalglobals» at h
    simp only at h
    split at h
    · rename_i heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      split at h
      · simp at h
      · rename_i v hv
        subst h
        obtain ⟨g, -, hk⟩ := guessC_some hv
        clear hv
        destr
        try simp only at hk
        peel hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        destr; subst_vars
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
        destr; undec; (try simp only [Prod.mk.injEq] at *); destr; subst_vars
        have h1 := eval_memLe hH ‹Eval_expr _ _ _ _›
        have h2 := memLe_of_ext (ext_allocglobal ‹«$allocglobal» _ _ _ = _›)
        have h3 := ih ‹«$evalglobals» _ _ _ = _›
        exact memLe_trans h1 (memLe_trans h2 h3)
    · simp at h

set_option maxHeartbeats 4000000 in
/-- **인스턴스화는 메모리를 줄이지 않는다** -/
theorem instantiate_memLe (hH : HostMemLe) {s : store} {m : module} {xs : List externaddr} {c : config}
    (h : «$instantiate» s m xs = some c) : MemLe s (cstore c) := by
  unfold «$instantiate» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, -, hk⟩ := guessC_some hv
    clear hv
    destr
    try simp only at hk
    peel hk
    simp only [Option.some.injEq] at hk
    subst hk
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
    destr; undec; (try simp only [Prod.mk.injEq] at *); destr; subst_vars
    undec; (try simp only [Prod.mk.injEq] at *); destr; subst_vars
    have h1 := evalglobals_memLe hH ‹«$evalglobals» _ _ _ = _›
    have h2 := evalexprs_memLe hH ‹«$evalexprs» _ _ = _›
    have h3 := evalexprss_memLe hH ‹«$evalexprss» _ _ = _›
    have h4 := memLe_of_ext (ext_allocmodule ‹«$allocmodule» _ _ _ _ _ _ = _›)
    exact memLe_trans h1 (memLe_trans h2 (memLe_trans h3 h4))

end

end Jeongbon.Logic
