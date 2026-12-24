import Jeongbon.Logic.LocalStep
import Jeongbon.Rules.Access
import Jeongbon.Logic.WSof

/-!
# 실제 스텝을 가상 저장소로 옮기기 (무신뢰, design.md 8.6 "가상 저장소")

공유 메모리의 실제 스텝은 추측한 스냅숏 `ρ` 위에서 돈다. 스레드의 순차 증명은 자기가 쥔 바이트만 맞는
가상 저장소 `S` 위에서 돈다. 여기서는 둘을 잇는다.
- `foc_focus`: 의미론의 `focus`와 발자국의 `foc`는 같은 redex를 가리킨다.
- `shape_of`: 스텝이 내는 동작은 발자국의 접근 하나(`accActs`)이거나 길이 읽기뿐이다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Relaxed Jeongbon.Wasm.ScDrf Conc
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem valsOf_allVal {l : List instr} (h : (valsOf l).isSome) : AllVal l := by
  induction l with
  | nil => intro i h; cases h
  | cons i r ih =>
    unfold valsOf at h
    cases hv : instrVal? i with
    | none => simp [hv] at h
    | some v =>
      have hr : (valsOf r).isSome := by
        unfold valsOf; cases hr : List.mapM instrVal? r with
        | none => simp [hv, hr] at h
        | some _ => rfl
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · cases j <;> simp [instrVal?, isValI] at hv ⊢
      · exact ih hr j hj

theorem foc_cons_nv {F : frame} {acc r : List instr} {i : instr} (hi : isValI i = false) :
    foc F acc (i :: r) = match i with
      | .«LABEL_%{%}%» n c b => some ((foc F [] b).getD (F, acc, .«LABEL_%{%}%» n c b))
      | .«HANDLER_%{%}%» n c b => some ((foc F [] b).getD (F, acc, .«HANDLER_%{%}%» n c b))
      | .«FRAME_%{%}%» n f b => some ((foc f [] b).getD (F, acc, .«FRAME_%{%}%» n f b))
      | i => some (F, acc, i) := by
  cases i <;> simp only [foc, hi, Bool.false_eq_true, ite_false] <;> simp [isValI] at hi

theorem focusAt_val {F : frame} {acc : List instr} {i : instr} {r : List instr} (h : isValI i = true) :
    focusAt F acc (i :: r) = focusAt F (acc ++ [i]) r := by
  obtain ⟨v, hv⟩ := instrVal_some h
  rw [focusAt]
  · simp only [hv]
  all_goals (intros; subst_vars; simp [isValI] at h)

/-- 블록 문맥의 몸체 -/
def inner (F : frame) : instr → Option (frame × List instr)
  | .«LABEL_%{%}%» _ _ b => some (F, b)
  | .«HANDLER_%{%}%» _ _ b => some (F, b)
  | .«FRAME_%{%}%» _ f b => some (f, b)
  | _ => none

theorem inner_size {F G : frame} {i : instr} {b : List instr} (h : inner F i = some (G, b)) : sizeOf b < sizeOf i := by
  cases i <;> simp [inner] at h <;> obtain ⟨-, rfl⟩ := h <;> simp <;> omega

/-- 몸체만 바꾼 블록 문맥 -/
def putIn : instr → List instr → instr
  | .«LABEL_%{%}%» n c _, b => .«LABEL_%{%}%» n c b
  | .«HANDLER_%{%}%» n c _, b => .«HANDLER_%{%}%» n c b
  | .«FRAME_%{%}%» n f _, b => .«FRAME_%{%}%» n f b
  | i, _ => i

/-- 값 아닌 명령이 앞이면: 몸체의 redex이거나 그 명령 자신 -/
theorem focusAt_nv {F : frame} {acc : List instr} {i : instr} {r : List instr} (h : isValI i = false) :
    (∃ G b g vs j k, inner F i = some (G, b) ∧ focusAt G [] b = some (g, vs, j, k) ∧
      focusAt F acc (i :: r) = some (g, vs, j, fun x => acc ++ putIn i (k x) :: r)) ∨
    ((∀ G b, inner F i = some (G, b) → focusAt G [] b = none) ∧ focusAt F acc (i :: r) = some (F, acc, i, fun x => x ++ r)) := by
  have hv := instrVal_none h
  cases i <;> first | (simp [isValI] at h; done) | skip
  case «LABEL_%{%}%» n c b =>
    rw [focusAt]; simp only [hv]
    cases hf : focusAt F [] b with
    | none => right; exact ⟨fun G b' e => by simp only [inner, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1, ← e.2]; exact hf, rfl⟩
    | some p => obtain ⟨g, vs, j, k⟩ := p; left; exact ⟨F, b, g, vs, j, k, rfl, hf, rfl⟩
  case «HANDLER_%{%}%» n c b =>
    rw [focusAt]; simp only [hv]
    cases hf : focusAt F [] b with
    | none => right; exact ⟨fun G b' e => by simp only [inner, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1, ← e.2]; exact hf, rfl⟩
    | some p => obtain ⟨g, vs, j, k⟩ := p; left; exact ⟨F, b, g, vs, j, k, rfl, hf, rfl⟩
  case «FRAME_%{%}%» n c b =>
    rw [focusAt]; simp only [hv]
    cases hf : focusAt c [] b with
    | none => right; exact ⟨fun G b' e => by simp only [inner, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1, ← e.2]; exact hf, rfl⟩
    | some p => obtain ⟨g, vs, j, k⟩ := p; left; exact ⟨c, b, g, vs, j, k, rfl, hf, rfl⟩
  all_goals (right; rw [focusAt] <;> first | (simp only [hv]; exact ⟨fun _ _ e => (by cases e), by trivial⟩) | (intros; rename_i e; cases e))

theorem focusAt_none {F : frame} : ∀ {l acc : List instr}, focusAt F acc l = none → AllVal l
  | [], _, _ => fun i h => by cases h
  | i :: r, acc, h => by
    cases hi : isValI i with
    | true =>
      rw [focusAt_val hi] at h
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hi
      · exact focusAt_none h j hj
    | false =>
      rcases focusAt_nv (F := F) (acc := acc) (r := r) hi with ⟨_, _, _, _, _, _, _, _, h3⟩ | ⟨_, h3⟩ <;> rw [h3] at h <;> cases h

theorem focus_none {F : frame} {l : List instr} (h : focus F l = none) : AllVal l := focusAt_none h

theorem focusAt_allVal {F : frame} : ∀ {l acc : List instr}, AllVal l → focusAt F acc l = none
  | [], _, _ => by unfold focusAt; rfl
  | i :: r, acc, h => by rw [focusAt_val (h i (.head _))]; exact focusAt_allVal fun j hj => h j (.tail _ hj)

theorem focus_nil (F : frame) : focus F [] = none := focusAt_allVal fun _ h => by cases h

theorem foc_nv {F : frame} {acc : List instr} {i : instr} {r : List instr} (h : isValI i = false) :
    foc F acc (i :: r) = some (match inner F i with
      | some (G, b) => (foc G [] b).getD (F, acc, i)
      | none => (F, acc, i)) := by
  cases i <;> simp only [foc, h, Bool.false_eq_true, ite_false, inner] <;> simp [isValI] at h

/-- 같은 redex를 가리킨다 -/
theorem foc_focusAt : ∀ (l : List instr) {F g : frame} {vs acc : List instr} {i : instr} {k}, focusAt F acc l = some (g, vs, i, k) →
    foc F acc l = some (g, vs, i)
  | [], F, g, vs, acc, i, k, h => by rw [focusAt_allVal fun _ h => by cases h] at h; cases h
  | i :: r, F, g, vs, acc, j, k, h => by
    cases hi : isValI i with
    | true =>
      rw [focusAt_val hi] at h
      rw [← foc_focusAt r h]
      exact foc_vals (V := [i]) (fun x hx => by cases hx with | head => exact hi | tail _ h => cases h) acc r
    | false =>
      rw [foc_nv hi]
      rcases focusAt_nv (F := F) (acc := acc) (r := r) hi with ⟨G, b, g1, vs1, j1, k1, h1, h2, h3⟩ | ⟨h1, h2⟩
      · have := inner_size h1
        rw [h3] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, -⟩ := h
        rw [h1]; simp only [foc_focusAt b h2, Option.getD_some]
      · rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, -⟩ := h
        cases hn : inner F i with
        | none => rfl
        | some p => obtain ⟨G, b⟩ := p; simp only [foc_allVal (focusAt_none (h1 G b hn)), Option.getD_none]
termination_by l => sizeOf l

theorem foc_focus (l : List instr) {F g : frame} {vs : List instr} {i : instr} {k} (h : focus F l = some (g, vs, i, k)) (acc : List instr) :
    ∃ V ws, foc F [] l = some (g, ws, i) ∧ acc ++ vs = V ++ ws := ⟨acc, vs, foc_focusAt l h, rfl⟩

/-! ## 스텝이 내는 동작의 꼴 -/

/-- 공유 메모리인 주소 -/
def Shr (s : store) (a : Nat) : Prop := (s.MEMS[a]?).any isShared = true

theorem sharedAddr_iff {s : store} {g : frame} {x : memidx} {a : Nat} :
    sharedAddr s g x = some a ↔ maddr g x = some a ∧ Shr s a := by
  unfold sharedAddr maddr Shr
  cases g.MODULE.MEMS[uNval x]? with
  | none => simp
  | some b =>
    by_cases h : (s.MEMS[b]?).any isShared = true
    · simp only [h, ite_true, Option.some.injEq]
      exact ⟨fun e => by subst e; exact ⟨rfl, h⟩, fun e => e.1⟩
    · simp only [h, Bool.false_eq_true, ite_false, reduceCtorEq, Option.some.injEq, false_iff, not_and]
      intro e; subst e; exact h

/-- 발자국의 접근 하나 -/
structure AccS (sρ s' : store) (P : List Fp) (L : List (Option Nat)) (acts : List Act) (a ea nb : Nat) (kd : Kind) (nt al : Bool) : Prop where
  eq : acts = accActs sρ s' a ea nb kd nt al
  shr : Shr sρ a
  ln : L = [some a]
  fp : ∀ x ∈ P, x = .al (some ea) nb ∨ (∃ e, x = .cx e) ∨ ∃ w, x = .mem (some a) (some ea) nb w ∧ (w = false → ∀ o, kd ≠ .wr o)
  wr : (∀ o, kd ≠ .rd o) → Fp.mem (some a) (some ea) nb true ∈ P
  nw : ∀ o, kd = .rd o → (∀ a e n, Fp.mem a e n true ∉ P) ∨
    ∃ exp, Fp.cx exp ∈ P ∧ some (slice (bytesOf sρ a) ea nb) ≠ exp
  rd : ∃ w, Fp.mem (some a) (some ea) nb w ∈ P
  al : al = true ∨ (Fp.al (some ea) nb ∈ P ∧ al = (ea % nb == 0))

/-- 길이 읽기뿐 -/
structure LenS (sρ : store) (P : List Fp) (L : List (Option Nat)) (As : List Act) : Prop where
  acts : ∀ z ∈ As, z = .FENCE ∨ ∃ o a, z = Act.RD o (lenLoc a) (.val (bytesOf sρ a).length) false
  ln : ∀ a, some a ∈ L → Shr sρ a → ∃ o, Act.RD o (lenLoc a) (.val (bytesOf sρ a).length) false ∈ As
  fp : ∀ a e n w, Fp.mem (some a) e n w ∈ P → ¬ Shr sρ a

theorem acc_none {sρ s' : store} {g : frame} {vs : List instr} {x : memidx} {ao : memarg} {pos N : Nat} {k : Kind}
    {int seq : Bool} (h : sharedAddr sρ g x = none) : acc sρ s' g vs x ao pos N k int seq = [] := by
  unfold acc; rw [h]

theorem acc_some {sρ s' : store} {g : frame} {vs : List instr} {x : memidx} {ao : memarg} {pos N a e : Nat} {k : Kind}
    {int seq : Bool} (h : sharedAddr sρ g x = some a) (he : effAddr vs pos ao = some e) :
    acc sρ s' g vs x ao pos N k int seq = accActs sρ s' a e (N / 8) k (tearing int N e) (!seq || e % (N / 8) == 0) := by
  unfold acc; rw [h, he]

theorem lenActs_z {sρ : store} {g : frame} {x : memidx} {o : Relaxed.Ord} :
    ∀ z ∈ lenActs sρ g x o, z = Act.FENCE ∨ ∃ o a, z = Act.RD o (lenLoc a) (.val (bytesOf sρ a).length) false := by
  intro z hz; unfold lenActs at hz
  split at hz
  · exact .inr ⟨_, _, List.mem_singleton.1 hz⟩
  · cases hz

theorem lenActs_in {sρ : store} {g : frame} {x : memidx} {o : Relaxed.Ord} {a : Nat} (h : some a = maddr g x) (hs : Shr sρ a) :
    Act.RD o (lenLoc a) (.val (bytesOf sρ a).length) false ∈ lenActs sρ g x o := by
  unfold lenActs; rw [sharedAddr_iff.2 ⟨h.symm, hs⟩]; exact .head _

theorem cond_wr (b : Bool) (o o' : Relaxed.Ord) : cond b Kind.rmw (.rd o') ≠ .wr o := by
  cases b <;> (intro h; cases h)

set_option maxHeartbeats 2000000 in
theorem shape_P {sρ s' : store} {g : frame} {V ws : List instr} {failed : Prop} {i : instr}
    (hw : Fp.wild ∉ fpP g ws i) (hs : ∀ a n w, Fp.mem a none n w ∉ fpP g ws i) :
    (∃ a ea nb kd nt al, AccS sρ s' (fpP g ws i) (lnP g i) (memActs sρ s' g (V ++ ws) failed i) a ea nb kd nt al) ∨
      LenS sρ (fpP g ws i) (lnP g i) (memActs sρ s' g (V ++ ws) failed i) := by
  have ln1 : ∀ x (acts : List Act) fp, (∀ z ∈ acts, z = Act.FENCE ∨ ∃ o a, z = .RD o (lenLoc a) (.val (bytesOf sρ a).length) false) →
      sharedAddr sρ g x = none → (∀ a e n w, Fp.mem (some a) e n w ∈ fp → some a = maddr g x) → LenS sρ fp [maddr g x] acts := by
    intro x acts fp h1 h2 h3
    have hn : ∀ a, maddr g x = some a → ¬ Shr sρ a := fun a h h' => by
      rw [sharedAddr_iff.2 ⟨h, h'⟩] at h2; cases h2
    exact ⟨h1, fun a ha hsh => absurd hsh (hn a (List.mem_singleton.1 ha).symm), fun a e n w h => hn a (h3 a e n w h).symm⟩
  cases i <;> try (simp [fpP] at hw; done)
  case LOAD t lo x ao =>
    simp only [fpP, lnP, memActs, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at hs ⊢
    cases hsh : sharedAddr sρ g x with
    | none => rw [acc_none hsh]; exact .inr (ln1 x _ _ (by simp) hsh (by simp; intros; simp_all))
    | some a =>
      cases he : effAddr ws 0 ao with
      | none => first | exact (hs _ _ _ ⟨rfl, he.symm, rfl, rfl⟩).elim | exact (hs _ _ _ (.inl ⟨rfl, he.symm, rfl, rfl⟩)).elim
      | some e =>
        rw [acc_some hsh (effAddr_app he), (sharedAddr_iff.1 hsh).1]
        refine .inl ⟨_, _, _, _, _, _, rfl, (sharedAddr_iff.1 hsh).2, rfl, by simp, ?_, ?_, ?_, ?_⟩
        · intro h; exact absurd rfl (h _)
        · intro o _; exact .inl (by simp)
        · exact ⟨false, by simp⟩
        · exact .inl rfl
  case STORE t lo x ao =>
    simp only [fpP, lnP, memActs, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at hs ⊢
    cases hsh : sharedAddr sρ g x with
    | none => rw [acc_none hsh]; exact .inr (ln1 x _ _ (by simp) hsh (by simp; intros; simp_all))
    | some a =>
      cases he : effAddr ws 1 ao with
      | none => first | exact (hs _ _ _ ⟨rfl, he.symm, rfl, rfl⟩).elim | exact (hs _ _ _ (.inl ⟨rfl, he.symm, rfl, rfl⟩)).elim
      | some e =>
        rw [acc_some hsh (effAddr_app he), (sharedAddr_iff.1 hsh).1]
        refine .inl ⟨_, _, _, _, _, _, rfl, (sharedAddr_iff.1 hsh).2, rfl, by simp, ?_, ?_, ?_, ?_⟩
        · intro _; simp
        · intro o h; cases h
        · exact ⟨true, by simp⟩
        · exact .inl rfl
  case «ATOMIC.LOAD» t so x ao =>
    simp only [fpP, lnP, memActs, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at hs ⊢
    cases hsh : sharedAddr sρ g x with
    | none => rw [acc_none hsh]; exact .inr (ln1 x _ _ (by simp) hsh (by simp; intros; simp_all))
    | some a =>
      cases he : effAddr ws 0 ao with
      | none => first | exact (hs _ _ _ ⟨rfl, he.symm, rfl, rfl⟩).elim | exact (hs _ _ _ (.inl ⟨rfl, he.symm, rfl, rfl⟩)).elim
      | some e =>
        rw [acc_some hsh (effAddr_app he), (sharedAddr_iff.1 hsh).1]
        refine .inl ⟨_, _, _, _, _, _, rfl, (sharedAddr_iff.1 hsh).2, rfl, by simp, ?_, ?_, ?_, ?_⟩
        · intro h; exact absurd rfl (h _)
        · intro o _; exact .inl (by simp)
        · exact ⟨false, by simp⟩
        · exact .inr ⟨by simp, by simp⟩
  case «ATOMIC.STORE» t so x ao =>
    simp only [fpP, lnP, memActs, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at hs ⊢
    cases hsh : sharedAddr sρ g x with
    | none => rw [acc_none hsh]; exact .inr (ln1 x _ _ (by simp) hsh (by simp; intros; simp_all))
    | some a =>
      cases he : effAddr ws 1 ao with
      | none => first | exact (hs _ _ _ ⟨rfl, he.symm, rfl, rfl⟩).elim | exact (hs _ _ _ (.inl ⟨rfl, he.symm, rfl, rfl⟩)).elim
      | some e =>
        rw [acc_some hsh (effAddr_app he), (sharedAddr_iff.1 hsh).1]
        refine .inl ⟨_, _, _, _, _, _, rfl, (sharedAddr_iff.1 hsh).2, rfl, by simp, ?_, ?_, ?_, ?_⟩
        · intro _; simp
        · intro o h; cases h
        · exact ⟨true, by simp⟩
        · exact .inr ⟨by simp, by simp⟩
  case «ATOMIC.RMW» t so op x ao =>
    simp only [fpP, lnP, memActs, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at hs ⊢
    cases hsh : sharedAddr sρ g x with
    | none => rw [acc_none hsh]; exact .inr (ln1 x _ _ (by simp) hsh (by simp; intros; simp_all))
    | some a =>
      cases he : effAddr ws 1 ao with
      | none => first | exact (hs _ _ _ ⟨rfl, he.symm, rfl, rfl⟩).elim | exact (hs _ _ _ (.inl ⟨rfl, he.symm, rfl, rfl⟩)).elim
      | some e =>
        rw [acc_some hsh (effAddr_app he), (sharedAddr_iff.1 hsh).1]
        refine .inl ⟨_, _, _, _, _, _, rfl, (sharedAddr_iff.1 hsh).2, rfl, by simp, ?_, ?_, ?_, ?_⟩
        · intro _; simp
        · intro o h; cases h
        · exact ⟨true, by simp⟩
        · exact .inr ⟨by simp, by simp⟩
  case «ATOMIC.CMPXCHG» t so x ao =>
    simp only [fpP, lnP, memActs, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at hs ⊢
    cases hsh : sharedAddr sρ g x with
    | none => rw [acc_none hsh]; exact .inr (ln1 x _ _ (by simp) hsh (by intro a e n w h; simp only [List.mem_cons, List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq] at h; rcases h with h | h <;> exact h.1))
    | some a =>
      cases he : effAddr ws 2 ao with
      | none => first | exact (hs _ _ _ ⟨rfl, he.symm, rfl, rfl⟩).elim | exact (hs _ _ _ (.inl ⟨rfl, he.symm, rfl, rfl⟩)).elim
      | some e =>
        rw [acc_some hsh (effAddr_app he), (sharedAddr_iff.1 hsh).1]
        refine .inl ⟨_, _, _, _, _, _, rfl, (sharedAddr_iff.1 hsh).2, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact .inr (.inr ⟨_, rfl, fun _ o => cond_wr _ _ _⟩)
          · exact .inr (.inr ⟨_, rfl, fun h => by cases h⟩)
          · exact .inl rfl
          · exact .inr (.inl ⟨_, rfl⟩)
        · intro _; simp
        · intro o ho
          have he' := effAddr_app (V := V) he
          have h2 : (V ++ ws).reverse[1]? = ws.reverse[1]? := by
            rw [List.reverse_append, List.getElem?_append_left]
            unfold effAddr at he
            cases hq : ws.reverse[2]? with
            | none => rw [hq] at he; cases he
            | some _ => have := (List.getElem?_eq_some_iff.1 hq).1; omega
          rw [he', h2] at ho
          refine .inr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), ?_⟩
          intro h
          cases hc : (ws.reverse[1]?).bind constNat with
          | none => rw [hc] at h; cases h
          | some c2 =>
            rw [hc] at h ho
            have h := Option.some.inj h
            dsimp only at ho
            rw [h] at ho
            simp at ho
        · exact ⟨true, by simp⟩
        · exact .inr ⟨by simp, by simp⟩
  case «MEMORY.COPY» x y =>
    refine .inr ⟨?_, ?_, by simp [fpP]⟩
    · intro z hz
      simp only [memActs, List.mem_append] at hz
      rcases hz with hz | hz
      · exact lenActs_z z hz
      · split at hz
        · cases hz
        · exact lenActs_z z hz
    · intro a ha hs
      simp only [lnP, List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [memActs, List.mem_append]
      rcases ha with ha | ha
      · exact ⟨_, .inl (lenActs_in ha hs)⟩
      · split
        · rename_i e
          rw [sharedAddr_iff.2 ⟨ha.symm, hs⟩] at e
          exact ⟨_, .inl (lenActs_in (sharedAddr_iff.1 e.symm).1.symm hs)⟩
        · exact ⟨_, .inr (lenActs_in ha hs)⟩
  all_goals first
    | exact .inr ⟨lenActs_z, fun a ha hs => ⟨_, lenActs_in (List.mem_singleton.1 ha) hs⟩, by simp [fpP]⟩
    | exact .inr ⟨by simp [memActs], by simp [lnP], by simp [fpP]⟩

/-- **스텝이 내는 동작의 꼴** (redex 기준) -/
theorem shape_of {sρ s' : store} {F g : frame} {l vs : List instr} {failed : Prop} {i : instr} {k}
    (hf : focus F l = some (g, vs, i, k)) (hw : Fp.wild ∉ fpF F l) (hs : FpS F l) :
    (∃ a ea nb kd nt al, AccS sρ s' (fpF F l) (lnF F l) (memActs sρ s' g vs failed i) a ea nb kd nt al) ∨
      LenS sρ (fpF F l) (lnF F l) (memActs sρ s' g vs failed i) := by
  obtain ⟨V, ws, h1, h2⟩ := foc_focus l hf []
  have e1 : fpF F l = fpP g ws i := by simp only [fpF, h1]
  have e2 : lnF F l = lnP g i := by simp only [lnF, h1]
  rw [List.nil_append] at h2; subst h2
  unfold FpS at hs
  rw [e1] at hw hs
  rw [e1, e2]; exact shape_P hw hs

end Jeongbon.Logic
