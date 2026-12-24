import Jeongbon.Rules.VecFam
import Jeongbon.Rules.Int
import Jeongbon.Num.Inv

/-!
# 짝지어 계산하는 SIMD 도우미 (무신뢰, design.md 8.13)

명세는 목록을 짝으로 가르는 일을 "이어 붙이면 이 목록이 되는 `j_1*`, `j_2*`"로 적는다. 그 답은 하나뿐이다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable

def prs {α : Type} (j1 j2 : List α) : Option (List α) :=
  ((zipMapM2 (fun a b => some [a, b]) j1 j2) >>= fun v => some v) >>= fun v => some («$concat_» α v)

theorem prs_nil {α : Type} : prs ([] : List α) [] = some [] := by simp [prs, zipMapM2, «$concat_»]
theorem prs_cons {α : Type} (a b : α) (j1 j2 : List α) : prs (a :: j1) (b :: j2) = (prs j1 j2).map fun l => a :: b :: l := by
  unfold prs
  simp only [zipMapM2, Option.bind_some, bind]
  cases zipMapM2 (fun a b => some [a, b]) j1 j2 with
  | none => rfl
  | some v => simp [«$concat_»]
theorem prs_l {α : Type} (a : α) (j1 : List α) : prs (a :: j1) [] = none := rfl
theorem prs_r {α : Type} (a : α) (j1 : List α) : prs [] (a :: j1) = none := rfl

theorem prs_split {α : Type} : ∀ (m : Nat) (xs : List α), xs.length = 2 * m →
    ∃ j1 j2, prs j1 j2 = some xs ∧ j1.length = m ∧ j2.length = m ∧ (∀ x ∈ j1, x ∈ xs) ∧ ∀ x ∈ j2, x ∈ xs
  | 0, xs, h => by
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; exact ⟨[], [], prs_nil, rfl, rfl, by simp, by simp⟩
  | m + 1, [], h => by simp at h
  | m + 1, [_], h => by simp at h; omega
  | m + 1, a :: b :: xs, h => by
    obtain ⟨j1, j2, h1, h2, h3, h4, h5⟩ := prs_split m xs (by simp at h; omega)
    refine ⟨a :: j1, b :: j2, by rw [prs_cons, h1]; rfl, by simp [h2], by simp [h3], ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [h4 x hx]
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [h5 x hx]

theorem prs_inj {α : Type} : ∀ {a b a' b' xs : List α}, prs a b = some xs → prs a' b' = some xs → a = a' ∧ b = b'
  | [], [], [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, h, _ => by rw [prs_r] at h; cases h
  | _ :: _, [], _, _, _, h, _ => by rw [prs_l] at h; cases h
  | _, _, [], _ :: _, _, _, h => by rw [prs_r] at h; cases h
  | _, _, _ :: _, [], _, _, h => by rw [prs_l] at h; cases h
  | [], [], _ :: _, _ :: _, xs, h, h' => by
    rw [prs_nil] at h; cases h; rw [prs_cons] at h'
    cases e : prs _ _ <;> rw [e] at h' <;> cases h'
  | _ :: _, _ :: _, [], [], xs, h, h' => by
    rw [prs_nil] at h'; cases h'; rw [prs_cons] at h
    cases e : prs _ _ <;> rw [e] at h <;> cases h
  | x :: a, y :: b, x' :: a', y' :: b', xs, h, h' => by
    rw [prs_cons] at h h'
    cases e : prs a b with
    | none => rw [e] at h; cases h
    | some l =>
      cases e' : prs a' b' with
      | none => rw [e'] at h'; cases h'
      | some l' =>
        rw [e] at h; rw [e'] at h'; simp at h h'
        subst h; simp at h'
        obtain ⟨rfl, rfl, rfl⟩ := h'
        obtain ⟨rfl, rfl⟩ := prs_inj e e'
        exact ⟨rfl, rfl⟩

/-- 짝 고르기의 답: 하나뿐인 `j1, j2`로 계산한 것 -/
theorem guess_pairs {α R : Type} {ok : List α × List α → Prop} {K : List α × List α → Option (Option R)} {xs : List α}
    {F : List α → List α → Option R} {j1 j2 : List α} {r : R}
    (hK : ∀ a b, K (a, b) = match prs a b with
      | none => some none | some v => if v = xs then some (F a b) else none)
    (h1 : ok (j1, j2)) (h2 : prs j1 j2 = some xs) (h3 : F j1 j2 = some r) : guessC ok K = some (some r) := by
  refine guessC_uniq (g := (j1, j2)) h1 (by rw [hK, h2]; simp [h3]) ?_
  rintro ⟨a, b⟩ r' h
  rw [hK] at h
  cases e : prs a b with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h; dsimp only at h
    split at h
    · subst v; obtain ⟨rfl, rfl⟩ := prs_inj h2 e; rw [h3] at h; simp at h; exact h.symm
    · cases h

section
variable {N : Nat}
theorem ivadd_pairwise_tot {is : List (iN N)} {m : Nat} (hl : is.length = 2 * m) (h : ∀ c ∈ is, uN.wf N c) :
    ∃ rs, «$ivadd_pairwise_» N is = some rs ∧ rs.length = m ∧ ∀ c ∈ rs, uN.wf N c := by
  obtain ⟨j1, j2, h1, h2, h3, h4, h5⟩ := prs_split m (is.map uval) (by simpa using hl)
  have hb : ∀ x ∈ is.map uval, x < 2 ^ N := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact uval_lt (h c hc)
  obtain ⟨rs, e1, e2, e3⟩ := zip2_tot (f := fun j_1 j_2 => (@uN.«%».ok? N j_1) >>= fun _ => (@uN.«%».ok? N j_2) >>= fun _ =>
      «$iadd_» N (@uN.«%» N j_1) (@uN.«%» N j_2)) (P := (· < 2 ^ N)) (P2 := (· < 2 ^ N)) (Q := uN.wf N) (h2.trans h3.symm)
    (fun c hc => hb c (h4 c hc)) (fun c hc => hb c (h5 c hc))
    (fun a b ha hb => by rw [uok' ha, uok' hb]; exact iadd_tot)
  refine ⟨rs, ?_, e2.trans h2, e3⟩
  unfold «$ivadd_pairwise_»; dsimp only
  rw [guess_pairs (xs := is.map uval) (j1 := j1) (j2 := j2) (r := rs) (F := fun a b => (zipMapM2 (fun j_1 j_2 => (@uN.«%».ok? N j_1) >>= fun _ => (@uN.«%».ok? N j_2) >>= fun _ =>
      «$iadd_» N (@uN.«%» N j_1) (@uN.«%» N j_2)) a b) >>= fun v => some v) ?_ trivial h1 (by rw [e1]; rfl)]
  intro a b
  dsimp only
  generalize hp : prs a b = p
  unfold prs at hp; rw [hp]
  cases p with
  | none => rfl
  | some p =>
    have huv : (List.map (fun i : iN N => match i with | uN.«%» x0 => x0) is) = is.map uval := rfl
    simp only [bind, Option.bind, huv, decide_eq_true_eq]

theorem dot_core {is1 is2 : List (iN N)} {m : Nat} {g : iN N → iN N → Option (iN N)} (hg : ∀ a b, uN.wf N a → uN.wf N b → Tot (uN.wf N) (g a b))
    (hl : is1.length = 2 * m) (hl2 : is2.length = 2 * m) :
    ∃ xs j1 j2 rs, zipMapM2 («$imul_» N) is1 is2 = some xs ∧ prs j1 j2 = some xs ∧ ((∀ c ∈ j1, uN.wf N c) ∧ ∀ c ∈ j2, uN.wf N c) ∧
      zipMapM2 g j1 j2 = some rs ∧ rs.length = m ∧ ∀ c ∈ rs, uN.wf N c := by
  obtain ⟨xs, a1, a2, a3⟩ := zip2_tot (f := «$imul_» N) (P := fun _ => True) (P2 := fun _ => True) (Q := uN.wf N) (hl.trans hl2.symm)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun a b _ _ => imul_tot)
  obtain ⟨j1, j2, h1, h2, h3, h4, h5⟩ := prs_split m xs (a2.trans hl)
  obtain ⟨rs, e1, e2, e3⟩ := zip2_tot (f := g) (Q := uN.wf N) (h2.trans h3.symm) (fun c hc => a3 c (h4 c hc)) (fun c hc => a3 c (h5 c hc)) hg
  exact ⟨xs, j1, j2, rs, a1, h1, ⟨fun c hc => a3 c (h4 c hc), fun c hc => a3 c (h5 c hc)⟩, e1, e2.trans h2, e3⟩

set_option hygiene false in
macro "dotrun' " x:ident g:term : tactic => `(tactic| (
  unfold $x; dsimp only
  rw [guess_pairs (xs := xs) (j1 := j1) (j2 := j2) (r := rs) (F := fun a b => (zipMapM2 $g a b) >>= fun v => some v) ?_ h3 h2 (by rw [h4]; rfl)]
  intro a b
  dsimp only
  generalize hp : prs a b = p
  unfold prs at hp
  have h1' : zipMapM2 (fun i_1 i_2 => «$imul_» N i_1 i_2) is1 is2 = some xs := h1
  rw [hp, h1']
  cases p with
  | none => rfl
  | some p => simp only [bind, Option.bind, decide_eq_true_eq]))

theorem ivdot_tot {is1 is2 : List (iN N)} {m : Nat} (hl : is1.length = 2 * m) (hl2 : is2.length = 2 * m) :
    ∃ rs, «$ivdot_» N is1 is2 = some rs ∧ rs.length = m ∧ ∀ c ∈ rs, uN.wf N c := by
  obtain ⟨xs, j1, j2, rs, h1, h2, h3, h4, h5, h6⟩ := dot_core (g := fun j_1 j_2 => «$iadd_» N j_1 j_2) (fun a b _ _ => iadd_tot) hl hl2
  refine ⟨rs, ?_, h5, h6⟩
  dotrun' «$ivdot_» (fun j_1 j_2 => «$iadd_» N j_1 j_2)
theorem ivdot_sat_tot (hN : 0 < N) {is1 is2 : List (iN N)} {m : Nat} (hl : is1.length = 2 * m) (hl2 : is2.length = 2 * m) :
    ∃ rs, «$ivdot_sat_» N is1 is2 = some rs ∧ rs.length = m ∧ ∀ c ∈ rs, uN.wf N c := by
  obtain ⟨xs, j1, j2, rs, h1, h2, h3, h4, h5, h6⟩ := dot_core (g := fun j_1 j_2 => «$iadd_sat_» N .S j_1 j_2) (fun a b ha hb => iadd_sat_tot hN ha hb) hl hl2
  refine ⟨rs, ?_, h5, h6⟩
  dotrun' «$ivdot_sat_» (fun j_1 j_2 => «$iadd_sat_» N .S j_1 j_2)
theorem ivmul_tot {is1 is2 : List (iN N)} (hl : is1.length = is2.length) :
    ∃ rs, «$ivmul_» N is1 is2 = some rs ∧ rs.length = is1.length ∧ ∀ c ∈ rs, uN.wf N c := by
  obtain ⟨xs, a1, a2, a3⟩ := zip2_tot (f := fun a b => «$imul_» N a b) (P := fun _ => True) (P2 := fun _ => True) (Q := uN.wf N) hl
    (fun _ _ => trivial) (fun _ _ => trivial) (fun a b _ _ => imul_tot)
  exact ⟨xs, by vrun «$ivmul_», a2, a3⟩
end
end Jeongbon.Rules
