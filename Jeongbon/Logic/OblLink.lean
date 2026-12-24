import Jeongbon.Logic.SIInv
import Jeongbon.Logic.Obl

/-!
# 의무 장부와 상태 해석의 연결 (무신뢰, design.md 8.7)

고스트 자원 `G`에서 의무 장부로 가는 준동형 `pj`(합을 합으로, 유효를 유효로)가 있으면,
상태 해석의 합성 가능(`Compat2`)에서 "한 의무를 쥔 곳은 하나"(`discharge_ledger`의 `uniq`)가 나온다.
쥔 곳은 주인(`.inl u`: 주인 고스트)과 불변식(`.inr ι`: 내용 고스트)이다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Logic Jeongbon.Logic.Obl

variable {G O M : Type} [RA G]

/-- 쥔 곳의 장부 -/
def bookAt (pj : G → Book O M) (rs : Option Nat → OwnR G) (W : World G) : Pl → Book O M
  | .inl u => pj (rs u).ghost
  | .inr ι => pj (W.gi ι)

def obAt (pj : G → Book O M) (rs : Option Nat → OwnR G) (W : World G) (p : Pl) (o : O) :
    Option (M × Option O) :=
  match bookAt pj rs W p o with
  | .some r => some r
  | _ => none

theorem obAt_uniq (pj : G → Book O M) (hop : ∀ a b, pj (a ⊙ b) = pj a ⊙ pj b)
    (hv : ∀ a, RA.valid a → RA.valid (pj a)) {rs : Option Nat → OwnR G} {W : World G} (hc : Compat2 rs W) :
    ∀ o p p' r r', obAt pj rs W p o = some r → obAt pj rs W p' o = some r' → p = p' := by
  intro o p p' r r' h h'
  apply Classical.byContradiction
  intro hne
  have hb : ∀ q x, obAt pj rs W q o = some x → bookAt pj rs W q o = .some x := by
    intro q x hq
    unfold obAt at hq
    split at hq
    · rename_i y hy; cases hq; exact hy
    · cases hq
  have hb1 := hb p r h
  have hb2 := hb p' r' h'
  -- 두 곳의 고스트 합이 유효하다
  have key : ∀ (g1 g2 : G) (x y : M × Option O), RA.valid (g1 ⊙ g2) → pj g1 o = .some x →
      pj g2 o = .some y → False := by
    intro g1 g2 x y hg e1 e2
    have := hv _ hg
    rw [hop] at this
    exact uniq_of_valid this e1 e2
  cases p with
  | inl u =>
    cases p' with
    | inl u' =>
      have hu : u ≠ u' := fun e => hne (by rw [e])
      have hg := (hc [u, u'] [] (by simp [hu]) (by simp)).2
      simp only [List.map, RA.big, RA.op_unit] at hg
      exact key _ _ _ _ hg hb1 hb2
    | inr ι' =>
      have hg := (hc [u] [ι'] (by simp) (by simp)).2
      simp only [List.map, RA.big, RA.op_unit] at hg
      exact key _ _ _ _ hg hb1 hb2
  | inr ι =>
    cases p' with
    | inl u' =>
      have hg := (hc [u'] [ι] (by simp) (by simp)).2
      simp only [List.map, RA.big, RA.op_unit] at hg
      exact key _ _ _ _ hg hb2 hb1
    | inr ι' =>
      have hi : ι ≠ ι' := fun e => hne (by rw [e])
      have hg := (hc [] [ι, ι'] (by simp) (by simp [hi])).2
      simp only [List.map, RA.big, RA.op_unit, RA.unit_op] at hg
      exact key _ _ _ _ hg hb1 hb2

end Jeongbon.Logic.Conc
