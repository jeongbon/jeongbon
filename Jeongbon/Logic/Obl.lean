import Jeongbon.Logic.Prog
import Jeongbon.Logic.Res

/-!
# 의무 장부: 2층 가정의 구체화 (무신뢰, design.md 8.7)

의무는 고스트 자원 안의 배타 칸이다. 칸 값은 `(척도, 대상)`이다. 쥔 곳은 주인(`.inl u`) 또는
불변식(`.inr ι`, 주차)이다. 실행 하나를 따라 시각마다 장부 `ob k p o`가 있다.

- 배타 칸 자원 `ExR`: 둘이 같은 칸을 쥐면 유효하지 않다. 그래서 한 의무를 쥔 곳은 하나다(`uniq_of_valid`).
- 장부에서 `pendL`(살아 있음), `holdL`(쥔 주인), `μL`(척도), `tgtL`(대상)을 읽는다.
- `discharge_ledger`: 장부가 아래를 지키면(공정성 말고는 모두 한 시각·한 스텝의 안전 성질) 살아 있는 모든
  의무는 언젠가 소진된다.
  - `uniq`: 한 의무를 쥔 곳은 하나(배타 칸과 합성 가능에서).
  - `frame`: 스텝을 밟지 않는 주인의 장부는 그대로(`run_res`의 틀 성질에서).
  - `stepR`: 스텝마다 의무의 기록은 그대로이거나 척도가 준다. 스텝을 밟는 주인이 쥔 의무는 척도가 줄거나,
    쥔 채로 기록이 그대로이고 기록의 대상(더 낮은 계층의 살아 있는 의무)을 기다린다(바쁜 대기 한 번).
  - `blkT`, `parkT`: 막힌 스레드가 쥔 의무와 주차된 의무의 대상은 더 낮은 계층의 살아 있는 의무다.
  - `noRev`: 소진된 의무는 되살아나지 않는다(새 의무는 새 이름).
  규칙(명령어별 규칙, 대기·깨우기 규칙, 회수 규칙)이 지는 것은 `stepR`, `blkT`, `parkT`, `noRev`이고
  이것들은 스텝 의무(`StepW`)처럼 스텝마다 따진다.
-/

namespace Jeongbon.Logic.Obl

open Jeongbon.Logic Jeongbon.Logic.Prog

/-! ## 배타 칸 -/

inductive ExR (α : Type) where
  | none
  | some (a : α)
  | bad

namespace ExR

variable {α : Type}

def op : ExR α → ExR α → ExR α
  | .none, x => x
  | x, .none => x
  | _, _ => .bad

def valid : ExR α → Prop
  | .bad => False
  | _ => True

instance : RA (ExR α) where
  op := op
  unit := .none
  valid := valid
  op_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  op_comm a b := by cases a <;> cases b <;> rfl
  unit_op _ := rfl
  valid_op a b h := by cases a <;> cases b <;> first | trivial | exact h
  valid_unit := trivial

theorem not_both {a b : α} : ¬ RA.valid ((ExR.some a : ExR α) ⊙ ExR.some b) := fun h => h

end ExR

/-- 한 자원에 든 의무 장부: 의무마다 `(척도, 대상)`의 배타 칸 -/
abbrev Book (O M : Type) := O → ExR (M × Option O)

theorem uniq_of_valid {O M : Type} {b1 b2 : Book O M} (hv : RA.valid (b1 ⊙ b2)) {o : O} {r1 r2 : M × Option O}
    (h1 : b1 o = .some r1) (h2 : b2 o = .some r2) : False := by
  have := hv o
  change RA.valid (b1 o ⊙ b2 o) at this
  rw [h1, h2] at this
  exact ExR.not_both this

/-! ## 장부에서 읽기 -/

abbrev Pl := Option Nat ⊕ Nat

section

variable {O M : Type} [WellFoundedRelation M] [Inhabited M]
  (ob : Nat → Pl → O → Option (M × Option O))

def pendL (o : O) (k : Nat) : Prop := ∃ p r, ob k p o = some r

/-- 쥔 곳과 기록 -/
noncomputable def recL (o : O) (k : Nat) : Option (Pl × (M × Option O)) :=
  open Classical in
  if h : ∃ p r, ob k p o = some r then some (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else none

noncomputable def μL (o : O) (k : Nat) : M :=
  match recL ob o k with
  | some (_, r) => r.1
  | none => default

noncomputable def tgtL (o : O) (k : Nat) : Option O := (recL ob o k).bind fun x => x.2.2

noncomputable def holdL (o : O) (k : Nat) : Option (Option Nat) :=
  match recL ob o k with
  | some (.inl u, _) => some u
  | _ => none

variable {ob}

theorem recL_eq (huniq : ∀ k o p p' r r', ob k p o = some r → ob k p' o = some r' → p = p')
    {o : O} {k : Nat} {p : Pl} {r : M × Option O} (h : ob k p o = some r) : recL ob o k = some (p, r) := by
  unfold recL
  have hex : ∃ p r, ob k p o = some r := ⟨p, r, h⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec (Classical.choose_spec hex)
  have hp := huniq k o _ _ _ _ hs h
  have h2 : ob k (Classical.choose hex) o = some r := by rw [hp]; exact h
  have hx := Option.some.inj (hs.symm.trans h2)
  simp only [Option.some.injEq, Prod.mk.injEq]
  exact ⟨hp, hx⟩

theorem recL_spec {o : O} {k : Nat} {p : Pl} {r : M × Option O} (h : recL ob o k = some (p, r)) :
    ob k p o = some r := by
  unfold recL at h
  split at h
  · rename_i hex
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Classical.choose_spec (Classical.choose_spec hex)
  · cases h

theorem holdL_spec {o : O} {k : Nat} {T : Option Nat} (h : holdL ob o k = some T) :
    ∃ r, ob k (.inl T) o = some r := by
  unfold holdL at h
  cases hr : recL ob o k with
  | none => rw [hr] at h; cases h
  | some x =>
    obtain ⟨p, r⟩ := x
    rw [hr] at h
    cases p with
    | inl u => obtain rfl : u = T := Option.some.inj h; exact ⟨r, recL_spec hr⟩
    | inr ι => cases h

theorem rel_irrefl (a : M) : ¬ WellFoundedRelation.rel a a := by
  induction a using (WellFoundedRelation.wf (α := M)).induction with
  | _ x ih => intro h; exact ih x h h

/-- **장부의 안전 성질과 공정성에서 모든 의무가 소진된다** -/
theorem discharge_ledger (level : O → Nat) (step : Nat → Option Nat) (en : Option Nat → Nat → Prop)
    (fair : FairP step en)
    (uniq : ∀ k o p p' r r', ob k p o = some r → ob k p' o = some r' → p = p')
    (frame : ∀ k u, u ≠ step k → ob (k + 1) (.inl u) = ob k (.inl u))
    (stepR : ∀ k o p r p' r', ob k p o = some r → ob (k + 1) p' o = some r' →
      (r' = r ∨ WellFoundedRelation.rel r'.1 r.1) ∧
      (p = .inl (step k) → WellFoundedRelation.rel r'.1 r.1 ∨
        (p' = .inl (step k) ∧ r' = r ∧ ∃ o', r.2 = some o' ∧ level o' < level o ∧ pendL ob o' k)))
    (blkT : ∀ k o T r, ob k (.inl T) o = some r → ¬ en T k →
      ∃ o', r.2 = some o' ∧ level o' < level o ∧ pendL ob o' k)
    (parkT : ∀ k o ι r, ob k (.inr ι) o = some r →
      ∃ o', r.2 = some o' ∧ level o' < level o ∧ pendL ob o' k)
    (noRev : ∀ o j k, j ≤ k → pendL ob o j → ¬ pendL ob o k → ¬ pendL ob o (k + 1)) :
    ∀ o i, pendL ob o i → Gone (pendL ob) o i := by
  have hrec := fun {o} {k} {p} {r} (h : ob k p o = some r) => recL_eq uniq (o := o) (k := k) (p := p) (r := r) h
  refine discharge (level := level) (μ := μL ob) (prem_of_safe (level := level) (hold := holdL ob) (step := step) (en := en) fair ?hs ?mono noRev
    (tgtL ob) ?tst ?run ?blk ?park)
  case hs =>
    intro o T k hh hne hpn
    obtain ⟨r, hr⟩ := holdL_spec hh
    have hr' := hr
    rw [← frame k T (Ne.symm hne)] at hr'
    simp [holdL, hrec hr']
  case mono =>
    intro o k ⟨p, r, hr⟩ ⟨p', r', hr'⟩
    simp only [μL, hrec hr, hrec hr']
    rcases (stepR k o p r p' r' hr hr').1 with h | h
    · exact .inl (by rw [h])
    · exact .inr h
  case tst =>
    intro o k ⟨p, r, hr⟩ ⟨p', r', hr'⟩ hμ
    simp only [μL, hrec hr, hrec hr'] at hμ
    simp only [tgtL, hrec hr, hrec hr', Option.bind_some]
    rcases (stepR k o p r p' r' hr hr').1 with h | h
    · rw [h]
    · rw [hμ] at h; exact absurd h (rel_irrefl _)
  case run =>
    intro o T k ⟨p, r, hr⟩ hh hsk ⟨p', r', hr'⟩
    simp only [holdL, hrec hr] at hh
    have hp : p = .inl (step k) := by
      cases p with
      | inl u => cases hh; rw [hsk]
      | inr ι => cases hh
    rcases (stepR k o p r p' r' hr hr').2 hp with h | ⟨hp', hr'r, o', ht, hlt, hpo⟩
    · exact .inl (by simp only [μL, hrec hr, hrec hr']; exact h)
    · refine .inr ⟨?_, o', ?_, hlt, hpo⟩
      · simp only [holdL, hrec hr', hp', hsk]
      · simp only [tgtL, hrec hr, Option.bind_some]; exact ht
  case blk =>
    intro o T k _ hh hen
    obtain ⟨r, hr⟩ := holdL_spec hh
    obtain ⟨o', ht, hlt, hpo⟩ := blkT k o T r hr hen
    exact ⟨o', by simp only [tgtL, hrec hr, Option.bind_some]; exact ht, hlt, hpo⟩
  case park =>
    intro o k ⟨p, r, hr⟩ hh
    simp only [holdL, hrec hr] at hh
    cases p with
    | inl u => cases hh
    | inr ι =>
      obtain ⟨o', ht, hlt, hpo⟩ := parkT k o ι r hr
      exact ⟨o', by simp only [tgtL, hrec hr, Option.bind_some]; exact ht, hlt, hpo⟩

end

end Jeongbon.Logic.Obl
