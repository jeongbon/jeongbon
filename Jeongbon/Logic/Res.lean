import Jeongbon.Trusted.Wasm.Sem

/-!
# 자원 대수 (무신뢰, design.md 6절 "분리 논리의 기반", 8.6)

- `RA`: 합성(`⊙`), 단위, 유효성. 교환·결합 법칙과 "유효한 합의 조각은 유효".
- 칸 자원 `CellR V`: 없음, 분수 권한 `q`와 값 `v`, 충돌(`bad`). 같은 값끼리만 합쳐지고 분수는 더한다.
  유효하려면 `0 < q ≤ 1`이다. 분수는 Lean 기본 `Rat`이다.
- 함수 자원(칸마다 합성), 곱 자원.
- 프레임 보존 갱신 `Upd a b`: 어떤 프레임과도 유효하던 것이 바뀐 뒤에도 유효하다.
-/

namespace Jeongbon.Logic

class RA (α : Type) where
  op : α → α → α
  unit : α
  valid : α → Prop
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  op_comm : ∀ a b, op a b = op b a
  unit_op : ∀ a, op unit a = a
  valid_op : ∀ a b, valid (op a b) → valid a
  valid_unit : valid unit

infixl:70 " ⊙ " => RA.op

namespace RA

variable {α : Type} [RA α]

theorem op_unit (a : α) : a ⊙ unit = a := by rw [op_comm]; exact unit_op a

theorem op_left_comm (a b c : α) : a ⊙ (b ⊙ c) = b ⊙ (a ⊙ c) := by
  rw [← op_assoc, op_comm a b, op_assoc]

theorem valid_op_right (a b : α) (h : valid (a ⊙ b)) : valid b := by
  rw [op_comm] at h; exact valid_op _ _ h

/-- 포함 -/
def Incl (a b : α) : Prop := ∃ c, b = a ⊙ c

/-- 프레임 보존 갱신 -/
def Upd (a b : α) : Prop := ∀ f, valid (a ⊙ f) → valid (b ⊙ f)

theorem Upd.refl (a : α) : Upd a a := fun _ h => h

theorem Upd.trans {a b c : α} (h1 : Upd a b) (h2 : Upd b c) : Upd a c := fun f h => h2 f (h1 f h)

/-- 프레임을 붙인 갱신 -/
theorem Upd.frame {a b : α} (c : α) (h : Upd a b) : Upd (a ⊙ c) (b ⊙ c) := by
  intro f hf
  rw [op_assoc] at hf ⊢
  exact h _ hf

/-- 목록의 합 -/
def big : List α → α
  | [] => unit
  | a :: l => a ⊙ big l

end RA

/-! ## 칸 자원 -/

inductive CellR (V : Type) where
  | none
  | own (q : Rat) (v : V)
  | bad

namespace CellR

variable {V : Type} [DecidableEq V]

def op : CellR V → CellR V → CellR V
  | .none, x => x
  | x, .none => x
  | .own q v, .own q' v' => if v = v' ∧ 0 < q ∧ 0 < q' then .own (q + q') v else .bad
  | _, _ => .bad

def valid : CellR V → Prop
  | .none => True
  | .own q _ => 0 < q ∧ q ≤ 1
  | .bad => False

theorem op_none (x : CellR V) : op x .none = x := by cases x <;> rfl

theorem op_comm (a b : CellR V) : op a b = op b a := by
  cases a <;> cases b <;> simp only [op]
  next q v q' v' =>
    by_cases h : v = v'
    · subst h
      by_cases h1 : 0 < q <;> by_cases h2 : 0 < q' <;> simp [h1, h2, Rat.add_comm]
    · simp [h, Ne.symm h]

theorem op_assoc (a b c : CellR V) : op (op a b) c = op a (op b c) := by
  cases a <;> cases b <;> cases c <;> simp only [op]
  all_goals (repeat' split) <;> simp_all <;> grind

theorem valid_op (a b : CellR V) (h : valid (op a b)) : valid a := by
  cases a with
  | none => trivial
  | bad => cases b <;> simp [op, valid] at h
  | own q v =>
    cases b with
    | none => exact h
    | bad => simp [op, valid] at h
    | own q' v' =>
      simp only [op] at h
      split at h
      · simp only [valid] at h ⊢; grind
      · exact h.elim

instance : RA (CellR V) where
  op := op
  unit := .none
  valid := valid
  op_assoc := op_assoc
  op_comm := op_comm
  unit_op _ := rfl
  valid_op := valid_op
  valid_unit := trivial

end CellR

/-! ## 함수 자원과 곱 자원 -/

instance funRA {ι α : Type} [RA α] : RA (ι → α) where
  op f g := fun i => f i ⊙ g i
  unit := fun _ => RA.unit
  valid f := ∀ i, RA.valid (f i)
  op_assoc _ _ _ := funext fun _ => RA.op_assoc _ _ _
  op_comm _ _ := funext fun _ => RA.op_comm _ _
  unit_op _ := funext fun _ => RA.unit_op _
  valid_op _ _ h i := RA.valid_op _ _ (h i)
  valid_unit _ := RA.valid_unit

instance prodRA {α β : Type} [RA α] [RA β] : RA (α × β) where
  op a b := (a.1 ⊙ b.1, a.2 ⊙ b.2)
  unit := (RA.unit, RA.unit)
  valid a := RA.valid a.1 ∧ RA.valid a.2
  op_assoc _ _ _ := by simp only [RA.op_assoc]
  op_comm _ _ := by simp only [Prod.mk.injEq]; exact ⟨RA.op_comm _ _, RA.op_comm _ _⟩
  unit_op _ := by simp only [RA.unit_op]
  valid_op _ _ h := ⟨RA.valid_op _ _ h.1, RA.valid_op _ _ h.2⟩
  valid_unit := ⟨RA.valid_unit, RA.valid_unit⟩

end Jeongbon.Logic
