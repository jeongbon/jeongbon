import Jeongbon.Trusted.Wasm.Spec

/-! # redex 모양 (무신뢰, design.md 8.8): 기본 규칙의 왼쪽은 값들 뒤 명령 하나, 또는 값들 뒤 trap/예외 -/

namespace Jeongbon.Logic
open Jeongbon.Wasm

def isValI : instr → Bool
  | .CONST .. | .VCONST .. | .«REF.I31_NUM» _ | .«REF.NULL_ADDR» | .«REF.STRUCT_ADDR» _
  | .«REF.ARRAY_ADDR» _ | .«REF.FUNC_ADDR» _ | .«REF.EXN_ADDR» _ | .«REF.HOST_ADDR» _
  | .«REF.EXTERN» _ => true
  | _ => false

@[simp] theorem isValI_to_instr (v : val) : isValI v.to_instr = true := by
  cases v <;> rfl

/-- 바깥으로 퍼지는 것: trap, 또는 던져진 예외 -/
def Escape (r : List instr) : Prop :=
  (∃ r', r = .TRAP :: r') ∨ (∃ a r', r = .«REF.EXN_ADDR» a :: .THROW_REF :: r')

/-- redex 모양: 값들 뒤 값이 아닌 명령 하나, 또는 값들 뒤 바깥으로 퍼지는 것과 나머지 -/
def RedexShape (l : List instr) : Prop :=
  (∃ vs i, l = vs ++ [i] ∧ (∀ v ∈ vs, isValI v = true) ∧ isValI i = false) ∨
  (∃ vs r, l = vs ++ r ∧ (∀ v ∈ vs, isValI v = true) ∧ Escape r)

@[simp] theorem isValI_ref (v : ref) : isValI v.to_instr = true := by
  cases v <;> rfl

theorem shape2 (a i : instr) (ha : isValI a = true) (h : isValI i = false) : RedexShape [a, i] :=
  Or.inl ⟨[a], i, rfl, by simpa using ha, h⟩
theorem shape3 (a b i : instr) (ha : isValI a = true) (hb : isValI b = true) (h : isValI i = false) :
    RedexShape [a, b, i] :=
  Or.inl ⟨[a, b], i, rfl, by simp [ha, hb], h⟩
theorem shape4 (a b c i : instr) (ha : isValI a = true) (hb : isValI b = true) (hc : isValI c = true)
    (h : isValI i = false) : RedexShape [a, b, c, i] :=
  Or.inl ⟨[a, b, c], i, rfl, by simp [ha, hb, hc], h⟩

theorem shape5 (a b c d i : instr) (ha : isValI a = true) (hb : isValI b = true) (hc : isValI c = true)
    (hd : isValI d = true) (h : isValI i = false) : RedexShape [a, b, c, d, i] :=
  Or.inl ⟨[a, b, c, d], i, rfl, by simp [ha, hb, hc, hd], h⟩
theorem shape6 (a b c d e i : instr) (ha : isValI a = true) (hb : isValI b = true) (hc : isValI c = true)
    (hd : isValI d = true) (he : isValI e = true) (h : isValI i = false) : RedexShape [a, b, c, d, e, i] :=
  Or.inl ⟨[a, b, c, d, e], i, rfl, by simp [ha, hb, hc, hd, he], h⟩

theorem shape_one (i : instr) (h : isValI i = false) : RedexShape [i] :=
  Or.inl ⟨[], i, rfl, by simp, h⟩

theorem shape_snoc (vs : List instr) (i : instr) (hv : ∀ v ∈ vs, isValI v = true) (h : isValI i = false) :
    RedexShape (vs ++ [i]) := Or.inl ⟨vs, i, rfl, hv, h⟩

set_option maxHeartbeats 4000000 in
theorem pure_shape [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]
    {l l' : List instr} (h : Step_pure l l') : RedexShape l := by
  cases h <;>
    (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def,
      ite_some_none_eq_some] at *) <;>
    (try subst_vars) <;> first
    | exact shape_one _ rfl
    | exact shape2 _ _ (by first | rfl | simp) rfl
    | exact shape3 _ _ _ (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape4 _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape5 _ _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape6 _ _ _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape_snoc _ _ (by simp) rfl
    | exact Or.inr ⟨_, _, rfl, by simp, Or.inl ⟨_, rfl⟩⟩
    | exact Or.inr ⟨_, _, rfl, by simp, Or.inr ⟨_, _, rfl⟩⟩
    | skip

set_option maxHeartbeats 8000000 in
theorem read_shape [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]
    {z : state} {l l' : List instr} (h : Step_read (.«%;%» z l) l') : RedexShape l := by
  cases h <;>
    (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def,
      ite_some_none_eq_some] at *) <;>
    (try subst_vars) <;> first
    | exact shape_one _ rfl
    | exact shape2 _ _ (by first | rfl | simp) rfl
    | exact shape3 _ _ _ (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape4 _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape5 _ _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape6 _ _ _ _ _ _ (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp) rfl
    | exact shape_snoc _ _ (by simp) rfl
    | exact Or.inr ⟨_, _, rfl, by simp, Or.inl ⟨_, rfl⟩⟩
    | exact Or.inr ⟨_, _, rfl, by simp, Or.inr ⟨_, _, rfl⟩⟩
    | skip


end Jeongbon.Logic
