import Jeongbon.Rules.Out
import Jeongbon.Rules.Grow
import Jeongbon.Logic.StoreMono

/-!
# GC 명령 규칙 (무신뢰, design.md 8.8)

상태를 바꾸지 않는 명령은 `wp_out_e`, 바꾸는 명령은 `wp_ops_d`로 적는다. 읽는 명령은
스칼라 `i32` 칸으로 한정한 규칙을 쓰고, 시험의 `extra`가 그 모양의 전제를 준다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-! ## 공통 보조정리 -/

/-- `|S.STRUCTS|`의 참조가 가리키는 칸 목록 -/
def sfields (S : store) (a : Nat) : List fieldval :=
  match S.STRUCTS[a]? with | some si => si.FIELDS | none => []

/-- `|S.ARRAYS|`의 참조가 가리키는 칸 목록 -/
def afields (S : store) (a : Nat) : List fieldval :=
  match S.ARRAYS[a]? with | some ai => ai.FIELDS | none => []

theorem val_to_fieldval_wf {v : val} (h : val.wf v) : fieldval.wf v.to_fieldval := by
  cases h <;> first
    | exact fieldval.wf.CONST ‹_›
    | exact fieldval.wf.VCONST ‹_›
    | exact fieldval.wf.«REF.I31_NUM» ‹_›
    | exact fieldval.wf.«REF.NULL_ADDR»
    | exact fieldval.wf.«REF.STRUCT_ADDR»
    | exact fieldval.wf.«REF.ARRAY_ADDR»
    | exact fieldval.wf.«REF.FUNC_ADDR»
    | exact fieldval.wf.«REF.EXN_ADDR»
    | exact fieldval.wf.«REF.HOST_ADDR»
    | exact fieldval.wf.«REF.EXTERN» ‹_›

theorem packfield_i32 {c : num_ .I32} : «$packfield_» .I32 (.CONST .I32 c) = some (fieldval.CONST .I32 c) := rfl

theorem packfield_i32_wf {v : val} (h : val.wf v) :
    ∃ fv, «$packfield_» .I32 v = some fv ∧ fieldval.wf fv := by
  cases v with
  | CONST t c =>
    cases t with
    | I32 =>
      exact ⟨_, rfl, by cases h; exact fieldval.wf.CONST ‹_›⟩
    | I64 =>
      simp only [«$packfield_»] at *
      exact ⟨_, rfl, by cases h; exact fieldval.wf.CONST ‹_›⟩
    | F32 =>
      simp only [«$packfield_»] at *
      exact ⟨_, rfl, by cases h; exact fieldval.wf.CONST ‹_›⟩
    | F64 =>
      simp only [«$packfield_»] at *
      exact ⟨_, rfl, by cases h; exact fieldval.wf.CONST ‹_›⟩
  | VCONST t c =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, by cases h; exact fieldval.wf.VCONST ‹_›⟩
  | «REF.I31_NUM» c =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, by cases h; exact fieldval.wf.«REF.I31_NUM» ‹_›⟩
  | «REF.NULL_ADDR» =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, fieldval.wf.«REF.NULL_ADDR»⟩
  | «REF.STRUCT_ADDR» a =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, fieldval.wf.«REF.STRUCT_ADDR»⟩
  | «REF.ARRAY_ADDR» a =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, fieldval.wf.«REF.ARRAY_ADDR»⟩
  | «REF.FUNC_ADDR» a =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, fieldval.wf.«REF.FUNC_ADDR»⟩
  | «REF.EXN_ADDR» a =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, fieldval.wf.«REF.EXN_ADDR»⟩
  | «REF.HOST_ADDR» a =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, fieldval.wf.«REF.HOST_ADDR»⟩
  | «REF.EXTERN» r =>
    simp only [«$packfield_»] at *
    exact ⟨_, rfl, by cases h; exact fieldval.wf.«REF.EXTERN» ‹_›⟩

theorem unpackfield_i32_wf {fv : fieldval} (h : fieldval.wf fv)
    {w : val} (hw : «$unpackfield_» .I32 none fv = some w) : val.wf w := by
  cases fv with
  | CONST t c =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    cases h
    exact val.wf.CONST ‹_›
  | VCONST t c =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    cases h
    exact val.wf.VCONST ‹_›
  | «REF.I31_NUM» c =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    cases h
    exact val.wf.«REF.I31_NUM» ‹_›
  | «REF.NULL_ADDR» =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    exact val.wf.«REF.NULL_ADDR»
  | «REF.STRUCT_ADDR» a =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    exact val.wf.«REF.STRUCT_ADDR»
  | «REF.ARRAY_ADDR» a =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    exact val.wf.«REF.ARRAY_ADDR»
  | «REF.FUNC_ADDR» a =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    exact val.wf.«REF.FUNC_ADDR»
  | «REF.EXN_ADDR» a =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    exact val.wf.«REF.EXN_ADDR»
  | «REF.HOST_ADDR» a =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    exact val.wf.«REF.HOST_ADDR»
  | «REF.EXTERN» r =>
    simp only [«$unpackfield_», Option.some.injEq] at hw
    rw [← hw]
    cases h
    exact val.wf.«REF.EXTERN» ‹_›
  | PACK t c =>
    simp only [«$unpackfield_»] at hw
    simp at hw

theorem fieldval_wf_of_mem {S : store} {a : Nat} {fv : fieldval}
    (hS : store.wf S) (h : fv ∈ sfields S a) : fieldval.wf fv := by
  unfold sfields at h
  cases S with
  | mk t g ms tb fs ds es ss as xs =>
  simp only at h
  cases hss : ss[a]? with
  | none => simp [hss] at h
  | some si =>
    simp only [hss] at h
    cases hS with
    | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have hw := h7 si (List.mem_of_getElem? hss)
    cases hw with
    | mk _ hf => exact hf fv h

theorem afieldval_wf_of_mem {S : store} {a : Nat} {fv : fieldval}
    (hS : store.wf S) (h : fv ∈ afields S a) : fieldval.wf fv := by
  unfold afields at h
  cases S with
  | mk t g ms tb fs ds es ss as xs =>
  simp only at h
  cases hss : as[a]? with
  | none => simp [hss] at h
  | some ai =>
    simp only [hss] at h
    cases hS with
    | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have hw := h8 ai (List.mem_of_getElem? hss)
    cases hw with
    | mk _ hf => exact hf fv h

theorem ref_to_instr_ne_trap (r : ref) : ref.to_instr r ≠ instr.TRAP := by
  cases r <;> simp [ref.to_instr]

theorem ref_to_instr_ne_unreachable (r : ref) : ref.to_instr r ≠ instr.UNREACHABLE := by
  cases r <;> simp [ref.to_instr]

theorem ref_to_instr_ne_nop (r : ref) : ref.to_instr r ≠ instr.NOP := by
  cases r <;> simp [ref.to_instr]

set_option hygiene false in
macro "else38cases" : tactic => `(tactic| (
  intro h
  generalize hc : [ref.to_instr r1, ref.to_instr r2, instr.«REF.EQ»] = cf at h
  cases h
  all_goals (first
    | (have h' := congrArg (fun l => instr.TRAP ∈ l) hc
       simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append,
         List.mem_singleton] at h'
       have hr1 : ref.to_instr r1 ≠ instr.TRAP := ref_to_instr_ne_trap r1
       have hr2 : ref.to_instr r2 ≠ instr.TRAP := ref_to_instr_ne_trap r2
       simp [hr1, hr2] at h'; done)
    | (injection hc with e1 e2
       first
         | (have h' := congrArg List.length e1; simp at h'; done)
         | (have h' := congrArg List.length e2; simp at h'; done)
         | (have h' := congrArg List.getLast? e1; simp at h'; done)
         | (have h' := congrArg List.getLast? e2; simp at h'; done)
         | (obtain ⟨h, -⟩ := List.cons.inj e1; injection h with h'; cases h'; done)
         | (obtain ⟨-, h⟩ := List.cons.inj e1; obtain ⟨h, -⟩ := List.cons.inj h; injection h with h'; cases h'; done)
         | (have hr : ref.to_instr r1 ≠ instr.UNREACHABLE := ref_to_instr_ne_unreachable r1
            simp [hr] at e1; done)
         | (have hr : ref.to_instr r1 ≠ instr.NOP := ref_to_instr_ne_nop r1
            simp [hr] at e1; done)
         | skip)
    | skip)))

theorem not_else38 {r1 r2 : ref} (h : r1 ≠ r2) :
    ¬ «Step_pure.else38» [ref.to_instr r1, ref.to_instr r2, instr.«REF.EQ»] := by
  else38cases
  obtain ⟨e3, e4⟩ := List.cons.inj e2
  obtain rfl : r2 = _ := ref_to_instr_inj e3
  obtain rfl : r1 = _ := ref_to_instr_inj e1
  rename_i _ _ _ _ _ _ hdec
  have heq : r1 = r2 := by simpa using hdec
  exact h heq

set_option hygiene false in
macro "else43_cases" : tactic => `(tactic| (
  intro h
  generalize hc : [ref.to_instr r, instr.«EXTERN.CONVERT_ANY»] = cf at h
  cases h
  all_goals (first
    | (have h' := congrArg (fun l => instr.TRAP ∈ l) hc
       simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append,
         List.mem_singleton] at h'
       have hr1 : ref.to_instr r ≠ instr.TRAP := ref_to_instr_ne_trap r
       simp [hr1] at h'; done)
    | (injection hc with e1 e2
       first
         | (have h' := congrArg List.length e1; simp at h'; done)
         | (have h' := congrArg List.length e2; simp at h'; done)
         | (have h' := congrArg List.getLast? e1; simp at h'; done)
         | (have h' := congrArg List.getLast? e2; simp at h'; done)
         | (obtain ⟨h, -⟩ := List.cons.inj e1; injection h with h'; cases h'; done)
         | (have hr : ref.to_instr r ≠ instr.UNREACHABLE := ref_to_instr_ne_unreachable r
            simp [hr] at e1; done)
         | (have hr : ref.to_instr r ≠ instr.NOP := ref_to_instr_ne_nop r
            simp [hr] at e1; done)
         | skip)
    | skip)))

theorem not_else43 {r : ref} (h : r ≠ ref.«REF.NULL_ADDR») :
    ¬ «Step_pure.else43» [ref.to_instr r, instr.«EXTERN.CONVERT_ANY»] := by
  else43_cases
  obtain rfl : r = _ := ref_to_instr_inj e1
  rename_i _ _ _ _ hdec
  have heq : r = ref.«REF.NULL_ADDR» := by simpa using hdec
  exact h heq

/-! ## ref.eq -/

theorem wp_ref_eq_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {r1 r2 : ref}
    (hops : V.drop (V.length - 2) = [ref.to_instr r1, ref.to_instr r2])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (h1 : ref.wf r1) (h2 : ref.wf r2)
    (hk1 : r1 = r2 → WPK R Φ z (V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» 1)] ++ rest))
    (hk0 : r1 ≠ r2 → WPK R Φ z (V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» 0)] ++ rest)) :
    WPK R Φ z (V ++ [instr.«REF.EQ»] ++ rest) := by
  have hw1 : instr.wf (ref.to_instr r1) := ref_instr_wf h1
  have hw2 : instr.wf (ref.to_instr r2) := ref_instr_wf h2
  have h0 : ∀ v ∈ [ref.to_instr r1, ref.to_instr r2, instr.«REF.EQ»], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hw1
    · exact hw2
    · exact instr.wf.«REF.EQ»
  refine wp_out_e (fun r => (r1 = r2 ∧ r = [.CONST .I32 (uN.«%» 1)]) ∨
      (r1 ≠ r2 ∧ r = [.CONST .I32 (uN.«%» 0)]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«REF.EQ» ?_ ?_ ?_ ?_
  · rintro r (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> exact constwf (u32wf _ (by decide))
  · by_cases h : r1 = r2
    · exact ⟨_, .inl ⟨h, rfl⟩, «Base.REF.EQ.sound» (.«p_ref.eq-true» (by rfl) h1 h2 (by simp [h]) hz
        h0 (constwf (u32wf _ (by decide))))⟩
    · exact ⟨_, .inr ⟨h, rfl⟩, «Base.REF.EQ.sound» (.«p_ref.eq-false» (by rfl) h1 h2 (not_else38 h) hz
        h0 (constwf (u32wf _ (by decide))))⟩
  · intro V2 z' l'' hb
    change «Base.REF.EQ» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«REF.EQ»]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_ref.eq-true» a1 a2 zB hok hw1' hw2' hdec _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr a1, ref.to_instr a2] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨e5a, e5b⟩ := he
      obtain rfl : a1 = r1 := ref_to_instr_inj e5a
      obtain rfl : a2 = r2 := ref_to_instr_inj e5b
      refine ⟨rfl, .inl ⟨?_, rfl⟩⟩
      have heq : a1 = a2 := by simpa using hdec
      rw [heq]
    | @«p_ref.eq-false» a1 a2 zB hok hw1' hw2' hnot _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr a1, ref.to_instr a2] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨e5a, e5b⟩ := he
      obtain rfl : a1 = r1 := ref_to_instr_inj e5a
      obtain rfl : a2 = r2 := ref_to_instr_inj e5b
      refine ⟨rfl, .inr ⟨?_, rfl⟩⟩
      intro heq
      apply hnot
      subst heq
      exact «Step_pure.else38».«ref.eq-true» hw1' hw2' (by simp)
  · rintro r (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk1 h
    · exact hk0 h

/-! ## ref.i31 -/

theorem wp_ref_i31_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {i : num_ .I32}
    (hops : V.drop (V.length - 1) = [.CONST .I32 i])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : num_.wf .I32 i)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [instr.«REF.I31_NUM» («$wrap__» 32 31 i)] ++ rest)) :
    WPK R Φ z (V ++ [instr.«REF.I31»] ++ rest) := by
  have h0 : ∀ v ∈ [instr.CONST .I32 i, instr.«REF.I31»], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact instr.wf.CONST hi
    · exact instr.wf.«REF.I31»
  have hw : ∀ v ∈ [instr.«REF.I31_NUM» («$wrap__» 32 31 i)], instr.wf v := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    exact instr.wf.«REF.I31_NUM» (by
      show u31.wf _
      have : «$wrap__» 32 31 i = uN.«%» (uval i % 2 ^ 31) := by
        show mkuN 31 (uval i % 2 ^ 31) = uN.«%» (uval i % 2 ^ 31)
        simp only [mkuN, Nat.mod_mod]
      rw [this]
      have hlt : uval i % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
      exact uN.wf.«%» (by
        have h1 : (((2 : Nat) ^ 31 : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ 31 - 1 : Nat) : Int) := by omega
        simp only [h1, intToNat, Int.natCast_nonneg, if_true, Int.toNat_natCast, bind, Option.bind]
        simp only [Option.some.injEq, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.zero_le _, Nat.le_pred_of_lt hlt⟩))
  refine wp_out_e (fun r => r = [instr.«REF.I31_NUM» («$wrap__» 32 31 i)])
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«REF.I31» ?_ ?_ ?_ ?_
  · rintro r rfl; exact hw
  · exact ⟨_, rfl, «Base.REF.I31.sound» (.«p_ref.i31» hi hz h0 hw)⟩
  · intro V2 z' l'' hb
    change «Base.REF.I31» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«REF.I31»]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_ref.i31» i' zB hi' _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [instr.CONST .I32 i'] ++ [_] from e2)
      simp only [List.cons.injEq, and_true, instr.CONST.injEq] at e5
      obtain ⟨rfl, -⟩ := e5
      refine ⟨rfl, fun he => ?_⟩
      simp only [List.cons.injEq, instr.CONST.injEq, and_true] at he
      obtain ⟨-, heq⟩ := he
      obtain rfl := eq_of_heq heq
      exact ⟨rfl, rfl⟩
  · rintro r rfl; exact hk

/-! ## i31.get -/

theorem wp_i31_get_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {s : sx} {i : u31}
    (hops : V.drop (V.length - 1) = [instr.«REF.I31_NUM» i])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : u31.wf i)
    (hk : WPK R Φ z (V.take (V.length - 1) ++
      [.CONST .I32 («$extend__» 31 32 s i)] ++ rest)) :
    WPK R Φ z (V ++ [instr.«I31.GET» s] ++ rest) := by
  have h0 : ∀ v ∈ [instr.«REF.I31_NUM» i, instr.«I31.GET» s], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact instr.wf.«REF.I31_NUM» hi
    · exact instr.wf.«I31.GET»
  have hw : ∀ v ∈ [instr.CONST .I32 («$extend__» 31 32 s i)], instr.wf v := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    obtain ⟨n, rfl⟩ : ∃ n, i = uN.«%» n := by cases i; exact ⟨_, rfl⟩
    have hn : n < 2 ^ 31 := by
      have := uN_wf_iff 31 n |>.mp hi
      exact this
    refine instr.wf.CONST ?_
    have he : «$extend__» 31 32 s (uN.«%» n) = uN.«%» (extv 31 32 s n) :=
      extend_eq s hn (by decide) (by decide)
    rw [he]
    exact u32wf _ (extv_lt s hn (by decide))
  refine wp_out_e (fun r => r = [.CONST .I32 («$extend__» 31 32 s i)])
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«I31.GET» ?_ ?_ ?_ ?_
  · rintro r rfl; exact hw
  · exact ⟨_, rfl, «Base.I31.GET.sound» (.«p_i31.get-num» hi hz h0 hw)⟩
  · intro V2 z' l'' hb
    change «Base.I31.GET» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«I31.GET» s]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_i31.get-null» s' zB _ _ _ =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [instr.«REF.NULL_ADDR»] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      simp at he
    | @«p_i31.get-num» i' s' zB hi' _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [instr.«REF.I31_NUM» i'] ++ [_] from e2)
      injection e5 with e5a
      subst e5a
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : i' = i := by injection e6a
      exact ⟨rfl, rfl⟩
  · rintro r rfl; exact hk

/-! ## extern.convert_any -/

theorem wp_extern_convert_any_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r)
    (hk0 : r = ref.«REF.NULL_ADDR» →
      WPK R Φ z (V.take (V.length - 1) ++ [instr.«REF.NULL_ADDR»] ++ rest))
    (hk1 : r ≠ ref.«REF.NULL_ADDR» →
      WPK R Φ z (V.take (V.length - 1) ++ [instr.«REF.EXTERN» r] ++ rest)) :
    WPK R Φ z (V ++ [instr.«EXTERN.CONVERT_ANY»] ++ rest) := by
  have h0 : ∀ v ∈ [ref.to_instr r, instr.«EXTERN.CONVERT_ANY»], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.«EXTERN.CONVERT_ANY»
  refine wp_out_e (fun rr => (r = ref.«REF.NULL_ADDR» ∧ rr = [instr.«REF.NULL_ADDR»]) ∨
      (r ≠ ref.«REF.NULL_ADDR» ∧ rr = [instr.«REF.EXTERN» r]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«EXTERN.CONVERT_ANY» ?_ ?_ ?_ ?_
  · rintro rr (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      exact instr.wf.«REF.NULL_ADDR»
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      exact instr.wf.«REF.EXTERN» hr
  · by_cases h : r = ref.«REF.NULL_ADDR»
    · exact ⟨_, .inl ⟨h, rfl⟩, «Base.EXTERN.CONVERT_ANY.sound»
        (.«p_extern.convert_any-null» hr (by simp [h]) hz h0
          (by intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact instr.wf.«REF.NULL_ADDR»))⟩
    · exact ⟨_, .inr ⟨h, rfl⟩, «Base.EXTERN.CONVERT_ANY.sound»
        (.«p_extern.convert_any-addr» hr (not_else43 h) hz h0
          (by intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact instr.wf.«REF.EXTERN» hr))⟩
  · intro V2 z' l'' hb
    change «Base.EXTERN.CONVERT_ANY» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«EXTERN.CONVERT_ANY»]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_extern.convert_any-null» r' zB hr' hdec _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r'] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e5a, -⟩ := List.cons.inj he
      obtain rfl : r' = r := ref_to_instr_inj e5a
      exact ⟨rfl, .inl ⟨by simpa using hdec, rfl⟩⟩
    | @«p_extern.convert_any-addr» r' zB hr' hnot _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r'] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e5a, -⟩ := List.cons.inj he
      obtain rfl : r' = r := ref_to_instr_inj e5a
      refine ⟨rfl, .inr ⟨?_, rfl⟩⟩
      intro heq
      apply hnot
      subst heq
      exact «Step_pure.else43».«extern.convert_any-null» hr' (by simp)
  · rintro rr (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk0 h
    · exact hk1 h

/-! ## any.convert_extern -/

theorem wp_any_convert_extern_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {r : ref}
    (hops : V.drop (V.length - 1) = [instr.«REF.EXTERN» r])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ z (V ++ [instr.«ANY.CONVERT_EXTERN»] ++ rest) := by
  have h0 : ∀ v ∈ [instr.«REF.EXTERN» r, instr.«ANY.CONVERT_EXTERN»], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact instr.wf.«REF.EXTERN» hr
    · exact instr.wf.«ANY.CONVERT_EXTERN»
  have hw : ∀ v ∈ [ref.to_instr r], instr.wf v := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    exact ref_instr_wf hr
  refine wp_out_e (fun rr => rr = [ref.to_instr r])
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) instr.wf.«ANY.CONVERT_EXTERN» ?_ ?_ ?_ ?_
  · rintro rr rfl; exact hw
  · exact ⟨_, rfl, «Base.ANY.CONVERT_EXTERN.sound» (.«p_any.convert_extern-addr» hr hz h0 hw)⟩
  · intro V2 z' l'' hb
    change «Base.ANY.CONVERT_EXTERN» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«ANY.CONVERT_EXTERN»]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«p_any.convert_extern-null» zB _ _ _ =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [instr.«REF.NULL_ADDR»] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      simp at he
    | @«p_any.convert_extern-addr» r' zB hr' _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [instr.«REF.EXTERN» r'] ++ [_] from e2)
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e5a, -⟩ := List.cons.inj he
      obtain rfl : r' = r := by injection e5a
      exact ⟨rfl, rfl⟩
  · rintro rr rfl; exact hk

/-! ## ref.cast (엘라보레이터 꼴) -/

theorem e_lift2 {P : List instr → Prop} {V ops : List instr} {k : Nat}
    (hops : V.drop (V.length - k) = ops) (hVa : AllVal V) (hV : WfL V)
    (h : ∀ vals : List val, (∀ v ∈ vals, val.wf v) → V.take (V.length - k) = vals.map val.to_instr →
      P (vals.map val.to_instr ++ ops)) : P V := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - k)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  rw [e, e2]; exact h vals hvals e2

theorem wp_ref_cast_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr}
    {rt : reftype} {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r) (hrt : reftype.wf rt) (hok : CastOk S F.MODULE r rt)
    (hk : WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«REF.CAST» rt] ++ rest) := by
  have := e_lift2 (P := fun W => W.take (W.length - 1) = V.take (V.length - 1) →
      WPK R Φ (.«%;%» S F) (W ++ [.«REF.CAST» rt] ++ rest))
    hops hVa hV (fun vals hvals e he => by
      have hk' : WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ [ref.to_instr r] ++ rest) := by
        have h1 : (vals.map val.to_instr ++ [ref.to_instr r]).take
            ((vals.map val.to_instr ++ [ref.to_instr r]).length - 1) = vals.map val.to_instr := by
          simp [ref.to_instr]
        rw [← h1, he]; exact hk
      have := wp_ref_cast (R := R) (Φ := Φ) hz hvals hrest hr hrt hok hk'
      simpa using this)
  exact this rfl

/-! ## ref.test -/

/-- 지금 저장소에서 참조 `r`이 `rt` 형인가 (형 검사가 참이 되는 조건 그대로) -/
def CastIs (S : store) (m : moduleinst) (r : ref) (rt : reftype) : Prop :=
  ((«$inst_reftype» m rt) >>= fun v1 => some v1).isSome = true ∧
  ∀ v2, ((«$inst_reftype» m rt) >>= fun v1 => some v1) = some v2 → Ref_ok S r v2

theorem castIs_of_wf {S : store} {F : frame} {r : ref} {rt : reftype} (hz : state.wf (.«%;%» S F))
    (h : CastOk S F.MODULE r rt) : CastIs S F.MODULE r rt :=
  have hS : store.wf S := by cases hz; assumption
  ⟨h.1, fun v2 hv => h.2 v2 hv S hS rfl rfl rfl rfl⟩

theorem castIs_of_ok {S : store} {m : moduleinst} {r : ref} {rt : reftype} (hS : store.wf S)
    (h : CastOk S m r rt) : CastIs S m r rt :=
  ⟨h.1, fun v2 hv => h.2 v2 hv S hS rfl rfl rfl rfl⟩

set_option hygiene false in
/-- 부정 전제 `¬ elseN`: 마지막 명령이 다른 생성자를 버리고 같은 명령의 것만 남긴다 -/
macro "else_last" : tactic => `(tactic| (
  cases h
  all_goals (first
    | (exfalso; have h' := congrArg (fun c => (cfgL c).getLast?) hc; simp [cfgL] at h'; done)
    | (exfalso; have h' := congrArg (fun c => instr.THROW_REF ∈ cfgL c) hc
       have hr' : instr.THROW_REF ≠ ref.to_instr r := by cases r <;> simp [ref.to_instr]
       simp [cfgL, hr'] at h'; done)
    | skip)))

theorem not_else200 {S : store} {F : frame} {r : ref} {rt : reftype}
    (hn : ¬ CastIs S F.MODULE r rt) :
    ¬ «Step_read.else200» (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.«REF.TEST» rt]) := by
  intro h
  generalize hc : config.«%;%» (state.«%;%» S F) [ref.to_instr r, instr.«REF.TEST» rt] = cf at h
  else_last
  rename_i hc
  injection hc with e1 e2
  injection e1 with e1a e1b; subst e1a; subst e1b
  obtain ⟨e3, e4⟩ := List.cons.inj e2
  obtain rfl := ref_to_instr_inj e3
  obtain ⟨e4, -⟩ := List.cons.inj e4
  injection e4 with e5
  subst_vars
  exact hn ⟨by assumption, by assumption⟩

theorem not_else3 {S : store} {F : frame} {r : ref} {l : labelidx} {rt1 rt2 : reftype}
    (hn : ¬ CastIs S F.MODULE r rt2) :
    ¬ «Step_read.else3» (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.BR_ON_CAST l rt1 rt2]) := by
  intro h
  generalize hc : config.«%;%» (state.«%;%» S F) [ref.to_instr r, instr.BR_ON_CAST l rt1 rt2] = cf at h
  else_last
  rename_i hc
  injection hc with e1 e2
  injection e1 with e1a e1b; subst e1a; subst e1b
  obtain ⟨e3, e4⟩ := List.cons.inj e2
  obtain rfl := ref_to_instr_inj e3
  obtain ⟨e4, -⟩ := List.cons.inj e4
  injection e4 with e5 e6 e7
  subst_vars
  exact hn ⟨by assumption, by assumption⟩

theorem not_else5 {S : store} {F : frame} {r : ref} {l : labelidx} {rt1 rt2 : reftype}
    (hn : ¬ CastIs S F.MODULE r rt2) :
    ¬ «Step_read.else5» (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.BR_ON_CAST_FAIL l rt1 rt2]) := by
  intro h
  generalize hc : config.«%;%» (state.«%;%» S F) [ref.to_instr r, instr.BR_ON_CAST_FAIL l rt1 rt2] = cf at h
  else_last
  rename_i hc
  injection hc with e1 e2
  injection e1 with e1a e1b; subst e1a; subst e1b
  obtain ⟨e3, e4⟩ := List.cons.inj e2
  obtain rfl := ref_to_instr_inj e3
  obtain ⟨e4, -⟩ := List.cons.inj e4
  injection e4 with e5 e6 e7
  subst_vars
  exact hn ⟨by assumption, by assumption⟩


theorem wp_ref_test_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr}
    {rt : reftype} {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r) (hrt : reftype.wf rt)
    (hk1 : CastIs S F.MODULE r rt → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» 1)] ++ rest))
    (hk0 : ¬ CastIs S F.MODULE r rt → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» 0)] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«REF.TEST» rt] ++ rest) := by
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have h0 : ∀ v ∈ cfgL (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.«REF.TEST» rt]), instr.wf v := by
    intro v hv
    simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.«REF.TEST» hrt
  have hw1 : ∀ v ∈ [instr.CONST .I32 (uN.«%» 1)], instr.wf v :=
    constwf (u32wf _ (by decide))
  have hw0 : ∀ v ∈ [instr.CONST .I32 (uN.«%» 0)], instr.wf v :=
    constwf (u32wf _ (by decide))
  -- cfgS는 원래 상태를 되돌려준다
  have hcfg : cfgS (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.«REF.TEST» rt]) = (.«%;%» S F) := rfl
  refine wp_out_e (fun rr => (CastIs S F.MODULE r rt ∧ rr = [.CONST .I32 (uN.«%» 1)]) ∨ (¬ CastIs S F.MODULE r rt ∧ rr = [.CONST .I32 (uN.«%» 0)]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) (instr.wf.«REF.TEST» hrt) ?_ ?_ ?_ ?_
  · rintro rr (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact hw1
    · exact hw0
  · by_cases h : CastIs S F.MODULE r rt
    · exact ⟨_, .inl ⟨h, rfl⟩, «Base.REF.TEST.sound» (.«r_ref.test-true» (by rfl) hS hF hr hrt h.1 h.2 hz h0 hw1)⟩
    · exact ⟨_, .inr ⟨h, rfl⟩, «Base.REF.TEST.sound» (.«r_ref.test-false» (by rfl) hS hF hr hrt (not_else200 h) hz h0 hw0)⟩
  · intro V2 z' l'' hb
    change «Base.REF.TEST» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«REF.TEST» rt]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«r_ref.test-true» s0 f0 r0 rt0 _ hs hf hr0 hrt0 hok0 hok1 _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4
      injection e1 with e1a e1b; subst e1a; subst e1b; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
      injection e5 with e5a
      subst e5a
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : r0 = r := ref_to_instr_inj e6a
      exact ⟨rfl, .inl ⟨⟨hok0, hok1⟩, rfl⟩⟩
    | @«r_ref.test-false» s0 f0 r0 rt0 _ hs hf hr0 hrt0 hnot _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4
      injection e1 with e1a e1b; subst e1a; subst e1b; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
      injection e5 with e5a
      subst e5a
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : r0 = r := ref_to_instr_inj e6a
      exact ⟨rfl, .inr ⟨fun hI => hnot («Step_read.else200».«ref.test-true» hs hf hr0 hrt0 hI.1 hI.2), rfl⟩⟩
  · rintro rr (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk1 h
    · exact hk0 h

/-! ## br_on_cast / br_on_cast_fail -/

theorem wp_br_on_cast_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr}
    {l : labelidx} {rt1 rt2 : reftype} {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r) (hl : labelidx.wf l) (h1 : reftype.wf rt1) (h2 : reftype.wf rt2)
    (hk1 : CastIs S F.MODULE r rt2 → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [ref.to_instr r, instr.BR l] ++ rest))
    (hk0 : ¬ CastIs S F.MODULE r rt2 → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [instr.BR_ON_CAST l rt1 rt2] ++ rest) := by
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have h0 : ∀ v ∈ cfgL (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.BR_ON_CAST l rt1 rt2]), instr.wf v := by
    intro v hv
    simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.BR_ON_CAST hl h1 h2
  have hw1 : ∀ v ∈ [ref.to_instr r, instr.BR l], instr.wf v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.BR hl
  have hw0 : ∀ v ∈ [ref.to_instr r], instr.wf v := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    exact ref_instr_wf hr
  refine wp_out_e (fun rr => (CastIs S F.MODULE r rt2 ∧ rr = [ref.to_instr r, instr.BR l]) ∨ (¬ CastIs S F.MODULE r rt2 ∧ rr = [ref.to_instr r]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) (instr.wf.BR_ON_CAST hl h1 h2) ?_ ?_ ?_ ?_
  · rintro rr (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact hw1
    · exact hw0
  · by_cases h : CastIs S F.MODULE r rt2
    · exact ⟨_, .inl ⟨h, rfl⟩, «Base.BR_ON_CAST.sound» (.«r_br_on_cast-succeed» hS hF hr hl h1 h2 h.1 h.2 hz h0 hw1)⟩
    · exact ⟨_, .inr ⟨h, rfl⟩, «Base.BR_ON_CAST.sound» (.«r_br_on_cast-fail» hS hF hr hl h1 h2 (not_else3 h) hz h0 hw0)⟩
  · intro V2 z' l'' hb
    change «Base.BR_ON_CAST» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.BR_ON_CAST l rt1 rt2]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«r_br_on_cast-succeed» s0 f0 r0 l0 rt10 rt20 hs hf hr0 hl0 h10 h20 hok0 hok1 _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4
      injection e1 with e1a e1b; subst e1a; subst e1b; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
      injection e5 with e5a e5b e5c
      subst e5a; subst e5b; subst e5c
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : r0 = r := ref_to_instr_inj e6a
      exact ⟨rfl, .inl ⟨⟨hok0, hok1⟩, rfl⟩⟩
    | @«r_br_on_cast-fail» s0 f0 r0 l0 rt10 rt20 hs hf hr0 hl0 h10 h20 hnot _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4
      injection e1 with e1a e1b; subst e1a; subst e1b; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
      injection e5 with e5a e5b e5c
      subst e5a; subst e5b; subst e5c
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : r0 = r := ref_to_instr_inj e6a
      exact ⟨rfl, .inr ⟨fun hI => hnot («Step_read.else3».«br_on_cast-succeed» hs hf hr0 hl0 h10 h20 hI.1 hI.2), rfl⟩⟩
  · rintro rr (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk1 h
    · exact hk0 h

theorem wp_br_on_cast_fail_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr}
    {l : labelidx} {rt1 rt2 : reftype} {r : ref}
    (hops : V.drop (V.length - 1) = [ref.to_instr r])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf r) (hl : labelidx.wf l) (h1 : reftype.wf rt1) (h2 : reftype.wf rt2)
    (hk1 : CastIs S F.MODULE r rt2 → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest))
    (hk0 : ¬ CastIs S F.MODULE r rt2 → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [ref.to_instr r, instr.BR l] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [instr.BR_ON_CAST_FAIL l rt1 rt2] ++ rest) := by
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have h0 : ∀ v ∈ cfgL (.«%;%» (.«%;%» S F) [ref.to_instr r, instr.BR_ON_CAST_FAIL l rt1 rt2]), instr.wf v := by
    intro v hv
    simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.BR_ON_CAST_FAIL hl h1 h2
  have hw1 : ∀ v ∈ [ref.to_instr r], instr.wf v := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    exact ref_instr_wf hr
  have hw0 : ∀ v ∈ [ref.to_instr r, instr.BR l], instr.wf v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ref_instr_wf hr
    · exact instr.wf.BR hl
  refine wp_out_e (fun rr => (CastIs S F.MODULE r rt2 ∧ rr = [ref.to_instr r]) ∨ (¬ CastIs S F.MODULE r rt2 ∧ rr = [ref.to_instr r, instr.BR l]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) (instr.wf.BR_ON_CAST_FAIL hl h1 h2) ?_ ?_ ?_ ?_
  · rintro rr (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact hw1
    · exact hw0
  · by_cases h : CastIs S F.MODULE r rt2
    · exact ⟨_, .inl ⟨h, rfl⟩, «Base.BR_ON_CAST_FAIL.sound» (.«r_br_on_cast_fail-succeed» hS hF hr hl h1 h2 h.1 h.2 hz h0 hw1)⟩
    · exact ⟨_, .inr ⟨h, rfl⟩, «Base.BR_ON_CAST_FAIL.sound» (.«r_br_on_cast_fail-fail» hS hF hr hl h1 h2 (not_else5 h) hz h0 hw0)⟩
  · intro V2 z' l'' hb
    change «Base.BR_ON_CAST_FAIL» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.BR_ON_CAST_FAIL l rt1 rt2]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«r_br_on_cast_fail-succeed» s0 f0 r0 l0 rt10 rt20 hs hf hr0 hl0 h10 h20 hok0 hok1 _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4
      injection e1 with e1a e1b; subst e1a; subst e1b; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
      injection e5 with e5a e5b e5c
      subst e5a; subst e5b; subst e5c
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : r0 = r := ref_to_instr_inj e6a
      exact ⟨rfl, .inl ⟨⟨hok0, hok1⟩, rfl⟩⟩
    | @«r_br_on_cast_fail-fail» s0 f0 r0 l0 rt10 rt20 hs hf hr0 hl0 h10 h20 hnot _ _ _ =>
      injection hc with e1 e2; injection hc' with e3 e4
      injection e1 with e1a e1b; subst e1a; subst e1b; subst e3; subst e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
      injection e5 with e5a e5b e5c
      subst e5a; subst e5b; subst e5c
      refine ⟨rfl, fun he => ?_⟩
      obtain ⟨e6a, -⟩ := List.cons.inj he
      obtain rfl : r0 = r := ref_to_instr_inj e6a
      exact ⟨rfl, .inr ⟨fun hI => hnot («Step_read.else5».«br_on_cast_fail-succeed» hs hf hr0 hl0 h10 h20 hI.1 hI.2), rfl⟩⟩
  · rintro rr (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hk1 h
    · exact hk0 h

/-! ## 엔진이 쓰는 꼴: 수는 자연수로, 정형성은 참조째로 받는다 -/

theorem i31_wf_n {k : Nat} (h : k < 2 ^ 31) : u31.wf (uN.«%» k) := (uN_wf_iff 31 k).mpr h

theorem wrap31 (a : Nat) : «$wrap__» 32 31 (uN.«%» a : iN 32) = uN.«%» (a % 2 ^ 31) := by simp [«$wrap__», mkuN, uval]

theorem wp_ref_i31_n {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {a : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» a)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (ha : a < 2 ^ 32)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [instr.«REF.I31_NUM» (uN.«%» (a % 2 ^ 31))] ++ rest)) :
    WPK R Φ z (V ++ [instr.«REF.I31»] ++ rest) :=
  wp_ref_i31_e hops hz hVa hV hrest (u32wf _ ha)
    (Eq.mpr (congrArg (fun x : iN 31 => WPK R Φ z (V.take (V.length - 1) ++ [instr.«REF.I31_NUM» x] ++ rest)) (wrap31 a)) hk)

theorem wp_i31_get_n {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {s : sx} {k : Nat}
    (hops : V.drop (V.length - 1) = [instr.«REF.I31_NUM» (uN.«%» k)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : ref.wf (.«REF.I31_NUM» (uN.«%» k)))
    (hk : k < 2 ^ 31 → WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» (extv 31 32 s k))] ++ rest)) :
    WPK R Φ z (V ++ [instr.«I31.GET» s] ++ rest) := by
  have hw : u31.wf (uN.«%» k) := by cases hi; assumption
  have hn : k < 2 ^ 31 := (uN_wf_iff 31 k).mp hw
  exact wp_i31_get_e hops hz hVa hV hrest hw
    (Eq.mpr (congrArg (fun x : iN 32 => WPK R Φ z (V.take (V.length - 1) ++ [instr.CONST .I32 x] ++ rest))
      (extend_eq s hn (by decide) (by decide))) (hk hn))

theorem wp_any_convert_extern_r {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {r : ref}
    (hops : V.drop (V.length - 1) = [instr.«REF.EXTERN» r])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hr : ref.wf (.«REF.EXTERN» r))
    (hk : ref.wf r → WPK R Φ z (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ z (V ++ [instr.«ANY.CONVERT_EXTERN»] ++ rest) :=
  have hr : ref.wf r := by cases hr; assumption
  wp_any_convert_extern_e hops hz hVa hV hrest hr (hk hr)


end

end Jeongbon.Rules
