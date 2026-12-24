import Jeongbon.Logic.ShareKeep

/-!
# IL 스텝은 함수 표를 바꾸지 않는다 (무신뢰)

증명 틀은 `ShareKeep`과 같다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Jeongbon.Logic.Conc

def FKeep (s s' : store) : Prop := s'.FUNCS = s.FUNCS

section
variable {z z' : state} {l l' : List instr}

macro "same_funcs " d:ident : tactic => `(tactic| (
  unfold FKeep; cases z
  simp only [$d:ident, Option.bind_eq_some_iff, bind, Option.some.injEq] at *
  destr; subst_vars; simp [cstore, «$sof», «$store», «$fof», «$frame»]))

theorem fk_local {x v} (h : «$with_local» z x v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_local»
theorem fk_global {x v} (h : «$with_global» z x v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_global»
theorem fk_table {x i v} (h : «$with_table» z x i v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_table»
theorem fk_tableinst {x v} (h : «$with_tableinst» z x v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_tableinst»
theorem fk_elem {x v} (h : «$with_elem» z x v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_elem»
theorem fk_data {x v} (h : «$with_data» z x v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_data»
theorem fk_struct {x i v} (h : «$with_struct» z x i v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_struct»
theorem fk_array {x i v} (h : «$with_array» z x i v = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_array»
theorem fk_mem {x i j bs} (h : «$with_mem» z x i j bs = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_mem»
theorem fk_meminst {x mi} (h : «$with_meminst» z x mi = some z') : FKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_funcs «$with_meminst»

end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 16000000 in
theorem step_fkeep (hH : ∀ hf s args s' r, hostcallresult.RES s' r ∈ «$hostcall» hf s args → FKeep s s') {c c' : config} (h : Step c c') :
    FKeep (cstore c) (cstore c') := by
  induction h
  all_goals first
    | exact rfl
    | assumption
    | skip
  all_goals
    (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *) <;> destr <;> (try subst_vars)
  all_goals first
    | exact rfl
    | assumption
    | exact fk_local ‹_›
    | exact fk_global ‹_›
    | exact fk_table ‹_›
    | exact fk_tableinst ‹_›
    | exact fk_elem ‹_›
    | exact fk_data ‹_›
    | exact fk_struct ‹_›
    | exact fk_array ‹_›
    | exact fk_mem ‹_›
    | exact fk_meminst ‹_›
    | exact hH _ _ _ _ _ (ofDecP (p := hostcallresult.RES _ _ ∈ «$hostcall» _ _ _) ‹_›)

end

/-- 바깥 없이 밟는 스텝은 함수 표를 그대로 둔다 -/
theorem istep_funcs {I : Impl} {s s' : store} {f f' : frame} {l l' : List instr} (hs : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) :
    s'.FUNCS = s.FUNCS :=
  @step_fkeep I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect I.rtrunc noHost
    (fun _ _ _ _ _ hm => (List.not_mem_nil hm).elim) _ _ hs

end Jeongbon.Logic
