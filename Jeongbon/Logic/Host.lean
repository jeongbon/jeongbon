import Jeongbon.Logic.OneStep
import Jeongbon.Rules.Local

/-!
# 바깥 함수를 부르는 자리 (무신뢰, design.md 8.12의 2)

redex가 호스트 함수의 `call_ref`이면, 어떤 호스트 아래에서든 스텝은 그 호스트의 응답뿐이다(`host_det`).
여기서 "호스트가 없으면 스텝이 없다", "부른 함수와 인자는 하나로 정해진다", "값으로 응답하면 그 자리에 값이 들어간다"가 나온다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Jeongbon.Rules

set_option maxHeartbeats 16000000 in
/-- 응답이 늘면 스텝도 는다 -/
theorem step_mono [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] {h1 h2 : «$hostcall.Impl»}
    (hm : ∀ hf s args r, r ∈ @«$hostcall» h1 hf s args → r ∈ @«$hostcall» h2 hf s args) {c c' : config}
    (h : @Step _ _ _ _ _ _ _ _ _ _ _ _ h1 c c') : @Step _ _ _ _ _ _ _ _ _ _ _ _ h2 c c' := by
  letI := h2
  induction h
  case «call_ref-hostfunc-res» a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
    refine Step.«call_ref-hostfunc-res» a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ?_ ?_
    · revert a17; split
      · intro a17
        have := hm _ _ _ _ (by simpa [bind] using a17)
        simp only [bind, Option.bind_some, Option.some.injEq, decide_eq_true_eq]
        exact List.length_pos_of_mem this
      · intro a17; simp [bind] at a17
    · revert a17; split
      · intro a17
        have := hm _ _ _ _ (by simpa [bind] using a17)
        simpa [bind] using this
      · intro a17; simp [bind] at a17
  case «call_ref-hostfunc-div» a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
    refine Step.«call_ref-hostfunc-div» a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 ?_ ?_
    · revert a16; split
      · intro a16
        have := hm _ _ _ _ (by simpa [bind] using a16)
        simp only [bind, Option.bind_some, Option.some.injEq, decide_eq_true_eq]
        exact List.length_pos_of_mem this
      · intro a16; simp [bind] at a16
    · revert a16; split
      · intro a16
        have := hm _ _ _ _ (by simpa [bind] using a16)
        simpa [bind] using this
      · intro a16; simp [bind] at a16
  case pure => apply Step.pure <;> assumption
  case read => apply Step.read <;> assumption
  case «ctxt-instrs» => apply Step.«ctxt-instrs» <;> assumption
  case «ctxt-label» => apply Step.«ctxt-label» <;> assumption
  case «ctxt-handler» => apply Step.«ctxt-handler» <;> assumption
  case «ctxt-frame» => apply Step.«ctxt-frame» <;> assumption
  case «call_ref-null» => apply Step.«call_ref-null» <;> assumption
  case «call_ref-func» a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => exact Step.«call_ref-func» a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  case throw a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => exact Step.throw a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  case «local.set» => apply Step.«local.set» <;> assumption
  case «global.set» => apply Step.«global.set» <;> assumption
  case «table.set-oob_I32» => apply Step.«table.set-oob_I32» <;> assumption
  case «table.set-oob_I64» => apply Step.«table.set-oob_I64» <;> assumption
  case «table.set-val_I32» => apply Step.«table.set-val_I32» <;> assumption
  case «table.set-val_I64» => apply Step.«table.set-val_I64» <;> assumption
  case «table.grow-succeed_I32» => apply Step.«table.grow-succeed_I32» <;> assumption
  case «table.grow-succeed_I64» => apply Step.«table.grow-succeed_I64» <;> assumption
  case «table.grow-fail_I32» => apply Step.«table.grow-fail_I32» <;> assumption
  case «table.grow-fail_I64» => apply Step.«table.grow-fail_I64» <;> assumption
  case «elem.drop» => apply Step.«elem.drop» <;> assumption
  case «store-num-oob_I32_I32» => apply Step.«store-num-oob_I32_I32» <;> assumption
  case «store-num-oob_I32_I64» => apply Step.«store-num-oob_I32_I64» <;> assumption
  case «store-num-oob_I32_F32» => apply Step.«store-num-oob_I32_F32» <;> assumption
  case «store-num-oob_I32_F64» => apply Step.«store-num-oob_I32_F64» <;> assumption
  case «store-num-oob_I64_I32» => apply Step.«store-num-oob_I64_I32» <;> assumption
  case «store-num-oob_I64_I64» => apply Step.«store-num-oob_I64_I64» <;> assumption
  case «store-num-oob_I64_F32» => apply Step.«store-num-oob_I64_F32» <;> assumption
  case «store-num-oob_I64_F64» => apply Step.«store-num-oob_I64_F64» <;> assumption
  case «store-num-val_I32_I32» => apply Step.«store-num-val_I32_I32» <;> assumption
  case «store-num-val_I32_I64» => apply Step.«store-num-val_I32_I64» <;> assumption
  case «store-num-val_I32_F32» => apply Step.«store-num-val_I32_F32» <;> assumption
  case «store-num-val_I32_F64» => apply Step.«store-num-val_I32_F64» <;> assumption
  case «store-num-val_I64_I32» => apply Step.«store-num-val_I64_I32» <;> assumption
  case «store-num-val_I64_I64» => apply Step.«store-num-val_I64_I64» <;> assumption
  case «store-num-val_I64_F32» => apply Step.«store-num-val_I64_F32» <;> assumption
  case «store-num-val_I64_F64» => apply Step.«store-num-val_I64_F64» <;> assumption
  case «store-pack-oob_I32_I32» => apply Step.«store-pack-oob_I32_I32» <;> assumption
  case «store-pack-oob_I32_I64» => apply Step.«store-pack-oob_I32_I64» <;> assumption
  case «store-pack-oob_I64_I32» => apply Step.«store-pack-oob_I64_I32» <;> assumption
  case «store-pack-oob_I64_I64» => apply Step.«store-pack-oob_I64_I64» <;> assumption
  case «store-pack-val_I32_I32» => apply Step.«store-pack-val_I32_I32» <;> assumption
  case «store-pack-val_I32_I64» => apply Step.«store-pack-val_I32_I64» <;> assumption
  case «store-pack-val_I64_I32» => apply Step.«store-pack-val_I64_I32» <;> assumption
  case «store-pack-val_I64_I64» => apply Step.«store-pack-val_I64_I64» <;> assumption
  case «vstore-oob_I32» => apply Step.«vstore-oob_I32» <;> assumption
  case «vstore-oob_I64» => apply Step.«vstore-oob_I64» <;> assumption
  case «vstore-val_I32» => apply Step.«vstore-val_I32» <;> assumption
  case «vstore-val_I64» => apply Step.«vstore-val_I64» <;> assumption
  case «vstore_lane-oob_I32» => apply Step.«vstore_lane-oob_I32» <;> assumption
  case «vstore_lane-oob_I64» => apply Step.«vstore_lane-oob_I64» <;> assumption
  case «vstore_lane-val_I32_I32» => apply Step.«vstore_lane-val_I32_I32» <;> assumption
  case «vstore_lane-val_I32_I64» => apply Step.«vstore_lane-val_I32_I64» <;> assumption
  case «vstore_lane-val_I32_I8» => apply Step.«vstore_lane-val_I32_I8» <;> assumption
  case «vstore_lane-val_I32_I16» => apply Step.«vstore_lane-val_I32_I16» <;> assumption
  case «vstore_lane-val_I64_I32» => apply Step.«vstore_lane-val_I64_I32» <;> assumption
  case «vstore_lane-val_I64_I64» => apply Step.«vstore_lane-val_I64_I64» <;> assumption
  case «vstore_lane-val_I64_I8» => apply Step.«vstore_lane-val_I64_I8» <;> assumption
  case «vstore_lane-val_I64_I16» => apply Step.«vstore_lane-val_I64_I16» <;> assumption
  case «atomic.store-trap_I32_I32» => apply Step.«atomic.store-trap_I32_I32» <;> assumption
  case «atomic.store-trap_I32_I64» => apply Step.«atomic.store-trap_I32_I64» <;> assumption
  case «atomic.store-trap_I64_I32» => apply Step.«atomic.store-trap_I64_I32» <;> assumption
  case «atomic.store-trap_I64_I64» => apply Step.«atomic.store-trap_I64_I64» <;> assumption
  case «atomic.store-val_I32_I32» => apply Step.«atomic.store-val_I32_I32» <;> assumption
  case «atomic.store-val_I32_I64» => apply Step.«atomic.store-val_I32_I64» <;> assumption
  case «atomic.store-val_I64_I32» => apply Step.«atomic.store-val_I64_I32» <;> assumption
  case «atomic.store-val_I64_I64» => apply Step.«atomic.store-val_I64_I64» <;> assumption
  case «atomic.rmw-trap_I32_I32» => apply Step.«atomic.rmw-trap_I32_I32» <;> assumption
  case «atomic.rmw-trap_I32_I64» => apply Step.«atomic.rmw-trap_I32_I64» <;> assumption
  case «atomic.rmw-trap_I64_I32» => apply Step.«atomic.rmw-trap_I64_I32» <;> assumption
  case «atomic.rmw-trap_I64_I64» => apply Step.«atomic.rmw-trap_I64_I64» <;> assumption
  case «atomic.rmw-val_I32_I32» => apply Step.«atomic.rmw-val_I32_I32» <;> assumption
  case «atomic.rmw-val_I32_I64» => apply Step.«atomic.rmw-val_I32_I64» <;> assumption
  case «atomic.rmw-val_I64_I32» => apply Step.«atomic.rmw-val_I64_I32» <;> assumption
  case «atomic.rmw-val_I64_I64» => apply Step.«atomic.rmw-val_I64_I64» <;> assumption
  case «atomic.cmpxchg-trap_I32_I32» => apply Step.«atomic.cmpxchg-trap_I32_I32» <;> assumption
  case «atomic.cmpxchg-trap_I32_I64» => apply Step.«atomic.cmpxchg-trap_I32_I64» <;> assumption
  case «atomic.cmpxchg-trap_I64_I32» => apply Step.«atomic.cmpxchg-trap_I64_I32» <;> assumption
  case «atomic.cmpxchg-trap_I64_I64» => apply Step.«atomic.cmpxchg-trap_I64_I64» <;> assumption
  case «atomic.cmpxchg-eq_I32_I32» => apply Step.«atomic.cmpxchg-eq_I32_I32» <;> assumption
  case «atomic.cmpxchg-eq_I32_I64» => apply Step.«atomic.cmpxchg-eq_I32_I64» <;> assumption
  case «atomic.cmpxchg-eq_I64_I32» => apply Step.«atomic.cmpxchg-eq_I64_I32» <;> assumption
  case «atomic.cmpxchg-eq_I64_I64» => apply Step.«atomic.cmpxchg-eq_I64_I64» <;> assumption
  case «atomic.cmpxchg-ne_I32_I32» => apply Step.«atomic.cmpxchg-ne_I32_I32» <;> assumption
  case «atomic.cmpxchg-ne_I32_I64» => apply Step.«atomic.cmpxchg-ne_I32_I64» <;> assumption
  case «atomic.cmpxchg-ne_I64_I32» => apply Step.«atomic.cmpxchg-ne_I64_I32» <;> assumption
  case «atomic.cmpxchg-ne_I64_I64» => apply Step.«atomic.cmpxchg-ne_I64_I64» <;> assumption
  case «memory.grow-succeed_I32» => apply Step.«memory.grow-succeed_I32» <;> assumption
  case «memory.grow-succeed_I64» => apply Step.«memory.grow-succeed_I64» <;> assumption
  case «memory.grow-fail_I32» => apply Step.«memory.grow-fail_I32» <;> assumption
  case «memory.grow-fail_I64» => apply Step.«memory.grow-fail_I64» <;> assumption
  case «data.drop» => apply Step.«data.drop» <;> assumption
  case «struct.new» => apply Step.«struct.new» <;> assumption
  case «struct.set-null» => apply Step.«struct.set-null» <;> assumption
  case «struct.set-struct» => apply Step.«struct.set-struct» <;> assumption
  case «array.new_fixed» => apply Step.«array.new_fixed» <;> assumption
  case «array.set-null» => apply Step.«array.set-null» <;> assumption
  case «array.set-oob» => apply Step.«array.set-oob» <;> assumption
  case «array.set-array» => apply Step.«array.set-array» <;> assumption

theorem valsOf_map' (vs : List val) : valsOf (vs.map val.to_instr) = some vs := by
  induction vs with
  | nil => rfl
  | cons v r ih =>
    simp only [List.map_cons, valsOf, List.mapM_cons] at ih ⊢
    rw [show instrVal? v.to_instr = some v by cases v <;> rfl]
    simp [ih]

/-- 호스트 함수를 부르는 자리의 `call_ref` 스텝은 호스트의 응답 하나다 -/
theorem base_call_host [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
    {S : store} {g : frame} {z' : state} {V2 l'' : List instr} {a : addr} {yy : typeuse} {fi : funcinst} {hn : String} {t1 t2 : List valtype}
    (hfi : S.FUNCS[a]? = some fi) (hcode : fi.CODE = ._HOSTFUNC hn)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (hlast : V2 ≠ [] → V2.getLast? = some (.«REF.FUNC_ADDR» a))
    (hbot : ∀ args, hostcallresult.BOT ∉ «$hostcall» (._HOSTFUNC hn) S args)
    (hb : BaseOf (.CALL_REF yy) (.«%;%» (.«%;%» S g) (V2 ++ [.CALL_REF yy])) (.«%;%» z' l'')) :
    ∃ args s' r, V2 = args.map val.to_instr ++ [.«REF.FUNC_ADDR» a] ∧ args.length = t1.length ∧
      hostcallresult.RES s' r ∈ «$hostcall» (._HOSTFUNC hn) S args ∧ z' = .«%;%» s' g ∧ l'' = «$lift_result» r := by
  change «Base.CALL_REF» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S g) (V2 ++ [instr.CALL_REF yy]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «s_call_ref-null» h1 h2 =>
    injection hc with e1 e2
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
    simp at hlast
  | «s_call_ref-func» h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    injection hc with e1 e2
    subst e1
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = (_ ++ [_]) ++ [_] by simpa using e2)
    simp at hlast; subst hlast
    rename_i n1 args a yy' m1 f1 body1 fi1 t1' t2' x1 ts1
    have hfi1 : fi1 = fi := by
      revert h13; simp only [«$s», «$store»]; rw [hfi]; intro h13; exact (ofDec (Option.some.inj h13)).symm
    subst hfi1
    have := ofDec h16; rw [hcode] at this; cases this
  | @«s_call_ref-hostfunc-res» s1 f1 n1 args a1 yy1 s2 res fi1 t1' m1 t2' hn1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    injection hc with e1 e2; injection hc' with e3 e4
    injection e1 with e5 e6; subst e5; subst e6; subst e3; subst e4
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = (_ ++ [_]) ++ [_] by simpa using e2)
    simp at hlast; subst hlast
    have hfi1 : fi1 = fi := by
      revert h12; rw [hfi]; intro h12; exact (ofDec (Option.some.inj h12)).symm
    subst hfi1
    have e7 := ofDec h15; rw [hcode] at e7; cases e7
    have hl : args.length = n1 := by
      by_cases e : args.length = n1
      · exact e
      · simp [e] at h1
    have hn : t1'.length = n1 ∧ list.«%».ok? valtype t1' = some (list.«%» t1') ∧
        list.«%».ok? valtype t2' = some (list.«%» t2') ∧ t2'.length = m1 := by
      revert h13; unfold list.«%».ok?
      by_cases e1 : t1'.length = n1
      case neg => simp [e1, bind, Option.bind]
      subst e1
      by_cases e2 : t2'.length = m1
      case neg => by_cases e3 : t1'.length < 4294967296 <;> simp [e2, e3, bind, Option.bind]
      subst e2
      by_cases e3 : t1'.length < 4294967296 <;> by_cases e4 : t2'.length < 4294967296 <;>
        simp [e3, e4, bind, Option.bind]
    obtain ⟨rfl, hok1, hok2, rfl⟩ := hn
    have he := h14 (.«FUNC%->%» (list.«%» t1') (list.«%» t2')) (by simp [hok1, hok2, bind, Option.bind])
    have := expand_det hexp he
    simp only [comptype.«FUNC%->%».injEq, list.«%».injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨args, s2, res, rfl, hl, ?_, rfl, rfl⟩
    simpa [hl, bind] using h17
  | @«s_call_ref-hostfunc-div» s1 f1 n1 args a1 yy1 fi1 t1' m1 t2' hn1 h1 h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    injection hc with e1 e2
    injection e1 with e5 e6; subst e5; subst e6
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = (_ ++ [_]) ++ [_] by simpa using e2)
    simp at hlast; subst hlast
    have hfi1 : fi1 = fi := by
      revert h10; rw [hfi]; intro h10; exact (ofDec (Option.some.inj h10)).symm
    subst hfi1
    have e7 := ofDec h13; rw [hcode] at e7; cases e7
    exfalso
    revert h15; split
    · intro h15; exact hbot _ (by simpa [bind] using h15)
    · intro h15; simp [bind] at h15

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]

/-- 응답이 있는 호스트 아래에서 redex 자리의 한 스텝 -/
theorem one_host [«$hostcall.Impl»] {S : store} {g : frame} {V0 args : List val} {a : addr} {yy : typeuse} {fi : funcinst} {hn : String} {t1 t2 : List valtype}
    (hS : store.wf S) (hg : frame.wf g) (hV : ∀ v ∈ V0, val.wf v) (hargs : ∀ v ∈ args, val.wf v) (hyy : typeuse.wf yy)
    (hfi : S.FUNCS[a]? = some fi) (hfiw : funcinst.wf fi) (hcode : fi.CODE = ._HOSTFUNC hn)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t) (hlen : args.length = t1.length)
    (h1 : t1.length < 2^32) (h2 : t2.length < 2^32)
    (hbot : ∀ args, hostcallresult.BOT ∉ «$hostcall» (._HOSTFUNC hn) S args)
    {s0 : store} {r0 : result} (hs0 : store.wf s0) (hr0 : result.wf r0) (hin : hostcallresult.RES s0 r0 ∈ «$hostcall» (._HOSTFUNC hn) S args) :
    OneS S g ((V0 ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] ++ [.CALL_REF yy]) (fun S' l =>
      ∃ r, hostcallresult.RES S' r ∈ «$hostcall» (._HOSTFUNC hn) S args ∧ l = V0.map val.to_instr ++ «$lift_result» r) := by
  have hz : state.wf (.«%;%» S g) := .«%;%» hS hg
  have hVa : AllVal ((V0 ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a]) := allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩
  have hrw : WfL («$lift_result» r0) := by
    cases hr0 with
    | _VALS h => exact wfL_vals h
    | «(REF.EXN_ADDR%)THROW_REF» =>
      simp only [«$lift_result», WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨instr.wf.«REF.EXN_ADDR», instr.wf.THROW_REF⟩
    | TRAP => simp only [«$lift_result», WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact instr.wf.TRAP
  refine ⟨⟨_, .CALL_REF yy, [], by simp, hVa, rfl, by simp, by simp⟩, ⟨s0, V0.map val.to_instr ++ «$lift_result» r0, ?_, hs0, wfL_append.mpr ⟨wfL_vals hV, hrw⟩⟩, ?_⟩
  · have hs : Step (.«%;%» (.«%;%» S g) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy])) (.«%;%» (.«%;%» s0 g) («$lift_result» r0)) := by
      refine «Base.CALL_REF.sound» (.«s_call_ref-hostfunc-res» (n' := t1.length) (m' := t2.length) (hf := hn) (fi := fi)
        (by simp [hlen]) hS hg hargs hyy hs0 hr0 hfiw ht1 ht2 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · have := List.getElem?_eq_some_iff.mp hfi; simp [this.1]
      · simp [hfi]
      · simp [ok32 h1, ok32 h2, bind, Option.bind]
      · intro v hv; simp [ok32 h1, ok32 h2, bind, Option.bind] at hv; subst hv; exact hexp
      · simp [hcode]
      · simp only [hlen, ite_true, bind, Option.bind_some, Option.some.injEq, decide_eq_true_eq]; exact List.length_pos_of_mem hin
      · simpa [hlen, bind] using hin
    have := step_ctxt (is1 := []) hz hV (by
        intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with hv | rfl | rfl
        · exact wfL_vals hargs v hv
        · exact instr.wf.«REF.FUNC_ADDR»
        · exact instr.wf.CALL_REF hyy) (by simp) (.«%;%» hs0 hg) hrw hs
    simpa using this
  · intro z' r hst
    obtain ⟨W, V2, l'', hV', rfl, hb⟩ := step_inv hVa rfl (by simp) (by simp) hst
    have hne : V2 ≠ [] → V2.getLast? = some (.«REF.FUNC_ADDR» a) := by
      intro hn
      obtain ⟨L, b, rfl⟩ := (List.eq_nil_or_concat V2).resolve_left hn
      have : (V0 ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] = (W ++ L) ++ [b] := by simpa using hV'
      simp [(snoc_inv this).2]
    obtain ⟨args', s', r, rfl, hl', hm, rfl, rfl⟩ := base_call_host hfi hcode hexp hne hbot hb
    have hV2 : (V0 ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] = W ++ args'.map val.to_instr ++ [.«REF.FUNC_ADDR» a] := by simpa using hV'
    have hV3 := (List.append_inj' hV2 rfl).1
    rw [List.map_append] at hV3
    obtain ⟨e1, e2⟩ := List.append_inj' hV3 (by simp [hlen, hl'])
    have e3 : args' = args := by
      have := congrArg valsOf e2
      rw [valsOf_map', valsOf_map'] at this; exact (Option.some.inj this).symm
    subst e3; subst e1
    exact ⟨s', rfl, r, hm, rfl⟩
end

/-! ## 전체 설정에서 -/

macro "useImpl " I:term : tactic =>
  `(tactic| (
    letI := ($I).nd; letI := ($I).fmadd; letI := ($I).fmin; letI := ($I).fmax; letI := ($I).idot; letI := ($I).idotAdd
    letI := ($I).iq15mulr; letI := ($I).truncU; letI := ($I).truncS; letI := ($I).swizzle; letI := ($I).laneselect; letI := ($I).rtrunc))

/-- 설정 `(F; l)`의 redex가 호스트 함수 `fa`를 인자 `args`로 부르는 자리. `K r`은 결과 `r`이 들어간 뒤의 목록이다. -/
structure AtHost (F : frame) (l : List instr) (fa : Nat) (fi : funcinst) (t1 t2 : List valtype) (args : List val) (K : List instr → List instr) : Prop where
  red : ∃ g V0 yy k, focus F l = some (g, (V0 ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» fa], .CALL_REF yy, k) ∧ K = fun r => k (V0.map val.to_instr ++ r)
  wfF : frame.wf F
  wfl : WfL l
  fiw : funcinst.wf fi
  code : fi.CODE = ._HOSTFUNC (toString fa)
  exp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2))
  w1 : ∀ t ∈ t1, valtype.wf t
  w2 : ∀ t ∈ t2, valtype.wf t
  len : args.length = t1.length
  l1 : t1.length < 2 ^ 32
  l2 : t2.length < 2 ^ 32

theorem wfL_vals_inv {vs : List val} (h : WfL (vs.map val.to_instr)) : ∀ v ∈ vs, val.wf v := by
  intro v hv
  have := h _ (List.mem_map_of_mem hv)
  cases v <;> cases this <;> constructor <;> assumption

theorem mem_respond {fa : Nat} {s : store} {args : List val} {s' : store} {r : result} {hf : hostfunc} {s0 : store} {args0 : List val} {x : hostcallresult} :
    x ∈ (respond fa s args s' r).val hf s0 args0 ↔ (hf = ._HOSTFUNC (toString fa) ∧ s0 = s ∧ args0 = args) ∧ x = .RES s' r := by
  unfold respond; simp only
  split
  · rename_i h; simp [h]
  · rename_i h; exact ⟨fun h1 => (by cases h1), fun h1 => absurd h1.1 h⟩

/-- 응답 하나를 더한 호스트 -/
noncomputable def withResp (h : «$hostcall.Impl») (fa : Nat) (s : store) (args : List val) (s' : store) (r : result) : «$hostcall.Impl» :=
  ⟨fun hf s0 args0 => h.val hf s0 args0 ++ (respond fa s args s' r).val hf s0 args0⟩

variable {F : frame} {l : List instr} {fa : Nat} {fi : funcinst} {t1 t2 : List valtype} {args : List val} {K : List instr → List instr}

/-- 문맥은 깊이를 늘리지 않는다 -/
theorem focusAt_sdepth : ∀ (l : List instr) {F g : frame} {acc vs : List instr} {i : instr} {k : List instr → List instr},
    focusAt F acc l = some (g, vs, i, k) → ∀ r, sdepth r = 0 → sdepth (k r) ≤ sdepth (acc ++ l)
  | [], F, g, acc, vs, i, k, h, r, hr => by rw [focusAt_allVal fun _ h => by cases h] at h; cases h
  | j :: t, F, g, acc, vs, i, k, h, r, hr => by
    cases hv : isValI j with
    | true =>
      rw [focusAt_val hv] at h
      have := focusAt_sdepth t h r hr
      simpa using this
    | false =>
      rcases focusAt_nv (F := F) (acc := acc) (r := t) hv with ⟨G, b, g1, vs1, j1, k1, h1, h2, h3⟩ | ⟨h1, h2⟩
      · have := inner_size h1
        rw [h3] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have h4 := focusAt_sdepth b h2 r hr
        rw [List.nil_append] at h4
        cases j <;> simp only [inner, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;>
          simp only [putIn, sdepth_append, sdepth] <;> omega
      · rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [sdepth_append, sdepth_append, sdepth_cons j t, hr]; omega
termination_by l => sizeOf l

theorem AtHost.sdepth (A : AtHost F l fa fi t1 t2 args K) (vs : List val) : Logic.sdepth (K (vs.map val.to_instr)) ≤ Logic.sdepth l := by
  obtain ⟨g, V0, yy, k, hfo, rfl⟩ := A.red
  have := focusAt_sdepth l hfo (V0.map val.to_instr ++ vs.map val.to_instr) (by rw [sdepth_append, sdepth_vals, sdepth_vals]; rfl)
  simpa using this

theorem AtHost.one (A : AtHost F l fa fi t1 t2 args K) (I : Impl) (h : «$hostcall.Impl») (hbot : ∀ hf s args, hostcallresult.BOT ∉ h.val hf s args)
    {s : store} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi) {s0 : store} {r0 : result} (hs0 : store.wf s0) (hr0 : result.wf r0) :
    @OneS I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect I.rtrunc (withResp h fa s args s0 r0)
      s F l (fun S' l' => ∃ r, hostcallresult.RES S' r ∈ (withResp h fa s args s0 r0).val (._HOSTFUNC (toString fa)) s args ∧ l' = K («$lift_result» r)) := by
  useImpl I
  letI : «$hostcall.Impl» := withResp h fa s args s0 r0
  obtain ⟨g, V0, yy, k, hfo, rfl⟩ := A.red
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := one_focus hs A.wfF A.wfl hfo (by intro G b; simp [inner])
  have hv := wfL_vals_inv (wfL_append.mp h2).1
  have hyy : typeuse.wf yy := by cases h3; assumption
  refine (h6 (one_host (s0 := s0) (r0 := r0) hs h5 (fun v h => hv v (by simp [h])) (fun v h => hv v (by simp [h])) hyy hfi A.fiw A.code A.exp A.w1 A.w2 A.len A.l1 A.l2 ?_ hs0 hr0 ?_)).mono ?_
  · intro args1 hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hbot _ _ _ hm
    · cases (mem_respond.mp hm).2
  · exact List.mem_append.mpr (.inr (mem_respond.mpr ⟨⟨rfl, rfl, rfl⟩, rfl⟩))
  · rintro S' l' ⟨r, rfl, r1, h7, rfl⟩
    exact ⟨r1, h7, rfl⟩

theorem AtHost.act (A : AtHost F l fa fi t1 t2 args K) (I : Impl) {s : store} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi) : Active l := by
  obtain ⟨h, -, -⟩ := A.one I noHost (by intro _ _ _ h; cases h) hs hfi hs result.wf.TRAP
  exact h

/-- 호스트 응답이 있으면 스텝이 있다 -/
theorem AtHost.step (A : AtHost F l fa fi t1 t2 args K) (I : Impl) {s : store} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi)
    {s0 : store} {r0 : result} (hs0 : store.wf s0) (hr0 : result.wf r0) : ∃ c', IStep I (respond fa s args s0 r0) (mkConfig s F l) c' := by
  useImpl I
  obtain ⟨-, ⟨S', r, h, -⟩, -⟩ := A.one I noHost (by intro _ _ _ h; cases h) hs hfi hs0 hr0
  refine ⟨_, step_mono (h1 := withResp noHost fa s args s0 r0) (h2 := respond fa s args s0 r0) ?_ h⟩
  intro hf s1 args1 r1 h1
  rcases List.mem_append.mp h1 with h1 | h1
  · cases h1
  · exact h1

theorem wf_more {s : store} (hs : store.wf s) : ∃ s', store.wf s' ∧ s' ≠ s := by
  cases hs with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    refine ⟨{ TAGS := a1, GLOBALS := a2, MEMS := a3, TABLES := a4, FUNCS := a5, DATAS := a6, ELEMS := a7, STRUCTS := a8, ARRAYS := a9, EXNS := a10 ++ [⟨0, []⟩] },
      .mk h1 h2 h3 h4 h5 h6 h7 h8 h9 ?_, fun e => ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact h10 v hv
      · simp only [List.mem_singleton] at hv; subst hv; exact .mk (by simp)
    · have := congrArg (fun s : store => s.EXNS.length) e; simp at this

/-- **호스트 자리의 스텝은 그 호스트의 응답뿐이다** -/
theorem AtHost.det (A : AtHost F l fa fi t1 t2 args K) (I : Impl) (h : «$hostcall.Impl») (hbot : ∀ hf s args, hostcallresult.BOT ∉ h.val hf s args)
    {s s' : store} {f' : frame} {l' : List instr} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi) (hst : IStep I h (mkConfig s F l) (mkConfig s' f' l')) :
    ∃ r, hostcallresult.RES s' r ∈ h.val (._HOSTFUNC (toString fa)) s args ∧ f' = F ∧ l' = K («$lift_result» r) := by
  useImpl I
  have key : ∀ s0, store.wf s0 → s' = s0 ∨ ∃ r, hostcallresult.RES s' r ∈ h.val (._HOSTFUNC (toString fa)) s args ∧ f' = F ∧ l' = K («$lift_result» r) := by
    intro s0 hs0
    have hst' : IStep I (withResp h fa s args s0 .TRAP) (mkConfig s F l) (mkConfig s' f' l') :=
      step_mono (h1 := h) (h2 := withResp h fa s args s0 .TRAP) (fun hf s args r h => List.mem_append.mpr (.inl h)) hst
    obtain ⟨-, -, hn⟩ := A.one I h hbot hs hfi hs0 result.wf.TRAP
    obtain ⟨S', e, r, hm, hl⟩ := hn _ _ hst'
    injection e with e1 e2; subst e1; subst e2
    rcases List.mem_append.mp hm with hm | hm
    · exact .inr ⟨r, hm, rfl, hl⟩
    · left; have := (mem_respond.mp hm).2; injection this
  obtain ⟨s1, hs1, hne⟩ := wf_more hs
  rcases key s hs with e | h1
  · rcases key s1 hs1 with e' | h1
    · exact absurd (e'.symm.trans e) hne
    · exact h1
  · exact h1

theorem AtHost.nostep (A : AtHost F l fa fi t1 t2 args K) (I : Impl) {s : store} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi) {c' : config} :
    ¬ IStep I noHost (mkConfig s F l) c' := by
  intro h
  cases c' with
  | «%;%» z l' => cases z with
    | «%;%» s' f' =>
      obtain ⟨r, hm, -⟩ := A.det I noHost (by intro _ _ _ h; cases h) hs hfi h; cases hm

theorem respond_bot {fa : Nat} {s : store} {args : List val} {s' : store} {r : result} : ∀ hf s0 args0, hostcallresult.BOT ∉ (respond fa s args s' r).val hf s0 args0 := by
  intro hf s0 args0 hm; cases (mem_respond.mp hm).2

/-- 부르는 함수와 인자는 하나로 정해진다 -/
theorem AtHost.calling (A : AtHost F l fa fi t1 t2 args K) (I : Impl) {s : store} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi) {fa' : Nat} {args' : List val}
    (h : CallingHost I s F l fa' args') : fa' = fa ∧ args' = args := by
  obtain ⟨-, s', r, c', h⟩ := h
  cases c' with
  | «%;%» z l' => cases z with
    | «%;%» s1 f' =>
      obtain ⟨r, hm, -⟩ := A.det I _ respond_bot hs hfi h
      obtain ⟨⟨e1, -, e2⟩, -⟩ := mem_respond.mp hm
      simp only [hostfunc._HOSTFUNC.injEq] at e1
      exact ⟨(Nat.repr_inj.mp e1).symm, e2.symm⟩

/-- 값으로 응답한 뒤 -/
theorem AtHost.ret (A : AtHost F l fa fi t1 t2 args K) (I : Impl) {s s' : store} {f' : frame} {l' : List instr} {vs : List val} (hs : store.wf s) (hfi : s.FUNCS[fa]? = some fi)
    (h : IStep I (respond fa s args s (._VALS vs)) (mkConfig s F l) (mkConfig s' f' l')) : s' = s ∧ f' = F ∧ l' = K (vs.map val.to_instr) := by
  obtain ⟨r, hm, e, hl⟩ := A.det I _ respond_bot hs hfi h
  have := (mem_respond.mp hm).2
  simp only [hostcallresult.RES.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, e, hl⟩

end Jeongbon.Logic
