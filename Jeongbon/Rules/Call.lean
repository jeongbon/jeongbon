import Jeongbon.Rules.Gen
import Jeongbon.Logic.Escape

/-!
# 함수 호출 일반 정리 (무신뢰, design.md 6절 "호출과 종료")

호출 한 번(`args`, 함수 참조, `call_ref`)을 "레이블로 감싼 본문이 계약 `Q`로 끝난다"로 줄인다.
본문의 끝은 값으로 끝나거나(`l = vs`), `return`으로 끝난다(`ws ++ vs ++ [return] ++ …`).
엘라보레이터는 함수마다 본문 목표만 증명하면 된다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

/-- 함수 본문(레이블 안)의 끝: 결과 값 `vs`(길이 `n`)가 저장소와 함께 `Q`를 만족한다. -/
def FnEnd (n : Nat) (Q : store → List val → Prop) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ ∃ ws vs : List val, (∀ v ∈ ws, val.wf v) ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n ∧
    Q («$sof» z) vs ∧
    (l = vs.map val.to_instr ∨ ∃ instrs, WfL instrs ∧ l = (ws ++ vs).map val.to_instr ++ .RETURN :: instrs)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem wp_invoke {Φ : state → List instr → Prop} {Q : store → List val → Prop}
    {S : store} {fo : frame} {args : List val}
    {a : addr} {yy : typeuse} {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr}
    {t1 t2 : List valtype} {ds : List (Option val)}
    (hS : store.wf S) (hfo : frame.wf fo) (hargs : ∀ v ∈ args, val.wf v)
    (hyy : typeuse.wf yy) (hfi : S.FUNCS[a]? = some fi) (hfiw : funcinst.wf fi)
    (hcode : fi.CODE = .FUNC x (ts.map .LOCAL) body)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t) (hts : ∀ t ∈ ts, valtype.wf t)
    (hx : idx.wf x) (hbody : WfL body) (hlen : args.length = t1.length)
    (h1 : t1.length < 2^32) (h2 : t2.length < 2^32)
    (hds : ts.mapM «$default_» = some ds) (hf : frame.wf (callFrame fi args ds))
    (hflat : sdepth body = 0) (hd : 1 ≤ R.dep ∨ R.trap)
    (hb : WPK R.down (FnEnd t2.length Q) (.«%;%» S (callFrame fi args ds)) [.«LABEL_%{%}%» t2.length [] body])
    (hpost : ∀ S' vs, Q S' vs → store.wf S' → (∀ v ∈ vs, val.wf v) →
      WPK R Φ (.«%;%» S' fo) (vs.map val.to_instr)) :
    WPK R Φ (.«%;%» S fo) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]) := by
  have hz : state.wf (.«%;%» S fo) := .«%;%» hS hfo
  have := wp_call_ref (R := R) (Φ := Φ) (W := []) (rest := []) hz (by simp) hargs (by simp [WfL]) hyy
    (by simpa [«$s», «$store»] using hfi) hfiw hcode hexp ht1 ht2 hts hx hbody hlen h1 h2 hds hf hflat hd ?_
  · simpa using this
  have := wp_frame (R := R) (Φ := Φ) (Ψ := FnEnd t2.length Q) (V := []) (rest := []) (k := t2.length)
    (fo := fo) (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) hfo hd ?_ hb S _ rfl hf
  · simpa using this
  rintro s' fi' b' ⟨hz', ws, vs, hws, hvs, hl, hQ, hend⟩
  have hs' : store.wf s' := by cases hz'; assumption
  have hfi' : frame.wf fi' := by cases hz'; assumption
  have hzo : state.wf (.«%;%» s' fo) := .«%;%» hs' hfo
  have hk : WPK R Φ (.«%;%» s' fo) ([] ++ vs.map val.to_instr ++ []) := by
    simpa using hpost s' vs hQ hs' hvs
  rcases hend with rfl | ⟨instrs, hins, rfl⟩
  · exact wp_frame_vals hzo (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) hfi' hvs hl hk
  · exact wp_return_frame hzo (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) hfi' hws hvs hins hl hk

end
end Jeongbon.Rules
