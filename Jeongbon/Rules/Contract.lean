import Jeongbon.Rules.Call
import Jeongbon.Rules.Local
import Jeongbon.Logic.Tail

/-!
# 함수 계약 (무신뢰, design.md 6절 "호출과 종료")

`Contract R a n Pre Post`: 주소 `a`의 함수를 인자 `args`로 부르면(`ref.func_addr a; call_ref`),
`Pre S args`일 때 결과 `vs`(길이 `n`)와 새 저장소 `S'`가 `Post S args S' vs`를 만족하며 이어 간다.
호출 앞의 값 `W`, 뒤의 명령 `rest`, 부르는 쪽 틀 `fo`, 타입 표시 `yy`에 대해 일반화되어 있어
부르는 쪽은 문맥 안에서 그대로 쓴다. 함수마다 본문을 한 번 증명하면(`contract_of_body`) 부르는 곳마다 다시 보지 않는다.
재귀 함수는 감소량에 대한 귀납 가정(작은 인자에 대한 계약)을 들고 본문을 증명한다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

/-- 함수 인스턴스의 정적 사실 (코드, 타입, 지역 변수 기본값) -/
structure FnFacts (fi : funcinst) (x : idx) (ts : List valtype) (body : List instr) (t1 t2 : List valtype)
    (ds : List (Option val)) : Prop where
  hfiw : funcinst.wf fi
  hcode : fi.CODE = .FUNC x (ts.map .LOCAL) body
  hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2))
  ht1 : ∀ t ∈ t1, valtype.wf t
  ht2 : ∀ t ∈ t2, valtype.wf t
  hts : ∀ t ∈ ts, valtype.wf t
  hx : idx.wf x
  hbody : WfL body
  hflat : sdepth body = 0
  h1 : t1.length < 2^32
  h2 : t2.length < 2^32
  hds : ts.mapM «$default_» = some ds
  hdsw : ∀ v ∈ ds, ∀ w, v = some w → val.wf w

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem store_func_wf {S : store} {a : addr} {fi : funcinst} (hS : store.wf S) (h : S.FUNCS[a]? = some fi) :
    funcinst.wf fi := by
  cases hS with
  | mk _ _ _ _ hf => exact hf fi (List.mem_of_getElem? h)

/-- 함수 계약 (연속 전달형) -/
def Contract (R : Foot) (a : addr) (k n : Nat) (Pre : store → List val → Prop)
    (Post : store → List val → store → List val → Prop) : Prop :=
  ∀ (S : store) (args : List val), args.length = k → Pre S args → store.wf S → (∀ v ∈ args, val.wf v) →
  ∀ (Φ : state → List instr → Prop) (fo : frame) (W : List val) (rest : List instr) (yy : typeuse),
    frame.wf fo → typeuse.wf yy → (∀ v ∈ W, val.wf v) → WfL rest →
    (∀ S' vs, Post S args S' vs → store.wf S' → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' fo) (W.map val.to_instr ++ vs.map val.to_instr ++ rest)) →
    WPK R Φ (.«%;%» S fo) ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest)

theorem callFrame_wf {fi : funcinst} {args : List val} {ds : List (Option val)} (hfi : funcinst.wf fi)
    (hargs : ∀ v ∈ args, val.wf v) (hds : ∀ v ∈ ds, ∀ w, v = some w → val.wf w) :
    frame.wf (callFrame fi args ds) := by
  unfold callFrame
  refine frame.wf.mk ?_ ?_
  · intro v hv w hw
    simp only [List.mem_append, List.mem_map] at hv
    rcases hv with ⟨u, hu, e⟩ | hv
    · subst e; injection hw with hw; subst hw; exact hargs _ hu
    · exact hds v hv w hw
  · cases hfi; assumption

/-- 본문 증명에서 계약으로 -/
theorem contract_of_body {R : Foot} {a : addr} {n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop}
    {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    {ds : List (Option val)} {k : Nat} (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k)
    (hn : t2.length = n)
    (hd : 1 ≤ R.dep ∨ R.trap)
    (hfa : ∀ S args, Pre S args → S.FUNCS[a]? = some fi)
    (hb : ∀ S args, args.length = k → Pre S args → store.wf S → (∀ v ∈ args, val.wf v) →
      WPK R.down (FnEnd n (Post S args)) (.«%;%» S (callFrame fi args ds)) [.«LABEL_%{%}%» n [] body]) :
    Contract R a k n Pre Post := by
  intro S args hl hpre hS hargs Φ fo W rest yy hfo hyy hW hrest hpost
  subst hn
  have hz : state.wf (.«%;%» S fo) := .«%;%» hS hfo
  have hf := callFrame_wf (args := args) hF.hfiw hargs hF.hdsw
  rw [show (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest =
    (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] ++ [.CALL_REF yy] ++ rest by simp]
  refine wp_call_ref (R := R) (Φ := Φ) (W := W) (rest := rest) hz hW hargs hrest hyy
    (by simpa [«$s», «$store»] using hfa S args hpre) hF.hfiw hF.hcode hF.hexp hF.ht1 hF.ht2 hF.hts hF.hx
    hF.hbody (hl.trans hk.symm) hF.h1 hF.h2 hF.hds hf hF.hflat hd ?_
  have := wp_frame (R := R) (Φ := Φ) (Ψ := FnEnd t2.length (Post S args)) (V := W.map val.to_instr)
    (rest := rest) (k := t2.length) (fo := fo) (allVal_map _) (wfL_vals hW) hrest hfo hd ?_
    (hb S args hl hpre hS hargs) S _ rfl hf
  · simpa using this
  rintro s' fi' b' ⟨hz', ws, vs, hws, hvs, hl, hQ, hend⟩
  have hs' : store.wf s' := by cases hz'; assumption
  have hfi' : frame.wf fi' := by cases hz'; assumption
  have hzo : state.wf (.«%;%» s' fo) := .«%;%» hs' hfo
  have hk := hpost s' vs hQ hs' hvs hl
  rcases hend with rfl | ⟨instrs, hins, rfl⟩
  · exact wp_frame_vals hzo (allVal_map _) (wfL_vals hW) hrest hfi' hvs hl hk
  · exact wp_return_frame hzo (allVal_map _) (wfL_vals hW) hrest hfi' hws hvs hins hl hk

/-- 본문 증명에서 계약으로 (표준 꼴): 본문 증명은 적격한 상태 하나만 받는다. 함수 증명 모듈은 모두 이 정리로 시작한다. -/
theorem contract_of_body' {R : Foot} {a : addr} {n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop}
    {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    {ds : List (Option val)} {k : Nat} (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k)
    (hn : t2.length = n)
    (hd : 1 ≤ R.dep ∨ R.trap)
    (hfa : ∀ S args, Pre S args → S.FUNCS[a]? = some fi)
    (hb : ∀ S args, Pre S args → state.wf (.«%;%» S (callFrame fi args ds)) →
      WPK R.down (FnEnd n (Post S args)) (.«%;%» S (callFrame fi args ds)) [.«LABEL_%{%}%» n [] body]) :
    Contract R a k n Pre Post :=
  contract_of_body hF hk hn hd hfa fun S args _ hp hS ha =>
    hb S args hp (.«%;%» hS (callFrame_wf hF.hfiw ha hF.hdsw))

/-! ## 예외로도 끝나는 계약과 꼬리 호출 -/

/-- 예외로도 끝날 수 있는 함수의 계약: 예외 인스턴스의 주소 `x`가 `T S args S' x`를 만족하며 던져진 채로 이어 간다. -/
def ContractX (R : Foot) (a : addr) (k n : Nat) (Pre : store → List val → Prop)
    (Post : store → List val → store → List val → Prop) (T : store → List val → store → addr → Prop) : Prop :=
  ∀ (S : store) (args : List val), args.length = k → Pre S args → store.wf S → (∀ v ∈ args, val.wf v) →
  ∀ (Φ : state → List instr → Prop) (fo : frame) (W : List val) (rest : List instr) (yy : typeuse),
    frame.wf fo → typeuse.wf yy → (∀ v ∈ W, val.wf v) → WfL rest →
    (∀ S' vs, Post S args S' vs → store.wf S' → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' fo) (W.map val.to_instr ++ vs.map val.to_instr ++ rest)) →
    (∀ S' x', T S args S' x' → store.wf S' →
      WPK R Φ (.«%;%» S' fo) (W.map val.to_instr ++ [.«REF.EXN_ADDR» x', .THROW_REF] ++ rest)) →
    WPK R Φ (.«%;%» S fo) ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest)

/-- 예외를 던지지 않음 -/
abbrev NoThrow : store → List val → store → addr → Prop := fun _ _ _ _ => False

theorem Contract.toX {R : Foot} {a : addr} {k n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop} (h : Contract R a k n Pre Post) :
    ContractX R a k n Pre Post NoThrow :=
  fun S args h1 h2 h3 h4 Φ fo W rest yy h5 h6 h7 h8 hk _ => h S args h1 h2 h3 h4 Φ fo W rest yy h5 h6 h7 h8 hk

theorem ContractX.toC {R : Foot} {a : addr} {k n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop} (h : ContractX R a k n Pre Post NoThrow) :
    Contract R a k n Pre Post :=
  fun S args h1 h2 h3 h4 Φ fo W rest yy h5 h6 h7 h8 hk =>
    h S args h1 h2 h3 h4 Φ fo W rest yy h5 h6 h7 h8 hk (fun _ _ h => h.elim)

theorem down_le (R : Foot) : R.down.Le R := ⟨fun _ _ h => h, id, Nat.sub_le _ _, fun _ h => h⟩

/-- 발자국을 넓힌 계약 -/
theorem ContractX.weaken {R R' : Foot} (hR : R.Le R') {a : addr} {k n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop} {T : store → List val → store → addr → Prop}
    (h : ContractX R a k n Pre Post T) : ContractX R' a k n Pre Post T := by
  intro S args h1 h2 h3 h4 Φ fo W rest yy h5 h6 h7 h8 hk ht
  have := h S args h1 h2 h3 h4 (WPK R' Φ) fo W rest yy h5 h6 h7 h8
    (fun S' vs a1 a2 a3 a4 => .done (hk S' vs a1 a2 a3 a4)) (fun S' x' a1 a2 => .done (ht S' x' a1 a2))
  have := WPK.seq (B := []) (by simp [WfL]) (fun z A' (hz : WPK R' Φ z A') => by simpa using hz) (this.weaken hR)
  simpa using this

/-- 함수 본문의 끝: 값(또는 `return`), 던져진 예외, 꼬리 호출 -/
def FnEndX (R : Foot) (n : Nat) (Q : store → List val → Prop) (QT : store → addr → Prop) (z : state) (l : List instr) : Prop :=
  FnEnd n Q z l ∨
  (state.wf z ∧ ∃ (ws : List val) (x' : addr) (is : List instr), (∀ v ∈ ws, val.wf v) ∧ WfL is ∧ QT («$sof» z) x' ∧
    l = ws.map val.to_instr ++ .«REF.EXN_ADDR» x' :: .THROW_REF :: is) ∨
  (state.wf z ∧ ∃ (ws args : List val) (a : addr) (yy : typeuse) (is : List instr) (Pre : store → List val → Prop)
    (Post : store → List val → store → List val → Prop) (T : store → List val → store → addr → Prop),
    (∀ v ∈ ws, val.wf v) ∧ (∀ v ∈ args, val.wf v) ∧ typeuse.wf yy ∧ WfL is ∧ Arity («$sof» z).FUNCS a args.length ∧
    ContractX R a args.length n Pre Post T ∧ Pre («$sof» z) args ∧ (∀ S' vs, Post («$sof» z) args S' vs → Q S' vs) ∧
    (∀ S' x', T («$sof» z) args S' x' → QT S' x') ∧
    l = (ws ++ args).map val.to_instr ++ .«REF.FUNC_ADDR» a :: .RETURN_CALL_REF yy :: is)

theorem fnEndX_vals {R : Foot} {n : Nat} {Q : store → List val → Prop} {QT : store → addr → Prop} {z : state} {l : List instr}
    (h : FnEnd n Q z l) : FnEndX R n Q QT z l := .inl h

theorem fnEndX_throw {R : Foot} {n : Nat} {Q : store → List val → Prop} {QT : store → addr → Prop} {z : state}
    (ws : List val) {x' : addr} {is : List instr} (hz : state.wf z) (hws : ∀ v ∈ ws, val.wf v) (his : WfL is)
    (h : QT («$sof» z) x') : FnEndX R n Q QT z (ws.map val.to_instr ++ .«REF.EXN_ADDR» x' :: .THROW_REF :: is) :=
  .inr (.inl ⟨hz, ws, x', is, hws, his, h, rfl⟩)

theorem fnEndX_tail {R : Foot} {n k : Nat} {Q : store → List val → Prop} {QT : store → addr → Prop} {S : store} {F : frame}
    (ws args : List val) {a : addr} {yy : typeuse} {is : List instr} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop} {T : store → List val → store → addr → Prop}
    (hz : state.wf (.«%;%» S F)) (hws : ∀ v ∈ ws ++ args, val.wf v) (hyy : typeuse.wf yy) (his : WfL is)
    (hl : args.length = k)
    (ha : Arity S.FUNCS a k) (hC : ContractX R a k n Pre Post T) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → Q S' vs) (hth : ∀ S' x', T S args S' x' → QT S' x') :
    FnEndX R n Q QT (.«%;%» S F) ((ws ++ args).map val.to_instr ++ .«REF.FUNC_ADDR» a :: .RETURN_CALL_REF yy :: is) := by
  subst hl
  exact .inr (.inr ⟨hz, ws, args, a, yy, is, Pre, Post, T, fun v h => hws v (List.mem_append_left _ h),
    fun v h => hws v (List.mem_append_right _ h), hyy, his, ha, hC, hpre, hk, hth, rfl⟩)

/-- 본문 증명에서 계약으로: 예외와 꼬리 호출까지 -/
theorem contractX_of_body {R : Foot} {a : addr} {n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop} {T : store → List val → store → addr → Prop}
    {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    {ds : List (Option val)} {k : Nat} (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k)
    (hn : t2.length = n)
    (hd : 1 ≤ R.dep ∨ R.trap)
    (hfa : ∀ S args, Pre S args → S.FUNCS[a]? = some fi)
    (hb : ∀ S args, Pre S args → state.wf (.«%;%» S (callFrame fi args ds)) →
      WPK R.down (FnEndX R.down n (Post S args) (T S args)) (.«%;%» S (callFrame fi args ds)) [.«LABEL_%{%}%» n [] body]) :
    ContractX R a k n Pre Post T := by
  intro S args hl hpre hS hargs Φ fo W rest yy hfo hyy hW hrest hpost hthr
  subst hn
  have hz : state.wf (.«%;%» S fo) := .«%;%» hS hfo
  have hf := callFrame_wf (args := args) hF.hfiw hargs hF.hdsw
  rw [show (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest =
    (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] ++ [.CALL_REF yy] ++ rest by simp]
  refine wp_call_ref (R := R) (Φ := Φ) (W := W) (rest := rest) hz hW hargs hrest hyy
    (by simpa [«$s», «$store»] using hfa S args hpre) hF.hfiw hF.hcode hF.hexp hF.ht1 hF.ht2 hF.hts hF.hx
    hF.hbody (hl.trans hk.symm) hF.h1 hF.h2 hF.hds hf hF.hflat hd ?_
  have := wp_frame (R := R) (Φ := Φ) (Ψ := FnEndX R.down t2.length (Post S args) (T S args)) (V := W.map val.to_instr)
    (rest := rest) (k := t2.length) (fo := fo) (allVal_map _) (wfL_vals hW) hrest hfo hd ?_
    (hb S args hpre (.«%;%» hS hf)) S _ rfl hf
  · simpa using this
  rintro s' fi' b' (⟨hz', ws, vs, hws, hvs, hl, hQ, hend⟩ | ⟨hz', ws, x', is, hws, his, hQ, rfl⟩ |
    ⟨hz', ws, args', a', yy', is, Pre', Post', T', hws, hargs', hyy', his, har, hC, hpre', hk1, hk2, rfl⟩)
  · have hs' : store.wf s' := by cases hz'; assumption
    have hfi' : frame.wf fi' := by cases hz'; assumption
    have hzo : state.wf (.«%;%» s' fo) := .«%;%» hs' hfo
    have hk := hpost s' vs hQ hs' hvs hl
    rcases hend with rfl | ⟨instrs, hins, rfl⟩
    · exact wp_frame_vals hzo (allVal_map _) (wfL_vals hW) hrest hfi' hvs hl hk
    · exact wp_return_frame hzo (allVal_map _) (wfL_vals hW) hrest hfi' hws hvs hins hl hk
  · have hs' : store.wf s' := by cases hz'; assumption
    have hfi' : frame.wf fi' := by cases hz'; assumption
    have hzo : state.wf (.«%;%» s' fo) := .«%;%» hs' hfo
    refine wp_throw_frame hzo (allVal_map _) (wfL_vals hW) hrest hfi' (hthr s' x' hQ hs') ⟨ws, is, hws, rfl⟩ ?_
    refine wfL_esc hws instr.wf.«REF.EXN_ADDR» ?_
    simpa using wfL_append.mpr ⟨wfL_one instr.wf.THROW_REF, his⟩
  · have hs' : store.wf s' := by cases hz'; assumption
    have hfi' : frame.wf fi' := by cases hz'; assumption
    have hzo : state.wf (.«%;%» s' fo) := .«%;%» hs' hfo
    refine wp_tail_frame hzo (allVal_map _) (wfL_vals hW) hrest hfi' hws hargs' hyy' his har expand_det ?_
    have := (hC.weaken (down_le R)) s' args' rfl hpre' hs' hargs' Φ fo W rest yy' hfo hyy' hW hrest
      (fun S'' vs a1 a2 a3 a4 => hpost S'' vs (hk1 _ _ a1) a2 a3 a4) (fun S'' x' a1 a2 => hthr S'' x' (hk2 _ _ a1) a2)
    simpa using this

/-- 예외를 던지지 않는 함수 (꼬리 호출은 있을 수 있음) -/
theorem contract_of_body_t {R : Foot} {a : addr} {n : Nat} {Pre : store → List val → Prop}
    {Post : store → List val → store → List val → Prop}
    {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    {ds : List (Option val)} {k : Nat} (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k)
    (hn : t2.length = n)
    (hd : 1 ≤ R.dep ∨ R.trap)
    (hfa : ∀ S args, Pre S args → S.FUNCS[a]? = some fi)
    (hb : ∀ S args, Pre S args → state.wf (.«%;%» S (callFrame fi args ds)) →
      WPK R.down (FnEndX R.down n (Post S args) (fun _ _ => False)) (.«%;%» S (callFrame fi args ds)) [.«LABEL_%{%}%» n [] body]) :
    Contract R a k n Pre Post :=
  (contractX_of_body (T := NoThrow) hF hk hn hd hfa hb).toC

theorem Arity.of {S : store} {fs : List funcinst} {a : addr} {m : moduleinst} {x : idx} {ts : List valtype} {body : List instr}
    {t1 t2 : List valtype} {ds : List (Option val)} {k : Nat} (hS : S.FUNCS = fs)
    (h : ∃ fi, S.FUNCS[a]? = some fi ∧ fi.MODULE = m ∧ FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k) : Arity fs a k := by
  obtain ⟨fi, h1, -, h2⟩ := h
  exact ⟨fi, t1, t2, hS ▸ h1, h2.hexp, hk, h2.ht1, h2.ht2, h2.h1, h2.h2⟩

/-- 계약 약화: 사전조건을 좁힌 계약 (재귀의 귀납 가정에서 쓴다) -/
theorem Contract.mono {R : Foot} {a : addr} {k n : Nat} {Pre Pre' : store → List val → Prop}
    {Post : store → List val → store → List val → Prop} (h : ∀ S args, Pre' S args → Pre S args)
    (hC : Contract R a k n Pre Post) : Contract R a k n Pre' Post :=
  fun S args hl hp => hC S args hl (h S args hp)

/-- 본문이 값으로 끝남 -/
theorem fnEnd_vals {n : Nat} {Q : store → List val → Prop} {z : state} (vs : List val) (hz : state.wf z)
    (hvs : ∀ v ∈ vs, val.wf v) (hl : vs.length = n) (hQ : Q («$sof» z) vs) :
    FnEnd n Q z (vs.map val.to_instr) :=
  ⟨hz, [], vs, by simp, hvs, hl, hQ, .inl rfl⟩

/-- 본문이 값들 뒤의 `return`으로 끝남: 결과는 마지막 `n`개 -/
theorem fnEnd_ret {n : Nat} {Q : store → List val → Prop} {z : state} (ws vs : List val) {is : List instr} (hz : state.wf z)
    (hvs : ∀ v ∈ ws ++ vs, val.wf v) (his : WfL is) (hl : vs.length = n) (hQ : Q («$sof» z) vs) :
    FnEnd n Q z ((ws ++ vs).map val.to_instr ++ .RETURN :: is) :=
  ⟨hz, ws, vs, fun v h => hvs v (List.mem_append_left _ h), fun v h => hvs v (List.mem_append_right _ h), hl, hQ,
    .inr ⟨is, his, rfl⟩⟩

@[simp] theorem sof_mk (S : store) (F : frame) : «$sof» (.«%;%» S F) = S := rfl

/-! ## `call x` -/

theorem base_call {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.CALL x) (.«%;%» z (V2 ++ [.CALL x])) (.«%;%» z' l'')) :
    ∃ a fi, V2 = [] ∧ z' = z ∧ («$f» z).MODULE.FUNCS[uval x]? = some a ∧ («$s» z).FUNCS[a]? = some fi ∧
      l'' = [.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)] := by
  change «Base.CALL» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.CALL x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | r_call h1 h2 h3 h4 h5 h6 w1 w2 w3 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1
    obtain ⟨rfl, hx⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] by simpa using e2)
    injection hx with hx; subst hx
    rename_i a v7
    cases hf : («$s» z).FUNCS[a]? with
    | none => simp [hf, bind, Option.bind] at h1
    | some fi =>
      simp [hf, bind, Option.bind] at h1
      subst h1
      cases hm : («$f» z).MODULE.FUNCS[uval x]? with
      | none =>
        cases x; simp [uval] at hm; simp [hm, bind, Option.bind] at h6
      | some a' =>
        have : a' = a := by
          cases x; simp [uval] at hm; simp [hm, bind, Option.bind] at h6; exact h6
        subst this
        refine ⟨a', fi, rfl, ?_, rfl, hf, ?_⟩
        · rw [e3]; rfl
        · rw [← e4]

theorem wp_call_x_e {R : Foot} {Φ : state → List instr → Prop} {S : store} {F : frame}
    {V rest : List instr} {x : idx} {a : addr} {fi : funcinst} {k : Nat} {args : List val} {n : Nat}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop} {T : store → List val → store → addr → Prop}
    (hops : V.drop (V.length - k) = args.map val.to_instr) (hk_len : args.length = k)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : F.MODULE.FUNCS[uval x]? = some a) (hfi : S.FUNCS[a]? = some fi) (hxw : idx.wf x)
    (hC : ContractX R a k n Pre Post T) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - k) ++ vs.map val.to_instr ++ rest))
    (hth : ∀ S' x', T S args S' x' → state.wf (.«%;%» S' F) →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - k) ++ [.«REF.EXN_ADDR» x', .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.CALL x] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have hfiw : funcinst.wf fi := store_func_wf hS hfi
  have hyy : typeuse.wf (deftype.to_typeuse fi.TYPE) := by
    cases hfiw with
    | mk hd _ _ => cases hd; exact typeuse.wf._DEF ‹_›
  have hlenF : uval x < F.MODULE.FUNCS.length := by
    have := List.getElem?_eq_some_iff.mp hx; exact this.1
  have hlenS : a < S.FUNCS.length := by
    have := List.getElem?_eq_some_iff.mp hfi; exact this.1
  -- 값 나누기
  have hsplit : vals = vals.take (vals.length - k) ++ args := by
    have e := List.take_append_drop (vals.length - k) vals
    have : vals.drop (vals.length - k) = args := by
      have := hops; simp only [List.length_map, ← List.map_drop] at this
      exact map_to_instr_inj this
    rw [this] at e; exact e.symm
  have hW : ∀ v ∈ vals.take (vals.length - k), val.wf v := fun v hv => hvals v (List.mem_of_mem_take hv)
  have hargs : ∀ v ∈ args, val.wf v := by
    intro v hv; rw [hsplit] at hvals; exact hvals v (List.mem_append_right _ hv)
  have hwr : instr.wf (.«REF.FUNC_ADDR» a) := instr.wf.«REF.FUNC_ADDR»
  have hwc : instr.wf (.CALL_REF (deftype.to_typeuse fi.TYPE)) := instr.wf.CALL_REF hyy
  refine wp_base hz hVa hV rfl (by simp) (by simp) (instr.wf.CALL hxw) hrest ?_ ?_
  · refine ⟨.«%;%» S F, vals.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)],
      ?_, hz, ?_⟩
    · have hs : Step (.«%;%» (.«%;%» S F) [.CALL x])
          (.«%;%» (.«%;%» S F) [.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)]) := by
        refine «Base.CALL.sound» (.r_call (a := a) ?_ hz hxw ?_ ?_ ?_ hz ?_ ?_)
        · simp [«$s», «$store», hfi, bind, Option.bind]
        · simp [«$s», «$store», hlenS]
        · cases x; simp [uval] at hlenF; simp [«$f», «$frame», hlenF]
        · cases x; simp [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind]
        · simp [cfgL, instr.wf.CALL hxw]
        · intro v hv; simp at hv; rcases hv with rfl | rfl; exact hwr; exact hwc
      have := step_ctxt (vals := vals) (is1 := []) hz hvals (by simp [WfL, instr.wf.CALL hxw]) (by simp [WfL])
        hz (by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hwr; exact hwc) hs
      simpa using this
    · exact wfL_append.mpr ⟨wfL_vals hvals, by
        intro v hv; simp at hv; rcases hv with rfl | rfl; exact hwr; exact hwc⟩
  · intro W V2 z' l'' e hb
    obtain ⟨a', fi', rfl, rfl, hx', hfi', rfl⟩ := base_call hb
    simp only [List.append_nil] at e; subst e
    have ha : a' = a := by
      simp only [«$f», «$frame»] at hx'; rw [hx] at hx'; exact (Option.some.inj hx').symm
    subst ha
    have hfe : fi' = fi := by
      simp only [«$s», «$store»] at hfi'; rw [hfi] at hfi'; exact (Option.some.inj hfi').symm
    subst hfe
    refine ⟨keep_refl _, ?_⟩
    generalize hWv : vals.take (vals.length - k) = Wv at hW hsplit hk hth
    clear hWv
    subst hsplit
    have e : ((Wv ++ args).map val.to_instr).take (((Wv ++ args).map val.to_instr).length - k) =
        Wv.map val.to_instr := by
      have : ((Wv ++ args).map val.to_instr).length - k = (Wv.map val.to_instr).length := by
        simp [hk_len]
      rw [this, List.map_append, List.take_left']
      rfl
    rw [e] at hk hth
    have := hC S args hk_len hpre hS hargs Φ F Wv rest _ hF hyy hW hrest
      (fun S' vs hP hS' hvs hl => hk S' vs hP (.«%;%» hS' hF) hvs hl)
      (fun S' x' hP hS' => hth S' x' hP (.«%;%» hS' hF))
    simpa using this

theorem wp_call_e {R : Foot} {Φ : state → List instr → Prop} {S : store} {F : frame}
    {V rest : List instr} {x : idx} {a : addr} {fi : funcinst} {k : Nat} {args : List val} {n : Nat}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop}
    (hops : V.drop (V.length - k) = args.map val.to_instr) (hk_len : args.length = k)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : F.MODULE.FUNCS[uval x]? = some a) (hfi : S.FUNCS[a]? = some fi) (hxw : idx.wf x)
    (hC : Contract R a k n Pre Post) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - k) ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.CALL x] ++ rest) :=
  wp_call_x_e hops hk_len hz hVa hV hrest hx hfi hxw hC.toX hpre hk (fun _ _ h => h.elim)

end
end Jeongbon.Rules
