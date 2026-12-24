import Jeongbon.Rules.Heap
import Jeongbon.Rules.Ref

/-!
# 예외 명령 규칙 (무신뢰, design.md 8.8)

- `throw x`: 예외 인스턴스를 새로 만들고 `ref.exn_addr a; throw_ref`가 된다.
- `ref.exn_addr a; throw_ref`는 레이블과 핸들러를 벗어나며, 핸들러에서는 `catch` 목록을 차례로 맞춰 본다.
- `try_table`: 핸들러와 레이블을 펼친다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 모듈 `m`의 태그 `x`는 주소 `ta`이고 값을 `k`개 싣는다 -/
def TagOk (S : store) (m : moduleinst) (x : idx) (ta : tagaddr) (k : Nat) : Prop :=
  m.TAGS[uval x]? = some ta ∧ ∃ tg dt t1, S.TAGS[ta]? = some tg ∧ «$as_deftype» tg.TYPE = some dt ∧
    Expand dt (.«FUNC%->%» (list.«%» t1) (list.«%» [])) ∧ t1.length = k ∧ (∀ t ∈ t1, valtype.wf t) ∧ t1.length < 2 ^ 32

@[wpe_ld, wpe_keep] theorem sheap_tagOk (S : store) (st : List structinst) (ar : List arrayinst) (ex : List exninst) (m : moduleinst)
    (x : idx) (ta : tagaddr) (k : Nat) : TagOk (sheap S st ar ex) m x ta k ↔ TagOk S m x ta k := Iff.rfl
theorem smemSet_TAGS (S : store) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) : (smemSet S m x ea bs).TAGS = S.TAGS := by
  unfold smemSet; split
  · split <;> rfl
  · rfl
theorem sgSet_TAGS (S : store) (m : moduleinst) (x : idx) (v : val) : (sgSet S m x v).TAGS = S.TAGS := by
  unfold sgSet; split
  · split <;> rfl
  · rfl
@[wpe_ld, wpe_keep] theorem smemSet_tagOk (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (bs : List byte) (ta : tagaddr) (k : Nat) :
    TagOk (smemSet S m' y ea bs) m x ta k ↔ TagOk S m x ta k := by unfold TagOk; rw [smemSet_TAGS]
@[wpe_ld, wpe_keep] theorem sgSet_tagOk (S : store) (m m' : moduleinst) (x y : idx) (v : val) (ta : tagaddr) (k : Nat) :
    TagOk (sgSet S m' y v) m x ta k ↔ TagOk S m x ta k := by unfold TagOk; rw [sgSet_TAGS]

theorem as_deftype_of {S : store} {F : frame} {x : idx} {ta : tagaddr} {tg : taginst} {dt : deftype}
    (h1 : F.MODULE.TAGS[uval x]? = some ta) (h2 : S.TAGS[ta]? = some tg) (h3 : «$as_deftype» tg.TYPE = some dt) :
    ((((«$tag» (.«%;%» S F) x >>= fun v3 => some v3.TYPE) >>= fun v4 => some v4) >>= fun v5 => «$as_deftype» v5) >>= fun v6 => some v6) = some dt := by
  cases x; simp only [uval] at h1
  simp [«$tag», «$fof», «$sof», «$frame», «$store», h1, h2, h3, bind, Option.bind]

theorem wp_throw_vals {Φ : state → List instr → Prop} {S : store} {F : frame} {vals vs : List val} {rest : List instr} {x : idx}
    {ta : tagaddr} (hR : ∀ s s', R.keep s s') (ht : TagOk S F.MODULE x ta vs.length)
    (hz : state.wf (.«%;%» S F)) (hvals : ∀ v ∈ vals, val.wf v) (hvs : ∀ v ∈ vs, val.wf v) (hrest : WfL rest) (hx : idx.wf x)
    (hk : state.wf (.«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F)
        (vals.map val.to_instr ++ [.«REF.EXN_ADDR» S.EXNS.length, .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F) ((vals ++ vs).map val.to_instr ++ [.THROW x] ++ rest) := by
  obtain ⟨h1, tg, dt, t1, h2, h3, h4, h5, h6, h7⟩ := ht
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have hwe : exninst.wf ⟨ta, vs⟩ := .mk hvs
  have hz' : state.wf (.«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F) := by
    obtain ⟨a, b, c⟩ := store_heap_wf hS
    refine .«%;%» (sheap_wf hS a b ?_) hF
    intro e he; simp at he; rcases he with he | rfl
    · exact c e he
    · exact hwe
  have hT : WfL [.«REF.EXN_ADDR» S.EXNS.length, instr.THROW_REF] := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact instr.wf.«REF.EXN_ADDR»
    · exact instr.wf.THROW_REF
  have hall : ∀ v ∈ vals ++ vs, val.wf v := by
    intro v hv; simp at hv; rcases hv with h | h; exact hvals v h; exact hvs v h
  have e0 := as_deftype_of h1 h2 h3
  have hxl := (List.getElem?_eq_some_iff.mp h1).1
  have hb : «Base.THROW» (.«%;%» (.«%;%» S F) (vs.map val.to_instr ++ [.THROW x]))
      (.«%;%» (.«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F) [.«REF.EXN_ADDR» S.EXNS.length, .THROW_REF]) := by
    refine .s_throw (z := .«%;%» S F) (n' := vs.length) («val*» := vs) (x := x) (exn := ⟨ta, vs⟩) (a := S.EXNS.length) («t*» := t1)
      (by simp) hz hvs hx hwe h6 (by rw [e0]; rfl) ?_ ?_ (by simp [«$s», «$store»]) ?_ ?_
    · intro dt' _
      have h7' : vs.length < 4294967296 := by rw [← h5]; exact h7
      simp [h5, list.«%».ok?, h7', bind, Option.bind]
    · intro dt' hd v8 h8
      rw [e0] at hd; injection hd with hd; subst hd
      have h7' : vs.length < 4294967296 := by rw [← h5]; exact h7
      simp [h5, list.«%».ok?, h7', bind, Option.bind] at h8
      subst h8; exact h4
    · cases x; exact decide_eq_true hxl
    · cases x; simp only [uval] at h1; simp [«$f», «$frame», h1, bind, Option.bind]
  refine wp_base hz (allVal_map _) (wfL_vals hall) rfl (by simp) (by simp) (instr.wf.THROW hx) hrest ?_ ?_
  · refine ⟨_, vals.map val.to_instr ++ [.«REF.EXN_ADDR» S.EXNS.length, .THROW_REF], ?_, hz', wfL_append.mpr ⟨wfL_vals hvals, hT⟩⟩
    have hw1 : WfL (vs.map val.to_instr ++ [.THROW x]) := wfL_append.mpr ⟨wfL_vals hvs, wfL_one (instr.wf.THROW hx)⟩
    have := step_ctxt (is1 := []) hz hvals hw1 (by simp) hz' hT («Base.THROW.sound» hb)
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.THROW» _ _ at hbs
    generalize e1 : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.THROW x]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @s_throw z0 n0 vs' x' e a t' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      subst e3
      obtain ⟨rfl, e7⟩ := snoc_inv (show V2 ++ [_] = vs'.map val.to_instr ++ [_] from e4)
      injection e7 with e7; subst e7
      obtain rfl : a = S.EXNS.length := of_decide_eq_true g10
      have hlen : vs'.length = vs.length := by
        have g1' : vs'.length = n0 := by simpa using g1
        have hu := g8 dt e0
        have hv := g9 dt e0
        by_cases a1 : t'.length = n0
        · by_cases b1 : n0 < 4294967296
          · have := expand_det h4 (hv (.«FUNC%->%» (list.«%» t') (list.«%» [])) (by simp [a1, b1, list.«%».ok?, bind, Option.bind]))
            simp at this
            rw [g1', ← a1, ← this, h5]
          · simp [a1, b1, list.«%».ok?, bind, Option.bind] at hu
        · simp [a1, bind, Option.bind] at hu
      have hVe' : vals.map val.to_instr ++ vs.map val.to_instr = W ++ vs'.map val.to_instr := by simpa using hVe
      obtain ⟨rfl, rfl⟩ := append_map_inj hVe' hlen.symm
      obtain rfl : e = ⟨ta, vs⟩ := by
        have g1' : vs.length = n0 := by simpa using g1
        cases x; simp only [uval] at h1; simpa [«$f», «$frame», h1, g1', bind, Option.bind] using g12
      have e8 : z' = .«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F := e5
      subst e8; subst e6
      exact ⟨.inr (hR _ _), by simpa using hk hz'⟩

theorem val_wf_of_i {v : val} (h : instr.wf v.to_instr) : val.wf v := by
  obtain ⟨vals, h1, h2⟩ := vals_of_allVal (allVal_map [v]) (by simpa [WfL] using h)
  have := map_to_instr_inj h1; subst this; exact h2 v (by simp)

theorem wp_throw_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx}
    {ta : tagaddr} {k : Nat} {vs : List val} (ht : TagOk S F.MODULE x ta k)
    (hops : V.drop (V.length - k) = vs.map val.to_instr) (hl : vs.length = k) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a, (S.EXNS ++ [⟨ta, vs⟩])[a]? = some ⟨ta, vs⟩ → state.wf (.«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS S.ARRAYS (S.EXNS ++ [⟨ta, vs⟩])) F)
        (V.take (V.length - k) ++ [.«REF.EXN_ADDR» a, .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.THROW x] ++ rest) := by
  subst hl
  have hvs : ∀ v ∈ vs, val.wf v := by
    have : WfL (vs.map val.to_instr) := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
    exact fun v hv => val_wf_of_i (this _ (List.mem_map_of_mem hv))
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - vs.length))
  rw [e2] at e hk; rw [e, ← List.map_append]
  exact wp_throw_vals hR ht hz hvals hvs hrest hx (hk _ (get_new _ _))

/-! ## 핸들러에 닿은 예외 -/

open Classical in
theorem handler_thrown_inv {S : store} {F : frame} {V2 : List instr} {k : n} {c : List «catch»} {a : addr} {e : exninst} {z' : state} {l'' : List instr}
    (he : S.EXNS[a]? = some e)
    (h : BaseOf (.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF])
      (.«%;%» (.«%;%» S F) (V2 ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]])) (.«%;%» z' l'')) :
    V2 = [] ∧ z' = .«%;%» S F ∧
    ((c = [] ∧ l'' = [.«REF.EXN_ADDR» a, .THROW_REF]) ∨
     (∃ x l c', c = .CATCH x l :: c' ∧ F.MODULE.TAGS[uval x]? = some e.TAG ∧ l'' = e.FIELDS.map val.to_instr ++ [.BR l]) ∨
     (∃ x l c', c = .CATCH_REF x l :: c' ∧ F.MODULE.TAGS[uval x]? = some e.TAG ∧ l'' = e.FIELDS.map val.to_instr ++ [.«REF.EXN_ADDR» a, .BR l]) ∨
     (∃ l c', c = .CATCH_ALL l :: c' ∧ l'' = [.BR l]) ∨
     (∃ l c', c = .CATCH_ALL_REF l :: c' ∧ l'' = [.«REF.EXN_ADDR» a, .BR l]) ∨
     (∃ ct c', c = ct :: c' ∧ ¬ «Step_read.else21» (.«%;%» (.«%;%» S F) [.«HANDLER_%{%}%» k (ct :: c') [.«REF.EXN_ADDR» a, .THROW_REF]]) ∧
       l'' = [.«HANDLER_%{%}%» k c' [.«REF.EXN_ADDR» a, .THROW_REF]])) := by
  change «Base.HANDLER_%{%}%» _ _ at h
  generalize e1 : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]]) = c1 at h
  generalize e2 : config.«%;%» z' l'' = c2 at h
  have tag : ∀ {x : idx} {vs : List val},
      ((((S.EXNS)[a]?) >>= fun v4 => some v4.TAG) >>= fun v5 => (((F.MODULE.TAGS)[(match x with | .«%» x0 => x0)]?) >>= fun v3 => some v3) >>= fun v6 => some (decide (v5 = v6))) = some true →
      ((((S.EXNS)[a]? >>= fun v7 => some v7.FIELDS) >>= fun v8 => some v8) >>= fun v9 => some (decide (vs = v9))) = some true →
      F.MODULE.TAGS[uval x]? = some e.TAG ∧ vs = e.FIELDS := by
    intro x vs h1 h2
    cases x with
    | «%» x =>
      simp [he, bind, Option.bind] at h1 h2
      refine ⟨?_, h2⟩
      simp only [uval]
      revert h1; cases F.MODULE.TAGS[x]? <;> simp <;> exact fun h => h.symm
  cases h with
  | «r_throw_ref-handler-empty» h1 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3
    obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
    exact ⟨rfl, e5, .inl ⟨rfl, by simp at e7; subst e7; exact e6⟩⟩
  | «r_throw_ref-handler-catch» h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3
    obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
    simp at e7; subst e7
    obtain ⟨t1, rfl⟩ := tag h8 h9
    exact ⟨rfl, e5, .inr (.inl ⟨_, _, _, rfl, t1, e6⟩)⟩
  | «r_throw_ref-handler-catch_ref» h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3
    obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
    simp at e7; subst e7
    obtain ⟨t1, rfl⟩ := tag h8 h9
    exact ⟨rfl, e5, .inr (.inr (.inl ⟨_, _, _, rfl, t1, e6.trans (by simp)⟩))⟩
  | «r_throw_ref-handler-catch_all» h1 h2 h3 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3
    obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
    simp at e7; subst e7
    exact ⟨rfl, e5, .inr (.inr (.inr (.inl ⟨_, _, rfl, e6⟩)))⟩
  | «r_throw_ref-handler-catch_all_ref» h1 h2 h3 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3
    obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
    simp at e7; subst e7
    exact ⟨rfl, e5, .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, e6⟩))))⟩
  | «r_throw_ref-handler-next» h1 h2 h3 h4 =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3
    obtain ⟨rfl, rfl, rfl, e7⟩ := handler_eq e4
    simp at e7; subst e7
    exact ⟨rfl, e5, .inr (.inr (.inr (.inr (.inr ⟨_, _, rfl, h4, e6⟩))))⟩
  | «s_ctxt-handler» h1 h2 h3 h4 h5 h6 =>
    injection e1 with e3 e4
    obtain ⟨-, -, -, rfl⟩ := handler_eq e4
    obtain ⟨-, ⟨ws, r, -, hw⟩, hlt, -⟩ := step_throw h6 (a := a) ⟨[], [], by simp, rfl⟩
    rw [hw] at hlt; simp at hlt; omega
  | «p_handler-vals» =>
    injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
    exact (not_mem_vals (j := .THROW_REF) rfl (by rw [← e7]; simp)).elim
  | «p_trap-handler» => injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4; simp at e7
  | @«p_br-handler» k' c' ws' l ins' =>
    injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
    exact (throw_body_nv (ws := []) (r := []) (j := .BR l) (allVal_map _) rfl (by simp) (by simpa using e7)).elim
  | @«p_return-handler» k' c' ws' ins' =>
    injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
    exact (throw_body_nv (ws := []) (r := []) (j := .RETURN) (allVal_map _) rfl (by simp) (by simpa using e7)).elim
  | @«r_return_call_ref-handler» z0 k' c' ws' yy ins' =>
    injection e1 with e3 e4; obtain ⟨-, -, -, e7⟩ := handler_eq e4
    exact (throw_body_nv (ws := []) (r := []) (j := .RETURN_CALL_REF yy) (allVal_map _) rfl (by simp) (by simpa using e7)).elim

section
variable {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {k : n} {c : List «catch»} {a : addr} {e : exninst}

theorem exn_two : WfL [.«REF.EXN_ADDR» a, instr.THROW_REF] := by
  intro v hv; simp at hv; rcases hv with rfl | rfl
  · exact instr.wf.«REF.EXN_ADDR»
  · exact instr.wf.THROW_REF

theorem exn_fields_wf (hz : state.wf (.«%;%» S F)) (he : S.EXNS[a]? = some e) : ∀ v ∈ e.FIELDS, val.wf v := by
  have hS : store.wf S := by cases hz; assumption
  have := (store_heap_wf hS).2.2 e (List.mem_of_getElem? he)
  cases this; assumption

/-- 핸들러 한 걸음의 틀 -/
theorem wp_handler_exn {r : List instr} (he : S.EXNS[a]? = some e)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ c, «catch».wf x)
    (hr : WfL r) (hd : sdepth r = 0)
    (hs : Step_read (.«%;%» (.«%;%» S F) [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]]) r)
    (hinv : ∀ {V2 z' l''}, BaseOf (.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF])
      (.«%;%» (.«%;%» S F) (V2 ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]])) (.«%;%» z' l'') →
      V2 = [] ∧ z' = .«%;%» S F ∧ l'' = r)
    (hk : WPK R Φ (.«%;%» S F) (V ++ r ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hw : instr.wf (.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]) := instr.wf.«HANDLER_%{%}%» hc exn_two
  refine wp_base' hz hVa hV rfl (by simp) (by simp) hw hrest ?_ ?_
  · refine ⟨_, vals.map val.to_instr ++ r, ?_, hz, wfL_append.mpr ⟨wfL_vals hvals, hr⟩⟩
    have := step_ctxt (is1 := []) hz hvals (wfL_one hw) (by simp) hz hr (Step.read hz (wfL_one hw) hr hs)
    simpa using this
  · intro W V2 z' l'' hVe hbs
    obtain ⟨rfl, rfl, rfl⟩ := hinv hbs
    simp at hVe; subst hVe
    exact ⟨keep_refl _, deep_of_le (by rw [hd]; exact Nat.zero_le _), by simpa using hk⟩

theorem wp_handler_nil_e (he : S.EXNS[a]? = some e)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hk : WPK R Φ (.«%;%» S F) (V ++ [.«REF.EXN_ADDR» a, .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k [] [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest) := by
  refine wp_handler_exn he hz hVa hV hrest (by simp) exn_two (by simp [sdepth]) (Step_read.«throw_ref-handler-empty» hz) ?_ hk
  intro V2 z' l'' h
  obtain ⟨h1, h2, (⟨-, h3⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩)⟩ := handler_thrown_inv he h
  · exact ⟨h1, h2, h3⟩
  all_goals simp at h

theorem catch_wf_inv {x : «catch»} {c' : List «catch»} (hc : ∀ y ∈ x :: c', «catch».wf y) : «catch».wf x ∧ ∀ y ∈ c', «catch».wf y :=
  ⟨hc x (by simp), fun y h => hc y (by simp [h])⟩

open Classical in
theorem tag_prem {x : idx} (he : S.EXNS[a]? = some e) (hx : F.MODULE.TAGS[uval x]? = some e.TAG) :
    decide (a < List.length («$s» (.«%;%» S F)).EXNS) = true ∧
    decide ((match x with | .«%» x0 => x0) < List.length («$f» (.«%;%» S F)).MODULE.TAGS) = true ∧
    ((((«$s» (.«%;%» S F)).EXNS[a]?) >>= fun v4 => some v4.TAG) >>= fun v5 => (((«$f» (.«%;%» S F)).MODULE.TAGS[(match x with | .«%» x0 => x0)]?) >>= fun v3 => some v3) >>= fun v6 => some (decide (v5 = v6))) = some true ∧
    (((((«$s» (.«%;%» S F)).EXNS[a]?) >>= fun v7 => some v7.FIELDS) >>= fun v8 => some v8) >>= fun v9 => some (decide (e.FIELDS = v9))) = some true := by
  have h1 := (List.getElem?_eq_some_iff.mp he).1
  have h2 := (List.getElem?_eq_some_iff.mp hx).1
  cases x; simp only [uval] at hx h2
  refine ⟨decide_eq_true h1, decide_eq_true h2, ?_, ?_⟩
  · show ((S.EXNS[a]? >>= fun v4 => some v4.TAG) >>= fun v5 => ((F.MODULE.TAGS[_]?) >>= fun v3 => some v3) >>= fun v6 => some (decide (v5 = v6))) = some true
    rw [he, hx]; simp [bind, Option.bind]
  · show (((S.EXNS[a]? >>= fun v7 => some v7.FIELDS) >>= fun v8 => some v8) >>= fun v9 => some (decide (e.FIELDS = v9))) = some true
    rw [he]; simp [bind, Option.bind]

set_option hygiene false in
macro "else_handler" : tactic => `(tactic| (
  cases h
  all_goals (first
    | (exfalso; have h' := congrArg (fun c => (cfgL c).getLast?) hc; simp [cfgL] at h'; done)
    | (exfalso; have h' := congrArg (fun c => instr.THROW_REF ∈ cfgL c) hc; simp [cfgL] at h'; done)
    | skip)))

open Classical in
theorem not_else21_tag {x : idx} {l : labelidx} {c' : List «catch»} {b : Bool} (he : S.EXNS[a]? = some e) (hx : F.MODULE.TAGS[uval x]? ≠ some e.TAG) :
    ¬ «Step_read.else21» (.«%;%» (.«%;%» S F) [.«HANDLER_%{%}%» k ((if b then .CATCH x l else .CATCH_REF x l) :: c') [.«REF.EXN_ADDR» a, .THROW_REF]]) := by
  intro h
  have tag : ∀ {x : idx},
      ((((S.EXNS)[a]?) >>= fun v4 => some v4.TAG) >>= fun v5 => (((F.MODULE.TAGS)[(match x with | .«%» x0 => x0)]?) >>= fun v3 => some v3) >>= fun v6 => some (decide (v5 = v6))) = some true →
      F.MODULE.TAGS[uval x]? = some e.TAG := by
    intro x h1
    cases x with
    | «%» x =>
      simp [he, bind, Option.bind] at h1
      simp only [uval]
      revert h1; cases F.MODULE.TAGS[x]? <;> simp <;> exact fun h => h.symm
  generalize hc : config.«%;%» (state.«%;%» S F) [instr.«HANDLER_%{%}%» k ((if b then .CATCH x l else .CATCH_REF x l) :: c') [.«REF.EXN_ADDR» a, .THROW_REF]] = cf at h
  else_handler
  all_goals (rename_i hc; injection hc with e1 e2; subst e1; obtain ⟨e3, -⟩ := List.cons.inj e2; injection e3 with e4 e5 e6)
  all_goals (first
    | (exact (throw_body_nv (ws := []) (r := []) (j := .RETURN_CALL_REF _) (allVal_map _) rfl (by simp) (by simpa using e6)).elim)
    | (exfalso; cases b <;> simp at e5; done)
    | (cases b <;> simp at e5 e6 <;> (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e5; subst e6; exact hx (tag (by assumption)))))

/-- `catch x l`: 태그가 같으면 싣고 온 값들과 함께 `l`로, 다르면 다음 것으로 -/
theorem wp_handler_catch_e {x : idx} {l : labelidx} {ta tx : tagaddr} {vs : List val} {j : Nat} (ht : TagOk S F.MODULE x tx j)
    (he : S.EXNS[a]? = some ⟨ta, vs⟩)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ y ∈ «catch».CATCH x l :: c, «catch».wf y)
    (hk1 : ta = tx → WPK R Φ (.«%;%» S F) (V ++ (vs.map val.to_instr ++ [.BR l]) ++ rest))
    (hk2 : ta ≠ tx → WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k (.CATCH x l :: c) [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest) := by
  obtain ⟨hc1, hc2⟩ := catch_wf_inv hc
  obtain ⟨wx, wl⟩ : idx.wf x ∧ labelidx.wf l := by cases hc1; exact ⟨by assumption, by assumption⟩
  have hvs := exn_fields_wf hz he
  by_cases h : ta = tx
  · have hx : F.MODULE.TAGS[uval x]? = some ta := by rw [h]; exact ht.1
    obtain ⟨p1, p2, p3, p4⟩ := tag_prem (F := F) (x := x) he hx
    refine wp_handler_exn he hz hVa hV hrest hc (wfL_append.mpr ⟨wfL_vals hvs, wfL_one (instr.wf.BR wl)⟩) (by simp [sdepth_append, sdepth])
      (Step_read.«throw_ref-handler-catch» hz wx wl hc2 hvs p1 p2 p3 p4) ?_ (hk1 h)
    intro V2 z' l'' hb
    obtain ⟨h1, h2, (⟨h, -⟩ | ⟨_, _, _, h, _, h3⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, h3, _⟩)⟩ := handler_thrown_inv he hb
    · simp at h
    · simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact ⟨h1, h2, h3⟩
    · simp at h
    · simp at h
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      exact (h3 (.«throw_ref-handler-catch» hz wx wl hc2 hvs p1 p2 p3 p4)).elim
  · have hx : F.MODULE.TAGS[uval x]? ≠ some ta := by rw [ht.1]; simpa using fun h' => h h'.symm
    have hn := not_else21_tag (k := k) (l := l) (c' := c) (b := true) he hx
    refine wp_handler_exn he hz hVa hV hrest hc (wfL_one (instr.wf.«HANDLER_%{%}%» hc2 exn_two)) (by simp [sdepth])
      (Step_read.«throw_ref-handler-next» hz hc1 hc2 hn) ?_ (hk2 h)
    intro V2 z' l'' hb
    obtain ⟨h1, h2, (⟨h, -⟩ | ⟨_, _, _, h, h3, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _, h3⟩)⟩ := handler_thrown_inv he hb
    · simp at h
    · simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact (hx h3).elim
    · simp at h
    · simp at h
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h1, h2, h3⟩

/-- `catch_ref x l`: 예외 참조도 함께 -/
theorem wp_handler_catch_ref_e {x : idx} {l : labelidx} {ta tx : tagaddr} {vs : List val} {j : Nat} (ht : TagOk S F.MODULE x tx j)
    (he : S.EXNS[a]? = some ⟨ta, vs⟩)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ y ∈ «catch».CATCH_REF x l :: c, «catch».wf y)
    (hk1 : ta = tx → WPK R Φ (.«%;%» S F) (V ++ (vs.map val.to_instr ++ [.«REF.EXN_ADDR» a, .BR l]) ++ rest))
    (hk2 : ta ≠ tx → WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k c [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k (.CATCH_REF x l :: c) [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest) := by
  obtain ⟨hc1, hc2⟩ := catch_wf_inv hc
  obtain ⟨wx, wl⟩ : idx.wf x ∧ labelidx.wf l := by cases hc1; exact ⟨by assumption, by assumption⟩
  have hvs := exn_fields_wf hz he
  by_cases h : ta = tx
  · have hx : F.MODULE.TAGS[uval x]? = some ta := by rw [h]; exact ht.1
    obtain ⟨p1, p2, p3, p4⟩ := tag_prem (F := F) (x := x) he hx
    have hw2 : WfL [.«REF.EXN_ADDR» a, .BR l] := by
      intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact instr.wf.«REF.EXN_ADDR»
      · exact instr.wf.BR wl
    refine wp_handler_exn he hz hVa hV hrest hc (wfL_append.mpr ⟨wfL_vals hvs, hw2⟩) (by simp [sdepth_append, sdepth])
      (by simpa using Step_read.«throw_ref-handler-catch_ref» (n' := k) hz wx wl hc2 hvs p1 p2 p3 p4) ?_ (hk1 h)
    intro V2 z' l'' hb
    obtain ⟨h1, h2, (⟨h, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _, h3⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, h3, _⟩)⟩ := handler_thrown_inv he hb
    · simp at h
    · simp at h
    · simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact ⟨h1, h2, h3⟩
    · simp at h
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      exact (h3 (.«throw_ref-handler-catch_ref» hz wx wl hc2 hvs p1 p2 p3 p4)).elim
  · have hx : F.MODULE.TAGS[uval x]? ≠ some ta := by rw [ht.1]; simpa using fun h' => h h'.symm
    have hn := not_else21_tag (k := k) (l := l) (c' := c) (b := false) he hx
    refine wp_handler_exn he hz hVa hV hrest hc (wfL_one (instr.wf.«HANDLER_%{%}%» hc2 exn_two)) (by simp [sdepth])
      (Step_read.«throw_ref-handler-next» hz hc1 hc2 hn) ?_ (hk2 h)
    intro V2 z' l'' hb
    obtain ⟨h1, h2, (⟨h, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, h3, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _, h3⟩)⟩ := handler_thrown_inv he hb
    · simp at h
    · simp at h
    · simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact (hx h3).elim
    · simp at h
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h1, h2, h3⟩

theorem wp_handler_catch_all_e {l : labelidx} (he : S.EXNS[a]? = some e)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ y ∈ «catch».CATCH_ALL l :: c, «catch».wf y)
    (hk : WPK R Φ (.«%;%» S F) (V ++ [.BR l] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k (.CATCH_ALL l :: c) [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest) := by
  obtain ⟨hc1, hc2⟩ := catch_wf_inv hc
  have wl : labelidx.wf l := by cases hc1; assumption
  refine wp_handler_exn he hz hVa hV hrest hc (wfL_one (instr.wf.BR wl)) (by simp [sdepth])
    (Step_read.«throw_ref-handler-catch_all» hz wl hc2) ?_ hk
  intro V2 z' l'' hb
  obtain ⟨h1, h2, (⟨h, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, h3⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, h3, _⟩)⟩ := handler_thrown_inv he hb
  · simp at h
  · simp at h
  · simp at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h1, h2, h3⟩
  · simp at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exact (h3 (.«throw_ref-handler-catch_all» hz wl hc2)).elim

theorem wp_handler_catch_all_ref_e {l : labelidx} (he : S.EXNS[a]? = some e)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ y ∈ «catch».CATCH_ALL_REF l :: c, «catch».wf y)
    (hk : WPK R Φ (.«%;%» S F) (V ++ [.«REF.EXN_ADDR» a, .BR l] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«HANDLER_%{%}%» k (.CATCH_ALL_REF l :: c) [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest) := by
  obtain ⟨hc1, hc2⟩ := catch_wf_inv hc
  have wl : labelidx.wf l := by cases hc1; assumption
  have hw2 : WfL [.«REF.EXN_ADDR» a, .BR l] := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact instr.wf.«REF.EXN_ADDR»
    · exact instr.wf.BR wl
  refine wp_handler_exn he hz hVa hV hrest hc hw2 (by simp [sdepth])
    (Step_read.«throw_ref-handler-catch_all_ref» hz wl hc2) ?_ hk
  intro V2 z' l'' hb
  obtain ⟨h1, h2, (⟨h, -⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, h3⟩ | ⟨_, _, h, h3, _⟩)⟩ := handler_thrown_inv he hb
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h1, h2, h3⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exact (h3 (.«throw_ref-handler-catch_all_ref» hz wl hc2)).elim

end

/-! ## 엔진 꼴: 레이블과 핸들러를 벗어나기 -/

section
variable {Φ : state → List instr → Prop} {z : state} {V rest c B W r : List instr} {ct : List «catch»} {k : n}

theorem thrown_of_split {a : addr} (hs : splitNV B = some (W ++ [.«REF.EXN_ADDR» a], .THROW_REF, r)) (hB : WfL B) : Thrown a B := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal (allVal_append.mp hWa).1 (fun v hv => hB v (by simp [hv]))
  exact ⟨ws, r, hws, by simp⟩

theorem wp_rcr_label_e {yy : typeuse} (hs : splitNV B = some (W, .RETURN_CALL_REF yy, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [.RETURN_CALL_REF yy] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  have hW : WfL W := fun v hv => hB v (by simp [hv])
  have hr : WfL r := fun v hv => hB v (by simp [hv])
  have hyy : typeuse.wf yy := by have := hB (.RETURN_CALL_REF yy) (by simp); cases this; assumption
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal hWa hW
  exact wp_rcr_label hz hVa hV hrest hc hws hyy hr hk

theorem wp_throw_label_e {a : addr} (hs : splitNV B = some (W ++ [.«REF.EXN_ADDR» a], .THROW_REF, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c) (hB : WfL B)
    (hk : WPK R Φ z (V ++ [.«REF.EXN_ADDR» a, .THROW_REF] ++ rest)) :
    WPK R Φ z (V ++ [.«LABEL_%{%}%» k c B] ++ rest) :=
  wp_throw_label hz hVa hV hrest hc hk (thrown_of_split hs hB) hB

theorem wp_throw_handler_e {a : addr} (hs : splitNV B = some (W ++ [.«REF.EXN_ADDR» a], .THROW_REF, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hB : WfL B)
    (hk : WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct [.«REF.EXN_ADDR» a, .THROW_REF]] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) :=
  wp_throw_handler hz hVa hV hrest hc hk (thrown_of_split hs hB) hB

theorem wp_handler_vals_e (hB : B.all isValI = true) (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hBw : WfL B) (hk : WPK R Φ z (V ++ B ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) := by
  obtain ⟨vs, rfl, hvs⟩ := vals_of_allVal (allVal_of_all hB) hBw
  exact wp_handler_vals hz hVa hV hrest hc hvs hk

theorem wp_handler_map_e {vs : List val} (hz : state.wf z) (hVa : AllVal V) (hV : WfL V)
    (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hvs : ∀ v ∈ vs, val.wf v)
    (hk : WPK R Φ z (V ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct (vs.map val.to_instr)] ++ rest) :=
  wp_handler_vals hz hVa hV hrest hc hvs hk

theorem wp_esc_handler_e {j : instr} (hs : splitNV B = some (W, j, r)) (hj : EscJ j)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [j] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  have hW : WfL W := fun v hv => hB v (by simp [hv])
  have hr : WfL r := fun v hv => hB v (by simp [hv])
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal hWa hW
  exact wp_esc_handler hz hVa hV hrest hc hws hj hr hk

theorem wp_br_handler_e {l : labelidx} (hs : splitNV B = some (W, .BR l, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [.BR l] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) :=
  wp_esc_handler_e hs (.br (by
    obtain ⟨rfl, -, -⟩ := splitNV_spec hs
    have := hB (.BR l) (by simp); cases this; assumption)) hz hVa hV hrest hc hB hk
theorem wp_return_handler_e (hs : splitNV B = some (W, .RETURN, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [.RETURN] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) := wp_esc_handler_e hs .ret hz hVa hV hrest hc hB hk
theorem wp_rcr_handler_e {yy : typeuse} (hs : splitNV B = some (W, .RETURN_CALL_REF yy, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hB : WfL B)
    (hk : WPK R Φ z (V ++ W ++ [.RETURN_CALL_REF yy] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) :=
  wp_esc_handler_e hs (.rcr (by
    obtain ⟨rfl, -, -⟩ := splitNV_spec hs
    have := hB (.RETURN_CALL_REF yy) (by simp); cases this; assumption)) hz hVa hV hrest hc hB hk

theorem wp_trap_handler_e (hs : splitNV B = some (W, .TRAP, r))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x) (hB : WfL B)
    (hk : WPK R Φ z (V ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) := by
  obtain ⟨rfl, hWa, -⟩ := splitNV_spec hs
  obtain ⟨ws, rfl, hws⟩ := vals_of_allVal hWa (fun v hv => hB v (by simp [hv]))
  exact wp_trap_handler hz hVa hV hrest hc hk ⟨ws, r, hws, rfl⟩ hB

theorem wp_handler_e (_hlive : liveB B = true) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : ∀ x ∈ ct, «catch».wf x)
    (h : WPK R (fun z' b' => WPK R Φ z' (V ++ [.«HANDLER_%{%}%» k ct b'] ++ rest)) z B) :
    WPK R Φ z (V ++ [.«HANDLER_%{%}%» k ct B] ++ rest) :=
  wp_handler hVa hV hrest hc (fun _ _ h => h) h

end

/-! ## try_table -/

theorem wp_try_table_e {Φ : state → List instr → Prop} {z : state} {V rest instrs : List instr}
    {bt : blocktype} {cs : List «catch»} {t1 t2 : List valtype} {m : Nat}
    (hty : «$blocktype_» z bt = some (instrtype.«%->_%%» (list.«%» t1) [] (list.«%» t2)))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hbt : blocktype.wf bt) (hcl : list.wf «catch» (list.«%» cs)) (hcs : ∀ x ∈ cs, «catch».wf x) (hins : WfL instrs)
    (ht1 : ∀ t ∈ t1, valtype.wf t) (ht2 : ∀ t ∈ t2, valtype.wf t)
    (hl1 : t1.length < 2^32) (hl2 : t2.length < 2^32) (hlen : t1.length ≤ V.length)
    (hk : WPK R Φ z (V.take (V.length - t1.length) ++
      [.«HANDLER_%{%}%» t2.length cs [.«LABEL_%{%}%» t2.length [] (V.drop (V.length - t1.length) ++ instrs)]] ++ rest)) :
    WPK R Φ z (V ++ [.TRY_TABLE bt (list.«%» cs) instrs] ++ rest) := by
  have e : V = V.take (V.length - t1.length) ++ V.drop (V.length - t1.length) := by simp
  have hVa1 : AllVal (V.take (V.length - t1.length)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  have hVa2 : AllVal (V.drop (V.length - t1.length)) := fun v hv => hVa v (List.mem_of_mem_drop hv)
  have hV2 : WfL (V.drop (V.length - t1.length)) := fun v hv => hV v (List.mem_of_mem_drop hv)
  obtain ⟨vs, e2, hvs⟩ := vals_of_allVal hVa2 hV2
  have hl : vs.length = t1.length := by
    have := congrArg List.length e2; simp at this; omega
  obtain ⟨vals, e3, hvals⟩ := vals_of_allVal hVa1 (wfL_take hV _)
  rw [e2, e3] at hk
  rw [e, e2, e3]
  have hwb : instr.wf (.TRY_TABLE bt (list.«%» cs) instrs) :=
    instr.wf.TRY_TABLE hbt hcl hins
  have hwl : instr.wf (.«HANDLER_%{%}%» t2.length cs
      [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)]) :=
    instr.wf.«HANDLER_%{%}%» hcs (wfL_one (instr.wf.«LABEL_%{%}%» (by simp) (wfL_append.mpr ⟨wfL_vals hvs, hins⟩)))
  have hVa' : AllVal (vals.map val.to_instr ++ vs.map val.to_instr) :=
    allVal_append.mpr ⟨allVal_map _, allVal_map _⟩
  have hV' : WfL (vals.map val.to_instr ++ vs.map val.to_instr) :=
    wfL_append.mpr ⟨wfL_vals hvals, wfL_vals hvs⟩
  refine wp_base hz hVa' hV' rfl (by simp) (by simp) hwb hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [.«HANDLER_%{%}%» t2.length cs
        [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)]], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL]; exact hwl⟩⟩
    have hr : Step_read (.«%;%» z (vs.map val.to_instr ++ [.TRY_TABLE bt (list.«%» cs) instrs]))
        [.«HANDLER_%{%}%» t2.length cs [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)]] := by
      refine Step_read.try_table (m' := t1.length) (n' := t2.length) ?_ ?_ hz hvs hbt hcs hins ht1 ht2 ?_
      · have hc' : cs.length < 4294967296 := by
          cases hcl with | «%» h => exact of_decide_eq_true h
        first | (simp [hl]; done) | simp [hl, list.«%».ok?, hc', bind, Option.bind]
      · have hc' : cs.length < 4294967296 := by
          cases hcl with | «%» h => exact of_decide_eq_true h
        first | (simp [hl]; done) | simp [hl, list.«%».ok?, hc', bind, Option.bind]
      · simp [hty, bind, Option.bind, list.«%».ok?, hl1, hl2]
    have hwA : WfL (vs.map val.to_instr ++ [.TRY_TABLE bt (list.«%» cs) instrs]) :=
      wfL_append.mpr ⟨wfL_vals hvs, by simp [WfL]; exact hwb⟩
    have hwR : WfL [.«HANDLER_%{%}%» t2.length cs
        [.«LABEL_%{%}%» t2.length [] (vs.map val.to_instr ++ instrs)]] := by
      simp [WfL]; exact hwl
    have h1 := Step.read hz hwA hwR hr
    have := step_ctxt (is1 := []) hz hvals hwA (by simp) hz hwR h1
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.TRY_TABLE» _ _ at hbs
    generalize e1 : config.«%;%» z (V2 ++ [instr.TRY_TABLE bt (list.«%» cs) instrs]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @r_try_table z0 m0 ws bt0 cs0 ins0 n0 u1 u2 h1 h2 h3 h4 h5 h6 h7 h8 h8b h9 w2 w3 =>
      injection e1 with e3 e4; injection e2 with e5 e6
      subst e3
      obtain ⟨rfl, e7⟩ := snoc_inv e4
      simp at e7; obtain ⟨rfl, rfl, rfl⟩ := e7
      subst e5; subst e6
      simp [hty, bind, Option.bind] at h9
      have key : u1.length = m0 ∧ u2.length = n0 ∧ t1 = u1 ∧ t2 = u2 := by
        revert h9
        by_cases a1 : u1.length = m0
        · subst a1
          by_cases a2 : u2.length = n0
          · subst a2
            by_cases b1 : u1.length < 4294967296 <;> by_cases b2 : u2.length < 4294967296 <;>
              simp [b1, b2, list.«%».ok?, Option.bind]
          · simp [a2, Option.bind]; cases list.«%».ok? valtype u1 <;> simp
        · simp [a1, Option.bind]
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key
      have hw : ws.length = t1.length := by
        revert h1; by_cases a : ws.length = t1.length <;> simp [a]
      obtain ⟨rfl, rfl⟩ := append_map_inj hVe (by rw [hl, hw])
      exact ⟨keep_refl _, by simpa using hk⟩


/-! ## 꼬리 호출 -/

theorem wp_return_call_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {a : addr} {fi : funcinst}
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : F.MODULE.FUNCS[uval x]? = some a) (hfi : S.FUNCS[a]? = some fi) (hxw : idx.wf x)
    (hk : typeuse.wf (deftype.to_typeuse fi.TYPE) →
      WPK R Φ (.«%;%» S F) (V ++ [.«REF.FUNC_ADDR» a, .RETURN_CALL_REF (deftype.to_typeuse fi.TYPE)] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.RETURN_CALL x] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hS : store.wf S := by cases hz; assumption
  have hyy : typeuse.wf (deftype.to_typeuse fi.TYPE) := by
    cases store_func_wf hS hfi with
    | mk hd _ _ => cases hd; exact typeuse.wf._DEF ‹_›
  have hlenF := (List.getElem?_eq_some_iff.mp hx).1
  have hlenS := (List.getElem?_eq_some_iff.mp hfi).1
  have hw : WfL [.«REF.FUNC_ADDR» a, .RETURN_CALL_REF (deftype.to_typeuse fi.TYPE)] := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact instr.wf.«REF.FUNC_ADDR»
    · exact instr.wf.RETURN_CALL_REF hyy
  refine wp_base hz hVa hV rfl (by simp) (by simp) (instr.wf.RETURN_CALL hxw) hrest ?_ ?_
  · refine ⟨_, vals.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .RETURN_CALL_REF (deftype.to_typeuse fi.TYPE)], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, hw⟩⟩
    have hs : Step (.«%;%» (.«%;%» S F) [.RETURN_CALL x])
        (.«%;%» (.«%;%» S F) [.«REF.FUNC_ADDR» a, .RETURN_CALL_REF (deftype.to_typeuse fi.TYPE)]) := by
      refine «Base.RETURN_CALL.sound» (.r_return_call (a := a) ?_ hz hxw ?_ ?_ ?_ hz (wfL_one (instr.wf.RETURN_CALL hxw)) hw)
      · simp [«$s», «$store», hfi, bind, Option.bind]
      · simp [«$s», «$store», hlenS]
      · cases x; simp [uval] at hlenF; simp [«$f», «$frame», hlenF]
      · cases x; simp [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind]
    have := step_ctxt (is1 := []) hz hvals (wfL_one (instr.wf.RETURN_CALL hxw)) (by simp) hz hw hs
    simpa using this
  · intro W V2 z' l'' hVe hbs
    change «Base.RETURN_CALL» _ _ at hbs
    generalize e1 : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.RETURN_CALL x]) = c1 at hbs
    generalize e2 : config.«%;%» z' l'' = c2 at hbs
    cases hbs with
    | @r_return_call z0 x' a' v7 h1 h2 h3 h4 h5 h6 =>
      injection e1 with e3 e4; injection e2 with e5 e6; subst e3
      obtain ⟨rfl, e7⟩ := snoc_inv (show V2 ++ [_] = [] ++ [_] by simpa using e4)
      injection e7 with e7; subst e7
      have : a' = a := by
        cases x; simp only [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind] at h6; exact h6.symm
      subst this
      simp [«$s», «$store», hfi, bind, Option.bind] at h1
      subst h1; subst e6
      have e8 : z' = .«%;%» S F := e5
      subst e8
      simp at hVe; subst hVe
      exact ⟨keep_refl _, by simpa using hk hyy⟩

theorem wp_return_call_indirect_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : idx} {yy : typeuse}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hyy : typeuse.wf yy)
    (hk : WPK R Φ z (V ++ [.«TABLE.GET» x, .«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .RETURN_CALL_REF yy] ++ rest)) :
    WPK R Φ z (V ++ [.RETURN_CALL_INDIRECT x yy] ++ rest) := by
  have hw : WfL [.«TABLE.GET» x, .«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .RETURN_CALL_REF yy] := by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
    · exact instr.wf.«TABLE.GET» hx
    · exact instr.wf.«REF.CAST» (.REF (typeuse_heaptype_wf hyy))
    · exact instr.wf.RETURN_CALL_REF hyy
  refine wp_fixed0 (Step_pure.return_call_indirect hx hyy) (instr.wf.RETURN_CALL_INDIRECT hx hyy) hw rfl (by simp) (by simp) ?_ hz hVa hV hrest hk
  intro V2 z' l'' hb
  change «Base.RETURN_CALL_INDIRECT» _ _ at hb
  generalize e1 : config.«%;%» z (V2 ++ [instr.RETURN_CALL_INDIRECT x yy]) = c1 at hb
  generalize e2 : config.«%;%» z' l'' = c2 at hb
  cases hb with
  | p_return_call_indirect =>
    injection e1 with e3 e4; injection e2 with e5 e6; subst e3 e5 e6
    obtain ⟨rfl, e7⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e4)
    injection e7 with e7 e8; subst e7 e8; exact ⟨rfl, rfl, rfl⟩

/-- 표의 칸이 함수 `a`를 가리키고 그 타입이 맞으면, 그 함수로의 꼬리 호출이다 -/
theorem wp_return_call_indirect_s {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx}
    {yy : typeuse} {t : tableinst} {i : Nat} {a : addr}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» i)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hyy : typeuse.wf yy)
    (hi : i < 2 ^ 32)
    (ht : stable S F.MODULE x = some t) (hr : t.REFS[i]? = some (.«REF.FUNC_ADDR» a))
    (hok : CastOk S F.MODULE (.«REF.FUNC_ADDR» a) (.REF (some .NULL) yy.to_heaptype))
    (hk : WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [.«REF.FUNC_ADDR» a, .RETURN_CALL_REF yy] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.RETURN_CALL_INDIRECT x yy] ++ rest) := by
  refine wp_return_call_indirect_e hz hVa hV hrest hx hyy ?_
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 1))
  rw [e2] at e hk; rw [e]
  have hrt : reftype.wf (.REF (some .NULL) yy.to_heaptype) := .REF (typeuse_heaptype_wf hyy)
  have wrc : instr.wf (.«REF.CAST» (.REF (some .NULL) yy.to_heaptype)) := instr.wf.«REF.CAST» hrt
  have w3 : WfL ([.RETURN_CALL_REF yy] ++ rest) := wfL_append.mpr ⟨wfL_one (instr.wf.RETURN_CALL_REF hyy), hrest⟩
  have w2 : WfL ([.«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .RETURN_CALL_REF yy] ++ rest) :=
    wfL_append (a := [_]) |>.mpr ⟨wfL_one wrc, w3⟩
  have h1 := wp_table_get (R := R) (Φ := Φ) (vals := vals)
    (rest := [.«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .RETURN_CALL_REF yy] ++ rest)
    hz hvals w2 hi hx (by simpa using ht) hr ?_
  · simpa [val.to_instr] using h1
  have h2 := wp_ref_cast (R := R) (Φ := Φ) (vals := vals) (rest := [.RETURN_CALL_REF yy] ++ rest)
    hz hvals w3 ref.wf.«REF.FUNC_ADDR» hrt hok ?_
  · simpa using h2
  simpa [ref.to_instr] using hk

theorem Arity.on {S : store} {fs : List funcinst} {a : addr} {k : Nat} (h : Arity fs a k) (hS : S.FUNCS = fs) : Arity S.FUNCS a k :=
  hS ▸ h

end
end Jeongbon.Rules
