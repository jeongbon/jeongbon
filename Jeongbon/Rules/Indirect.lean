import Jeongbon.Rules.Attr
import Jeongbon.Rules.Contract
import Jeongbon.Rules.Mem

/-!
# 전역 변수, 테이블, 간접 호출 규칙 (무신뢰)

- `global.get`/`global.set`: `__stack_pointer` 같은 전역 변수.
- `table.get`, `ref.cast`: `call_indirect`가 펼쳐지는 두 걸음.
- `wp_call_indirect_e`: 테이블 칸이 함수 주소 `a`이고 형 변환이 성공하면, `a`의 계약으로 호출을 건넌다.
  트레이트 객체 호출(vtable)이 이 꼴이다. 테이블 칸 → 계약의 대응이 테이블 불변식이다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-! ## global.get -/

theorem global_wf {z : state} {x : idx} {g : globalinst} (hz : state.wf z) (hg : «$global» z x = some g) :
    globalinst.wf g := by
  cases hz with
  | «%;%» hs _ =>
    cases hs with
    | mk _ hgl =>
      simp only [«$global», bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at hg
      obtain ⟨a, -, hg'⟩ := hg
      exact hgl _ (List.mem_of_getElem? hg')

theorem base_global_get {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.«GLOBAL.GET» x) (.«%;%» z (V2 ++ [.«GLOBAL.GET» x])) (.«%;%» z' l'')) :
    V2 = [] ∧ z' = z ∧ ∃ g, «$global» z x = some g ∧ l'' = [val.to_instr g.VALUE] := by
  change «Base.GLOBAL.GET» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«GLOBAL.GET» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «r_global.get» h1 h2 h3 h4 w1 w2 w3 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    have hl := congrArg List.length e2; simp at hl; subst hl
    simp at e2; subst e2
    refine ⟨rfl, rfl, ?_⟩
    revert h4
    cases hg : «$global» _ _ with
    | none => intro h4; simp [bind, Option.bind] at h4
    | some g => intro h4; simp [bind, Option.bind] at h4; subst h4; exact ⟨g, rfl, rfl⟩

theorem wp_global_get_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : idx}
    {g : globalinst}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hg : «$global» z x = some g)
    (hk : WPK R Φ z (V ++ [val.to_instr g.VALUE] ++ rest)) :
    WPK R Φ z (V ++ [.«GLOBAL.GET» x] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hv : val.wf g.VALUE := by cases global_wf hz hg; assumption
  have wv : instr.wf (val.to_instr g.VALUE) := wfL_vals (vals := [g.VALUE]) (by simpa using hv) _ (by simp)
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) (instr.wf.«GLOBAL.GET» hx)
    hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [val.to_instr g.VALUE], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wv]⟩⟩
    have hs : Step (.«%;%» z [.«GLOBAL.GET» x]) (.«%;%» z [val.to_instr g.VALUE]) :=
      «Base.GLOBAL.GET.sound» (.«r_global.get» hz hx hv (by simp [hg, bind, Option.bind])
        hz (by simp [cfgL, instr.wf.«GLOBAL.GET» hx]) (by simp [wv]))
    simpa using step_ctxt (is1 := []) hz hvals (by simp [instr.wf.«GLOBAL.GET» hx]) (by simp) hz
      (by simp [wv]) hs
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, rfl, g', hg', rfl⟩ := base_global_get hb'
    rw [hg] at hg'; simp only [Option.some.injEq] at hg'; subst hg'
    simp at hV; subst hV
    exact ⟨keep_refl _, by simpa using hk⟩

/-! ## global.set -/

theorem with_global_wf {z z' : state} {x : idx} {v : val} (hz : state.wf z) (hv : val.wf v)
    (hty : ∀ g, «$global» z x = some g → globaltype.wf g.TYPE)
    (h : «$with_global» z x v = some z') : state.wf z' := by
  cases hz with
  | «%;%» hs hf =>
    rename_i S F
    have hty' := hty
    simp only [«$global», «$fof», «$sof», «$store», «$frame», bind, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right] at hty'
    simp only [«$with_global», «$fof», «$sof», «$store», «$frame», bind, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, listModify] at h
    obtain ⟨_, ⟨a, ha, gs, hgs, rfl⟩, rfl⟩ := h
    cases hga : S.GLOBALS[a]? with
    | none => simp [hga] at hgs
    | some g0 =>
      simp only [hga, Option.map_some, Option.some.injEq] at hgs
      subst hgs
      refine state.wf.«%;%» ?_ hf
      cases hs with
      | mk h0 hgl h2 h3 h4 h5 h6 h7 h8 h9 =>
        refine store.wf.mk h0 ?_ h2 h3 h4 h5 h6 h7 h8 h9
        intro g hg
        rcases List.mem_or_eq_of_mem_set hg with hg | hg
        · exact hgl _ hg
        · subst hg
          exact .mk (hty' _ ⟨a, ha, hga⟩) hv

theorem base_global_set {z z' : state} {x : idx} {V2 l'' : List instr}
    (hb : BaseOf (.«GLOBAL.SET» x) (.«%;%» z (V2 ++ [.«GLOBAL.SET» x])) (.«%;%» z' l'')) :
    ∃ v, V2 = [val.to_instr v] ∧ «$with_global» z x v = some z' ∧ l'' = [] := by
  change «Base.GLOBAL.SET» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«GLOBAL.SET» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | @«s_global.set» z0 v x0 v4 h1 h2 h3 h4 =>
    injection hc with e1 e2; subst e1; subst hc'
    obtain ⟨rfl, e3⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
    simp at e3; subst e3
    revert h1
    cases hw : «$with_global» z x v with
    | none => simp [bind, Option.bind]
    | some zz =>
      intro h1
      simp [bind, Option.bind] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨v, rfl, hw, rfl⟩

theorem wp_global_set_e {Φ : state → List instr → Prop} {z z' : state} {V rest : List instr} {x : idx}
    {v : val}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hv : val.wf v) (hty : ∀ g, «$global» z x = some g → globaltype.wf g.TYPE)
    (hl : «$with_global» z x v = some z') (hR : Keep R z z')
    (hk : state.wf z' → WPK R Φ z' (V.take (V.length - 1) ++ rest)) :
    WPK R Φ z (V ++ [.«GLOBAL.SET» x] ++ rest) := by
  have hz' := with_global_wf hz hv hty hl
  have := e_lift (P := fun W => W.take (W.length - 1) = V.take (V.length - 1) →
      WPK R Φ z (W ++ [.«GLOBAL.SET» x] ++ rest))
    hops hVa hV (fun vals hvals e he => by
      have hk' : WPK R Φ z' (vals.map val.to_instr ++ rest) := by
        have : (vals.map val.to_instr ++ [val.to_instr v]).take
            ((vals.map val.to_instr ++ [val.to_instr v]).length - 1) = vals.map val.to_instr := by simp
        rw [← this, he]; exact hk hz'
      have wv : instr.wf (val.to_instr v) := wfL_vals (vals := [v]) (by simpa using hv) _ (by simp)
      have e0 : vals.map val.to_instr ++ [val.to_instr v] = (vals ++ [v]).map val.to_instr := by simp
      rw [e0]
      have hvals' : ∀ w ∈ vals ++ [v], val.wf w := by
        intro w hw; simp at hw; rcases hw with hw | rfl
        · exact hvals w hw
        · exact hv
      refine wp_base hz (allVal_map _) (wfL_vals hvals') rfl (by simp) (by simp) (instr.wf.«GLOBAL.SET» hx)
        hrest ?_ ?_
      · refine ⟨z', vals.map val.to_instr, ?_, hz', wfL_vals hvals⟩
        have hs : Step (.«%;%» z [val.to_instr v, .«GLOBAL.SET» x]) (.«%;%» z' []) :=
          «Base.GLOBAL.SET.sound» (.«s_global.set» (by simp [hl, bind, Option.bind]) hz hv hx)
        have := step_ctxt (is1 := []) hz hvals (by simp [wv, instr.wf.«GLOBAL.SET» hx]) (by simp) hz'
          (by simp) hs
        simpa using this
      · intro W V2 z'' l'' hV hb'
        obtain ⟨v', rfl, hl', rfl⟩ := base_global_set hb'
        have e2 : W ++ [val.to_instr v'] = vals.map val.to_instr ++ [val.to_instr v] := by
          simpa using hV.symm
        obtain ⟨rfl, e3⟩ := snoc_inv e2
        obtain rfl := to_instr_inj e3
        rw [hl] at hl'; injection hl' with hl'; subst hl'
        exact ⟨hR, by simpa using hk'⟩)
  exact this rfl

/-! ## table.get -/

theorem table_wf {z : state} {x : idx} {t : tableinst} (hz : state.wf z) (ht : «$table» z x = some t) :
    tableinst.wf t := by
  cases hz with
  | «%;%» hs _ =>
    cases hs with
    | mk _ _ _ htl =>
      simp only [«$table», bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at ht
      obtain ⟨a, -, ht'⟩ := ht
      exact htl _ (List.mem_of_getElem? ht')

theorem base_table_get {z z' : state} {x : idx} {V2 l'' : List instr} {t : tableinst}
    (ht : «$table» z x = some t) (h64 : ∀ j, V2 ≠ [.CONST .I64 j])
    (hb : BaseOf (.«TABLE.GET» x) (.«%;%» z (V2 ++ [.«TABLE.GET» x])) (.«%;%» z' l'')) :
    ∃ i, V2 = [.CONST .I32 (uN.«%» i)] ∧
      (t.REFS.length ≤ i ∨ ∃ r, t.REFS[i]? = some r ∧ z' = z ∧ l'' = [ref.to_instr r]) := by
  change «Base.TABLE.GET» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«TABLE.GET» x]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «r_table.get-oob_I32» h1 h2 h3 h4 w1 w2 w3 =>
    rename_i i0 x0
    injection hc with e1 e2; subst e1
    obtain ⟨rfl, e6⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] by simpa using e2)
    injection e6 with e7; subst e7
    cases i0 with
    | «%» i =>
      refine ⟨i, rfl, .inl ?_⟩
      simp [ht, bind, Option.bind] at h4; omega
  | «r_table.get-oob_I64» h1 h2 h3 h4 w1 w2 w3 =>
    rename_i i0 x0
    injection hc with e1 e2; subst e1
    obtain ⟨rfl, e6⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] by simpa using e2)
    injection e6 with e7; subst e7
    exact absurd rfl (h64 i0)
  | «r_table.get-val_I32» h0 h1 h2 h3 h4 w1 w2 w3 =>
    rename_i i0 x0 v6
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3
    obtain ⟨rfl, e6⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] by simpa using e2)
    injection e6 with e7; subst e7
    cases i0 with
    | «%» i =>
      refine ⟨i, rfl, .inr ?_⟩
      revert h0
      simp only [ht, bind, Option.bind]
      cases hr : t.REFS[i]? with
      | none => simp
      | some r => intro h0; simp at h0; subst h0; exact ⟨r, rfl, by simp_all⟩
  | «r_table.get-val_I64» h0 h1 h2 h3 h4 w1 w2 w3 =>
    rename_i i0 x0 v6
    injection hc with e1 e2; subst e1
    obtain ⟨rfl, e6⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] by simpa using e2)
    injection e6 with e7; subst e7
    exact absurd rfl (h64 i0)

theorem ref_val_wf {r : ref} (h : ref.wf r) : val.wf (ref.to_val r) := by
  cases h <;> first | (constructor; assumption) | constructor

@[simp] theorem ref_to_val_instr (r : ref) : (ref.to_val r).to_instr = ref.to_instr r := by
  cases r <;> rfl

theorem ref_instr_wf {r : ref} (h : ref.wf r) : instr.wf (ref.to_instr r) := by
  have := wfL_vals (vals := [ref.to_val r]) (by simpa using ref_val_wf h) (ref.to_instr r) (by simp)
  exact this

theorem wp_table_get {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest : List instr}
    {x : idx} {t : tableinst} {i : Nat} {r : ref}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hi : i < 2 ^ 32)
    (hx : idx.wf x) (ht : «$table» z x = some t) (hr : t.REFS[i]? = some r)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i)] ++ [.«TABLE.GET» x] ++ rest) := by
  have hrw : ref.wf r := by
    cases table_wf hz ht with
    | mk _ hrs => exact hrs r (List.mem_of_getElem? hr)
  have wr := ref_instr_wf hrw
  have hc : val.wf (val.CONST .I32 (uN.«%» i)) := val.wf.CONST (u32wf i hi)
  have e : vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» i)] = (vals ++ [val.CONST .I32 (uN.«%» i)]).map val.to_instr := by
    simp [val.to_instr]
  rw [e]
  have hvals' : ∀ w ∈ vals ++ [val.CONST .I32 (uN.«%» i)], val.wf w := by
    intro w hw; simp at hw; rcases hw with hw | rfl
    · exact hvals w hw
    · exact hc
  have hlen : i < t.REFS.length := (List.getElem?_eq_some_iff.mp hr).1
  have wci : instr.wf (instr.CONST .I32 (uN.«%» i)) :=
    wfL_vals (vals := [val.CONST .I32 (uN.«%» i)]) (by simpa using hc) (instr.CONST .I32 (uN.«%» i)) (by simp [val.to_instr])
  refine wp_base hz (allVal_map _) (wfL_vals hvals') rfl (by simp) (by simp) (instr.wf.«TABLE.GET» hx)
    hrest ?_ ?_
  · refine ⟨z, vals.map val.to_instr ++ [ref.to_instr r], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wr]⟩⟩
    have wl : ∀ v ∈ [instr.CONST (addrtype.to_numtype .I32) (uN.«%» i), instr.«TABLE.GET» x], instr.wf v := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact wci
      · exact instr.wf.«TABLE.GET» hx
    have hb : «Base.TABLE.GET» (.«%;%» z [.CONST (addrtype.to_numtype .I32) (uN.«%» i), .«TABLE.GET» x])
        (.«%;%» z [ref.to_instr r]) :=
      .«r_table.get-val_I32» (v6 := [ref.to_instr r]) (by simp [ht, hr, bind, Option.bind]) hz (u32wf i hi) hx
        (by simp [ht, hlen, bind, Option.bind]) hz wl (by simp [wr])
    have hs : Step (.«%;%» z [.CONST .I32 (uN.«%» i), .«TABLE.GET» x]) (.«%;%» z [ref.to_instr r]) :=
      «Base.TABLE.GET.sound» hb
    have := step_ctxt (is1 := []) hz hvals (by simp [wci, instr.wf.«TABLE.GET» hx]) (by simp) hz (by simp [wr]) hs
    simpa [val.to_instr] using this
  · intro W V2 z' l'' hV hb'
    have h64 : ∀ j, V2 ≠ [.CONST .I64 j] := by
      intro j hj; subst hj
      have := snoc_inv (show (vals.map val.to_instr) ++ [.CONST .I32 (uN.«%» i)] = W ++ [.CONST .I64 j] by
        simpa [val.to_instr] using hV)
      injection this.2 with h; cases h
    obtain ⟨i', rfl, hcase⟩ := base_table_get ht h64 hb'
    obtain ⟨rfl, e3⟩ := snoc_inv (show (vals.map val.to_instr) ++ [.CONST .I32 (uN.«%» i)] = W ++ [.CONST .I32 (uN.«%» i')] by
      simpa [val.to_instr] using hV)
    injection e3 with _ e4; injection e4 with e5; subst e5
    rcases hcase with hle | ⟨r', hr', rfl, rfl⟩
    · omega
    · rw [hr] at hr'; injection hr' with hr'; subst hr'
      exact ⟨keep_refl _, hk⟩

theorem wp_table_get_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {x : idx} {t : tableinst} {i : Nat} {r : ref}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» i)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hi : i < 2 ^ 32)
    (hx : idx.wf x) (ht : «$table» z x = some t) (hr : t.REFS[i]? = some r)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ z (V ++ [.«TABLE.GET» x] ++ rest) := by
  have := e_lift (P := fun W => W.take (W.length - 1) = V.take (V.length - 1) →
      WPK R Φ z (W ++ [.«TABLE.GET» x] ++ rest))
    hops hVa hV (fun vals hvals e he => by
      have hk' : WPK R Φ z (vals.map val.to_instr ++ [ref.to_instr r] ++ rest) := by
        have : (vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» i)]).take
            ((vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» i)]).length - 1) = vals.map val.to_instr := by simp
        rw [← this, he]; exact hk
      simpa using wp_table_get (R := R) (Φ := Φ) hz hvals hrest hi hx ht hr hk')
  exact this rfl

/-! ## ref.cast -/

theorem ref_to_instr_inj {a b : ref} (h : ref.to_instr a = ref.to_instr b) : a = b := by
  cases a <;> cases b <;> simp_all [ref.to_instr]

/-- 형 변환이 성공하는 조건 (의미론의 `ref.cast-succeed` 전제).
`Ref_ok`는 저장소의 정형성과 함수·구조체·배열·예외 목록만 본다. 그래서 그 목록이 같은 정형 저장소
어디서나 성립한다고 적는다: 메모리·전역 쓰기를 지나도 그대로 옮겨진다. -/
def CastOk (S : store) (m : moduleinst) (r : ref) (rt : reftype) : Prop :=
  ((«$inst_reftype» m rt) >>= fun v1 => some v1).isSome = true ∧
  ∀ v2, ((«$inst_reftype» m rt) >>= fun v1 => some v1) = some v2 →
    ∀ S' : store, store.wf S' → S'.FUNCS = S.FUNCS → S'.STRUCTS = S.STRUCTS → S'.ARRAYS = S.ARRAYS →
      S'.EXNS = S.EXNS → Ref_ok S' r v2

theorem base_ref_cast {S : store} {F : frame} {z' : state} {rt : reftype} {V2 l'' : List instr} {r : ref}
    (hS : store.wf S) (hok : CastOk S F.MODULE r rt) (hV2 : V2 = [ref.to_instr r])
    (hb : BaseOf (.«REF.CAST» rt) (.«%;%» (.«%;%» S F) (V2 ++ [.«REF.CAST» rt])) (.«%;%» z' l'')) :
    z' = .«%;%» S F ∧ l'' = [ref.to_instr r] := by
  subst hV2
  change «Base.REF.CAST» _ _ at hb
  generalize hc : config.«%;%» (state.«%;%» S F) ([ref.to_instr r] ++ [instr.«REF.CAST» rt]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | «r_ref.cast-succeed» h1 h2 h3 h4 h5 h6 w1 w2 w3 =>
    rename_i s0 f0 r0 rt0
    injection hc with e1 e2; injection hc' with e3 e4
    injection e1 with e5 e6; subst e5; subst e6
    have e2' : ref.to_instr r = ref.to_instr r0 ∧ rt = rt0 := by simpa using e2
    obtain ⟨e7, e9⟩ := e2'; subst e9
    obtain rfl := ref_to_instr_inj e7
    exact ⟨e3, e4⟩
  | «r_ref.cast-fail» h1 h2 h3 h4 h5 w1 w2 w3 =>
    rename_i s0 f0 r0 rt0
    exfalso
    injection hc with e1 e2
    injection e1 with e5 e6; subst e5; subst e6
    have e2' : ref.to_instr r = ref.to_instr r0 ∧ rt = rt0 := by simpa using e2
    obtain ⟨e7, e9⟩ := e2'; subst e9
    obtain rfl := ref_to_instr_inj e7
    exact h5 («Step_read.else202».«ref.cast-succeed» h1 h2 h3 h4 hok.1
      (fun v2 hv2 => hok.2 v2 hv2 _ hS rfl rfl rfl rfl))

theorem base_ref_cast_shape {z z' : state} {rt : reftype} {V2 l'' : List instr}
    (hb : BaseOf (.«REF.CAST» rt) (.«%;%» z (V2 ++ [.«REF.CAST» rt])) (.«%;%» z' l'')) :
    ∃ r0, V2 = [ref.to_instr r0] := by
  change «Base.REF.CAST» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«REF.CAST» rt]) = c at hb
  cases hb with
  | «r_ref.cast-succeed» h1 h2 h3 h4 h5 h6 w1 w2 w3 =>
    rename_i s0 f0 r0 rt0
    injection hc with e1 e2
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
    exact ⟨r0, rfl⟩
  | «r_ref.cast-fail» h1 h2 h3 h4 h5 w1 w2 w3 =>
    rename_i s0 f0 r0 rt0
    injection hc with e1 e2
    obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [ref.to_instr r0] ++ [_] from e2)
    exact ⟨r0, rfl⟩

theorem wp_ref_cast {Φ : state → List instr → Prop} {S : store} {F : frame} {vals : List val}
    {rest : List instr} {rt : reftype} {r : ref}
    (hz : state.wf (.«%;%» S F)) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest)
    (hr : ref.wf r) (hrt : reftype.wf rt) (hok : CastOk S F.MODULE r rt)
    (hk : WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ [ref.to_instr r] ++ rest)) :
    WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ [ref.to_instr r] ++ [.«REF.CAST» rt] ++ rest) := by
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have wr := ref_instr_wf hr
  have wc : instr.wf (.«REF.CAST» rt) := instr.wf.«REF.CAST» hrt
  have e : vals.map val.to_instr ++ [ref.to_instr r] = (vals ++ [ref.to_val r]).map val.to_instr := by simp
  rw [e]
  have hvals' : ∀ w ∈ vals ++ [ref.to_val r], val.wf w := by
    intro w hw; simp at hw; rcases hw with hw | rfl
    · exact hvals w hw
    · exact ref_val_wf hr
  refine wp_base hz (allVal_map _) (wfL_vals hvals') rfl (by simp) (by simp) wc hrest ?_ ?_
  · refine ⟨.«%;%» S F, vals.map val.to_instr ++ [ref.to_instr r], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wr]⟩⟩
    have hb : «Base.REF.CAST» (.«%;%» (.«%;%» S F) [ref.to_instr r, .«REF.CAST» rt])
        (.«%;%» (.«%;%» S F) [ref.to_instr r]) :=
      .«r_ref.cast-succeed» hS hF hr hrt hok.1 (fun v2 hv2 => hok.2 v2 hv2 _ hS rfl rfl rfl rfl) hz
        (by intro v hv; simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact wr
            · exact wc) (by simp [wr])
    have := step_ctxt (is1 := []) hz hvals (by simp [WfL, wr, wc]) (by simp) hz (by simp [wr])
      («Base.REF.CAST.sound» hb)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨r0, rfl⟩ := base_ref_cast_shape hb'
    have e2 : W ++ [ref.to_instr r0] = vals.map val.to_instr ++ [ref.to_instr r] := by simpa using hV.symm
    obtain ⟨rfl, e3⟩ := snoc_inv e2
    obtain rfl := ref_to_instr_inj e3
    obtain ⟨rfl, rfl⟩ := base_ref_cast hS hok rfl hb'
    exact ⟨keep_refl _, by simpa using hk⟩

/-! ## call_indirect -/

theorem typeuse_heaptype_wf {yy : typeuse} (h : typeuse.wf yy) : heaptype.wf yy.to_heaptype := by
  cases h <;> (constructor <;> assumption)

theorem base_call_indirect {z z' : state} {x : idx} {yy : typeuse} {V2 l'' : List instr}
    (hb : BaseOf (.CALL_INDIRECT x yy) (.«%;%» z (V2 ++ [.CALL_INDIRECT x yy])) (.«%;%» z' l'')) :
    V2 = [] ∧ z' = z ∧
      l'' = [.«TABLE.GET» x, .«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .CALL_REF yy] := by
  change «Base.CALL_INDIRECT» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.CALL_INDIRECT x yy]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb with
  | p_call_indirect h1 h2 h3 w1 w2 =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] by simpa using e2)
    injection e5 with e6 e7; subst e6; subst e7
    exact ⟨rfl, rfl, rfl⟩

/-- 간접 호출: 테이블 `x`의 `i`번 칸이 함수 주소 `a`이고 형 변환이 성공하면, `a`의 계약으로 건넌다. -/
theorem wp_call_indirect {Φ : state → List instr → Prop} {S : store} {F : frame}
    {Wv args : List val} {rest : List instr} {x : idx} {yy : typeuse} {t : tableinst} {i : Nat}
    {a : addr} {k n : Nat} {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop}
    {T : store → List val → store → addr → Prop}
    (hz : state.wf (.«%;%» S F)) (hW : ∀ v ∈ Wv, val.wf v) (hargs : ∀ v ∈ args, val.wf v)
    (hk_len : args.length = k) (hrest : WfL rest)
    (hx : idx.wf x) (hyy : typeuse.wf yy) (hi : i < 2 ^ 32)
    (ht : «$table» (.«%;%» S F) x = some t) (hr : t.REFS[i]? = some (.«REF.FUNC_ADDR» a))
    (hok : CastOk S F.MODULE (.«REF.FUNC_ADDR» a) (.REF (some .NULL) yy.to_heaptype))
    (hC : ContractX R a k n Pre Post T) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (Wv.map val.to_instr ++ vs.map val.to_instr ++ rest))
    (hth : ∀ S' x', T S args S' x' → state.wf (.«%;%» S' F) →
      WPK R Φ (.«%;%» S' F) (Wv.map val.to_instr ++ [.«REF.EXN_ADDR» x', .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F)
      ((Wv ++ args).map val.to_instr ++ [.CONST .I32 (uN.«%» i)] ++ [.CALL_INDIRECT x yy] ++ rest) := by
  have hS : store.wf S := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  have hWA : ∀ v ∈ Wv ++ args, val.wf v := by
    intro v hv; simp at hv; rcases hv with hv | hv
    · exact hW v hv
    · exact hargs v hv
  have hc : val.wf (val.CONST .I32 (uN.«%» i)) := val.wf.CONST (u32wf i hi)
  have hrt : reftype.wf (.REF (some .NULL) yy.to_heaptype) := .REF (typeuse_heaptype_wf hyy)
  have wtg : instr.wf (.«TABLE.GET» x) := instr.wf.«TABLE.GET» hx
  have wrc : instr.wf (.«REF.CAST» (.REF (some .NULL) yy.to_heaptype)) := instr.wf.«REF.CAST» hrt
  have wcr : instr.wf (.CALL_REF yy) := instr.wf.CALL_REF hyy
  have wci : instr.wf (.CALL_INDIRECT x yy) := instr.wf.CALL_INDIRECT hx hyy
  have hvals : ∀ w ∈ (Wv ++ args) ++ [val.CONST .I32 (uN.«%» i)], val.wf w := by
    intro w hw; simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with hw | rfl
    · exact hWA w (List.mem_append.mpr hw)
    · exact hc
  have e : (Wv ++ args).map val.to_instr ++ [instr.CONST .I32 (uN.«%» i)] =
      ((Wv ++ args) ++ [val.CONST .I32 (uN.«%» i)]).map val.to_instr := by simp [val.to_instr]
  rw [e]
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) wci hrest ?_ ?_
  · refine ⟨.«%;%» S F, ((Wv ++ args) ++ [val.CONST .I32 (uN.«%» i)]).map val.to_instr ++
      [.«TABLE.GET» x, .«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .CALL_REF yy], ?_, hz, ?_⟩
    · have hb : «Base.CALL_INDIRECT» (.«%;%» (.«%;%» S F) [.CALL_INDIRECT x yy])
          (.«%;%» (.«%;%» S F) [.«TABLE.GET» x, .«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .CALL_REF yy]) :=
        .p_call_indirect hx hyy hz (by simp [wci])
          (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact wtg
              · exact wrc
              · exact wcr)
      have := step_ctxt (is1 := []) hz hvals (by simp [WfL, wci]) (by simp) hz
        (by simp [wtg, wrc, wcr]) («Base.CALL_INDIRECT.sound» hb)
      simpa using this
    · exact wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, wtg, wrc, wcr]⟩
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, rfl, rfl⟩ := base_call_indirect hb'
    simp only [List.append_nil] at hV; subst hV
    refine ⟨keep_refl _, ?_⟩
    -- table.get
    have hrest1 : WfL ([.«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .CALL_REF yy] ++ rest) :=
      wfL_append.mpr ⟨by simp [WfL, wrc, wcr], hrest⟩
    have h1 := wp_table_get (R := R) (Φ := Φ) (vals := Wv ++ args)
      (rest := [.«REF.CAST» (.REF (some .NULL) yy.to_heaptype), .CALL_REF yy] ++ rest)
      hz hWA hrest1 hi hx ht hr ?_
    · simpa [val.to_instr] using h1
    -- ref.cast
    have hrest2 : WfL ([.CALL_REF yy] ++ rest) := wfL_append.mpr ⟨by simp [WfL, wcr], hrest⟩
    have h2 := wp_ref_cast (R := R) (Φ := Φ) (vals := Wv ++ args) (rest := [.CALL_REF yy] ++ rest)
      hz hWA hrest2 ref.wf.«REF.FUNC_ADDR» hrt hok ?_
    · simpa using h2
    -- 계약
    have h3 := hC S args hk_len hpre hS hargs Φ F Wv rest yy hF hyy hW hrest
      (fun S' vs hP hS' hvs hl => hk S' vs hP (.«%;%» hS' hF) hvs hl)
      (fun S' x' hP hS' => hth S' x' hP (.«%;%» hS' hF))
    simpa [ref.to_instr] using h3

/-! ## 저장소 수준 이름: 전역 값, 전역 쓰기, 테이블 -/

/-- 모듈 `m`에서 본 전역 `x`의 값 -/
def sgval (S : store) (m : moduleinst) (x : idx) : Option val :=
  (m.GLOBALS[uval x]? >>= fun a => S.GLOBALS[a]?).map (·.VALUE)

/-- 모듈 `m`에서 본 전역 `x`에 `v`를 쓴 저장소 -/
def sgSet (S : store) (m : moduleinst) (x : idx) (v : val) : store :=
  match m.GLOBALS[uval x]? with
  | some a =>
    match S.GLOBALS[a]? with
    | some g => { S with GLOBALS := S.GLOBALS.set a { g with VALUE := v } }
    | none => S
  | none => S

/-- 모듈 `m`에서 본 테이블 `x` -/
def stable (S : store) (m : moduleinst) (x : idx) : Option tableinst :=
  m.TABLES[uval x]? >>= fun a => S.TABLES[a]?

@[simp] theorem table_mk (S : store) (F : frame) (x : idx) : «$table» (.«%;%» S F) x = stable S F.MODULE x := by
  cases x; simp [«$table», stable, «$fof», «$sof», «$store», «$frame», uval, bind]

theorem global_of_sgval {S : store} {F : frame} {x : idx} {v : val} (h : sgval S F.MODULE x = some v) :
    ∃ g, «$global» (.«%;%» S F) x = some g ∧ g.VALUE = v := by
  cases x
  simp only [sgval, uval, bind, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨g, ⟨a, ha, hg⟩, rfl⟩ := h
  exact ⟨g, by simp [«$global», «$fof», «$sof», «$store», «$frame», ha, hg, bind], rfl⟩

theorem with_global_mk {S : store} {F : frame} {x : idx} {v : val} (h : (sgval S F.MODULE x).isSome) :
    «$with_global» (.«%;%» S F) x v = some (.«%;%» (sgSet S F.MODULE x v) F) := by
  cases x
  simp only [sgval, uval, bind, Option.isSome_map] at h
  rename_i xn
  cases ha : F.MODULE.GLOBALS[xn]? with
  | none => simp [ha] at h
  | some a =>
    cases hg : S.GLOBALS[a]? with
    | none => simp [ha, hg] at h
    | some g =>
      simp [«$with_global», «$fof», «$sof», «$store», «$frame», sgSet, uval, ha, hg, listModify, bind]

@[simp] theorem sgval_sgSet_same {S : store} {m : moduleinst} {x : idx} {v : val} (h : (sgval S m x).isSome) :
    sgval (sgSet S m x v) m x = some v := by
  simp only [sgval, bind, Option.isSome_map] at h
  cases ha : m.GLOBALS[uval x]? with
  | none => simp [ha] at h
  | some a =>
    cases hg : S.GLOBALS[a]? with
    | none => simp [ha, hg] at h
    | some g =>
      have hl : a < S.GLOBALS.length := (List.getElem?_eq_some_iff.mp hg).1
      simp [sgval, sgSet, ha, hg, bind, hl]

@[simp] theorem isSome_sgval_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) :
    (sgval (sgSet S m' y v) m x).isSome = (sgval S m x).isSome := by
  unfold sgval sgSet
  split
  · split
    · rename_i a _ g _
      cases hb : m.GLOBALS[uval x]? with
      | none => simp
      | some b =>
        simp only [bind, Option.bind_some, Option.isSome_map, List.getElem?_set]
        split
        · rename_i hgs _
          subst_vars
          simp [(List.getElem?_eq_some_iff.mp hgs).1]
        · rfl
    · rfl
  · rfl

/-- 다른 전역에 쓴 것은 보이지 않는다 -/
theorem sgval_sgSet_ne {S : store} {m : moduleinst} {x y : idx} {v : val} (h : m.GLOBALS.Nodup) (hxy : uval x ≠ uval y) :
    sgval (sgSet S m y v) m x = sgval S m x := by
  unfold sgval sgSet
  split
  · rename_i a ha
    split
    · cases hb : m.GLOBALS[uval x]? with
      | none => rfl
      | some b =>
        have hab : a ≠ b := by
          rintro rfl
          obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 ha
          obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hb
          exact hxy ((List.getElem?_inj h3 h).1 (hb.trans ha.symm))
        simp only [bind, Option.bind_some, List.getElem?_set, if_neg hab]
    · rfl
  · rfl

theorem sgSet_fields (S : store) (m : moduleinst) (x : idx) (v : val) :
    (sgSet S m x v).MEMS = S.MEMS ∧ (sgSet S m x v).TABLES = S.TABLES ∧ (sgSet S m x v).FUNCS = S.FUNCS ∧
    (sgSet S m x v).STRUCTS = S.STRUCTS ∧ (sgSet S m x v).ARRAYS = S.ARRAYS ∧ (sgSet S m x v).EXNS = S.EXNS := by
  unfold sgSet; split
  · split <;> simp
  · simp

theorem smemSet_fields (S : store) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) :
    (smemSet S m x ea bs).GLOBALS = S.GLOBALS ∧ (smemSet S m x ea bs).TABLES = S.TABLES ∧
    (smemSet S m x ea bs).FUNCS = S.FUNCS ∧ (smemSet S m x ea bs).STRUCTS = S.STRUCTS ∧
    (smemSet S m x ea bs).ARRAYS = S.ARRAYS ∧ (smemSet S m x ea bs).EXNS = S.EXNS := by
  unfold smemSet; split
  · split <;> simp
  · simp

@[simp, wpe_keep] theorem sgSet_FUNCS (S : store) (m : moduleinst) (x : idx) (v : val) :
    (sgSet S m x v).FUNCS = S.FUNCS := (sgSet_fields S m x v).2.2.1
@[simp, wpe_keep] theorem smemSet_FUNCS (S : store) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) :
    (smemSet S m x ea bs).FUNCS = S.FUNCS := (smemSet_fields S m x ea bs).2.2.1
@[simp] theorem smbytes_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) :
    smbytes (sgSet S m' y v) m x = smbytes S m x := by
  simp only [smbytes, (sgSet_fields S m' y v).1]
@[simp] theorem sld32_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) (e : Nat) :
    sld32 (sgSet S m' y v) m x e = sld32 S m x e := by
  simp only [sld32, smbytes_sgSet]
@[simp] theorem sgval_smemSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (bs : List byte) :
    sgval (smemSet S m' y ea bs) m x = sgval S m x := by
  simp only [sgval, (smemSet_fields S m' y ea bs).1]
@[simp] theorem stable_smemSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (bs : List byte) :
    stable (smemSet S m' y ea bs) m x = stable S m x := by
  simp only [stable, (smemSet_fields S m' y ea bs).2.1]
@[simp] theorem stable_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) :
    stable (sgSet S m' y v) m x = stable S m x := by
  simp only [stable, (sgSet_fields S m' y v).2.1]
@[simp] theorem castOk_smemSet (S : store) (m m' : moduleinst) (y : idx) (ea : Nat) (bs : List byte) (r rt) :
    CastOk (smemSet S m' y ea bs) m r rt ↔ CastOk S m r rt := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := smemSet_fields S m' y ea bs
  simp only [CastOk, h1, h2, h3, h4]
@[simp] theorem castOk_sgSet (S : store) (m m' : moduleinst) (y : idx) (v : val) (r rt) :
    CastOk (sgSet S m' y v) m r rt ↔ CastOk S m r rt := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := sgSet_fields S m' y v
  simp only [CastOk, h1, h2, h3, h4]

/-! ## 풀이기용 규칙 (일반 스택) -/

theorem wp_global_get_s {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr}
    {x : idx} {v : val}
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hg : sgval S F.MODULE x = some v)
    (hk : WPK R Φ (.«%;%» S F) (V ++ [val.to_instr v] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«GLOBAL.GET» x] ++ rest) := by
  obtain ⟨g, hg', rfl⟩ := global_of_sgval hg
  exact wp_global_get_e hz hVa hV hrest hx hg' hk

theorem wp_global_set_s {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr}
    {x : idx} {n : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hx : idx.wf x) (hex : (sgval S F.MODULE x).isSome)
    (hR : Keep R (.«%;%» S F) (.«%;%» (sgSet S F.MODULE x (.CONST .I32 (uN.«%» n))) F))
    (hk : state.wf (.«%;%» (sgSet S F.MODULE x (.CONST .I32 (uN.«%» n))) F) →
      WPK R Φ (.«%;%» (sgSet S F.MODULE x (.CONST .I32 (uN.«%» n))) F) (V.take (V.length - 1) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«GLOBAL.SET» x] ++ rest) :=
  wp_global_set_e (v := .CONST .I32 (uN.«%» n)) (by simpa [val.to_instr] using hops) hz hVa hV hrest hx
    (val.wf.CONST (u32wf n hn)) (fun g hg => by cases global_wf hz hg; assumption) (with_global_mk hex) hR hk

theorem wp_call_indirect_x_e {Φ : state → List instr → Prop} {S : store} {F : frame}
    {V rest : List instr} {x : idx} {yy : typeuse} {t : tableinst} {i : Nat}
    {a : addr} {k n : Nat} {args : List val}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop} {T : store → List val → store → addr → Prop}
    (hops : V.drop (V.length - (k + 1)) = args.map val.to_instr ++ [.CONST .I32 (uN.«%» i)])
    (hk_len : args.length = k)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hyy : typeuse.wf yy) (hi : i < 2 ^ 32)
    (ht : stable S F.MODULE x = some t) (hr : t.REFS[i]? = some (.«REF.FUNC_ADDR» a))
    (hok : CastOk S F.MODULE (.«REF.FUNC_ADDR» a) (.REF (some .NULL) yy.to_heaptype))
    (hC : ContractX R a k n Pre Post T) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - (k + 1)) ++ vs.map val.to_instr ++ rest))
    (hth : ∀ S' x', T S args S' x' → state.wf (.«%;%» S' F) →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - (k + 1)) ++ [.«REF.EXN_ADDR» x', .THROW_REF] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.CALL_INDIRECT x yy] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  have hd : vals.drop (vals.length - (k + 1)) = args ++ [val.CONST .I32 (uN.«%» i)] := by
    apply map_to_instr_inj
    have := hops; simp only [List.length_map, ← List.map_drop] at this
    simpa [val.to_instr] using this
  have hsplit : vals = vals.take (vals.length - (k + 1)) ++ (args ++ [val.CONST .I32 (uN.«%» i)]) := by
    have e := List.take_append_drop (vals.length - (k + 1)) vals
    rw [hd] at e; exact e.symm
  have hW : ∀ v ∈ vals.take (vals.length - (k + 1)), val.wf v := fun v hv => hvals v (List.mem_of_mem_take hv)
  have hargs : ∀ v ∈ args, val.wf v := by
    intro v hv; rw [hsplit] at hvals; exact hvals v (by simp [hv])
  generalize hWv : vals.take (vals.length - (k + 1)) = Wv at hW hsplit hk hth
  have hk' : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (Wv.map val.to_instr ++ vs.map val.to_instr ++ rest) := by
    intro S' vs h1 h2 h3 h4
    have := hk S' vs h1 h2 h3 h4
    rw [← List.map_take, List.length_map, hWv] at this
    exact this
  rw [hsplit]
  have := wp_call_indirect (R := R) (Φ := Φ) hz hW hargs hk_len hrest hx hyy hi (by simpa using ht) hr hok hC hpre hk'
    (fun S' x' h1 h2 => by
      have := hth S' x' h1 h2
      rw [← List.map_take, List.length_map, hWv] at this
      exact this)
  simpa [val.to_instr] using this


theorem wp_call_indirect_e {Φ : state → List instr → Prop} {S : store} {F : frame}
    {V rest : List instr} {x : idx} {yy : typeuse} {t : tableinst} {i : Nat}
    {a : addr} {k n : Nat} {args : List val}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop}
    (hops : V.drop (V.length - (k + 1)) = args.map val.to_instr ++ [.CONST .I32 (uN.«%» i)])
    (hk_len : args.length = k)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hyy : typeuse.wf yy) (hi : i < 2 ^ 32)
    (ht : stable S F.MODULE x = some t) (hr : t.REFS[i]? = some (.«REF.FUNC_ADDR» a))
    (hok : CastOk S F.MODULE (.«REF.FUNC_ADDR» a) (.REF (some .NULL) yy.to_heaptype))
    (hC : Contract R a k n Pre Post) (hpre : Pre S args)
    (hk : ∀ S' vs, Post S args S' vs → state.wf (.«%;%» S' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      WPK R Φ (.«%;%» S' F) (V.take (V.length - (k + 1)) ++ vs.map val.to_instr ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.CALL_INDIRECT x yy] ++ rest) :=
  wp_call_indirect_x_e hops hk_len hz hVa hV hrest hx hyy hi ht hr hok hC.toX hpre hk (fun _ _ h => h.elim)

end
end Jeongbon.Rules
