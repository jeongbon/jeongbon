import Jeongbon.Assemble.CInst
import Jeongbon.Assemble.Module

/-!
# 인스턴스화는 정의된다 (무신뢰, design.md 단계 6)

`cinst`가 결과를 내고 그 성분이 적격하면(`linkB`, 커널 계산) IL `$instantiate`도 결과를 낸다: 링크 실패는 없다.
IL의 추측 절(`guessC`)에는 우리가 계산한 값을 추측으로 준다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid

theorem guessC_ne_none {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} (hv : guessC ok k = none) (g : G) {r : R}
    (hg : ok g) (hk : k g = some (some r)) : False := by
  unfold guessC at hv
  have h : ∃ r g, ok g ∧ k g = some (some r) := ⟨r, g, hg, hk⟩
  rw [dif_pos h] at hv; cases hv

theorem guessC_def {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} {o : Option R} (hv : guessC ok k = some o)
    (g : G) {r : R} (hg : ok g) (hk : k g = some (some r)) : ∃ r, o = some r := by
  unfold guessC at hv
  have h : ∃ r g, ok g ∧ k g = some (some r) := ⟨r, g, hg, hk⟩
  rw [dif_pos h] at hv; cases hv; exact ⟨_, rfl⟩

/-! ## 할당 함수는 정의된다 -/

theorem alloctags_some : ∀ (ts : List tagtype) (s : store), ∃ r, «$alloctags» s ts = some r
  | [], s => ⟨_, by unfold «$alloctags»; rfl⟩
  | t :: ts, s => by
    obtain ⟨⟨s1, a⟩, h1⟩ : ∃ r, «$alloctag» s t = some r := ⟨_, by unfold «$alloctag»; rfl⟩
    obtain ⟨⟨s2, as⟩, h2⟩ := alloctags_some ts s1
    exact ⟨_, by unfold «$alloctags»; simp only [h1, h2, bind, Option.bind]; rfl⟩

theorem allocglobals_some : ∀ (ts : List globaltype) (vs : List val) (s : store), ts.length = vs.length →
    ∃ r, «$allocglobals» s ts vs = some r
  | [], [], s, _ => ⟨_, by unfold «$allocglobals»; rfl⟩
  | t :: ts, v :: vs, s, h => by
    obtain ⟨⟨s1, a⟩, h1⟩ : ∃ r, «$allocglobal» s t v = some r := ⟨_, by unfold «$allocglobal»; rfl⟩
    obtain ⟨⟨s2, as⟩, h2⟩ := allocglobals_some ts vs s1 (by simpa using h)
    exact ⟨_, by unfold «$allocglobals»; simp only [h1, h2, bind, Option.bind]; rfl⟩

theorem allocmem_some (s : store) (t : memtype) : ∃ r, «$allocmem» s t = some r := by
  obtain ⟨at', ⟨⟨i⟩, j⟩, sh⟩ := t
  exact ⟨_, by unfold «$allocmem»; simp [bind, Option.bind, byte.«%».ok?]; rfl⟩

theorem allocmems_some : ∀ (ts : List memtype) (s : store), ∃ r, «$allocmems» s ts = some r
  | [], s => ⟨_, by unfold «$allocmems»; rfl⟩
  | t :: ts, s => by
    obtain ⟨⟨s1, a⟩, h1⟩ := allocmem_some s t
    obtain ⟨⟨s2, as⟩, h2⟩ := allocmems_some ts s1
    exact ⟨_, by unfold «$allocmems»; simp only [h1, h2, bind, Option.bind]; rfl⟩

theorem alloctables_some : ∀ (ts : List tabletype) (xs : List ref) (s : store), ts.length = xs.length →
    ∃ r, «$alloctables» s ts xs = some r
  | [], [], s, _ => ⟨_, by unfold «$alloctables»; rfl⟩
  | t :: ts, x :: xs, s, h => by
    obtain ⟨⟨s1, a⟩, h1⟩ : ∃ r, «$alloctable» s t x = some r := by
      obtain ⟨at', ⟨⟨i⟩, j⟩, rt⟩ := t; exact ⟨_, by unfold «$alloctable»; rfl⟩
    obtain ⟨⟨s2, as⟩, h2⟩ := alloctables_some ts xs s1 (by simpa using h)
    exact ⟨_, by unfold «$alloctables»; simp only [h1, h2, bind, Option.bind]; rfl⟩

theorem allocfuncs_some : ∀ (ts : List deftype) (cs : List funccode) (ms : List moduleinst) (s : store),
    ts.length = cs.length → ts.length = ms.length → ∃ r, «$allocfuncs» s ts cs ms = some r
  | [], [], [], s, _, _ => ⟨_, by unfold «$allocfuncs»; rfl⟩
  | t :: ts, c :: cs, m :: ms, s, h, h' => by
    obtain ⟨⟨s1, a⟩, h1⟩ : ∃ r, «$allocfunc» s t c m = some r := ⟨_, by unfold «$allocfunc»; rfl⟩
    obtain ⟨⟨s2, as⟩, h2⟩ := allocfuncs_some ts cs ms s1 (by simpa using h) (by simpa using h')
    exact ⟨_, by unfold «$allocfuncs»; simp only [h1, h2, bind, Option.bind]; rfl⟩

theorem allocdatas_some : ∀ (bss : List (List byte)) (s : store),
    ∃ r, «$allocdatas» s (List.replicate bss.length .OK) bss = some r
  | [], s => ⟨_, by unfold «$allocdatas»; rfl⟩
  | bs :: bss, s => by
    obtain ⟨⟨s1, a⟩, h1⟩ : ∃ r, «$allocdata» s .OK bs = some r := ⟨_, by unfold «$allocdata»; rfl⟩
    obtain ⟨⟨s2, as⟩, h2⟩ := allocdatas_some bss s1
    exact ⟨_, by unfold «$allocdatas»; simp only [List.length_cons, List.replicate_succ, List.map_id', h1, h2, bind, Option.bind]; rfl⟩

theorem allocelems_some : ∀ (ts : List elemtype) (xs : List (List ref)) (s : store), ts.length = xs.length →
    ∃ r, «$allocelems» s ts xs = some r
  | [], [], s, _ => ⟨_, by unfold «$allocelems»; rfl⟩
  | t :: ts, x :: xs, s, h => by
    obtain ⟨⟨s1, a⟩, h1⟩ : ∃ r, «$allocelem» s t x = some r := ⟨_, by unfold «$allocelem»; rfl⟩
    obtain ⟨⟨s2, as⟩, h2⟩ := allocelems_some ts xs s1 (by simpa using h)
    exact ⟨_, by unfold «$allocelems»; simp only [List.map_id', h1, h2, bind, Option.bind]; rfl⟩

/-! ## 상수 식의 평가는 정의된다 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem val_wf_of_instr {v : val} (h : instr.wf v.to_instr) : val.wf v := by
  obtain ⟨vals, h1, h2⟩ := vals_of_allVal (allVal_map [v]) (by simpa [WfL] using h)
  have := map_to_instr_inj h1; subst this; exact h2 v (by simp)

theorem cval_wf {fa : List Nat} {e : expr} {v : val} (he : expr.wf e) (hc : cval fa e = some v) : val.wf v := by
  match e, hc with
  | [i], hc =>
    have hi : instr.wf i := he i (by simp)
    simp only [cval] at hc
    cases hv : instrVal? i with
    | some w => rw [hv] at hc; cases hc; exact val_wf_of_instr (instrVal_eq hv ▸ hi)
    | none =>
      rw [hv] at hc
      cases i <;> simp at hc
      case «REF.NULL» ht => subst hc; exact val.wf.«REF.NULL_ADDR»
      case «REF.FUNC» x => obtain ⟨a, -, rfl⟩ := hc; exact val.wf.«REF.FUNC_ADDR»

theorem eval_cexpr_def {z : state} {e : expr} {v : val} (hz : state.wf z) (he : expr.wf e)
    (hc : cval («$f» z).MODULE.FUNCS e = some v) : Eval_expr z e z [v] := by
  have hv := cval_wf he hc
  refine .rule0 hz he hz (by simpa using hv) ?_
  have hvi : ∀ i ∈ [v].map val.to_instr, instr.wf i := wfL_vals (vals := [v]) (by simpa using hv)
  match e, hc with
  | [i], hc =>
    have hi : instr.wf i := he i (by simp)
    have w1 : ∀ v1 ∈ [i], instr.wf v1 := by simpa using hi
    simp only [cval] at hc
    cases hvv : instrVal? i with
    | some w =>
      rw [hvv] at hc; cases hc
      rw [instrVal_eq hvv]
      exact .refl hz hvi
    | none =>
      rw [hvv] at hc
      cases i <;> simp at hc
      case «REF.NULL» ht =>
        subst hc
        have hht : heaptype.wf ht := by cases hi; assumption
        have hs : Step (.«%;%» z [.«REF.NULL» ht]) (.«%;%» z [.«REF.NULL_ADDR»]) :=
          «Base.REF.NULL.sound» (.«r_ref.null» hz hht hz (by simp [cfgL, instr.wf.«REF.NULL» hht])
            (by simp [instr.wf.«REF.NULL_ADDR»]))
        exact .trans hz w1 hz hvi hz hvi hs (.refl hz hvi)
      case «REF.FUNC» x =>
        obtain ⟨a, ha, rfl⟩ := hc
        have hx : idx.wf x := by cases hi; assumption
        have hlt : uval x < («$f» z).MODULE.FUNCS.length := (List.getElem?_eq_some_iff.mp ha).1
        have hs : Step (.«%;%» z [.«REF.FUNC» x]) (.«%;%» z [.«REF.FUNC_ADDR» a]) := by
          refine «Base.REF.FUNC.sound» (.«r_ref.func» ?_ hz hx ?_ hz (by simp [cfgL, instr.wf.«REF.FUNC» hx])
            (by simp [instr.wf.«REF.FUNC_ADDR»]))
          · cases x; simp [uval] at ha; simp [ha, bind, Option.bind]
          · cases x; simp [uval] at hlt; simpa using hlt
        exact .trans hz w1 hz hvi hz hvi hs (.refl hz hvi)

theorem evalexprs_some : ∀ {es : List expr} {z : state} {rs : List ref}, state.wf z → (∀ e ∈ es, expr.wf e) →
    (∀ r ∈ rs, ref.wf r) → es.mapM (cval («$f» z).MODULE.FUNCS) = some (rs.map ref.to_val) →
    «$evalexprs» z es = some (z, rs)
  | [], z, rs, _, _, _, h => by
    simp at h; subst h; unfold «$evalexprs»; rfl
  | e :: es, z, rs, hz, hw, hr, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨w, hw1, ws, hws, hwe⟩ := h
    cases rs with
    | nil => simp at hwe
    | cons r0 rs0 =>
      simp only [List.map_cons, List.cons.injEq] at hwe
      obtain ⟨rfl, rfl⟩ := hwe
      have ih := evalexprs_some hz (fun e he => hw e (by simp [he])) (fun r h => hr r (by simp [h])) hws
      have hE := eval_cexpr_def hz (hw e (by simp)) hw1
      obtain ⟨q, hq⟩ : ∃ q, «$evalexprs» z (e :: es) = some q := by
        unfold «$evalexprs»
        simp only
        split
        all_goals rename_i hv
        · exact (guessC_ne_none hv (z, r0, rs0, z) (r := (z, r0 :: rs0))
            ⟨hz, hr r0 (by simp), fun r h => hr r (by simp [h]), hz⟩ (by
            simp only [hE, ih, bind, Option.bind, decide_true, if_true, List.append_eq, List.cons_append, List.nil_append])).elim
        · exact guessC_def hv (z, r0, rs0, z) (r := (z, r0 :: rs0))
            ⟨hz, hr r0 (by simp), fun r h => hr r (by simp [h]), hz⟩ (by
            simp only [hE, ih, bind, Option.bind, decide_true, if_true, List.append_eq, List.cons_append, List.nil_append])
      obtain ⟨q1, q2⟩ := q
      obtain ⟨rfl, rfl⟩ := evalexprs_eq (rs' := r0 :: rs0) hq (by simp [hw1, hws])
      exact hq

theorem evalexprss_some : ∀ {ess : List (List expr)} {z : state} {rss : List (List ref)}, state.wf z →
    (∀ es ∈ ess, ∀ e ∈ es, expr.wf e) → (∀ rs ∈ rss, ∀ r ∈ rs, ref.wf r) →
    (∀ (k : Nat) (es : List expr) (rs : List ref), ess[k]? = some es → rss[k]? = some rs →
        es.mapM (cval («$f» z).MODULE.FUNCS) = some (rs.map ref.to_val)) → ess.length = rss.length →
    «$evalexprss» z ess = some (z, rss)
  | [], z, rss, _, _, _, _, hl => by
    cases rss with
    | nil => unfold «$evalexprss»; rfl
    | cons _ _ => simp at hl
  | es :: ess, z, rss, hz, hw, hr, hc, hl => by
    cases rss with
    | nil => simp at hl
    | cons rs rss =>
      have h1 := evalexprs_some hz (hw es (by simp)) (hr rs (by simp)) (hc 0 es rs rfl rfl)
      have h2 := evalexprss_some hz (fun e h => hw e (by simp [h])) (fun e h => hr e (by simp [h]))
        (fun k a b h1 h2 => hc (k + 1) a b h1 h2) (by simpa using hl)
      unfold «$evalexprss»
      simp only [List.map_id', h1, h2, bind, Option.bind]
      rfl

theorem state_wf_split {s : store} {f : frame} (h : state.wf (.«%;%» s f)) : store.wf s ∧ frame.wf f := by
  cases h; exact ⟨‹_›, ‹_›⟩

theorem globals_wf {s : store} (hs : store.wf s) {gs : List globalinst} (h : ∀ g ∈ gs, globalinst.wf g) :
    store.wf { s with GLOBALS := s.GLOBALS ++ gs } := by
  cases hs with
  | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine .mk h0 (fun g hg => ?_) h2 h3 h4 h5 h6 h7 h8 h9
    rcases List.mem_append.mp hg with hg | hg
    · exact h1 g hg
    · exact h g hg

theorem frame_globals_wf {f : frame} (hf : frame.wf f) (l : List Nat) :
    frame.wf { f with MODULE := { f.MODULE with GLOBALS := l } } := by
  cases hf with
  | mk h0 h1 => cases h1 with | mk h2 h3 => exact .mk h0 (.mk h2 h3)

theorem evalglobals_some : ∀ {gts : List globaltype} {es : List expr} {s : store} {f : frame} {ws : List val},
    state.wf (.«%;%» s f) → (∀ t ∈ gts, globaltype.wf t) → (∀ e ∈ es, expr.wf e) → gts.length = es.length →
    es.mapM (cval f.MODULE.FUNCS) = some ws →
    ∃ z' vs, «$evalglobals» (.«%;%» s f) gts es = some (z', vs) ∧ state.wf z' ∧ ∀ v ∈ vs, val.wf v
  | [], [], s, f, ws, hz, _, _, _, _ => ⟨_, [], by unfold «$evalglobals»; rfl, hz, by simp⟩
  | [], _ :: _, _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl, _ => by simp at hl
  | gt :: gts, e :: es, s, f, ws, hz, hg, he, hl, hc => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨w, hw, ws', hws, rfl⟩ := hc
    obtain ⟨hs, hf⟩ := state_wf_split hz
    have hE := eval_cexpr_def hz (he e (by simp)) hw
    have hwv := cval_wf (he e (by simp)) hw
    obtain ⟨r1, h1⟩ : ∃ r, «$allocglobal» s gt w = some r := ⟨_, by unfold «$allocglobal»; rfl⟩
    have e1 := allocglobal_eq h1
    subst e1
    have hs2 : store.wf { s with GLOBALS := s.GLOBALS ++ [{ TYPE := gt, VALUE := w }] } :=
      globals_wf hs (by simpa using globalinst.wf.mk (hg gt (by simp)) hwv)
    have hf2 := frame_globals_wf hf (f.MODULE.GLOBALS ++ [s.GLOBALS.length])
    obtain ⟨z', vs, h2, hz', hvs⟩ := evalglobals_some (ws := ws') (.«%;%» hs2 hf2) (fun t h => hg t (List.mem_cons_of_mem _ h))
      (fun t h => he t (List.mem_cons_of_mem _ h)) (by simpa using hl) hws
    obtain ⟨q, hq⟩ : ∃ q, «$evalglobals» (.«%;%» s f) (gt :: gts) (e :: es) = some q := by
      unfold «$evalglobals»
      simp only
      split
      all_goals rename_i hv
      · exact (guessC_ne_none hv (z', w, vs, state.«%;%» s f, s, f, _, s.GLOBALS.length) (r := (z', w :: vs))
          ⟨hz', hwv, hvs, hz, hs, hf, hs2⟩ (by
          simp only [hE, h1, bind, Option.bind, decide_true, if_true, List.append_eq, h2, List.cons_append, List.nil_append])).elim
      · exact guessC_def hv (z', w, vs, state.«%;%» s f, s, f, _, s.GLOBALS.length) (r := (z', w :: vs))
          ⟨hz', hwv, hvs, hz, hs, hf, hs2⟩ (by
          simp only [hE, h1, bind, Option.bind, decide_true, if_true, List.append_eq, h2, List.cons_append, List.nil_append])
    obtain ⟨q1, q2⟩ := q
    obtain ⟨e1, e2⟩ := evalglobals_eq (ws := w :: ws') hq (by simp [hw, hws])
    subst e1; subst e2
    refine ⟨_, _, hq, .«%;%» (globals_wf hs ?_) (frame_globals_wf hf _), ?_⟩
    · intro g hgm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hgm
      have := List.of_mem_zip hp
      refine .mk (hg _ this.1) ?_
      obtain ⟨e3, -⟩ := evalglobals_eq h2 hws; subst e3
      rcases List.mem_cons.mp this.2 with h | h
      · rw [h]; exact hwv
      · exact hvs _ h
    · obtain ⟨e3, -⟩ := evalglobals_eq h2 hws; subst e3
      intro v h
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact hwv
      · exact hvs _ h

end

/-! ## `$allocmodule`과 `$instantiate`는 정의된다 -/

theorem zip2_of {α β γ : Type} {f : α → β → γ} {pa : γ → α} {pb : γ → β} (hf : ∀ c, f (pa c) (pb c) = c) :
    ∀ cs : List γ, zipMapM2 (fun a b => some (f a b)) (cs.map pa) (cs.map pb) = some cs
  | [] => rfl
  | c :: cs => by simp [zipMapM2, zip2_of hf cs, hf]

theorem zip3_of {α β γ δ ε : Type} {f : α → β → γ → ε} {pa : δ → α} {pb : δ → β} {pc : δ → γ} :
    ∀ cs : List δ, zipMapM3 (fun a b c => some (f a b c)) (cs.map pa) (cs.map pb) (cs.map pc) =
      some (cs.map fun x => f (pa x) (pb x) (pc x))
  | [] => rfl
  | c :: cs => by simp [zipMapM3, zip3_of cs]

theorem memInit_wf {t : memtype} (h : memtype.wf t) : meminst.wf (memInit t) := by
  obtain ⟨at', ⟨⟨i⟩, j⟩, sh⟩ := t
  refine .mk h (fun b hb => ?_)
  rw [(List.mem_replicate.mp hb).2]
  exact wfB_byte_sound (by decide)

theorem tableInit_wf {t : tabletype} {r : ref} (h : tabletype.wf t) (hr : ref.wf r) : tableinst.wf (tableInit t r) := by
  obtain ⟨at', ⟨⟨i⟩, j⟩, rt⟩ := t
  refine .mk h (fun b hb => ?_)
  rw [(List.mem_replicate.mp hb).2]; exact hr

/-- 모듈 성분에서 계산한 값들의 적격성 -/
structure CompWf (dts : List deftype) (tts : List tagtype) (gts : List globaltype) (mts : List memtype)
    (tbts : List tabletype) (rts : List reftype) (vg : List val) (rt : List ref) (re : List (List ref))
    (xi : List exportinst) : Prop where
  dts : ∀ x ∈ dts, deftype.wf x
  tts : ∀ x ∈ tts, tagtype.wf x
  gts : ∀ x ∈ gts, globaltype.wf x
  mts : ∀ x ∈ mts, memtype.wf x
  tbts : ∀ x ∈ tbts, tabletype.wf x
  rts : ∀ x ∈ rts, reftype.wf x
  vg : ∀ x ∈ vg, val.wf x
  rt : ∀ x ∈ rt, ref.wf x
  re : ∀ x ∈ re, ∀ r ∈ x, ref.wf r
  xi : ∀ x ∈ xi, exportinst.wf x

/-- 모듈 성분의 적격성 -/
structure ModWf (tags : List tag) (globals : List global) (mems : List mem) (tables : List table) (funcs : List func)
    (datas : List data) (elems : List elem) (st : Option start) : Prop where
  tags : ∀ x ∈ tags, tag.wf x
  globals : ∀ x ∈ globals, global.wf x
  mems : ∀ x ∈ mems, mem.wf x
  tables : ∀ x ∈ tables, table.wf x
  funcs : ∀ x ∈ funcs, func.wf x
  datas : ∀ x ∈ datas, data.wf x
  elems : ∀ x ∈ elems, elem.wf x
  start : ∀ x, st = some x → start.wf x

theorem mem_map_wf {α β : Type} {l : List α} {f : α → β} {P : α → Prop} {Q : β → Prop} (h : ∀ x ∈ l, P x)
    (hf : ∀ x, P x → Q (f x)) : ∀ y ∈ l.map f, Q y := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hf x (h x hx)

theorem zip_wf {α β γ : Type} {l : List α} {l' : List β} {f : α × β → γ} {P : α → Prop} {P' : β → Prop} {Q : γ → Prop}
    (h : ∀ x ∈ l, P x) (h' : ∀ x ∈ l', P' x) (hf : ∀ x y, P x → P' y → Q (f (x, y))) : ∀ y ∈ (l.zip l').map f, Q y := by
  intro y hy; obtain ⟨⟨a, b⟩, hx, rfl⟩ := List.mem_map.mp hy
  exact hf a b (h a (List.of_mem_zip hx).1) (h' b (List.of_mem_zip hx).2)

theorem app_wf {α : Type} {l l' : List α} {P : α → Prop} (h : ∀ x ∈ l, P x) (h' : ∀ x ∈ l', P x) :
    ∀ x ∈ l ++ l', P x := by
  intro x hx; rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

set_option maxHeartbeats 16000000 in
theorem allocmodule_some {ims : List «import»} {xs : List externaddr} {ix : ImpAddrs} (hxa : XA xs ix) {s : store} {types : List type} {tags : List tag} {globals : List global} {mems : List mem}
    {tables : List table} {funcs : List func} {datas : List data} {elems : List elem} {start : Option start}
    {exports : List «export»} {vg : List val} {rt : List ref} {re : List (List ref)}
    {dts : List deftype} {tts : List tagtype} {gts : List globaltype} {mts : List memtype} {tbts : List tabletype}
    {rts : List reftype} {fdts : List deftype} {xi : List exportinst}
    (hs : store.wf s) (hm : ModWf tags globals mems tables funcs datas elems start)
    (hw : CompWf dts tts gts mts tbts rts vg rt re xi) (hwf : ∀ x ∈ fdts, deftype.wf x)
    (hdt : «$alloctypes» types = some dts)
    (htg : (tags.map tgtype).mapM (fun t => «$subst_all_tagtype» t (dts.map deftype.to_typeuse)) = some tts)
    (hgt : (globals.map gtype).mapM (fun t => «$subst_all_globaltype» t (dts.map deftype.to_typeuse)) = some gts)
    (hmt : (mems.map mtype).mapM (fun t => «$subst_all_memtype» t (dts.map deftype.to_typeuse)) = some mts)
    (htt : (tables.map ttype).mapM (fun t => «$subst_all_tabletype» t (dts.map deftype.to_typeuse)) = some tbts)
    (hrt : (elems.map ert).mapM (fun t => «$subst_all_reftype» t (dts.map deftype.to_typeuse)) = some rts)
    (hfx : (funcs.map fidx).mapM (fun x => dts[x.1]?) = some fdts)
    (hvg : gts.length = vg.length) (hvt : tbts.length = rt.length) (hve : rts.length = re.length)
    (hxi : «$allocexports» (mi0Of ix s tags.length globals.length mems.length tables.length funcs.length) exports = some xi) :
    ∃ s7 mi, «$allocmodule» s (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals)
      (list.«%» mems) (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start
      (list.«%» exports)) xs vg rt re = some (s7, mi) ∧ store.wf s7 ∧ moduleinst.wf mi := by
  obtain ⟨sT, sG, sM, sB, sF, sD, sE, sS, sA, sX⟩ := s
  have l1 := mapM_length htg
  have l2 := mapM_length hgt
  have l3 := mapM_length hmt
  have l4 := mapM_length htt
  have l5 := mapM_length hrt
  have l6 := mapM_length hfx
  simp only [List.length_map] at l1 l2 l3 l4 l5 l6
  let s0 : store := ⟨sT, sG, sM, sB, sF, sD, sE, sS, sA, sX⟩
  let mi := miOf ix dts s0 tags.length globals.length mems.length tables.length funcs.length datas.length elems.length xi
  obtain ⟨s1, a1, E1⟩ : ∃ s', «$alloctags» s0 tts = some (s', addrs sT.length tags.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), sG, sM, sB, sF, sD, sE, sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := alloctags_some tts s0
    have e := alloctags_eq h
    simp only [l1] at e; subst e
    exact ⟨_, h, rfl⟩
  obtain ⟨s2, a2, E2⟩ : ∃ s', «$allocglobals» s1 gts vg = some (s', addrs sG.length globals.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), (sG ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }), sM, sB, sF, sD, sE, sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := allocglobals_some gts vg s1 hvg
    have e := (allocglobals_eq h).2
    subst E1
    simp only [l2] at e; subst e
    exact ⟨_, h, rfl⟩
  obtain ⟨s3, a3, E3⟩ : ∃ s', «$allocmems» s2 mts = some (s', addrs sM.length mems.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), (sG ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }), (sM ++ mts.map memInit), sB, sF, sD, sE, sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := allocmems_some mts s2
    have e := allocmems_eq h
    subst E2
    simp only [l3] at e; subst e
    exact ⟨_, h, rfl⟩
  obtain ⟨s4, a4, E4⟩ : ∃ s', «$alloctables» s3 tbts rt = some (s', addrs sB.length tables.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), (sG ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }), (sM ++ mts.map memInit), (sB ++ (tbts.zip rt).map fun p => tableInit p.1 p.2), sF, sD, sE, sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := alloctables_some tbts rt s3 hvt
    have e := (alloctables_eq h).2
    subst E3
    simp only [l4] at e; subst e
    exact ⟨_, h, rfl⟩
  obtain ⟨s5, a5, E5⟩ : ∃ s', «$allocdatas» s4 (List.replicate datas.length .OK) (datas.map dbytes) = some (s', addrs sD.length datas.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), (sG ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }), (sM ++ mts.map memInit), (sB ++ (tbts.zip rt).map fun p => tableInit p.1 p.2), sF, (sD ++ (datas.map dbytes).map fun bs => { BYTES := bs }), sE, sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := allocdatas_some (datas.map dbytes) s4
    rw [List.length_map] at h
    have e := (allocdatas_eq h).2
    subst E4
    simp only [l1] at e; subst e
    exact ⟨_, h, rfl⟩
  obtain ⟨s6, a6, E6⟩ : ∃ s', «$allocelems» s5 rts re = some (s', addrs sE.length elems.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), (sG ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }), (sM ++ mts.map memInit), (sB ++ (tbts.zip rt).map fun p => tableInit p.1 p.2), sF, (sD ++ (datas.map dbytes).map fun bs => { BYTES := bs }), (sE ++ (rts.zip re).map fun p => { TYPE := p.1, REFS := p.2 }), sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := allocelems_some rts re s5 hve
    have e := (allocelems_eq h).2
    subst E5
    simp only [l5] at e; subst e
    exact ⟨_, h, rfl⟩
  obtain ⟨s7, a7, E7⟩ : ∃ s', «$allocfuncs» s6 fdts (funcs.map fcode) (List.replicate funcs.length mi) = some (s', addrs sF.length funcs.length) ∧ s' = (⟨(sT ++ tts.map fun t => { TYPE := t }), (sG ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }), (sM ++ mts.map memInit), (sB ++ (tbts.zip rt).map fun p => tableInit p.1 p.2), (sF ++ ((fdts.zip (funcs.map fcode)).zip (List.replicate funcs.length mi)).map fun p => { TYPE := p.1.1, MODULE := p.2, CODE := p.1.2 }), (sD ++ (datas.map dbytes).map fun bs => { BYTES := bs }), (sE ++ (rts.zip re).map fun p => { TYPE := p.1, REFS := p.2 }), sS, sA, sX⟩ : store) := by
    obtain ⟨r, h⟩ := allocfuncs_some fdts (funcs.map fcode) (List.replicate funcs.length mi) s6 (by simp [l6]) (by simp [l6])
    have e := (allocfuncs_eq h).2.2
    subst E6
    simp only [l6] at e; subst e
    exact ⟨_, h, rfl⟩
  have hmi : moduleinst.wf mi := .mk hw.dts hw.xi
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  have w0 := app_wf h0 (mem_map_wf (f := fun t => { TYPE := t }) hw.tts fun _ h => taginst.wf.mk h)
  have w1 := app_wf h1 (zip_wf (f := fun p => { TYPE := p.1, VALUE := p.2 }) hw.gts hw.vg fun _ _ h h' => globalinst.wf.mk h h')
  have w2 := app_wf h2 (mem_map_wf (f := memInit) hw.mts fun _ h => memInit_wf h)
  have w3 := app_wf h3 (zip_wf (f := fun p => tableInit p.1 p.2) hw.tbts hw.rt fun _ _ h h' => tableInit_wf h h')
  have w5 := app_wf h5 (mem_map_wf (f := fun bs => { BYTES := bs }) (P := fun bs => ∀ b ∈ bs, byte.wf b)
    (mem_map_wf (f := dbytes) hm.datas fun _ h => by cases h; assumption) fun _ h => datainst.wf.mk h)
  have w6 := app_wf h6 (zip_wf (f := fun p => { TYPE := p.1, REFS := p.2 }) hw.rts hw.re fun _ _ h h' => eleminst.wf.mk h h')
  have w4 : ∀ x ∈ sF ++ ((fdts.zip (funcs.map fcode)).zip (List.replicate funcs.length mi)).map
      (fun p => ({ TYPE := p.1.1, MODULE := p.2, CODE := p.1.2 } : funcinst)), funcinst.wf x := by
    refine app_wf h4 ?_
    intro y hy; obtain ⟨⟨⟨a, b⟩, c⟩, hx, rfl⟩ := List.mem_map.mp hy
    have hx1 := List.of_mem_zip hx
    have hx2 := List.of_mem_zip hx1.1
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx2.2
    refine .mk (hwf a hx2.1) ((List.mem_replicate.mp hx1.2).2 ▸ hmi) ?_
    have := hm.funcs f hf; cases this
    exact .FUNC ‹_› ‹_› ‹_›
  have W1 : store.wf s1 := E1 ▸ .mk w0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have W2 : store.wf s2 := E2 ▸ .mk w0 w1 h2 h3 h4 h5 h6 h7 h8 h9
  have W3 : store.wf s3 := E3 ▸ .mk w0 w1 w2 h3 h4 h5 h6 h7 h8 h9
  have W4 : store.wf s4 := E4 ▸ .mk w0 w1 w2 w3 h4 h5 h6 h7 h8 h9
  have W5 : store.wf s5 := E5 ▸ .mk w0 w1 w2 w3 h4 w5 h6 h7 h8 h9
  have W6 : store.wf s6 := E6 ▸ .mk w0 w1 w2 w3 h4 w5 w6 h7 h8 h9
  have W7 : store.wf s7 := E7 ▸ .mk w0 w1 w2 w3 w4 w5 w6 h7 h8 h9
  suffices h : ∃ q, «$allocmodule» s0 (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals)
      (list.«%» mems) (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start
      (list.«%» exports)) xs vg rt re = some q by
    obtain ⟨⟨s7, mi'⟩, hq⟩ := h
    obtain ⟨xi', hxi', rfl, rfl⟩ := allocmodule_eq hxa hq hdt htg hgt hmt htt hrt hfx
    rw [hxi] at hxi'; cases hxi'
    refine ⟨_, _, hq, ?_, hmi⟩
    simp only [List.map_map] at w5
    exact .mk w0 w1 w2 w3 w4 w5 w6 h7 h8 h9
  have wt : ∀ x ∈ tags.map tgtype, tagtype.wf x := mem_map_wf hm.tags fun _ h => by cases h; assumption
  have wg1 : ∀ x ∈ globals.map gexpr, expr.wf x := mem_map_wf hm.globals fun _ h => by cases h; assumption
  have wg2 : ∀ x ∈ globals.map gtype, globaltype.wf x := mem_map_wf hm.globals fun _ h => by cases h; assumption
  have wm : ∀ x ∈ mems.map mtype, memtype.wf x := mem_map_wf hm.mems fun _ h => by cases h; assumption
  have wb1 : ∀ x ∈ tables.map texpr, expr.wf x := mem_map_wf hm.tables fun _ h => by cases h; assumption
  have wb2 : ∀ x ∈ tables.map ttype, tabletype.wf x := mem_map_wf hm.tables fun _ h => by cases h; assumption
  have wf1 : ∀ x ∈ funcs.map fbody, expr.wf x := mem_map_wf hm.funcs fun _ h => by cases h; assumption
  have wf2 : ∀ x ∈ funcs.map flocals, ∀ y ∈ x, «local».wf y := mem_map_wf hm.funcs fun _ h => by cases h; assumption
  have wf3 : ∀ x ∈ funcs.map fidx, idx.wf x := mem_map_wf hm.funcs fun _ h => by cases h; assumption
  have wd1 : ∀ x ∈ datas.map dbytes, ∀ y ∈ x, byte.wf y := mem_map_wf hm.datas fun _ h => by cases h; assumption
  have wd2 : ∀ x ∈ datas.map dmode, datamode.wf x := mem_map_wf hm.datas fun _ h => by cases h; assumption
  have we1 : ∀ x ∈ elems.map emode, elemmode.wf x := mem_map_wf hm.elems fun _ h => by cases h; assumption
  have we2 : ∀ x ∈ elems.map ert, elemtype.wf x := mem_map_wf hm.elems fun _ h => by cases h; assumption
  have we3 : ∀ x ∈ elems.map eexprs, ∀ y ∈ x, expr.wf y := mem_map_wf hm.elems fun _ h => by cases h; assumption
  have z0 : tags = (tags.map tgtype).map tag.TAG := by
    rw [List.map_map]; exact (List.map_id'' (fun x => by cases x; rfl) _).symm
  have z1 := zip2_of (f := fun e t => global.GLOBAL t e) (pa := gexpr) (pb := gtype) (fun c => by cases c; rfl) globals
  have z2 : mems = (mems.map mtype).map mem.MEMORY := by
    rw [List.map_map]; exact (List.map_id'' (fun x => by cases x; rfl) _).symm
  have z3 := zip2_of (f := fun e t => table.TABLE t e) (pa := texpr) (pb := ttype) (fun c => by cases c; rfl) tables
  have z4 := zip3_of (f := fun e l x => func.FUNC x l e) (pa := fbody) (pb := flocals) (pc := fidx) funcs
  have z4' : (funcs.map fun x => func.FUNC (fidx x) (flocals x) (fbody x)) = funcs :=
    List.map_id'' (fun x => by cases x; rfl) _
  rw [z4'] at z4
  have z5 := zip2_of (f := fun e t => data.DATA e t) (pa := dbytes) (pb := dmode) (fun c => by cases c; rfl) datas
  have z6 := zip3_of (f := fun m t e => elem.ELEM t e m) (pa := emode) (pb := ert) (pc := eexprs) elems
  have z6' : (elems.map fun x => elem.ELEM (ert x) (eexprs x) (emode x)) = elems :=
    List.map_id'' (fun x => by cases x; rfl) _
  rw [z6'] at z6
  have z7 := zip3_of (f := fun e l x => funccode.FUNC x l e) (pa := fbody) (pb := flocals) (pc := fidx) funcs
  rw [fcode_eq] at z7
  simp only [mi0Of] at hxi
  unfold «$allocmodule»
  simp only
  generalize hv : guessC _ _ = o
  cases o
  · refine (guessC_ne_none hv (s7, mi, tags.map tgtype, globals.map gexpr, globals.map gtype, mems.map mtype, tables.map texpr,
      tables.map ttype, funcs.map fbody, funcs.map flocals, funcs.map fidx, datas.map dbytes, datas.map dmode,
      elems.map emode, elems.map ert, elems.map eexprs, s1, addrs sT.length tags.length, s2,
      addrs sG.length globals.length, s3, addrs sM.length mems.length, s4, addrs sB.length tables.length, s5,
      addrs sD.length datas.length, s6, addrs sE.length elems.length, xi) (r := (s7, mi))
      ⟨W7, hmi, wt, wg1, wg2, wm, wb1, wb2, wf1, wf2, wf3, wd1, wd2, we1, we2, we3, W1, W2, W3, W4, W5, W6, hw.xi⟩ ?_).elim
    simp only [← z0, ← z2, z1, z3, z4, z5, z6, z7, hxa.tags, hxa.globals, hxa.mems, hxa.tables, hxa.funcs,
      hdt, htg, hgt, hmt, htt, hrt, hfx, a1, a2, a3, a4, a5, a6, a7, bind, Option.bind, decide_true, if_true, List.map_id']
    have hr : List.map (fun i_F => s0.FUNCS.length + i_F) (List.range funcs.length) = addrs sF.length funcs.length := rfl
    simp only [hr, List.append_eq, List.nil_append, decide_true, if_true, hxi]
    exact if_pos (decide_eq_true rfl)
  · refine guessC_def hv (s7, mi, tags.map tgtype, globals.map gexpr, globals.map gtype, mems.map mtype, tables.map texpr,
      tables.map ttype, funcs.map fbody, funcs.map flocals, funcs.map fidx, datas.map dbytes, datas.map dmode,
      elems.map emode, elems.map ert, elems.map eexprs, s1, addrs sT.length tags.length, s2,
      addrs sG.length globals.length, s3, addrs sM.length mems.length, s4, addrs sB.length tables.length, s5,
      addrs sD.length datas.length, s6, addrs sE.length elems.length, xi) (r := (s7, mi))
      ⟨W7, hmi, wt, wg1, wg2, wm, wb1, wb2, wf1, wf2, wf3, wd1, wd2, we1, we2, we3, W1, W2, W3, W4, W5, W6, hw.xi⟩ ?_
    simp only [← z0, ← z2, z1, z3, z4, z5, z6, z7, hxa.tags, hxa.globals, hxa.mems, hxa.tables, hxa.funcs,
      hdt, htg, hgt, hmt, htt, hrt, hfx, a1, a2, a3, a4, a5, a6, a7, bind, Option.bind, decide_true, if_true, List.map_id']
    have hr : List.map (fun i_F => s0.FUNCS.length + i_F) (List.range funcs.length) = addrs sF.length funcs.length := rfl
    simp only [hr, List.append_eq, List.nil_append, decide_true, if_true, hxi]
    exact if_pos (decide_eq_true rfl)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 16000000 in
/-- **인스턴스화는 정의된다** (import 없음) -/
theorem instantiate_some {ims : List «import»} {xs : List externaddr} {ix : ImpAddrs} (hxa : XA xs ix) {s0 : store} (hes : store.wf s0)
    {xt : List externtype} (hxtw : ∀ x ∈ xt, externtype.wf x) (hxl : xs.length = xt.length)
    (hxo : ∀ i, i < xs.length → ∀ a t, xs[i]? = some a → xt[i]? = some t → Externaddr_ok s0 a t) {types : List type} {tags : List tag}
    {globals : List global} {mems : List mem} {tables : List table} {funcs : List func} {datas : List data}
    {elems : List elem} {st : Option start} {exports : List «export»} {xe : List externtype}
    (hok : Module_ok (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals)
      (list.«%» mems) (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) st
      (list.«%» exports)) (.«%->%» xt xe)) (hxe : ∀ x ∈ xe, externtype.wf x)
    (hm : ModWf tags globals mems tables funcs datas elems st)
    {dts : List deftype} {tts : List tagtype} {gts : List globaltype} {mts : List memtype}
    {tbts : List tabletype} {rts : List reftype} {fdts : List deftype} {vg : List val} {rt : List ref}
    {re : List (List ref)} {id ie : List instr} {xi : List exportinst}
    (hw : CompWf dts tts gts mts tbts rts vg rt re xi) (hwf : ∀ x ∈ fdts, deftype.wf x)
    (hdt : «$alloctypes» types = some dts)
    (htg : (tags.map tgtype).mapM (fun t => «$subst_all_tagtype» t (dts.map deftype.to_typeuse)) = some tts)
    (hgt : (globals.map gtype).mapM (fun t => «$subst_all_globaltype» t (dts.map deftype.to_typeuse)) = some gts)
    (hmt : (mems.map mtype).mapM (fun t => «$subst_all_memtype» t (dts.map deftype.to_typeuse)) = some mts)
    (htt : (tables.map ttype).mapM (fun t => «$subst_all_tabletype» t (dts.map deftype.to_typeuse)) = some tbts)
    (hrt : (elems.map ert).mapM (fun t => «$subst_all_reftype» t (dts.map deftype.to_typeuse)) = some rts)
    (hfx : (funcs.map fidx).mapM (fun x => dts[x.1]?) = some fdts)
    (hvg : (globals.map gexpr).mapM (cval (ix.funcs ++ addrs s0.FUNCS.length funcs.length)) = some vg)
    (hvt : (tables.map texpr).mapM (cval (ix.funcs ++ addrs s0.FUNCS.length funcs.length)) = some (rt.map ref.to_val))
    (hve : ∀ (k : Nat) (es : List expr) (rs : List ref), (elems.map eexprs)[k]? = some es → re[k]? = some rs →
      es.mapM (cval (ix.funcs ++ addrs s0.FUNCS.length funcs.length)) = some (rs.map ref.to_val))
    (hvl : elems.length = re.length)
    (hid : dataInstrs datas = some id) (hie : elemInstrs elems = some ie)
    (hxi : «$allocexports» (mi0Of ix (tempGlobals s0 (globals.map gtype) vg) tags.length globals.length mems.length
      tables.length funcs.length) exports = some xi) :
    ∃ c, «$instantiate» s0 (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals)
      (list.«%» mems) (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) st
      (list.«%» exports)) xs = some c := by
  have l2 := mapM_length hgt
  have l4 := mapM_length htt
  have l5 := mapM_length hrt
  have l2' := mapM_length hvg
  have l4' := mapM_length hvt
  simp only [List.length_map] at l2 l4 l5 l2' l4'
  have wg1 : ∀ x ∈ globals.map gexpr, expr.wf x := mem_map_wf hm.globals fun _ h => by cases h; assumption
  have wg2 : ∀ x ∈ globals.map gtype, globaltype.wf x := mem_map_wf hm.globals fun _ h => by cases h; assumption
  have wb1 : ∀ x ∈ tables.map texpr, expr.wf x := mem_map_wf hm.tables fun _ h => by cases h; assumption
  have wb2 : ∀ x ∈ tables.map ttype, tabletype.wf x := mem_map_wf hm.tables fun _ h => by cases h; assumption
  have wd1 : ∀ x ∈ datas.map dbytes, ∀ y ∈ x, byte.wf y := mem_map_wf hm.datas fun _ h => by cases h; assumption
  have wd2 : ∀ x ∈ datas.map dmode, datamode.wf x := mem_map_wf hm.datas fun _ h => by cases h; assumption
  have we1 : ∀ x ∈ elems.map emode, elemmode.wf x := mem_map_wf hm.elems fun _ h => by cases h; assumption
  have we2 : ∀ x ∈ elems.map ert, reftype.wf x := mem_map_wf hm.elems fun _ h => by cases h; assumption
  have we3 : ∀ x ∈ elems.map eexprs, ∀ y ∈ x, expr.wf y := mem_map_wf hm.elems fun _ h => by cases h; assumption
  let mi0 : moduleinst := .mk dts [] ix.globals [] [] (ix.funcs ++ addrs s0.FUNCS.length funcs.length) [] [] []
  have hmi0 : moduleinst.wf mi0 := .mk hw.dts (by simp)
  have hz0 : state.wf (.«%;%» s0 ⟨[], mi0⟩) := .«%;%» hes (.mk (by simp) hmi0)
  obtain ⟨z1, vs, g1, hz1, -⟩ := evalglobals_some hz0 wg2 wg1 (by simp) hvg
  obtain ⟨rfl, e1⟩ := evalglobals_eq g1 hvg
  have hf1 : («$f» z1).MODULE.FUNCS = ix.funcs ++ addrs s0.FUNCS.length funcs.length := by rw [e1]; rfl
  have g2 := evalexprs_some hz1 wb1 hw.rt (hf1 ▸ hvt)
  have g3 := evalexprss_some hz1 we3 hw.re (hf1 ▸ hve) (by simpa using hvl)
  obtain ⟨s1, f1⟩ := z1
  obtain ⟨hs1, hff1⟩ := state_wf_split hz1
  simp only [state.«%;%».injEq] at e1
  obtain ⟨es1, -⟩ := e1
  have es1 : s1 = tempGlobals s0 (globals.map gtype) vs := es1
  obtain ⟨s7, mi, g4, hs7, hmi⟩ := allocmodule_some (ims := ims) hxa (start := st) hs1 hm hw hwf hdt htg hgt hmt htt hrt hfx (by omega) (by omega) (by omega)
    (es1 ▸ hxi)
  have z1' := zip2_of (f := fun e t => global.GLOBAL t e) (pa := gexpr) (pb := gtype) (fun c => by cases c; rfl) globals
  have z3 := zip2_of (f := fun e t => table.TABLE t e) (pa := texpr) (pb := ttype) (fun c => by cases c; rfl) tables
  have z5 := zip2_of (f := fun e t => data.DATA e t) (pa := dbytes) (pb := dmode) (fun c => by cases c; rfl) datas
  have z6 := zip3_of (f := fun m e t => elem.ELEM t e m) (pa := emode) (pb := eexprs) (pc := ert) elems
  have z6' : (elems.map fun x => elem.ELEM (ert x) (eexprs x) (emode x)) = elems :=
    List.map_id'' (fun x => by cases x; rfl) _
  rw [z6'] at z6
  let sx : Wasm.start → idx := fun | Wasm.start.START x => x
  have zs : st = (st.map sx).map Wasm.start.START := by
    cases st with | none => rfl | some a => cases a; rfl
  have wsx : ∀ x, st.map sx = some x → idx.wf x := by
    intro x h; obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have := hm.start a h1; cases this; assumption
  have wsi : ∀ x, (st.map sx).map instr.CALL = some x → instr.wf x := by
    intro x h; obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .CALL (wsx a h1)
  unfold dataInstrs at hid
  unfold elemInstrs at hie
  rw [Option.map_eq_some_iff] at hid hie
  obtain ⟨il, hid, -⟩ := hid
  obtain ⟨el, hie, -⟩ := hie
  simp only [mi0] at g1
  simp only [bind, Option.bind] at hid hie
  unfold «$instantiate»
  simp only
  generalize hv : guessC _ _ = o
  cases o
  · refine (guessC_ne_none hv (s7, mi, (st.map sx).map instr.CALL, xt, xe, globals.map gexpr, globals.map gtype, tables.map texpr,
      tables.map ttype, datas.map dbytes, datas.map dmode, elems.map emode, elems.map eexprs, elems.map ert, st.map sx,
      .«%;%» s1 f1, vs, .«%;%» s1 f1, rt, .«%;%» s1 f1, re, s1, f1) (r := .«%;%» (.«%;%» s7 ⟨[], mi⟩) (el.flatten ++ (il.flatten ++ ((st.map sx).map instr.CALL).toList)))
      ⟨hs7, hmi, wsi, hxtw, hxe, wg1, wg2, wb1, wb2, wd1, wd2, we1, we3, we2, wsx, hz1, hw.vg, hz1, hw.rt, hz1, hw.re, hs1, hff1⟩ ?_).elim
    have hr : List.map (fun i_F => s0.FUNCS.length + i_F) (List.range funcs.length) = addrs s0.FUNCS.length funcs.length := rfl
    refine (if_pos hok).trans ((if_pos ⟨hxl, hxo⟩).trans ?_)
    simp only [← zs, z1', z3, z5, z6, hxa.globals, hxa.funcs, hdt, g1, g2, g3, g4, hr, bind, Option.bind, decide_true, if_true, List.map_id',
      List.append_eq, hid, hie, concat_eq]
  · refine guessC_def hv (s7, mi, (st.map sx).map instr.CALL, xt, xe, globals.map gexpr, globals.map gtype, tables.map texpr,
      tables.map ttype, datas.map dbytes, datas.map dmode, elems.map emode, elems.map eexprs, elems.map ert, st.map sx,
      .«%;%» s1 f1, vs, .«%;%» s1 f1, rt, .«%;%» s1 f1, re, s1, f1) (r := .«%;%» (.«%;%» s7 ⟨[], mi⟩) (el.flatten ++ (il.flatten ++ ((st.map sx).map instr.CALL).toList)))
      ⟨hs7, hmi, wsi, hxtw, hxe, wg1, wg2, wb1, wb2, wd1, wd2, we1, we3, we2, wsx, hz1, hw.vg, hz1, hw.rt, hz1, hw.re, hs1, hff1⟩ ?_
    have hr : List.map (fun i_F => s0.FUNCS.length + i_F) (List.range funcs.length) = addrs s0.FUNCS.length funcs.length := rfl
    refine (if_pos hok).trans ((if_pos ⟨hxl, hxo⟩).trans ?_)
    simp only [← zs, z1', z3, z5, z6, hxa.globals, hxa.funcs, hdt, g1, g2, g3, g4, hr, bind, Option.bind, decide_true, if_true, List.map_id',
      List.append_eq, hid, hie, concat_eq]

end

/-- 링크 검사 (커널 계산): `cinst`의 성분들이 적격하다 -/
def linkB (xt xe : List externtype) (m : module) : Bool :=
  xt.all wfB_externtype && (hostTys m).all wfB_deftype && decide (xt = (hostTys m).map fun t => .FUNC t.to_typeuse) &&
  match m with
  | .MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) _ (list.«%» exports) =>
    (do
      let dts ← calloctypes types
      let tu := dts.map deftype.to_typeuse
      let tts ← (tags.map tgtype).mapM fun t => «csubst_all_tagtype» t tu
      let gts ← (globals.map gtype).mapM fun t => sall «csubst_globaltype» t tu
      let mts ← (mems.map mtype).mapM fun t => «$subst_all_memtype» t tu
      let tbts ← (tables.map ttype).mapM fun t => sall «csubst_tabletype» t tu
      let rts ← (elems.map ert).mapM fun t => sall «csubst_reftype» t tu
      let fdts ← (funcs.map fidx).mapM fun x => dts[x.1]?
      let fa := (ixOf m).funcs ++ addrs (S0 m).FUNCS.length funcs.length
      let vg ← (globals.map gexpr).mapM (cval fa)
      let rt ← (tables.map texpr).mapM (cref fa)
      let re ← (elems.map eexprs).mapM fun es => es.mapM (cref fa)
      let _ ← dataInstrs datas
      let _ ← elemInstrs elems
      let xi ← «$allocexports» (mi0Of (ixOf m) (tempGlobals (S0 m) (globals.map gtype) vg) tags.length globals.length
        mems.length tables.length funcs.length) exports
      some (xe.all wfB_externtype && (dts.all wfB_deftype && (tts.all wfB_tagtype && (gts.all wfB_globaltype &&
        (mts.all wfB_memtype && (tbts.all wfB_tabletype && (rts.all wfB_reftype && (vg.all wfB_val && (rt.all wfB_ref &&
        (re.all (fun l => l.all wfB_ref) && (xi.all wfB_exportinst && fdts.all wfB_deftype)))))))))))) == some true

theorem hostFns_get : ∀ {ts : List deftype} {k i : Nat}, (hostFns k ts)[i]? = ts[i]?.map fun t => { TYPE := t, MODULE := emptyInst, CODE := ._HOSTFUNC (toString (k + i)) }
  | [], _, _ => by simp [hostFns]
  | t :: ts, k, 0 => by simp [hostFns]
  | t :: ts, k, i + 1 => by simp [hostFns, hostFns_get (ts := ts), Nat.add_assoc, Nat.add_comm 1 i]

theorem hostFn_wf {t : deftype} (h : deftype.wf t) (k : Nat) : funcinst.wf { TYPE := t, MODULE := emptyInst, CODE := ._HOSTFUNC (toString k) } :=
  .mk h (.mk (by simp) (by simp)) ._HOSTFUNC

theorem S0_wf {m : module} (h : (hostTys m).all wfB_deftype = true) : store.wf (S0 m) := by
  refine .mk (by simp [S0, emptyStore]) (by simp [S0, emptyStore]) (by simp [S0, emptyStore]) (by simp [S0, emptyStore]) (fun fi hf => ?_)
    (by simp [S0, emptyStore]) (by simp [S0, emptyStore]) (by simp [S0, emptyStore]) (by simp [S0, emptyStore]) (by simp [S0, emptyStore])
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
  have hi : (hostFns 0 (hostTys m))[i]? = some fi := hi
  rw [hostFns_get, Option.map_eq_some_iff] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  exact hostFn_wf (allL (fun _ => wfB_deftype_sound) h t (List.mem_of_getElem? ht)) _

theorem host_ok {m : module} (h : (hostTys m).all wfB_deftype = true) {i : Nat} {a : externaddr} {t : externtype}
    (ha : (xsOf m)[i]? = some a) (ht : ((hostTys m).map fun t => externtype.FUNC t.to_typeuse)[i]? = some t) : Externaddr_ok (S0 m) a t := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨d, hd, rfl⟩ := ht
  have hi : i < nI m := (List.getElem?_eq_some_iff.mp hd).1
  have : a = .FUNC i := by unfold xsOf at ha; simp [List.getElem?_range hi] at ha; exact ha.symm
  subst this
  have hf : (S0 m).FUNCS[i]? = some { TYPE := d, MODULE := emptyInst, CODE := ._HOSTFUNC (toString (0 + i)) } := by
    show (hostFns 0 (hostTys m))[i]? = _
    rw [hostFns_get, hd]; rfl
  refine .func (funcinst' := { TYPE := d, MODULE := emptyInst, CODE := ._HOSTFUNC (toString (0 + i)) }) (S0_wf h)
    (hostFn_wf (allL (fun _ => wfB_deftype_sound) h d (List.mem_of_getElem? hd)) _) ?_ ?_
  · rw [S0_len]; exact decide_eq_true hi
  · rw [hf]; simp

theorem link_of {I : Impl} {m : module} {xt xe : List externtype} (hok : Module_ok m (.«%->%» xt xe))
    (h : linkB xt xe m = true) : IInstantiate I (S0 m) m (xsOf m) ≠ none := by
  unfold linkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  have hS := S0_wf h2
  have h3 := of_decide_eq_true h3
  have hl : (xsOf m).length = xt.length := by rw [h3]; simp [xsOf, nI]
  have ho : ∀ i, i < (xsOf m).length → ∀ a t, (xsOf m)[i]? = some a → xt[i]? = some t → Externaddr_ok (S0 m) a t := by
    intro i hi a t ha ht
    rw [h3] at ht
    exact host_ok h2 ha ht
  match m, h, hS, hl, ho with
  | .MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) st (list.«%» exports), h, hS, hl, ho =>
    simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨dts, hdt, tts, htg, gts, hgt, mts, hmt, tbts, htt, rts, hrt, fdts, hfx, vg, hvg, rt, hvt, re, hve,
      id, hid, ie, hie, xi, hxi, hw⟩ := h
    simp only [Bool.and_eq_true] at hw
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hw
    have hm : ModWf tags globals mems tables funcs datas elems st := by
      cases hok; constructor <;> assumption
    unfold IInstantiate
    useI I, noHost
    obtain ⟨c, hc⟩ := instantiate_some (xaOf _) hS (allL (fun _ => wfB_externtype_sound) h1) hl ho hok (allL (fun _ => wfB_externtype_sound) b0) hm
      ⟨allL (fun _ => wfB_deftype_sound) b1, allL (fun _ => wfB_tagtype_sound) b2, allL (fun _ => wfB_globaltype_sound) b3,
        allL (fun _ => wfB_memtype_sound) b4, allL (fun _ => wfB_tabletype_sound) b5, allL (fun _ => wfB_reftype_sound) b6,
        allL (fun _ => wfB_val_sound) b7, allL (fun _ => wfB_ref_sound) b8,
        allL (fun _ h => allL (fun _ => wfB_ref_sound) h) b9, allL (fun _ => wfB_exportinst_sound) b10⟩
      (allL (fun _ => wfB_deftype_sound) b11)
      (calloctypes_le hdt)
      (mapM_le (fun a b h => opt_le_some («csubst_all_tagtype».le _ _) h) htg)
      (mapM_le (fun _ _ => csall_globaltype) hgt) hmt
      (mapM_le (fun _ _ => csall_tabletype) htt)
      (mapM_le (fun _ _ => csall_reftype) hrt)
      hfx hvg (mapM_cval_of_cref hvt)
      (fun k es rs h1 h2 => mapM_cval_of_cref (mapM_getElem hve h1 h2))
      (by have := mapM_length hve; simpa using this.symm) hid hie hxi
    rw [hc]; simp

/-- 링크 검사: import는 함수뿐이고 성분들이 적격하다 -/
def linkTB (mt : moduletype) (m : module) : Bool := match mt with | .«%->%» xt xe => linkB xt xe m

theorem linkT_of {I : Impl} {m : module} {mt : moduletype} (hok : Module_ok m mt) (h : linkTB mt m = true) :
    IInstantiate I (S0 m) m (xsOf m) ≠ none := by
  match mt, h with
  | .«%->%» xt xe, h => exact link_of hok h

end Jeongbon.Assemble
