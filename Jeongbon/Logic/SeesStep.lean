import Jeongbon.Logic.SeesElse

/-! # 인스턴스 하나의 국소성: `Step` (무신뢰, SeesBase 참조) -/

namespace Jeongbon.Logic
open Jeongbon.Wasm Jeongbon.Logic.Conc
set_option linter.unusedSectionVars false

/-- 스텝이 `mi`의 전역·표·원소·데이터 밖을 바꾸지 않았다 (메모리는 따로 본다) -/
structure Frm (mi : moduleinst) (s s' : store) : Prop where
  funcs : s'.FUNCS = s.FUNCS
  tags : s'.TAGS = s.TAGS
  globals : s'.GLOBALS.length = s.GLOBALS.length ∧ ∀ a, a ∉ mi.GLOBALS → s'.GLOBALS[a]? = s.GLOBALS[a]?
  tables : s'.TABLES.length = s.TABLES.length ∧ ∀ a, a ∉ mi.TABLES → s'.TABLES[a]? = s.TABLES[a]?
  elems : s'.ELEMS.length = s.ELEMS.length ∧ ∀ a, a ∉ mi.ELEMS → s'.ELEMS[a]? = s.ELEMS[a]?
  datas : s'.DATAS.length = s.DATAS.length ∧ ∀ a, a ∉ mi.DATAS → s'.DATAS[a]? = s.DATAS[a]?
  structs : s'.STRUCTS = s.STRUCTS
  arrays : s'.ARRAYS = s.ARRAYS
  exns : s'.EXNS = s.EXNS

theorem Frm.refl (mi : moduleinst) (s : store) : Frm mi s s :=
  ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
theorem Frm.trans {mi : moduleinst} {s s2 s3 : store} (h : Frm mi s s2) (g : Frm mi s2 s3) : Frm mi s s3 :=
  ⟨g.funcs.trans h.funcs, g.tags.trans h.tags, ⟨g.globals.1.trans h.globals.1, fun a m => (g.globals.2 a m).trans (h.globals.2 a m)⟩,
   ⟨g.tables.1.trans h.tables.1, fun a m => (g.tables.2 a m).trans (h.tables.2 a m)⟩,
   ⟨g.elems.1.trans h.elems.1, fun a m => (g.elems.2 a m).trans (h.elems.2 a m)⟩,
   ⟨g.datas.1.trans h.datas.1, fun a m => (g.datas.2 a m).trans (h.datas.2 a m)⟩,
   g.structs.trans h.structs, g.arrays.trans h.arrays, g.exns.trans h.exns⟩

/-- 상태 `z`가 `z'`로 갈 때 `s2`에서도 같은 자리에서 같은 일이 된다 -/
def Fol (mi : moduleinst) (s s2 : store) (z' : state) (G : state → Option state) (f : frame) : Prop :=
  ∃ s2', G (.«%;%» s2 f) = some (.«%;%» s2' z'.2) ∧ Sees mi z'.1 s2' ∧ Frm mi s2 s2' ∧ Frm mi s z'.1

theorem lm_two {α : Type} {l l' l2 : List α} {i : Nat} {g : α → Option α} (h : listModify l i g = some l') (e : l2[i]? = l[i]?) :
    ∃ l2', listModify l2 i g = some l2' ∧ l2'.length = l2.length ∧ (∀ a, a ≠ i → l2'[a]? = l2[a]?) ∧
      (∀ a : Nat, l2[a]? = l[a]? → l2'[a]? = l'[a]?) := by
  unfold listModify at h ⊢
  cases hx : l[i]? with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h
    simp only [e, hx]
    cases hg : g x with
    | none => simp [hg] at h
    | some y =>
      simp only [hg, Option.map_some, Option.some.injEq] at h ⊢
      subst h
      refine ⟨_, rfl, by simp, fun a ha => by rw [List.getElem?_set_ne (Ne.symm ha)], fun a ha => ?_⟩
      by_cases ei : a = i
      · subst ei
        have h1 := (List.getElem?_eq_some_iff.mp hx).1
        have h2 := (List.getElem?_eq_some_iff.mp (e.trans hx)).1
        rw [List.getElem?_set_self h1, List.getElem?_set_self h2]
      · rw [List.getElem?_set_ne (Ne.symm ei), List.getElem?_set_ne (Ne.symm ei)]; exact ha

theorem lm_one {α : Type} {l l' : List α} {i : Nat} {g : α → Option α} (h : listModify l i g = some l') {M : List Nat} (hi : i ∈ M) :
    l'.length = l.length ∧ ∀ a, a ∉ M → l'[a]? = l[a]? := by
  obtain ⟨l2, h1, h2, h3, -⟩ := lm_two h (rfl : l[i]? = l[i]?)
  rw [h] at h1; cases h1
  exact ⟨h2, fun a ha => h3 a fun e => ha (e ▸ hi)⟩

section
variable {mi : moduleinst} {s s2 : store} {f : frame} {z' : state}

theorem fo_local {x v} (hS : Sees mi s s2) (h : «$with_local» (.«%;%» s f) x v = some z') :
    Fol mi s s2 z' (fun z => «$with_local» z x v) f := by
  simp only [Fol, «$with_local», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  destr; subst_vars
  rename_i hl
  exact ⟨s2, by simp [hl], hS, Frm.refl _ _, Frm.refl _ _⟩

theorem fo_global {x v} (hS : Sees mi s s2) (hf : SubM f.MODULE mi) (h : «$with_global» (.«%;%» s f) x v = some z') :
    Fol mi s s2 z' (fun z => «$with_global» z x v) f := by
  simp only [Fol, «$with_global», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have hm := hf.globals a (List.mem_of_getElem? ha)
  obtain ⟨l2, h1, h2, h3, h4⟩ := lm_two hl (hS.globals a hm)
  refine ⟨{ s2 with GLOBALS := l2 }, by simp [ha, h1], { hS with globals := fun b hb => h4 b (hS.globals b hb) },
    { Frm.refl mi s2 with globals := ⟨h2, fun b hb => h3 b fun e => hb (e ▸ hm)⟩ }, { Frm.refl mi s with globals := lm_one hl hm }⟩

theorem fo_table {x i r} (hS : Sees mi s s2) (hf : SubM f.MODULE mi) (h : «$with_table» (.«%;%» s f) x i r = some z') :
    Fol mi s s2 z' (fun z => «$with_table» z x i r) f := by
  simp only [Fol, «$with_table», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have hm := hf.tables a (List.mem_of_getElem? ha)
  obtain ⟨l2, h1, h2, h3, h4⟩ := lm_two hl (hS.tables a hm)
  refine ⟨{ s2 with TABLES := l2 }, by simp [ha, h1], { hS with tables := fun b hb => h4 b (hS.tables b hb) },
    { Frm.refl mi s2 with tables := ⟨h2, fun b hb => h3 b fun e => hb (e ▸ hm)⟩ }, { Frm.refl mi s with tables := lm_one hl hm }⟩

theorem fo_tableinst {x t} (hS : Sees mi s s2) (hf : SubM f.MODULE mi) (h : «$with_tableinst» (.«%;%» s f) x t = some z') :
    Fol mi s s2 z' (fun z => «$with_tableinst» z x t) f := by
  simp only [Fol, «$with_tableinst», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have hm := hf.tables a (List.mem_of_getElem? ha)
  obtain ⟨l2, h1, h2, h3, h4⟩ := lm_two hl (hS.tables a hm)
  refine ⟨{ s2 with TABLES := l2 }, by simp [ha, h1], { hS with tables := fun b hb => h4 b (hS.tables b hb) },
    { Frm.refl mi s2 with tables := ⟨h2, fun b hb => h3 b fun e => hb (e ▸ hm)⟩ }, { Frm.refl mi s with tables := lm_one hl hm }⟩

theorem fo_elem {x r} (hS : Sees mi s s2) (hf : SubM f.MODULE mi) (h : «$with_elem» (.«%;%» s f) x r = some z') :
    Fol mi s s2 z' (fun z => «$with_elem» z x r) f := by
  simp only [Fol, «$with_elem», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have hm := hf.elems a (List.mem_of_getElem? ha)
  obtain ⟨l2, h1, h2, h3, h4⟩ := lm_two hl (hS.elems a hm)
  refine ⟨{ s2 with ELEMS := l2 }, by simp [ha, h1], { hS with elems := fun b hb => h4 b (hS.elems b hb) },
    { Frm.refl mi s2 with elems := ⟨h2, fun b hb => h3 b fun e => hb (e ▸ hm)⟩ }, { Frm.refl mi s with elems := lm_one hl hm }⟩

theorem fo_data {x r} (hS : Sees mi s s2) (hf : SubM f.MODULE mi) (h : «$with_data» (.«%;%» s f) x r = some z') :
    Fol mi s s2 z' (fun z => «$with_data» z x r) f := by
  simp only [Fol, «$with_data», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have hm := hf.datas a (List.mem_of_getElem? ha)
  obtain ⟨l2, h1, h2, h3, h4⟩ := lm_two hl (hS.datas a hm)
  refine ⟨{ s2 with DATAS := l2 }, by simp [ha, h1], { hS with datas := fun b hb => h4 b (hS.datas b hb) },
    { Frm.refl mi s2 with datas := ⟨h2, fun b hb => h3 b fun e => hb (e ▸ hm)⟩ }, { Frm.refl mi s with datas := lm_one hl hm }⟩

theorem fo_mem {x i j bs} (hS : Sees mi s s2) (h : «$with_mem» (.«%;%» s f) x i j bs = some z') :
    Fol mi s s2 z' (fun z => «$with_mem» z x i j bs) f := by
  simp only [Fol, «$with_mem», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  refine ⟨{ s2 with MEMS := l' }, ?_, { hS with mems := rfl }, { Frm.refl mi s2 with }, { Frm.refl mi s with }⟩
  exact ⟨_, ⟨_, ⟨_, ⟨a, ha, l', by rw [hS.mems]; exact hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem fo_meminst {x m} (hS : Sees mi s s2) (h : «$with_meminst» (.«%;%» s f) x m = some z') :
    Fol mi s s2 z' (fun z => «$with_meminst» z x m) f := by
  simp only [Fol, «$with_meminst», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨a, ha, l', hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  refine ⟨{ s2 with MEMS := l' }, ?_, { hS with mems := rfl }, { Frm.refl mi s2 with }, { Frm.refl mi s with }⟩
  exact ⟨_, ⟨_, ⟨_, ⟨a, ha, l', by rw [hS.mems]; exact hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem getE_wf {α : Type} {P : α → Prop} {l l1 l2 : List α} (h : ∀ a : Nat, l[a]? = l1[a]? ∨ l[a]? = l2[a]?) (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) :
    ∀ x ∈ l, P x := by
  intro x hx
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hx
  rcases h a with e | e <;> rw [e] at ha
  · exact h1 x (List.mem_of_getElem? ha)
  · exact h2 x (List.mem_of_getElem? ha)

/-- 따라간 저장소도 잘 짜여 있다 -/
theorem fol_wf {s' s2' : store} (hS : Sees mi s' s2') (hF : Frm mi s2 s2') (h1 : store.wf s') (h2 : store.wf s2) : store.wf s2' := by
  have key : ∀ {α : Type} {l l1 l2 : List α} {M : List Nat}, (∀ a ∈ M, l[a]? = l1[a]?) → (∀ a, a ∉ M → l[a]? = l2[a]?) →
      ∀ a : Nat, l[a]? = l1[a]? ∨ l[a]? = l2[a]? := fun h1 h2 a => (Classical.em _).imp (h1 a) (h2 a)
  have e1 := hF.funcs; have e2 := hF.tags; have e3 := hS.mems; have e4 := hS.structs; have e5 := hS.arrays; have e6 := hS.exns
  have g1 := key hS.globals hF.globals.2; have g2 := key hS.tables hF.tables.2
  have g3 := key hS.elems hF.elems.2; have g4 := key hS.datas hF.datas.2
  cases h1; cases h2; cases s2'
  simp only at e1 e2 e3 e4 e5 e6 g1 g2 g3 g4
  subst e1 e2 e3 e4 e5 e6
  constructor
  all_goals first | assumption | exact getE_wf g1 ‹_› ‹_› | exact getE_wf g2 ‹_› ‹_› | exact getE_wf g3 ‹_› ‹_› | exact getE_wf g4 ‹_› ‹_›

end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 스텝이 다른 저장소에서도 된다 -/
def SSees (mi : moduleinst) (c c' : config) : Prop :=
  ∀ s f l s' f' l', c = .«%;%» (.«%;%» s f) l → c' = .«%;%» (.«%;%» s' f') l' →
    ∀ s2, OwnS mi s → OwnF mi f → ownB mi l → Sees mi s s2 → store.wf s → store.wf s2 → frame.wf f →
      ∃ s2', Step (.«%;%» (.«%;%» s2 f) l) (.«%;%» (.«%;%» s2' f') l') ∧ Sees mi s' s2' ∧ Frm mi s2 s2' ∧ Frm mi s s'

theorem grE {X X' : Option state} {Y : Option (List instr)} {z z' : state} {l : List instr}
    (h : (((X >>= fun v => some v) >>= fun v => Y >>= fun w => some (config.«%;%» v w)) >>= fun v => some v) = some (.«%;%» z l))
    (hx : X' = some z') :
    (((X' >>= fun v => some v) >>= fun v => Y >>= fun w => some (config.«%;%» v w)) >>= fun v => some v) = some (.«%;%» z' l) := by
  subst hx
  cases X <;> cases Y <;> simp [bind] at h ⊢
  exact h.2

theorem stw {s : store} {f : frame} (h : state.wf (.«%;%» s f)) : store.wf s ∧ frame.wf f := by cases h; exact ⟨‹_›, ‹_›⟩

set_option hygiene false in
macro "sees_prem" : tactic => `(tactic| (
  all_goals first
   | (intro h; exact h)
   | (intro h; exact gfE h)
   | (intro h; simp only [hS.global hf.1, hS.table hf.1, hS.elem hf.1, hS.data hf.1, hS.tag hf.1, hS.mem, bt_sees (s := s) (s2 := s2)]; exact h; done)
   | (have ha := hl; simp only [List.append_eq, ownB_append, ownB_cons, ownB_nil, ownI, and_true] at ha
      replace ha := ha.2
      intro h
      first
        | exact lt_iff_get (hS.funcs _ ha) h
        | (rw [hS.func ha]; exact h))
   | skip))

set_option maxHeartbeats 16000000 in
theorem step_sees (hH : ∀ hf s a, «$hostcall» hf s a = []) {mi : moduleinst} {c c' : config} (hr : Step c c') : SSees mi c c' := by
  have mark : True := trivial
  induction hr
  all_goals (intro s f l s1 f1 l1 hc hc' s2 hos hf hl hS hs1 hs2 hfw)
  all_goals (injection hc with hz hl0)
  case «ctxt-instrs» ih =>
    subst hz hl0; injection hc' with hz' hl'; subst hz' hl'
    simp only [List.append_eq, ownB_append] at hl
    obtain ⟨s2', hst, h1, h2, h3⟩ := ih _ _ _ _ _ _ rfl rfl s2 hos hf hl.2.1 hS hs1 hs2 hfw
    obtain ⟨hw, hf1⟩ := stw ‹state.wf (.«%;%» s1 f1)›
    exact ⟨s2', .«ctxt-instrs» (.«%;%» hs2 hfw) ‹_› ‹_› ‹_› (.«%;%» (fol_wf h1 h2 hw hs2) hf1) ‹_› hst ‹_›, h1, h2, h3⟩
  case «ctxt-label» ih =>
    subst hz hl0; injection hc' with hz' hl'; subst hz' hl'
    simp only [ownB_cons, ownB_nil, ownI, and_true] at hl
    obtain ⟨s2', hst, h1, h2, h3⟩ := ih _ _ _ _ _ _ rfl rfl s2 hos hf hl.2 hS hs1 hs2 hfw
    obtain ⟨hw, hf1⟩ := stw ‹state.wf (.«%;%» s1 f1)›
    exact ⟨s2', .«ctxt-label» (.«%;%» hs2 hfw) ‹_› ‹_› (.«%;%» (fol_wf h1 h2 hw hs2) hf1) ‹_› hst, h1, h2, h3⟩
  case «ctxt-handler» ih =>
    subst hz hl0; injection hc' with hz' hl'; subst hz' hl'
    simp only [ownB_cons, ownB_nil, ownI, and_true] at hl
    obtain ⟨s2', hst, h1, h2, h3⟩ := ih _ _ _ _ _ _ rfl rfl s2 hos hf hl hS hs1 hs2 hfw
    obtain ⟨hw, hf1⟩ := stw ‹state.wf (.«%;%» s1 f1)›
    exact ⟨s2', .«ctxt-handler» (.«%;%» hs2 hfw) ‹_› ‹_› (.«%;%» (fol_wf h1 h2 hw hs2) hf1) ‹_› hst, h1, h2, h3⟩
  case «ctxt-frame» ih =>
    injection hz with hz1 hz2; subst hz1 hz2 hl0; injection hc' with hz' hl'; injection hz' with hz1 hz2; subst hz1 hz2 hl'
    simp only [ownB_cons, ownB_nil, ownI, and_true] at hl
    obtain ⟨s2', hst, h1, h2, h3⟩ := ih _ _ _ _ _ _ rfl rfl s2 hos hl.1 hl.2 hS hs1 hs2 ‹_›
    exact ⟨s2', .«ctxt-frame» hs2 ‹_› ‹_› ‹_› (fol_wf h1 h2 ‹_› hs2) ‹_› ‹_› hst, h1, h2, h3⟩
  case pure =>
    subst hz hl0; injection hc' with hz' hl'; injection hz' with hz1 hz2; subst hz1 hz2 hl'
    exact ⟨s2, .pure (.«%;%» hs2 hfw) ‹_› ‹_› ‹_›, hS, Frm.refl _ _, Frm.refl _ _⟩
  case read =>
    subst hz hl0; injection hc' with hz' hl'; injection hz' with hz1 hz2; subst hz1 hz2 hl'
    exact ⟨s2, .read (.«%;%» hs2 hfw) ‹_› ‹_› (read_moveso _ mi _ _ _ _ ‹_› hos hf hl hS hs1 hs2 (.«%;%» hs1 hfw) (.«%;%» hs2 hfw)), hS, Frm.refl _ _, Frm.refl _ _⟩
  case «call_ref-hostfunc-res» => rename_i h; simp [hH, bind, Option.bind] at h; split at h <;> simp at h
  case «call_ref-hostfunc-div» => rename_i h; simp [hH, bind, Option.bind] at h; split at h <;> simp at h
  all_goals (try subst hz)
  all_goals (try subst hl0)
  all_goals (first | (exfalso; simp [ownI, ownR] at hl; done) | skip)
  all_goals have hz2 := state.wf.«%;%» hs2 hfw
  all_goals first
    | (injection hc' with hz' hl'; injection hz' with e1 e2; subst e1 e2 hl'
       keep_tag refine ⟨s2, ?_, hS, Frm.refl _ _, Frm.refl _ _⟩
       same_ctor s s2 with mark hs2 hz2
       sees_prem)
    | skip
  all_goals (try subst hc')
  all_goals have hE := ‹_ = some (config.«%;%» (.«%;%» s1 f1) l1)›
  all_goals have hc := hE
  all_goals (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc; destr; subst_vars)
  all_goals (injection ‹config.«%;%» _ _ = _› with hz' hl'; subst hl')
  all_goals first
    | (injection hz' with e1 e2; subst e1 e2
       keep_tag refine ⟨s2, ?_, hS, Frm.refl _ _, Frm.refl _ _⟩
       same_ctor s s2 with mark hs2 hz2
       sees_prem)
    | (subst hz'
       first
         | have hw := fo_local hS ‹_›
         | have hw := fo_global hS hf.1 ‹_›
         | have hw := fo_table hS hf.1 ‹_›
         | have hw := fo_tableinst hS hf.1 ‹_›
         | have hw := fo_elem hS hf.1 ‹_›
         | have hw := fo_data hS hf.1 ‹_›
         | have hw := fo_mem hS ‹_›
         | have hw := fo_meminst hS ‹_›
       obtain ⟨s2', hw', h1, h2, h3⟩ := hw
       dsimp only at hw' h1 h3
       keep_tag refine ⟨s2', ?_, h1, h2, h3⟩
       same_ctor s s2 with mark hs2 hz2
       all_goals first
         | (simp only [bind, Option.bind_some, hw']; done)
         | exact wmE (ratDiv_toNat ‹_› ‹_›) hw'
         | (simp only [hS.table hf.1]; simp [*, bind]; done)
         | (simp only [hS.mem]; exact grE hE hw')
         | (intro _; simp only [bind, Option.bind_some, hw']; done)
         | (intro _; exact wmE (ratDiv_toNat ‹_› ‹_›) hw')
         | skip
       sees_prem)

end
end Jeongbon.Logic
