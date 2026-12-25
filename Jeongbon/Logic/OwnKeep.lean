import Jeongbon.Logic.OwnDef

/-! # 스텝은 "자기 것"을 지킨다 (무신뢰, design.md 8.12 스레드마다의 인스턴스) -/

namespace Jeongbon.Logic
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Jeongbon.Logic.Conc

section
variable {mi : moduleinst} {s s' : store} {f f' : frame}

theorem lm_get {α : Type} {l l' : List α} {i : Nat} {g : α → Option α} (h : listModify l i g = some l') {a : Nat} {y : α}
    (hy : l'[a]? = some y) : l[a]? = some y ∨ (a = i ∧ ∃ x, l[i]? = some x ∧ g x = some y) := by
  unfold listModify at h
  split at h
  · simp at h
  · rename_i x hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨z, hz, rfl⟩ := h
    by_cases e : a = i
    · subst e
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      rw [List.getElem?_set_self hlt] at hy; cases hy
      exact .inr ⟨rfl, x, hx, hz⟩
    · rw [List.getElem?_set_ne (Ne.symm e)] at hy; exact .inl hy

theorem mem_getE {α : Type} {l : List α} {x : α} (h : x ∈ l) : ∃ i : Nat, l[i]? = some x := List.mem_iff_getElem?.mp h

theorem ow_local {x v} (h : «$with_local» (.«%;%» s f) x v = some (.«%;%» s' f')) (hv : ownV mi v)
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by
  simp only [«$with_local», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  rename_i h; cases h
  refine ⟨hs, hf.1, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := mem_getE hw
  rcases lm_get ‹_› hi with h | ⟨-, x, -, h⟩
  · exact hf.2 w (List.mem_of_getElem? h)
  · cases h; exact hv

theorem ow_global {x v} (h : «$with_global» (.«%;%» s f) x v = some (.«%;%» s' f')) (hv : ownV mi v)
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by
  simp only [«$with_global», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  rename_i h; cases h
  refine ⟨⟨hs.funcs, fun a ha g hg => ?_, hs.tables, hs.elems⟩, hf⟩
  rcases lm_get ‹_› hg with h | ⟨-, x, -, h⟩
  · exact hs.globals a ha g h
  · cases h; exact hv

theorem ow_table {x i r} (h : «$with_table» (.«%;%» s f) x i r = some (.«%;%» s' f')) (hv : ownR mi r)
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by
  simp only [«$with_table», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  rename_i h; cases h
  refine ⟨⟨hs.funcs, hs.globals, fun a ha g hg => ?_, hs.elems⟩, hf⟩
  rcases lm_get ‹listModify s.TABLES _ _ = _› hg with h | ⟨rfl, x, hx, h⟩
  · exact hs.tables a ha g h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rs, h1, rfl⟩ := h
    intro w hw
    obtain ⟨i, hi⟩ := mem_getE hw
    rcases lm_get h1 hi with h | ⟨-, _, -, h⟩
    · exact hs.tables _ ha _ hx w (List.mem_of_getElem? h)
    · cases h; exact hv

theorem ow_tableinst {x t} (h : «$with_tableinst» (.«%;%» s f) x t = some (.«%;%» s' f')) (hv : ∀ r ∈ t.REFS, ownR mi r)
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by
  simp only [«$with_tableinst», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  rename_i h; cases h
  refine ⟨⟨hs.funcs, hs.globals, fun a ha g hg => ?_, hs.elems⟩, hf⟩
  rcases lm_get ‹_› hg with h | ⟨rfl, x, hx, h⟩
  · exact hs.tables a ha g h
  · cases h; exact hv

theorem ow_elem {x rs} (h : «$with_elem» (.«%;%» s f) x rs = some (.«%;%» s' f')) (hv : ∀ r ∈ rs, ownR mi r)
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by
  simp only [«$with_elem», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  rename_i h; cases h
  refine ⟨⟨hs.funcs, hs.globals, hs.tables, fun a ha g hg => ?_⟩, hf⟩
  rcases lm_get ‹_› hg with h | ⟨rfl, x, hx, h⟩
  · exact hs.elems a ha g h
  · cases h; exact hv

theorem ow_same (hF : s'.FUNCS = s.FUNCS) (hG : s'.GLOBALS = s.GLOBALS) (hT : s'.TABLES = s.TABLES) (hE : s'.ELEMS = s.ELEMS)
    (hs : OwnS mi s) : OwnS mi s' := by
  constructor
  · rw [hF]; exact hs.funcs
  · rw [hG]; exact hs.globals
  · rw [hT]; exact hs.tables
  · rw [hE]; exact hs.elems

set_option hygiene false in
macro "ow_tac " d:ident : tactic => `(tactic| (
  simp only [$d:ident, «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at *
  destr; subst_vars
  rename_i h; cases h
  exact ⟨ow_same (s := s) rfl rfl rfl rfl hs, hf⟩))

theorem ow_data {x bs} (h : «$with_data» (.«%;%» s f) x bs = some (.«%;%» s' f'))
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by ow_tac «$with_data»
theorem ow_mem {x i j bs} (h : «$with_mem» (.«%;%» s f) x i j bs = some (.«%;%» s' f'))
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by ow_tac «$with_mem»
theorem ow_meminst {x m} (h : «$with_meminst» (.«%;%» s f) x m = some (.«%;%» s' f'))
    (hs : OwnS mi s) (hf : OwnF mi f) : OwnS mi s' ∧ OwnF mi f' := by ow_tac «$with_meminst»

/-! 상태로 적은 꼴 -/
def OwnZ (mi : moduleinst) (z : state) : Prop := OwnS mi z.1 ∧ OwnF mi z.2

theorem oz_mk {z : state} (h1 : OwnS mi z.1) (h2 : OwnF mi z.2) : OwnZ mi z := ⟨h1, h2⟩
theorem oz_local {z z' : state} {x v} (hz : OwnZ mi z) (h : «$with_local» z x v = some z') (hv : ownV mi v) : OwnZ mi z' := by
  cases z; cases z'; exact ow_local h hv hz.1 hz.2
theorem oz_global {z z' : state} {x v} (hz : OwnZ mi z) (h : «$with_global» z x v = some z') (hv : ownV mi v) : OwnZ mi z' := by
  cases z; cases z'; exact ow_global h hv hz.1 hz.2
theorem oz_table {z z' : state} {x i v} (hz : OwnZ mi z) (h : «$with_table» z x i v = some z') (hv : ownR mi v) : OwnZ mi z' := by
  cases z; cases z'; exact ow_table h hv hz.1 hz.2
theorem oz_tableinst {z z' : state} {x t} (hz : OwnZ mi z) (h : «$with_tableinst» z x t = some z') (hv : ∀ r ∈ t.REFS, ownR mi r) : OwnZ mi z' := by
  cases z; cases z'; exact ow_tableinst h hv hz.1 hz.2
theorem oz_elem {z z' : state} {x} (hz : OwnZ mi z) (h : «$with_elem» z x [] = some z') : OwnZ mi z' := by
  cases z; cases z'; exact ow_elem h (by simp) hz.1 hz.2
theorem oz_data {z z' : state} {x t} (hz : OwnZ mi z) (h : «$with_data» z x t = some z') : OwnZ mi z' := by
  cases z; cases z'; exact ow_data h hz.1 hz.2
theorem oz_mem {z z' : state} {x i j t} (hz : OwnZ mi z) (h : «$with_mem» z x i j t = some z') : OwnZ mi z' := by
  cases z; cases z'; exact ow_mem h hz.1 hz.2
theorem oz_meminst {z z' : state} {x t} (hz : OwnZ mi z) (h : «$with_meminst» z x t = some z') : OwnZ mi z' := by
  cases z; cases z'; exact ow_meminst h hz.1 hz.2

/-! 읽은 것 -/
theorem ow_getglobal {x g} (hs : OwnS mi s) (hf : OwnF mi f) (h : «$global» (.«%;%» s f) x = some g) : ownV mi g.VALUE := by
  simp only [«$global», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  exact hs.globals _ (hf.1.globals _ (List.mem_of_getElem? ‹_›)) _ ‹_›
theorem ow_gettable {x g} (hs : OwnS mi s) (hf : OwnF mi f) (h : «$table» (.«%;%» s f) x = some g) : ∀ r ∈ g.REFS, ownR mi r := by
  simp only [«$table», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  exact hs.tables _ (hf.1.tables _ (List.mem_of_getElem? ‹_›)) _ ‹_›
theorem ow_getelem {x g} (hs : OwnS mi s) (hf : OwnF mi f) (h : «$elem» (.«%;%» s f) x = some g) : ∀ r ∈ g.REFS, ownR mi r := by
  simp only [«$elem», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  exact hs.elems _ (hf.1.elems _ (List.mem_of_getElem? ‹_›)) _ ‹_›
theorem ow_getlocal {x v} (hf : OwnF mi f) (h : «$local» (.«%;%» s f) x = some (some v)) : ownV mi v := by
  simp only [«$local», «$fof», «$sof», «$store», «$frame», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  exact hf.2 _ (List.mem_of_getElem? ‹_›)
theorem ow_default {t : valtype} {v : val} (h : «$default_» t = some (some v)) : ownV mi v := by
  unfold «$default_» at h
  repeat' split at h
  all_goals (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h)
  all_goals (try contradiction)
  all_goals (destr; subst_vars; (try cases ‹some (val.CONST _ _) = some _›); simp [ownV])
theorem ow_growtable {t t' : tableinst} {n : Nat} {r : ref} (h : «$growtable» t n r = some (some t')) (hr : ownR mi r)
    (ht : ∀ r ∈ t.REFS, ownR mi r) : ∀ r ∈ t'.REFS, ownR mi r := by
  unfold «$growtable» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    unfold guessC at hv
    split at hv
    · rename_i hex
      have hs := Classical.choose_spec hex
      simp only [Option.some.injEq] at hv
      rw [hv] at hs
      obtain ⟨g, -, hk⟩ := hs
      obtain ⟨m3, at', i, j, rt, rs, i'⟩ := g
      simp only at hk
      repeat' (first | (simp at hk; done) | split at hk)
      simp only [Option.some.injEq] at hk; subst hk; subst_vars
      have e1 := decEq' (a := t) ‹_›
      have e2 := decEq' (a := m3) ‹_›
      subst e1 e2
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact ht w h
      · rw [List.eq_of_mem_replicate h]; exact hr
    · split at hv <;> simp at hv
theorem oz_grow {z z' : state} {x} {t t1 ti : tableinst} {n : Nat} {r : ref} (hz : OwnZ mi z) (h1 : «$table» z x = some t)
    (h2 : «$growtable» t n r = some (some t1)) {i : Decidable (ti = t1)} (he : @decide _ i = true) (hr : ownR mi r)
    (h : «$with_tableinst» z x ti = some z') : OwnZ mi z' := by
  cases of_decide_eq_true he
  exact oz_tableinst hz h (ow_growtable h2 hr (by cases z; exact ow_gettable hz.1 hz.2 h1))

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r → ∀ y ∈ r, ∃ x ∈ l, g x = some y
  | [], r, h, y, hy => by simp at h; subst h; cases hy
  | a :: l, r, h, y, hy => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, hb⟩
    · obtain ⟨x, hx, hg⟩ := mapM_mem hbs y hy
      exact ⟨x, by simp [hx], hg⟩

theorem oz_call {z : state} {a : Nat} {fi w : funcinst} {f' : frame} {vs : List val} {ts : List valtype} {ds : List (Option val)}
    {x : idx} {t : List «local»} {b : List instr} (hz : OwnZ mi z) (ha : a ∈ mi.FUNCS) (hw : z.1.FUNCS[a]? = some w)
    {i1 : Decidable (w = fi)} (h1 : @decide _ i1 = true) (hv : ∀ v ∈ vs, ownV mi v)
    (hd : ts.mapM (fun t => «$default_» t) = some ds)
    {i2 : Decidable (f' = { LOCALS := (vs.map fun v => some v).append ds, MODULE := fi.MODULE })} (h2 : @decide _ i2 = true)
    {i3 : Decidable (fi.CODE = .FUNC x t b)} (h3 : @decide _ i3 = true) : OwnF mi f' ∧ ownB mi b := by
  cases of_decide_eq_true h1; cases of_decide_eq_true h2
  obtain ⟨g1, g2⟩ := hz.1.funcs a ha _ hw
  refine ⟨⟨g1, fun v h => ?_⟩, g2 x t b (of_decide_eq_true h3)⟩
  rcases List.mem_append.mp h with h | h
  · simp at h; exact hv v h
  · obtain ⟨y, -, hy⟩ := mapM_mem hd _ h
    exact ow_default hy
end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {mi : moduleinst}

set_option maxHeartbeats 8000000 in
theorem pure_own {l l' : List instr} (h : Step_pure l l') (ho : ownB mi l) : ownB mi l' := by
  cases h
  all_goals first
    | (simp_all [ownI, ownR]; done)
    | (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *; destr; subst_vars; simp_all [ownI, ownR]; done)
    | skip

set_option maxHeartbeats 16000000 in
theorem read_own {s : store} {f : frame} {l l' : List instr} (h : Step_read (.«%;%» (.«%;%» s f) l) l') (hs : OwnS mi s) (hf : OwnF mi f)
    (ho : ownB mi l) : ownB mi l' := by
  cases h
  all_goals first
    | (simp_all [ownI, ownR]; done)
    | (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *; destr; subst_vars; simp_all [ownI, ownR]; done)
    | skip
  all_goals simp only [«$f», «$frame», «$s», «$store», bind, Option.bind_eq_some_iff, Option.some.injEq] at *
  all_goals destr
  all_goals subst_vars
  all_goals (try simp only [decide_eq_true_eq] at *)
  all_goals (try subst_vars)
  all_goals simp only [ownB_cons, ownB_nil, ownI, ownI_val, ownI_ref, and_true, true_and]
  all_goals first
    | exact hf.1.funcs _ (List.mem_of_getElem? ‹f.MODULE.FUNCS[_]? = some _›)
    | exact ow_getlocal hf ‹_›
    | exact ow_getglobal hs hf ‹_›
    | exact ow_gettable hs hf ‹_› _ (List.mem_of_getElem? ‹_›)
    | exact ow_getelem hs hf ‹_› _ (List.mem_of_getElem? ‹_›)

set_option maxHeartbeats 16000000 in
/-- **스텝은 자기 것을 지킨다** -/
theorem step_own (hH : ∀ hf s a, «$hostcall» hf s a = []) {c c' : config} (h : Step c c') : OwnC mi c → OwnC mi c' := by
  induction h
  all_goals intro ho
  case «ctxt-instrs» z _ _ _ z' _ _ _ _ _ _ _ _ _ ih =>
    cases z; cases z'
    simp only [OwnC, List.append_eq, ownB_append] at *
    obtain ⟨h1, h2, h3, h4, h5⟩ := ho
    obtain ⟨g1, g2, g3⟩ := ih ⟨h1, h2, h4⟩
    exact ⟨g1, g2, h3, g3, h5⟩
  case «ctxt-label» z _ _ _ z' _ _ _ _ _ _ _ ih =>
    cases z; cases z'
    simp only [OwnC, ownB_cons, ownB_nil, ownI, and_true] at *
    obtain ⟨h1, h2, h3, h4⟩ := ho
    obtain ⟨g1, g2, g3⟩ := ih ⟨h1, h2, h4⟩
    exact ⟨g1, g2, h3, g3⟩
  case «ctxt-handler» z _ _ _ z' _ _ _ _ _ _ _ ih =>
    cases z; cases z'
    simp only [OwnC, ownB_cons, ownB_nil, ownI, and_true] at *
    exact ih ho
  case «ctxt-frame» ih =>
    simp only [OwnC, ownB_cons, ownB_nil, ownI, and_true] at *
    obtain ⟨h1, h2, h3, h4⟩ := ho
    obtain ⟨g1, g2, g3⟩ := ih ⟨h1, h3, h4⟩
    exact ⟨g1, h2, g2, g3⟩
  case pure z _ _ _ _ _ h => cases z; exact ⟨ho.1, ho.2.1, pure_own h ho.2.2⟩
  case read z _ _ _ _ _ h => cases z; exact ⟨ho.1, ho.2.1, read_own h ho.1 ho.2.1 ho.2.2⟩
  case «call_ref-hostfunc-res» => rename_i h; simp [hH, bind, Option.bind] at h; split at h <;> simp at h
  case «call_ref-hostfunc-div» => rename_i h; simp [hH, bind, Option.bind] at h; split at h <;> simp at h
  all_goals first
    | (simp_all [OwnC, ownI, ownR]; done)
    | skip
  all_goals (simp only [«$s», «$store», bind, Option.bind_eq_some_iff, Option.some.injEq] at *; destr; subst_vars)
  all_goals simp only [OwnC, List.append_eq, ownB_append, ownB_cons, ownB_nil, ownB_vals, ownI, ownI_val, ownI_ref, and_true, true_and] at ho ⊢
  all_goals first | have hz := oz_mk ho.1 ho.2.1 | have hz := oz_mk ho.1 ho.2
  all_goals first
    | exact hz
    | exact oz_local hz ‹_› ho.2.2
    | exact oz_global hz ‹_› ho.2.2
    | exact oz_table hz ‹_› ho.2.2
    | exact oz_elem hz ‹_›
    | exact oz_data hz ‹_›
    | exact oz_mem hz ‹_›
    | exact oz_meminst hz ‹_›
    | (have g := ‹«$growtable» _ _ _ = some (some _)›; exact oz_grow hz (by assumption) g (by assumption) ho.2.2 (by assumption))
    | exact ⟨ho.1, ho.2.1, oz_call hz ho.2.2.2 ‹_› ‹_› ho.2.2.1 ‹_› ‹_› ‹_›⟩

end
end Jeongbon.Logic
