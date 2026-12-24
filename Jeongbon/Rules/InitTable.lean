import Jeongbon.Rules.Init
import Jeongbon.Rules.Indirect

/-!
# 부팅 명령 규칙: 테이블 (무신뢰, design.md 단계 6 일반 조립)

원소 세그먼트의 `table.init`(IL에서 원소 하나씩 `table.set`으로 풀림)과 `elem.drop`.
`memory.init`과 같은 구조: 한 원소 규칙을 세그먼트 길이에 대한 귀납으로 묶는다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

/-! ## 참조 목록 덮어쓰기 -/

def rsplice {α : Type} (l : List α) (ea : Nat) (bs : List α) : List α :=
  if ea + bs.length ≤ l.length then l.take ea ++ bs ++ l.drop (ea + bs.length) else l

@[simp] theorem rsplice_length {α : Type} (l : List α) (ea : Nat) (bs : List α) :
    (rsplice l ea bs).length = l.length := by
  unfold rsplice; split
  · simp; omega
  · rfl

theorem rsplice_nil {α : Type} {l : List α} {ea : Nat} (h : ea ≤ l.length) : rsplice l ea [] = l := by
  simp [rsplice, h]

theorem rsplice_single {α : Type} {l : List α} {ea : Nat} {b : α} (h : ea < l.length) :
    rsplice l ea [b] = l.set ea b := by
  simp only [rsplice, List.length_singleton, show ea + 1 ≤ l.length by omega, if_true]
  rw [List.set_eq_take_append_cons_drop, if_pos h]; simp

theorem rsplice_cons {α : Type} {l : List α} {ea : Nat} {b : α} {bs : List α}
    (h : ea + 1 + bs.length ≤ l.length) :
    rsplice (rsplice l ea [b]) (ea + 1) bs = rsplice l ea (b :: bs) := by
  obtain ⟨A, R0, rfl, hA⟩ : ∃ A R, l = A ++ R ∧ A.length = ea :=
    ⟨l.take ea, l.drop ea, by simp, by simp; omega⟩
  subst hA
  cases R0 with
  | nil => simp at h; omega
  | cons c R =>
    simp only [List.length_append, List.length_cons] at h
    have e1 : rsplice (A ++ c :: R) A.length [b] = A ++ b :: R := by
      simp [rsplice]
    rw [e1]
    simp only [rsplice, List.length_append, List.length_cons, List.length_singleton]
    rw [if_pos (by omega), if_pos (by omega)]
    rw [show A ++ b :: R = (A ++ [b]) ++ R by simp]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    simp only [List.drop_append, List.length_append, List.length_singleton, List.length_cons]
    rw [show A.length + 1 + bs.length - A.length = bs.length + 1 by omega]
    simp
    omega

/-! ## 테이블 상태 -/

def trefs (z : state) (x : idx) : List ref :=
  match «$table» z x with
  | some t => t.REFS
  | none => []

def erefs (z : state) (y : idx) : List ref :=
  match «$elem» z y with
  | some e => e.REFS
  | none => []

def stabSet (S : store) (m : moduleinst) (x : idx) (ea : Nat) (rs : List ref) : store :=
  match m.TABLES[uval x]? with
  | some a =>
    match S.TABLES[a]? with
    | some t => { S with TABLES := S.TABLES.set a { t with REFS := rsplice t.REFS ea rs } }
    | none => S
  | none => S

def tabSet (z : state) (x : idx) (ea : Nat) (rs : List ref) : state :=
  match z with
  | .«%;%» S F => .«%;%» (stabSet S F.MODULE x ea rs) F

@[simp] theorem trefs_tabSet (z : state) (x : idx) (ea : Nat) (rs : List ref) :
    trefs (tabSet z x ea rs) x = rsplice (trefs z x) ea rs := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold trefs «$table» tabSet stabSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind]
  cases ha : F.MODULE.TABLES[k]? with
  | none => simp [rsplice]
  | some a =>
    simp only
    cases hti : S.TABLES[a]? with
    | none => simp [hti, rsplice]
    | some ti =>
      have hlt : a < S.TABLES.length := (List.getElem?_eq_some_iff.mp hti).1
      simp [List.getElem?_set_self hlt]

theorem stabSet_other (S : store) (m : moduleinst) (x : idx) (ea : Nat) (rs : List ref) :
    (stabSet S m x ea rs).MEMS = S.MEMS ∧ (stabSet S m x ea rs).DATAS = S.DATAS ∧
    (stabSet S m x ea rs).ELEMS = S.ELEMS ∧ (stabSet S m x ea rs).GLOBALS = S.GLOBALS ∧
    (stabSet S m x ea rs).FUNCS = S.FUNCS := by
  unfold stabSet; split <;> (try split) <;> simp

@[simp] theorem mbytes_tabSet (z : state) (x x' : idx) (ea : Nat) (rs : List ref) :
    mbytes (tabSet z x ea rs) x' = mbytes z x' := by
  cases z with
  | «%;%» S F =>
  unfold tabSet mbytes «$mem»
  simp only [«$fof», «$frame», «$sof», «$store», (stabSet_other S F.MODULE x ea rs).1]

@[simp] theorem erefs_tabSet (z : state) (x y : idx) (ea : Nat) (rs : List ref) :
    erefs (tabSet z x ea rs) y = erefs z y := by
  cases z with
  | «%;%» S F =>
  unfold tabSet erefs «$elem»
  simp only [«$fof», «$frame», «$sof», «$store», (stabSet_other S F.MODULE x ea rs).2.2.1]

theorem tabSet_nil {z : state} {x : idx} {ea : Nat} (h : ea ≤ (trefs z x).length) : tabSet z x ea [] = z := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold trefs «$table» at h
  unfold tabSet stabSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h ⊢
  cases ha : F.MODULE.TABLES[k]? with
  | none => rfl
  | some a =>
    simp only [ha] at h ⊢
    cases hti : S.TABLES[a]? with
    | none => rfl
    | some ti =>
      simp only [hti] at h ⊢
      rw [rsplice_nil h]
      have hlt : a < S.TABLES.length := (List.getElem?_eq_some_iff.mp hti).1
      have hm : S.TABLES[a] = ti := by simpa [hlt] using hti
      have e : S.TABLES.set a { ti with REFS := ti.REFS } = S.TABLES := by
        rw [show ({ ti with REFS := ti.REFS } : tableinst) = ti from rfl, ← hm]; simp
      rw [e]

theorem tabSet_cons {z : state} {x : idx} {ea : Nat} {b : ref} {bs : List ref}
    (h : ea + 1 + bs.length ≤ (trefs z x).length) :
    tabSet (tabSet z x ea [b]) x (ea + 1) bs = tabSet z x ea (b :: bs) := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold trefs «$table» at h
  unfold tabSet stabSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h ⊢
  cases ha : F.MODULE.TABLES[k]? with
  | none => rfl
  | some a =>
    simp only [ha] at h ⊢
    cases hti : S.TABLES[a]? with
    | none => simp [hti]
    | some ti =>
      simp only [hti] at h ⊢
      have hlt : a < S.TABLES.length := (List.getElem?_eq_some_iff.mp hti).1
      simp [List.getElem?_set_self hlt, rsplice_cons h]

theorem tabSet_wf {z : state} {x : idx} {ea : Nat} {rs : List ref} (hz : state.wf z)
    (hr : ∀ r ∈ rs, ref.wf r) : state.wf (tabSet z x ea rs) := by
  cases z with
  | «%;%» S F =>
  cases hz with
  | «%;%» hS hF =>
  refine state.wf.«%;%» ?_ hF
  unfold stabSet
  split
  · split
    · rename_i ti hti
      cases S with
      | mk t g ms tb fs ds es ss as xs =>
      cases hS with
      | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      refine store.wf.mk h0 h1 h2 ?_ h4 h5 h6 h7 h8 h9
      intro m hm
      rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact h3 m hm
      · have hw := h3 ti (List.mem_of_getElem? hti)
        cases ti with
        | mk ty B =>
        cases hw with
        | mk hty hB =>
        refine tableinst.wf.mk hty ?_
        intro b hbm
        unfold rsplice at hbm
        split at hbm
        · simp only [List.mem_append] at hbm
          rcases hbm with (hbm | hbm) | hbm
          · exact hB b (List.mem_of_mem_take hbm)
          · exact hr b hbm
          · exact hB b (List.mem_of_mem_drop hbm)
        · exact hB b hbm
    · exact hS
  · exact hS

theorem with_table_eq {z : state} {x : idx} {i : Nat} {r : ref} (h : i < (trefs z x).length) :
    «$with_table» z x i r = some (tabSet z x i [r]) := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold trefs «$table» at h
  unfold «$with_table» tabSet stabSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h ⊢
  cases ha : F.MODULE.TABLES[k]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases hti : S.TABLES[a]? with
    | none => simp [hti] at h
    | some ti =>
      simp only [hti] at h ⊢
      simp [listModify, hti, rsplice_single h, List.getElem?_eq_getElem h]

theorem to_ref_inj {a b : ref} (h : ref.to_instr a = ref.to_instr b) : a = b := by
  cases a <;> cases b <;> simp_all [ref.to_instr]

theorem table_of_trefs {z : state} {x : idx} (h : 0 < (trefs z x).length) :
    ∃ t, «$table» z x = some t ∧ t.REFS = trefs z x := by
  unfold trefs at *
  cases ht : «$table» z x with
  | none => simp [ht] at h
  | some t => exact ⟨t, rfl, by simp⟩

theorem elem_of_erefs {z : state} {y : idx} {j : Nat} {r : ref} (h : (erefs z y)[j]? = some r) :
    ∃ e, «$elem» z y = some e ∧ e.REFS[j]? = some r := by
  unfold erefs at h
  cases he : «$elem» z y with
  | none => simp [he] at h
  | some e => exact ⟨e, rfl, by simpa [he] using h⟩

theorem erefs_wf {z : state} {y : idx} (hz : state.wf z) : ∀ r ∈ erefs z y, ref.wf r := by
  intro r hr
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
  obtain ⟨e, he, hej⟩ := elem_of_erefs hj
  cases hz with
  | «%;%» hs _ =>
    cases hs with
    | mk _ _ _ _ _ _ hes =>
      unfold «$elem» at he
      simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_right] at he
      obtain ⟨a, -, hea⟩ := he
      have hw := hes e (List.mem_of_getElem? hea)
      cases hw with
      | mk _ hrw => exact hrw r (List.mem_of_getElem? hej)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-! ## `table.set` -/

theorem base_table_set {z z' : state} {x : idx} {V2 l'' W Vp : List instr} {a : num_ .I32} {r : ref}
    (hV : Vp ++ [.CONST .I32 a, ref.to_instr r] = W ++ V2)
    (hb : BaseOf (.«TABLE.SET» x) (.«%;%» z (V2 ++ [.«TABLE.SET» x])) (.«%;%» z' l'')) :
    V2 = [.CONST .I32 a, ref.to_instr r] ∧
      ((l'' = [.TRAP] ∧ z' = z ∧ (trefs z x).length ≤ uval a) ∨
       (l'' = [] ∧ «$with_table» z x (uval a) r = some z')) := by
  change «Base.TABLE.SET» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«TABLE.SET» x]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
             obtain ⟨-, ha1, ha2⟩ := snoc2_inv hV
             cases hl
             try (injection ha1 with ha0 ha1; cases ha0; done))
  · cases ha1
    injection hc' with e3 e4; subst e3 e4
    refine ⟨by rw [ha2]; rfl, .inl ⟨rfl, rfl, ?_⟩⟩
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold trefs
    cases hm : «$table» z' x <;> simp [hm, bind, Option.bind, uval] at hh ⊢ <;> exact hh
  · cases ha1
    have hh : (_ : Option config) = some _ := ‹_›
    have hr : r = _ := to_ref_inj ha2
    subst hr
    refine ⟨rfl, .inr ?_⟩
    rw [← hc'] at hh
    simp [bind, Option.bind_eq_some_iff] at hh
    obtain ⟨s, h1, rfl, h2⟩ := hh
    exact ⟨h2, h1⟩

theorem wp_table_set {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {x : idx} {i : Nat} {r : ref} (hR : ∀ s s', R.keep s s')
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hi : i < 2 ^ 32) (hr : ref.wf r)
    (hx : idx.wf x) (hb : i < (trefs z x).length)
    (hk : WPK R Φ (tabSet z x i [r]) (vals.map val.to_instr ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), ref.to_instr r] ++ [.«TABLE.SET» x] ++ rest) := by
  have hiw := instr.wf.CONST (u32wf _ hi)
  have hrw := ref_instr_wf hr
  have hs : instr.wf (.«TABLE.SET» x) := instr.wf.«TABLE.SET» hx
  have hz' : state.wf (tabSet z x i [r]) := tabSet_wf hz (by simpa using hr)
  obtain ⟨t, ht, htr⟩ := table_of_trefs (z := z) (x := x) (by omega)
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by cases r <;> simp [AllVal, isValI, ref.to_instr]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, hiw, hrw]⟩) rfl (by simp) (by simp) hs hrest ?_ ?_
  · refine ⟨tabSet z x i [r], vals.map val.to_instr, ?_, hz', wfL_vals hvals⟩
    have hst : Step (.«%;%» z [.CONST .I32 (uN.«%» i), ref.to_instr r, .«TABLE.SET» x])
        (.«%;%» (tabSet z x i [r]) []) :=
      «Base.TABLE.SET.sound» (.«s_table.set-val_I32» (i := uN.«%» i) (ref' := r) (x := x)
        (by simp [with_table_eq hb, bind, Option.bind]) hz (u32wf _ hi) hr hx
        (by simp [ht, htr, bind, Option.bind, hb]))
    have := step_ctxt (is1 := []) hz hvals
      (by intro w hw; simp at hw
          rcases hw with rfl | rfl | rfl <;> assumption)
      (by simp) hz' (by simp) hst
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at this ⊢
    exact this
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, h⟩ := base_table_set hV hb'
    have hW : vals.map val.to_instr = W := List.append_cancel_right hV
    subst hW
    rcases h with ⟨-, -, hc⟩ | ⟨rfl, hw⟩
    · simp [uval] at hc; omega
    · simp only [uval] at hw
      rw [with_table_eq hb] at hw; cases hw
      exact ⟨.inr (hR _ _), by simpa using hk⟩

/-! ## `table.init` -/

theorem base_table_init {z z' : state} {x y : idx} {V2 l'' W Vp : List instr} {a b c : num_ .I32}
    (hV : Vp ++ [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c] = W ++ V2)
    (hb : BaseOf (.«TABLE.INIT» x y) (.«%;%» z (V2 ++ [.«TABLE.INIT» x y])) (.«%;%» z' l'')) :
    V2 = [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c] ∧ z' = z ∧
      ((l'' = [.TRAP] ∧ ((trefs z x).length < uval a + uval c ∨ (erefs z y).length < uval b + uval c)) ∨
       (uval c = 0 ∧ l'' = []) ∨
       (∃ k r, uval c = k + 1 ∧ (erefs z y)[uval b]? = some r ∧
         l'' = [.CONST .I32 a, ref.to_instr r, .«TABLE.SET» x, .CONST .I32 (uN.«%» (uval a + 1)),
           .CONST .I32 (uN.«%» (uval b + 1)), .CONST .I32 (uN.«%» k), .«TABLE.INIT» x y])) := by
  change «Base.TABLE.INIT» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«TABLE.INIT» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2)
             obtain ⟨-, ha1, ha2, ha3⟩ := snoc3_inv hV
             cases hl <;> cases ha1 <;> cases ha2 <;> cases ha3)
  all_goals (injection hc' with e3 e4; subst e3 e4)
  · refine ⟨rfl, rfl, .inl ⟨rfl, ?_⟩⟩
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold trefs erefs
    cases hm : «$table» z' x <;> cases hd : «$elem» z' y <;>
      simp [hm, hd, bind, Option.bind, uval] at hh ⊢ <;> omega
  · refine ⟨rfl, rfl, .inr (.inl ⟨by simpa [uval] using of_decide_eq_true ‹decide (_ = 0) = true›, rfl⟩)⟩
  · refine ⟨rfl, rfl, .inr (.inr ?_)⟩
    have hh : (_ : Option (List instr)) = some l'' := ‹_›
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hh
    destr; subst_vars
    have hk := ‹intToNat _ = some _›
    have hd := ‹«$elem» z' y = some _›
    have hbt := ‹(_ : eleminst).REFS[_]? = some _›
    exact ⟨_, _, succ_of_intToNat hk, by simp [erefs, hd]; exact hbt, rfl⟩

theorem not_else71_ti {z : state} {x y : idx} {i j : num_ .I32} {n : Nat}
    (h1 : uval i + n ≤ (trefs z x).length) (h2 : uval j + n ≤ (erefs z y).length) :
    ¬ «Step_read.else71» (.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«TABLE.INIT» x y]) := by
  intro h
  generalize hc : config.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«TABLE.INIT» x y] = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | skip)
  · subst e1
    injection e2 with e3 e2; injection e3 with _ e3; cases e3
    injection e2 with e4 e2; injection e4 with _ e4; cases e4
    injection e2 with e5 e2; injection e5 with _ e5
    injection e5 with e5; subst e5
    injection e2 with e6 _; injection e6 with e7 e8; subst e7 e8
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold trefs erefs at *
    cases i; cases j
    cases hm : «$table» z x <;> cases hd : «$elem» z y <;>
      simp [hm, hd, bind, Option.bind, uval] at hh h1 h2 <;> (try omega) <;> (rcases hh with hh | hh; exact absurd h1 (Nat.not_le.mpr hh); exact absurd h2 (Nat.not_le.mpr hh))
  · obtain ⟨h, -⟩ := List.cons.inj e2
    injection h with h'
    cases h' 

theorem not_else73_ti {z : state} {x y : idx} {i j : num_ .I32} {n : Nat}
    (h1 : uval i + n ≤ (trefs z x).length) (h2 : uval j + n ≤ (erefs z y).length) (hn : n ≠ 0) :
    ¬ «Step_read.else73» (.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«TABLE.INIT» x y]) := by
  intro h
  generalize hc : config.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«TABLE.INIT» x y] = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | skip)
  · subst e1
    injection e2 with e3 e2; injection e3 with _ e3; cases e3
    injection e2 with e4 e2; injection e4 with _ e4; cases e4
    injection e2 with e5 e2; injection e5 with _ e5
    injection e5 with e5; subst e5
    injection e2 with e6 _; injection e6 with e7 e8; subst e7 e8
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold trefs erefs at *
    cases i; cases j
    cases hm : «$table» z x <;> cases hd : «$elem» z y <;>
      simp [hm, hd, bind, Option.bind, uval] at hh h1 h2 <;> (try omega) <;> (rcases hh with hh | hh; exact absurd h1 (Nat.not_le.mpr hh); exact absurd h2 (Nat.not_le.mpr hh))
  · obtain ⟨h, -⟩ := List.cons.inj e2
    injection h with h'
    cases h'
  · subst e1
    injection e2 with e3 e2
    injection e2 with e4 e2
    injection e2 with e5 e2; injection e5 with _ e5
    injection e5 with e5; subst e5
    exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)
  · obtain ⟨h, -⟩ := List.cons.inj e2
    injection h with h'
    cases h'

theorem step_ti_zero {z : state} {x y : idx} {i j : Nat} (hz : state.wf z) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32)
    (hx : idx.wf x) (hy : idx.wf y) (h1 : i ≤ (trefs z x).length) (h2 : j ≤ (erefs z y).length) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» 0), .«TABLE.INIT» x y])
      (.«%;%» z []) := by
  refine «Base.TABLE.INIT.sound» (.«r_table.init-zero_I32» (by simp [uok32]) hz (u32wf _ hi) (u32wf _ hj) hx hy
    (not_else71_ti (by simpa [uval] using h1) (by simpa [uval] using h2)) (by decide) hz ?_ (by simp))
  intro v hv
  simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact instr.wf.CONST (u32wf _ hi)
  · exact instr.wf.CONST (u32wf _ hj)
  · exact instr.wf.CONST (u32wf _ (by decide))
  · exact instr.wf.«TABLE.INIT» hx hy


theorem step_ti_succ {z : state} {x y : idx} {i j k : Nat} {r : ref} (hz : state.wf z)
    (hi : i + k + 1 < 2 ^ 32) (hj : j + k + 1 < 2 ^ 32)
    (hx : idx.wf x) (hy : idx.wf y) (h1 : i + k + 1 ≤ (trefs z x).length) (h2 : j + k + 1 ≤ (erefs z y).length)
    (hr : (erefs z y)[j]? = some r) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» (k + 1)),
        .«TABLE.INIT» x y])
      (.«%;%» z [.CONST .I32 (uN.«%» i), ref.to_instr r, .«TABLE.SET» x,
        .CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)), .CONST .I32 (uN.«%» k), .«TABLE.INIT» x y]) := by
  have hrw : ref.wf r := erefs_wf hz r (List.mem_of_getElem? hr)
  obtain ⟨ei, he, hej⟩ := elem_of_erefs hr
  have hjl : j < ei.REFS.length := (List.getElem?_eq_some_iff.mp hej).1
  refine «Base.TABLE.INIT.sound» (.«r_table.init-succ_I32» ?_ (by simp [uok32 (show k + 1 < 2 ^ 32 by omega)])
    hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy ?_
    (not_else73_ti (by simp [uval]; omega) (by simp [uval]; omega) (by omega)) hz ?_ ?_)
  · have hi1 : i + 1 ≤ 4294967295 := by omega
    have hj1 : j + 1 ≤ 4294967295 := by omega
    have hk' : k ≤ 4294967295 := by omega
    simp [he, hej, bind, Option.bind, intToNat, uN.«%».ok?, hi1, hj1, hk']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
  · simp [he, bind, Option.bind, hjl]
  · intro v hv
    simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.«TABLE.INIT» hx hy
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact ref_instr_wf hrw
    · exact instr.wf.«TABLE.SET» hx
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.«TABLE.INIT» hx hy

theorem take_drop_succ' {α : Type} {d : List α} {j k : Nat} {b : α} (h : d[j]? = some b) :
    (d.drop j).take (k + 1) = b :: (d.drop (j + 1)).take k := by
  have hj : j < d.length := (List.getElem?_eq_some_iff.mp h).1
  have hb : d[j] = b := by simpa [hj] using h
  rw [List.drop_eq_getElem_cons hj, hb]; rfl

/-- **`table.init` 전체**: 경계 안이면 세그먼트의 `[j, j+n)`을 테이블 `[i, i+n)`에 덮어쓴 상태로 넘어간다 -/
theorem wp_table_init_run {R : Foot} {Φ : state → List instr → Prop} {x y : idx}
    (hR : ∀ s s', R.keep s s') (hx : idx.wf x) (hy : idx.wf y) :
    ∀ (n : Nat) {z : state} {vals : List val} {rest : List instr} {i j : Nat},
      state.wf z → (∀ v ∈ vals, val.wf v) → WfL rest →
      i + n < 2 ^ 32 → j + n < 2 ^ 32 → i + n ≤ (trefs z x).length → j + n ≤ (erefs z y).length →
      WPK R Φ (tabSet z x i (((erefs z y).drop j).take n)) (vals.map val.to_instr ++ rest) →
      WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)] ++
        [.«TABLE.INIT» x y] ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro z vals rest i j hz hvals hrest hi hj h1 h2 hk
    have hz0 : tabSet z x i (((erefs z y).drop j).take 0) = z := by simpa using tabSet_nil (by omega)
    rw [hz0] at hk
    refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST (u32wf _ (show i < 2 ^ 32 by omega)),
        instr.wf.CONST (u32wf _ (show j < 2 ^ 32 by omega)), instr.wf.CONST (u32wf _ (show 0 < 2 ^ 32 by decide))]⟩)
      rfl (by simp) (by simp) (instr.wf.«TABLE.INIT» hx hy) hrest ?_ ?_
    · refine ⟨_, vals.map val.to_instr, ?_, hz, wfL_vals hvals⟩
      have := step_ctxt (is1 := []) hz hvals
        (by intro w hw; simp at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact instr.wf.CONST (u32wf _ (show i < 2 ^ 32 by omega))
            · exact instr.wf.CONST (u32wf _ (show j < 2 ^ 32 by omega))
            · exact instr.wf.CONST (u32wf _ (by decide))
            · exact instr.wf.«TABLE.INIT» hx hy)
        (by simp) hz (by simp) (step_ti_zero hz (show i < 2 ^ 32 by omega) (show j < 2 ^ 32 by omega) hx hy
          (by omega) (by omega))
      simpa using this
    · intro W V2 z' l'' hV hb'
      obtain ⟨rfl, rfl, h⟩ := base_table_init hV hb'
      have hW : vals.map val.to_instr = W := List.append_cancel_right hV
      subst hW
      rcases h with ⟨rfl, hc⟩ | ⟨-, rfl⟩ | ⟨k, bt, hk0, -⟩
      · simp [uval] at hc; omega
      · exact ⟨keep_refl _, by simpa using hk⟩
      · simp [uval] at hk0
  | succ k ih =>
    intro z vals rest i j hz hvals hrest hi hj h1 h2 hk
    obtain ⟨bt, hbt⟩ : ∃ bt, (erefs z y)[j]? = some bt :=
      ⟨(erefs z y)[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hrw : ref.wf bt := erefs_wf hz bt (List.mem_of_getElem? hbt)
    have hwi : ∀ m, m < 2 ^ 32 → instr.wf (.CONST .I32 (uN.«%» m)) := fun m hm => instr.wf.CONST (u32wf _ hm)
    have hws : instr.wf (.«TABLE.SET» x) := instr.wf.«TABLE.SET» hx
    refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, hwi i (by omega), hwi j (by omega), hwi (k + 1) (by omega)]⟩)
      rfl (by simp) (by simp) (instr.wf.«TABLE.INIT» hx hy) hrest ?_ ?_
    · refine ⟨_, vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), ref.to_instr bt,
        .«TABLE.SET» x, .CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)),
        .CONST .I32 (uN.«%» k), .«TABLE.INIT» x y], ?_, hz, ?_⟩
      · have := step_ctxt (is1 := []) hz hvals
          (by intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hwi i (by omega)
              · exact hwi j (by omega)
              · exact hwi (k + 1) (by omega)
              · exact instr.wf.«TABLE.INIT» hx hy)
          (by simp) hz
          (by intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hwi i (by omega)
              · exact ref_instr_wf hrw
              · exact hws
              · exact hwi (i + 1) (by omega)
              · exact hwi (j + 1) (by omega)
              · exact hwi k (by omega)
              · exact instr.wf.«TABLE.INIT» hx hy)
          (step_ti_succ hz (by omega) (by omega) hx hy (by omega) (by omega) hbt)
        simpa using this
      · refine wfL_append.mpr ⟨wfL_vals hvals, ?_⟩
        simp [WfL, hwi i (by omega), ref_instr_wf hrw, hws, hwi (i + 1) (by omega),
          hwi (j + 1) (by omega), hwi k (by omega), instr.wf.«TABLE.INIT» hx hy]
    · intro W V2 z' l'' hV hb'
      obtain ⟨rfl, hzz, h⟩ := base_table_init hV hb'
      subst z'
      have hW : vals.map val.to_instr = W := List.append_cancel_right hV
      subst hW
      rcases h with ⟨rfl, hc⟩ | ⟨hc, -⟩ | ⟨k', bt', hk0, hbt', rfl⟩
      · simp [uval] at hc; omega
      · simp [uval] at hc
      · simp only [uval, Nat.add_right_cancel_iff] at hk0
        subst hk0
        simp only [uval] at hbt'; rw [hbt] at hbt'; cases hbt'
        refine ⟨.inr (hR _ _), ?_⟩
        have hz1 : state.wf (tabSet z x i [bt]) := tabSet_wf hz (by simpa using hrw)
        have hrest' : WfL ([.CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)), .CONST .I32 (uN.«%» k)] ++
            [.«TABLE.INIT» x y] ++ rest) := by
          simp [WfL, hwi (i + 1) (by omega), hwi (j + 1) (by omega), hwi k (by omega),
            instr.wf.«TABLE.INIT» hx hy]
          exact hrest
        have hk' : WPK R Φ (tabSet z x i [bt])
            (vals.map val.to_instr ++ ([.CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)),
              .CONST .I32 (uN.«%» k)] ++ [.«TABLE.INIT» x y] ++ rest)) := by
          have := ih hz1 hvals hrest (i := i + 1) (j := j + 1) (by omega) (by omega) (by simp; omega)
            (by rw [erefs_tabSet]; omega) (by
              rw [erefs_tabSet, tabSet_cons (by simp; omega), ← take_drop_succ' hbt]
              exact hk)
          simpa using this
        have key := wp_table_set hR hz hvals hrest' (by omega) hrw hx (by omega) hk'
        simp only [List.append_assoc, List.cons_append, List.nil_append] at key ⊢
        exact key

/-! ## `elem.drop` -/

/-- 원소 세그먼트 `y`를 비운 상태 -/
def selemDrop (S : store) (m : moduleinst) (y : idx) : store :=
  match m.ELEMS[y.1]? with
  | some a =>
    match S.ELEMS[a]? with
    | some e => { S with ELEMS := S.ELEMS.set a { e with REFS := [] } }
    | none => S
  | none => S

def elemDrop (z : state) (y : idx) : state :=
  match z with
  | .«%;%» S F => .«%;%» (selemDrop S F.MODULE y) F

theorem with_elem_eq {z : state} {y : idx} (h : («$elem» z y).isSome) :
    «$with_elem» z y [] = some (elemDrop z y) := by
  cases z with
  | «%;%» S F =>
  unfold «$elem» at h
  unfold «$with_elem» elemDrop selemDrop
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind] at h ⊢
  cases ha : F.MODULE.ELEMS[y.1]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases hd : S.ELEMS[a]? with
    | none => simp [hd] at h
    | some di => simp [listModify, hd]

theorem elemDrop_wf {z : state} {y : idx} (hz : state.wf z) : state.wf (elemDrop z y) := by
  cases z with
  | «%;%» S F =>
  cases hz with
  | «%;%» hS hF =>
  refine state.wf.«%;%» ?_ hF
  unfold selemDrop
  split
  · split
    · rename_i e he
      cases S with
      | mk t g ms tb fs ds es ss as xs =>
      cases hS with
      | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      refine store.wf.mk h0 h1 h2 h3 h4 h5 ?_ h7 h8 h9
      intro d hd
      rcases List.mem_or_eq_of_mem_set hd with hd | rfl
      · exact h6 d hd
      · have hw := h6 e (List.mem_of_getElem? he)
        cases hw with
        | mk ht _ => exact eleminst.wf.mk ht (by simp)
    · exact hS
  · exact hS

@[simp] theorem mbytes_elemDrop (z : state) (x y : idx) : mbytes (elemDrop z y) x = mbytes z x := by
  cases z with
  | «%;%» S F =>
  have e : (selemDrop S F.MODULE y).MEMS = S.MEMS := by unfold selemDrop; split <;> (try split) <;> rfl
  unfold elemDrop mbytes «$mem»; simp only [«$fof», «$frame», «$sof», «$store», e]

theorem selemDrop_get {S : store} {m : moduleinst} {y : idx} {b : Nat} (h : m.ELEMS[y.1]? ≠ some b) :
    (selemDrop S m y).ELEMS[b]? = S.ELEMS[b]? := by
  unfold selemDrop
  split
  · rename_i a ha
    split
    · have hab : a ≠ b := fun e => h (by rw [ha, e])
      simp [List.getElem?_set_ne hab]
    · rfl
  · rfl

theorem erefs_elemDrop_ne {S : store} {F : frame} {y y' : idx} (h : F.MODULE.ELEMS[y.1]? ≠ F.MODULE.ELEMS[y'.1]?) :
    erefs (elemDrop (.«%;%» S F) y) y' = erefs (.«%;%» S F) y' := by
  unfold elemDrop erefs «$elem»
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  cases hb : F.MODULE.ELEMS[y'.1]? with
  | none => rfl
  | some b => rw [hb] at h; simp only [selemDrop_get h]

theorem step_elem_drop {z : state} {y : idx} (hz : state.wf z) (hy : idx.wf y) (h : («$elem» z y).isSome) :
    Step (.«%;%» z [.«ELEM.DROP» y]) (.«%;%» (elemDrop z y) []) :=
  «Base.ELEM.DROP.sound» (.«s_elem.drop» (by simp [with_elem_eq h, bind, Option.bind]) hz hy)

theorem wp_elem_drop {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {y : idx} (hR : ∀ s s', R.keep s s')
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hy : idx.wf y) (h : («$elem» z y).isSome)
    (hk : WPK R Φ (elemDrop z y) (vals.map val.to_instr ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.«ELEM.DROP» y] ++ rest) := by
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) (instr.wf.«ELEM.DROP» hy) hrest ?_ ?_
  · refine ⟨elemDrop z y, vals.map val.to_instr, ?_, elemDrop_wf hz, wfL_vals hvals⟩
    have := step_ctxt (is1 := []) hz hvals (by intro w hw; simp at hw; subst hw; exact instr.wf.«ELEM.DROP» hy)
      (by simp) (elemDrop_wf hz) (by simp) (step_elem_drop hz hy h)
    simpa using this
  · intro W V2 z' l'' hV hb'
    change «Base.ELEM.DROP» _ _ at hb'
    generalize hc : config.«%;%» z (V2 ++ [instr.«ELEM.DROP» y]) = cf at hb'
    generalize hc' : config.«%;%» z' l'' = cf' at hb'
    cases hb'
    injection hc with e1 e2; subst e1
    have hV2 : V2 = [] := by
      have := congrArg List.length e2; simpa using this
    subst hV2
    simp at e2; subst e2
    simp only [List.append_nil] at hV; subst hV
    have hw : (_ : Option config) = some _ := ‹_›
    rw [with_elem_eq h] at hw
    simp [bind, Option.bind] at hw
    rw [← hw] at hc'; injection hc' with e3 e4; subst e3 e4
    exact ⟨.inr (hR _ _), by simpa using hk⟩

end

end Jeongbon.Rules
