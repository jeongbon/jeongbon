import Jeongbon.Rules.GcCopy

/-! # 조각에서 배열로: `array.init_data`, `array.init_elem`, `array.new_data`, `array.new_elem` (무신뢰, design.md 8.8) -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 바이트 조각이 배열에 놓이는 칸 -/
noncomputable def lfv : storagetype → List byte → fieldval
  | .I8, bs => .PACK .I8 (uN.«%» (ldv bs))
  | .I16, bs => .PACK .I16 (uN.«%» (ldv bs))
  | zt, bs => (lval zt bs).to_fieldval

theorem lfv_pack {zt : storagetype} {bs : List byte} (hn : numz zt = true) (hl : bs.length = zbn zt) (hb : ∀ b ∈ bs, bval b < 256) :
    «$packfield_» zt (lval zt bs) = some (lfv zt bs) := by
  have h := ldv_lt bs hb
  rw [hl] at h
  cases zt with
  | I8 => exact pack_i8.trans (by rw [Nat.mod_eq_of_lt (show ldv bs < 2 ^ 8 from h)]; rfl)
  | I16 => exact pack_i16.trans (by rw [Nat.mod_eq_of_lt (show ldv bs < 2 ^ 16 from h)]; rfl)
  | I32 => rfl
  | I64 => rfl
  | F32 => rfl
  | F64 => rfl
  | V128 => rfl
  | REF a b => cases hn
  | BOT => cases hn

/-- 바이트열을 칸 `n`개로 -/
noncomputable def dflds (zt : storagetype) (n : Nat) (bs : List byte) : List fieldval := (bsplit (zbn zt) n bs).map (lfv zt)
@[simp] theorem dflds_length (zt : storagetype) (n : Nat) (bs : List byte) : (dflds zt n bs).length = n := by
  unfold dflds; rw [List.length_map]
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [bsplit, ih]
theorem bsplit_get {w n : Nat} {bs : List byte} {k : Nat} (h : k < n) : (bsplit w n bs)[k]? = some ((bs.drop (k * w)).take w) := by
  induction n generalizing bs k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [bsplit]
    | succ k => simp only [bsplit, List.getElem?_cons_succ]; rw [ih (by omega), List.drop_drop]; congr 4; rw [Nat.add_mul]; omega
theorem dflds_get {zt : storagetype} {n : Nat} {bs : List byte} {k : Nat} (h : k < n) :
    (dflds zt n bs)[k]? = some (lfv zt ((bs.drop (k * zbn zt)).take (zbn zt))) := by
  unfold dflds; rw [List.getElem?_map, bsplit_get h]; rfl

theorem vi_wf {v : val} (h : val.wf v) : instr.wf v.to_instr := wfL_vals (vals := [v]) (by simpa using h) _ (by simp)

/-! ## 두 명령이 같이 쓰는 꼴 -/

theorem opt_dec {α : Type} {o : Option α} {a : α} {I : ∀ v, Decidable (a = v)} (h : (o >>= fun v => some (@decide (a = v) (I v))) = some true) : o = some a := by
  cases o with
  | none => cases h
  | some b => simp only [bind, Option.bind, Option.some.injEq] at h; rw [ofDec h]

abbrev sgI (p i j n : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)]
abbrev sgl (o : instr) (p i j n : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n), o]
abbrev sgS (o : instr) (x : idx) (p i j w k : Nat) (c : instr) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), c, .«ARRAY.SET» x,
    .«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + w)), .CONST .I32 (uN.«%» k), o]

theorem sgI_ops {p i j n : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (hn : n < 2 ^ 32) : AllVal (sgI p i j n) ∧ WfL (sgI p i j n) := by
  refine ⟨by simp [AllVal, isValI], ?_⟩
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf hi, ciwf hj, ciwf hn⟩
theorem sgl_wf {o : instr} {p i j n : Nat} (ho : instr.wf o) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (hn : n < 2 ^ 32) : WfL (sgl o p i j n) := by
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf hi, ciwf hj, ciwf hn, ho⟩
theorem sgS_wf {o c : instr} {x : idx} {p i j w k : Nat} (ho : instr.wf o) (hc : instr.wf c) (hx : idx.wf x) (hi : i + 1 < 2 ^ 32) (hj : j + w < 2 ^ 32)
    (hk : k < 2 ^ 32) : WfL (sgS o x p i j w k c) := by
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf (by omega), hc, .«ARRAY.SET» hx, .«REF.ARRAY_ADDR», ciwf hi, ciwf hj, ciwf hk, ho⟩

/-- 조각의 `k`번째 칸이 값 `vs k`이고, 명세의 한 걸음이 그 값을 쓰고 되풀이하면, 전체는 한 번의 덮어쓰기다 -/
theorem wp_seg_run {Φ : state → List instr → Prop} {F : frame} {o : instr} {x : idx} {p w : Nat} {mt : Option «mut»} {zt : storagetype} {len : Nat}
    {vs : Nat → val} {fv : Nat → fieldval} {I : store → Prop}
    (hR : ∀ s s', R.keep s s') (ht : ArrTy F.MODULE x mt zt) (hx : idx.wf x) (ho : instr.wf o)
    (o1 : isValI o = false) (o2 : o ≠ .TRAP) (o3 : o ≠ .THROW_REF) (o4 : ∀ S V, ∀ x ∈ fpI («$fof» (.«%;%» S F)) V o, R.acc x)
    (hvw : ∀ j, j + w ≤ len → val.wf (vs j)) (hvp : ∀ j, j + w ≤ len → «$packfield_» zt (vs j) = some (fv j))
    (hI : ∀ {S : store} {d : Nat} {bs : List fieldval}, I S → I (arrPut S p d bs))
    (hstep : ∀ {S : store} {i j n : Nat}, I S → state.wf (.«%;%» S F) → i + n < 2 ^ 32 → j + n * w < 2 ^ 32 →
      i + n ≤ (afields S p).length → j + n * w ≤ len →
      ∃ r, Step (.«%;%» (.«%;%» S F) (sgl o p i j n)) (.«%;%» (.«%;%» S F) r) ∧ WfL r)
    (hinv : ∀ {S : store} {i j n : Nat}, I S → state.wf (.«%;%» S F) → i + n < 2 ^ 32 → j + n * w < 2 ^ 32 → i + n ≤ (afields S p).length → j + n * w ≤ len →
      ∀ V2 z' l'', BaseOf o (.«%;%» (.«%;%» S F) (V2 ++ [o])) (.«%;%» z' l'') → V2.length = 4 ∧ sdepth l'' = 0 ∧ (V2 = sgI p i j n → z' = .«%;%» S F ∧
        ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ l'' = sgS o x p i j w k (vs j).to_instr)))) :
    ∀ (n : Nat) {S : store} {vals : List val} {rest : List instr} {i j : Nat},
      I S → state.wf (.«%;%» S F) → (∀ v ∈ vals, val.wf v) → WfL rest → i + n < 2 ^ 32 → j + n * w < 2 ^ 32 →
      i + n ≤ (afields S p).length → j + n * w ≤ len →
      WPK R Φ (.«%;%» (arrPut S p i ((List.range n).map fun k => fv (j + k * w))) F) (vals.map val.to_instr ++ rest) →
      WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ sgl o p i j n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro S vals rest i j hS hz hvals hrest hi hj h1 h2 hk
    rw [show (List.range 0).map (fun k => fv (j + k * w)) = [] from rfl, arrPut_nil (by omega)] at hk
    obtain ⟨a1, a2⟩ := sgI_ops (p := p) (i := i) (j := j) (n := 0) (by omega) (by omega) (by omega)
    refine wp_ops_v (ops := sgI p i j 0) hz hvals a1 a2 hrest o1 o2 o3 ho (hstep hS hz hi hj h1 h2) ?_ (o4 S)
    intro V2 z' l'' hb
    obtain ⟨h3, h5, h4⟩ := hinv hS hz hi hj h1 h2 V2 z' l'' hb
    refine ⟨h3, h5, fun he => ?_⟩
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨k', h, -⟩⟩ := h4 he
    · exact ⟨rfl, by simpa using hk⟩
    · omega
  | succ k ih =>
    intro S vals rest i j hS hz hvals hrest hi hj h1 h2 hk
    have hkw : (k + 1) * w = k * w + w := by rw [Nat.add_mul, Nat.one_mul]
    obtain ⟨a1, a2⟩ := sgI_ops (p := p) (i := i) (j := j) (n := k + 1) (by omega) (by omega) (by omega)
    refine wp_ops_v (ops := sgI p i j (k + 1)) hz hvals a1 a2 hrest o1 o2 o3 ho (hstep hS hz hi hj h1 h2) ?_ (o4 S)
    intro V2 z' l'' hb
    obtain ⟨h3, h5, h4⟩ := hinv hS hz hi hj h1 h2 V2 z' l'' hb
    refine ⟨h3, h5, fun he => ?_⟩
    obtain ⟨rfl, ⟨h, -⟩ | ⟨k', h, rfl⟩⟩ := h4 he
    · omega
    obtain rfl : k' = k := by omega
    refine ⟨rfl, ?_⟩
    refine arr_one (tl := sgl o p (i + 1) (j + w) k') hR ht (hvw j (by omega)) (hvp j (by omega)) (by omega) (by omega) hz hvals
      (wfL_append.mpr ⟨sgl_wf ho (by omega) (by omega) (by omega), hrest⟩) hx fun hz1 => ?_
    have := ih (vals := vals) (rest := rest) (i := i + 1) (j := j + w) (hI hS) hz1 hvals hrest (by omega) (by omega) (by rw [af_len]; omega) (by omega)
      (by
        rw [arrPut_cons (by simp; omega)]
        have e : fv j :: (List.range k').map (fun k => fv (j + w + k * w)) = (List.range (k' + 1)).map (fun k => fv (j + k * w)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.zero_mul, Nat.add_zero, List.cons.injEq, true_and]
          apply List.map_congr_left; intro a _
          simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]; congr 1; omega
        rw [e]; exact hk)
    simpa using this

set_option hygiene false in
macro "sg_split" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4, g5⟩ := e2
  injection g1 with g1; injection g2 with _ g2; injection g3 with _ g3; injection g4 with _ g4; injection g4 with g4
  subst g1 g2 g3 g4))

/-! ## `array.init_elem` -/

theorem not_ie230 {S : store} {F : frame} {x y : idx} {p i j n : Nat} (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (serefs S F.MODULE y).length) :
    ¬ «Step_read.else230» (.«%;%» (.«%;%» S F) (sgl (.«ARRAY.INIT_ELEM» x y) p i j n)) := by
  elseA (sgl (.«ARRAY.INIT_ELEM» x y) p i j n)
  all_goals (have g6 := e2.2.2.2.2; injection g6 with g6 g7; subst g6 g7; sg_split)
  · exact arr_bad h1 ‹_›
  · exact elem_bad h2 ‹_›
theorem not_ie231 {S : store} {F : frame} {x y : idx} {p i j n : Nat} (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (serefs S F.MODULE y).length)
    (hn : n ≠ 0) : ¬ «Step_read.else231» (.«%;%» (.«%;%» S F) (sgl (.«ARRAY.INIT_ELEM» x y) p i j n)) := by
  elseA (sgl (.«ARRAY.INIT_ELEM» x y) p i j n)
  all_goals (have g6 := e2.2.2.2.2; injection g6 with g6 g7; subst g6 g7; sg_split)
  · exact arr_bad h1 ‹_›
  · exact elem_bad h2 ‹_›
  · exact hn (ofDec ‹decide (_ = 0) = true›)

/-- 원소 조각의 `j`번째 -/
def eref (S : store) (m : moduleinst) (y : idx) (j : Nat) : ref := (serefs S m y)[j]?.getD .«REF.NULL_ADDR»
theorem eref_get {S : store} {m : moduleinst} {y : idx} {j : Nat} (h : j < (serefs S m y).length) : (serefs S m y)[j]? = some (eref S m y j) := by
  unfold eref; rw [List.getElem?_eq_getElem h]; rfl
theorem eref_elem {S : store} {F : frame} {y : idx} {j : Nat} (h : j < (serefs S F.MODULE y).length) :
    ∃ e, «$elem» (.«%;%» S F) y = some e ∧ e.REFS[j]? = some (eref S F.MODULE y j) ∧ j < e.REFS.length ∧ e.REFS = serefs S F.MODULE y := by
  have h' := eref_get h
  rw [← erefs_mk] at h'
  obtain ⟨e, he, hj⟩ := elem_of_erefs h'
  refine ⟨e, he, hj, (List.getElem?_eq_some_iff.mp hj).1, ?_⟩
  rw [← erefs_mk]; unfold erefs; rw [he]
theorem eref_wf {S : store} {F : frame} {y : idx} {j : Nat} (hz : state.wf (.«%;%» S F)) (h : j < (serefs S F.MODULE y).length) : ref.wf (eref S F.MODULE y j) := by
  have := eref_get h
  exact erefs_wf hz _ (by rw [erefs_mk]; exact List.mem_of_getElem? this)

theorem step_ie {S : store} {F : frame} {x y : idx} {p i j n : Nat} (hz : state.wf (.«%;%» S F)) (hx : idx.wf x) (hy : idx.wf y)
    (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32) (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (serefs S F.MODULE y).length) :
    ∃ r, Step (.«%;%» (.«%;%» S F) (sgl (.«ARRAY.INIT_ELEM» x y) p i j n)) (.«%;%» (.«%;%» S F) r) ∧ WfL r := by
  have ho : instr.wf (.«ARRAY.INIT_ELEM» x y) := .«ARRAY.INIT_ELEM» hx hy
  have hw := sgl_wf (p := p) ho (show i < 2 ^ 32 by omega) (show j < 2 ^ 32 by omega) (show n < 2 ^ 32 by omega)
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.ARRAY.INIT_ELEM.sound» (.«r_array.init_elem-zero» hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy (not_ie230 h1 h2)
      (mkDec rfl) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, he, hj', hjl, -⟩ := eref_elem (S := S) (F := F) (y := y) (j := j) (by omega)
    have hrw := eref_wf (S := S) (F := F) (y := y) (j := j) hz (by omega)
    have hr := sgS_wf (x := x) (p := p) (i := i) (j := j) (w := 1) (k := k) ho (ref_instr_wf hrw) hx (by omega) (by omega) (by omega)
    refine ⟨_, «Base.ARRAY.INIT_ELEM.sound» (.«r_array.init_elem-succ» (ref' := eref S F.MODULE y j) ?_ hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy hrw
      (not_ie231 h1 h2 (by omega)) (by simp only [he, bind, Option.bind, hjl, decide_true])
      (by simp only [he, hj', bind, Option.bind, decide_true]) hz hw hr), hr⟩
    simp only [bind, Option.bind, itn1, uok32 (show i + 1 < 2 ^ 32 by omega), uok32 (show j + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
    rfl

theorem ie_inv {S : store} {F : frame} {z' : state} {x y : idx} {V2 l'' : List instr} {p i j n : Nat} (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32)
    (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (serefs S F.MODULE y).length)
    (hb : BaseOf (.«ARRAY.INIT_ELEM» x y) (.«%;%» (.«%;%» S F) (V2 ++ [.«ARRAY.INIT_ELEM» x y])) (.«%;%» z' l'')) :
    V2.length = 4 ∧ sdepth l'' = 0 ∧ (V2 = sgI p i j n → z' = .«%;%» S F ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ l'' = sgS (.«ARRAY.INIT_ELEM» x y) x p i j 1 k (ref.to_val (eref S F.MODULE y j)).to_instr))) := by
  have hd := base_sdepth (i := .«ARRAY.INIT_ELEM» x y) rfl hb
  change «Base.ARRAY.INIT_ELEM» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S F) (V2 ++ [instr.«ARRAY.INIT_ELEM» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _, _] ++ [_] from e2); injection hl with hl hl2; subst hl hl2
             refine ⟨rfl, by simpa [sdepth] using hd, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  all_goals (simp only [sgI, List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3, g4⟩ := he
             injection g1 with g1; injection g2 with _ g2; injection g3 with _ g3; injection g4 with _ g4; injection g4 with g4; subst g1 g2 g3
             obtain rfl := g4.symm
             injection hc' with e3 e4; subst e3 e4)
  · exact (arr_bad h1 ‹_›).elim
  · exact (elem_bad h2 ‹_›).elim
  · exact ⟨rfl, .inl ⟨ofDec ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr ?_⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else231» _›
      exact .«array.init_elem-zero» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_ie230 h1 h2) (mkDec h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, ?_⟩
    have hi' : i + (k + 1) < 2 ^ 32 := hi
    have hj'' : j + (k + 1) < 2 ^ 32 := hj
    obtain ⟨e, he, hj', hjl, -⟩ := eref_elem (S := S) (F := F) (y := y) (j := j) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h2)
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hr := opt_dec (by assumption)
    simp only [he, hj', bind, Option.bind, Option.some.injEq] at hr
    subst hr
    simp only [bind, Option.bind, itn1, uok32 (show i + 1 < 2 ^ 32 by omega), uok32 (show j + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    rw [ref_to_val_instr]
    exact (Option.some.inj heq).symm

/-! ## `array.init_data` -/

/-- 자료 조각의 `j`번째부터 `w`바이트 -/
def dsl (S : store) (m : moduleinst) (y : idx) (j w : Nat) : List byte := ((sdbytes S m y).drop j).take w
theorem dsl_len {S : store} {m : moduleinst} {y : idx} {j w : Nat} (h : j + w ≤ (sdbytes S m y).length) : (dsl S m y j w).length = w := by
  unfold dsl; simp; omega
theorem dsl_lt {S : store} {F : frame} {y : idx} {j w : Nat} (hz : state.wf (.«%;%» S F)) : ∀ b ∈ dsl S F.MODULE y j w, bval b < 256 := fun b hb =>
  data_bytes_lt hz b (by rw [segBytes_mk]; exact List.mem_of_mem_drop (List.mem_of_mem_take hb))
theorem data_ex {S : store} {F : frame} {y : idx} (h : DataOk S F.MODULE y) :
    ∃ d, «$data» (.«%;%» S F) y = some d ∧ d.BYTES = sdbytes S F.MODULE y := by
  rw [data_mk]; unfold DataOk at h; unfold sdbytes
  cases hd : (F.MODULE.DATAS[uval y]? >>= fun a => S.DATAS[a]?) with
  | none => rw [hd] at h; cases h
  | some d => exact ⟨d, rfl, rfl⟩
theorem lsl_get {S : store} {m : moduleinst} {y : idx} {j w : Nat} (h : j + w ≤ (sdbytes S m y).length) :
    listSlice (sdbytes S m y) j w = some (dsl S m y j w) := by unfold listSlice dsl; rw [if_pos h]

theorem litI_dep {zt : storagetype} {c : lit_ zt} {i : instr} (h : litI zt c = some i) : sdepth [i] = 0 := by
  cases zt with
  | I32 => have h : some (instr.CONST .I32 c) = some i := h; injection h with h; subst h; simp [sdepth]
  | I64 => have h : some (instr.CONST .I64 c) = some i := h; injection h with h; subst h; simp [sdepth]
  | F32 => have h : some (instr.CONST .F32 c) = some i := h; injection h with h; subst h; simp [sdepth]
  | F64 => have h : some (instr.CONST .F64 c) = some i := h; injection h with h; subst h; simp [sdepth]
  | V128 => have h : some (instr.VCONST .V128 c) = some i := h; injection h with h; subst h; simp [sdepth]
  | I8 => have h : some (instr.CONST .I32 («$extend__» 8 32 .U c)) = some i := h; injection h with h; subst h; simp [sdepth]
  | I16 => have h : some (instr.CONST .I32 («$extend__» 16 32 .U c)) = some i := h; injection h with h; subst h; simp [sdepth]
  | REF a b => cases c
  | BOT => cases c

theorem id_dep {α : Type} {o1 : Option instr} {o2 : Option α} {A B : Option (num_ .I32)} {p : Nat} {x y : idx} {i i' : num_ .I32} {l : List instr}
    (h1 : ∀ i, o1 = some i → sdepth [i] = 0)
    (h : ((o1 >>= fun v15 => o2 >>= fun _ => (A >>= fun v10 => some (instr.CONST .I32 v10)) >>= fun v16 => (B >>= fun v14 => some (instr.CONST .I32 v14)) >>= fun v17 =>
      some [instr.«REF.ARRAY_ADDR» p, .CONST .I32 i, v15, .«ARRAY.SET» x, .«REF.ARRAY_ADDR» p, .CONST .I32 i', v16, v17, .«ARRAY.INIT_DATA» x y]) >>= fun v => some v) = some l) :
    sdepth l = 0 := by
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b =>
      cases A with
      | none => cases h
      | some c =>
        cases B with
        | none => cases h
        | some d =>
          simp only [bind, Option.bind, Option.some.injEq] at h; subst h
          apply sdepth_flat
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          refine ⟨?_, ?_, h1 a rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sdepth]

theorem not_id235 {S : store} {F : frame} {x y : idx} {p i j n : Nat} {mt : Option «mut»} {zt : storagetype} (ht : ArrTy F.MODULE x mt zt) (hn : numz zt = true)
    (h1 : i + n ≤ (afields S p).length) (h2 : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length) :
    ¬ «Step_read.else235» (.«%;%» (.«%;%» S F) (sgl (.«ARRAY.INIT_DATA» x y) p i j n)) := by
  obtain ⟨-, dt, hdt, hex⟩ := ht
  have e0 := type_mk (S := S) hdt
  elseA (sgl (.«ARRAY.INIT_DATA» x y) p i j n)
  all_goals (have g6 := e2.2.2.2.2; injection g6 with g6 g7; subst g6 g7; sg_split)
  · exact arr_bad h1 ‹_›
  · obtain rfl := arr_inv (‹∀ v9, _ = some v9 → Expand v9 _› _ e0) hex
    exact data_bad hn h2 ‹_›
theorem not_id236 {S : store} {F : frame} {x y : idx} {p i j n : Nat} {mt : Option «mut»} {zt : storagetype} (ht : ArrTy F.MODULE x mt zt) (hn : numz zt = true)
    (h1 : i + n ≤ (afields S p).length) (h2 : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length) (h0 : n ≠ 0) :
    ¬ «Step_read.else236» (.«%;%» (.«%;%» S F) (sgl (.«ARRAY.INIT_DATA» x y) p i j n)) := by
  obtain ⟨-, dt, hdt, hex⟩ := ht
  have e0 := type_mk (S := S) hdt
  elseA (sgl (.«ARRAY.INIT_DATA» x y) p i j n)
  all_goals (have g6 := e2.2.2.2.2; injection g6 with g6 g7; subst g6 g7; sg_split)
  · exact arr_bad h1 ‹_›
  · obtain rfl := arr_inv (‹∀ v9, _ = some v9 → Expand v9 _› _ e0) hex
    exact data_bad hn h2 ‹_›
  · exact h0 (ofDec ‹decide (_ = 0) = true›)

theorem step_id {S : store} {F : frame} {x y : idx} {p i j n : Nat} {mt : Option «mut»} {zt : storagetype} (ht : ArrTy F.MODULE x mt zt) (hnz : numz zt = true)
    (hz : state.wf (.«%;%» S F)) (hx : idx.wf x) (hy : idx.wf y) (hd : DataOk S F.MODULE y)
    (hi : i + n < 2 ^ 32) (hj : j + n * zbn zt < 2 ^ 32) (h1 : i + n ≤ (afields S p).length) (h2 : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length) :
    ∃ r, Step (.«%;%» (.«%;%» S F) (sgl (.«ARRAY.INIT_DATA» x y) p i j n)) (.«%;%» (.«%;%» S F) r) ∧ WfL r := by
  have ho : instr.wf (.«ARRAY.INIT_DATA» x y) := .«ARRAY.INIT_DATA» hx hy
  have hw := sgl_wf (p := p) ho (show i < 2 ^ 32 by omega) (show j < 2 ^ 32 by omega) (show n < 2 ^ 32 by omega)
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.ARRAY.INIT_DATA.sound» (.«r_array.init_data-zero» hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy (not_id235 ht hnz h1 h2)
      (mkDec rfl) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hkw : (k + 1) * zbn zt = k * zbn zt + zbn zt := by rw [Nat.add_mul, Nat.one_mul]
    have hne := not_id236 ht hnz h1 h2 (by omega)
    obtain ⟨hzt, dt, hdt, hex⟩ := ht
    have e0 := type_mk (S := S) hdt
    obtain ⟨d, hd1, hd2⟩ := data_ex hd
    have hsl : j + zbn zt ≤ (sdbytes S F.MODULE y).length := by omega
    have hl := dsl_len hsl
    obtain ⟨c, hc, hcb⟩ := lit_ex hnz hl (dsl_lt hz)
    have hr := sgS_wf (x := x) (p := p) (i := i) (j := j) (w := zbn zt) (k := k) ho (vi_wf (lval_wf hl (dsl_lt hz))) hx (by omega) (by omega) (by omega)
    refine ⟨_, «Base.ARRAY.INIT_DATA.sound» (.«r_array.init_data-num» (zt := zt) (c := c) («mut?» := mt) ?_ hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy hzt hc
      (mkDec (numz_iff.mp hnz)) hne (by rw [e0]; rfl) (fun d hd => by rw [e0] at hd; cases hd; exact hex) ?_ hz hw hr), hr⟩
    · have hli := (lit_inv hnz hc).1
      rw [hcb] at hli; unfold litI at hli; rw [hli]
      simp only [bind, Option.bind, zsize_lw hnz, rat_div8, ← Rat.natCast_add, rat_toNat, itn1, uok32 (show i + 1 < 2 ^ 32 by omega),
        uok32 (show j + zbn zt < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl
    · simp only [hd1, hd2, bind, Option.bind, zsize_lw hnz, rat_div8, rat_toNat, lsl_get hsl, hcb, decide_true]

theorem id_inv {S : store} {F : frame} {z' : state} {x y : idx} {V2 l'' : List instr} {p i j n : Nat} {mt : Option «mut»} {zt : storagetype}
    (ht : ArrTy F.MODULE x mt zt) (hnz : numz zt = true) (hd : DataOk S F.MODULE y)
    (hi : i + n < 2 ^ 32) (hj : j + n * zbn zt < 2 ^ 32) (h1 : i + n ≤ (afields S p).length) (h2 : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length)
    (hb : BaseOf (.«ARRAY.INIT_DATA» x y) (.«%;%» (.«%;%» S F) (V2 ++ [.«ARRAY.INIT_DATA» x y])) (.«%;%» z' l'')) :
    V2.length = 4 ∧ sdepth l'' = 0 ∧ (V2 = sgI p i j n → z' = .«%;%» S F ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ l'' = sgS (.«ARRAY.INIT_DATA» x y) x p i j (zbn zt) k (lval zt (dsl S F.MODULE y j (zbn zt))).to_instr))) := by
  have ht0 := ht
  obtain ⟨hzt, dt, hdt, hex⟩ := ht
  have e0 := type_mk (S := S) hdt
  change «Base.ARRAY.INIT_DATA» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S F) (V2 ++ [instr.«ARRAY.INIT_DATA» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _, _] ++ [_] from e2); injection hl with hl hl2; subst hl hl2
             injection hc' with e3 e4; subst e3 e4
             refine ⟨rfl, ?_, fun he => ?_⟩
             · first | exact sdepth_nil | (simp [sdepth]; done) | exact id_dep (fun _ h => litI_dep h) (by assumption)
             first | (injection he with he; cases he; done) | skip)
  all_goals (simp only [sgI, List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3, g4⟩ := he
             injection g1 with g1; injection g2 with _ g2; injection g3 with _ g3; injection g4 with _ g4; injection g4 with g4; subst g1 g2 g3
             obtain rfl := g4.symm)
  · exact (arr_bad h1 ‹_›).elim
  · obtain rfl := arr_inv (‹∀ v9, _ = some v9 → Expand v9 _› _ e0) hex
    exact (data_bad hnz h2 ‹_›).elim
  · exact ⟨rfl, .inl ⟨ofDec ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr ?_⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else236» _›
      exact .«array.init_data-zero» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_id235 ht0 hnz h1 h2) (mkDec h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, ?_⟩
    have hkw : (k + 1) * zbn zt = k * zbn zt + zbn zt := by rw [Nat.add_mul, Nat.one_mul]
    have hi' : i + (k + 1) < 2 ^ 32 := hi
    have hj' : j + (k * zbn zt + zbn zt) < 2 ^ 32 := by rw [← hkw]; exact hj
    have h2' : j + (k * zbn zt + zbn zt) ≤ (sdbytes S F.MODULE y).length := by rw [← hkw]; exact h2
    have hsl' : j + zbn zt ≤ (sdbytes S F.MODULE y).length := by omega
    obtain rfl := arr_inv hex (‹∀ v9, _ = some v9 → Expand v9 _› _ e0)
    obtain ⟨d, hd1, hd2⟩ := data_ex hd
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hcb := opt_dec (by assumption)
    simp only [hd1, hd2, bind, Option.bind, zsize_lw hnz, rat_div8, rat_toNat, lsl_get hsl', Option.some.injEq] at hcb
    have hli := (lit_inv hnz (by assumption)).1
    rw [← hcb] at hli; unfold litI at hli; rw [hli] at heq
    simp only [bind, Option.bind, zsize_lw hnz, rat_div8, ← Rat.natCast_add, rat_toNat, itn1, uok32 (show i + 1 < 2 ^ 32 by omega),
      uok32 (show j + zbn zt < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm

/-! ## 앞의 두 명령의 규칙 -/

/-- 원소 조각의 참조들을 칸으로 -/
def eflds (rs : List ref) : List fieldval := rs.map fun r => (ref.to_val r).to_fieldval
@[simp] theorem eflds_length (rs : List ref) : (eflds rs).length = rs.length := by simp [eflds]

theorem arrPut_other {S : store} {p d : Nat} {bs : List fieldval} : (arrPut S p d bs).ELEMS = S.ELEMS ∧ (arrPut S p d bs).DATAS = S.DATAS := by
  unfold arrPut; split <;> exact ⟨rfl, rfl⟩

/-- 두 명령의 마무리: 되풀이 정리를 스택 전체의 규칙으로 옮긴다 -/
theorem seg_fin {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {o : instr} {p i j n : Nat} {ai : arrayinst} {bs : List fieldval}
    (hops : V.drop (V.length - 4) = sgI p i j n) (ha : S.ARRAYS[p]? = some ai) (hbs : ∀ f ∈ bs, fieldval.wf f)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V)
    (hrun : ∀ vals : List val, (∀ v ∈ vals, val.wf v) → WPK R Φ (.«%;%» (arrPut S p i bs) F) (vals.map val.to_instr ++ rest) →
      WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ sgl o p i j n ++ rest))
    (hk : (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i bs⟩)[p]? = some ⟨ai.TYPE, rsplice ai.FIELDS i bs⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i bs⟩) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i bs⟩) S.EXNS) F) (V.take (V.length - 4) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [o] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 4))
  rw [e2] at e hk; rw [e]
  have hz1 := arrPut_wf (p := p) (d := i) (bs := bs) hz hbs
  rw [arrPut_get ha] at hz1
  have := hrun vals hvals (by rw [arrPut_get ha]; exact hk (get_set_same ha) hz1)
  simpa using this

theorem range_slice {α β : Type} {f : Nat → β} {g : α → β} {l : List α} {j n : Nat} (h : j + n ≤ l.length)
    (hf : ∀ k (hk : j + k < l.length), k < n → f k = g l[j + k]) : (List.range n).map f = ((l.drop j).take n).map g := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    exact hf k (by omega) h1

theorem arrPut_serefs {S : store} {p d : Nat} {bs : List fieldval} {m : moduleinst} {y : idx} : serefs (arrPut S p d bs) m y = serefs S m y := by
  unfold serefs; rw [arrPut_other.1]
theorem arrPut_sdbytes {S : store} {p d : Nat} {bs : List fieldval} {m : moduleinst} {y : idx} : sdbytes (arrPut S p d bs) m y = sdbytes S m y := by
  unfold sdbytes; rw [arrPut_other.2]
theorem arrPut_dataOk {S : store} {p d : Nat} {bs : List fieldval} {m : moduleinst} {y : idx} : DataOk (arrPut S p d bs) m y ↔ DataOk S m y := by
  unfold DataOk; rw [arrPut_other.2]

theorem wp_array_init_elem_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {p i j n : Nat}
    {ai : arrayinst} {mt : Option «mut»} {a : Option null} {b : heaptype}
    (ht : ArrTy F.MODULE x mt (.REF a b)) (hops : V.drop (V.length - 4) = sgI p i j n)
    (ha : S.ARRAYS[p]? = some ai) (h1 : i + n ≤ ai.FIELDS.length) (h2 : j + n ≤ (serefs S F.MODULE y).length)
    (h3 : i + n < 2 ^ 32) (h4 : j + n < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hk : (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (eflds (((serefs S F.MODULE y).drop j).take n))⟩)[p]? = some ⟨ai.TYPE, rsplice ai.FIELDS i (eflds (((serefs S F.MODULE y).drop j).take n))⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (eflds (((serefs S F.MODULE y).drop j).take n))⟩) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (eflds (((serefs S F.MODULE y).drop j).take n))⟩) S.EXNS) F) (V.take (V.length - 4) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.INIT_ELEM» x y] ++ rest) := by
  have hrw : ∀ j, j < (serefs S F.MODULE y).length → ref.wf (eref S F.MODULE y j) := fun j hj => eref_wf hz hj
  refine seg_fin hops ha ?_ hz hVa hV (fun vals hvals hk' => ?_) hk
  · intro f hf
    unfold eflds at hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    have hr' := erefs_wf hz r (by rw [erefs_mk]; exact List.mem_of_mem_drop (List.mem_of_mem_take hr))
    exact pack_wf (zt := .REF a b) (ref_val_wf hr') rfl
  · refine wp_seg_run (o := .«ARRAY.INIT_ELEM» x y) (w := 1) (len := (serefs S F.MODULE y).length) (vs := fun j => ref.to_val (eref S F.MODULE y j))
      (fv := fun j => (ref.to_val (eref S F.MODULE y j)).to_fieldval) (I := fun S' => serefs S' F.MODULE y = serefs S F.MODULE y) hR ht hx (.«ARRAY.INIT_ELEM» hx hy) rfl (by simp) (by simp)
      (fun S V => by fp_none) (fun j hj => ref_val_wf (hrw j (by omega))) (fun j _ => rfl) (fun h => by rw [arrPut_serefs]; exact h) ?_ ?_ n rfl hz hvals hrest h3 (by omega)
      (by rw [af_get ha]; exact h1) (by omega) ?_
    · intro S' i j n hS hz hi hj h1 h2
      rw [Nat.mul_one] at hj h2; rw [← hS] at h2
      exact step_ie hz hx hy hi hj h1 h2
    · intro S' i j n hS hz hi hj h1 h2 V2 z' l'' hb
      rw [Nat.mul_one] at hj h2; rw [← hS] at h2
      have := ie_inv hi hj h1 h2 hb
      unfold eref at this ⊢; rw [hS] at this; exact this
    · rw [range_slice (l := serefs S F.MODULE y) (j := j) (g := fun r => (ref.to_val r).to_fieldval) h2 (fun k hk _ => by
        unfold eref; rw [Nat.mul_one, List.getElem?_eq_getElem hk]; rfl)]
      exact hk'

theorem dflds_slice {S : store} {m : moduleinst} {y : idx} {zt : storagetype} {j n : Nat} :
    (List.range n).map (fun k => lfv zt (dsl S m y (j + k * zbn zt) (zbn zt))) = dflds zt n (dsl S m y j (n * zbn zt)) := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < n
  · have e : k * zbn zt + zbn zt ≤ n * zbn zt := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    rw [dflds_get hk, List.getElem?_map, List.getElem?_range hk]
    unfold dsl
    simp only [Option.map_some, Option.some.injEq]
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem dflds_wf {zt : storagetype} {n : Nat} {bs : List byte} (hnz : numz zt = true) (hl : bs.length = n * zbn zt) (hb : ∀ b ∈ bs, bval b < 256) :
    ∀ f ∈ dflds zt n bs, fieldval.wf f := by
  intro f hf
  unfold dflds at hf
  obtain ⟨l, h1, rfl⟩ := List.mem_map.mp hf
  obtain ⟨h2, h3⟩ := (bsplit_props hl).2.2 l h1
  have hb' : ∀ b ∈ l, bval b < 256 := fun b hb'' => hb b (h3 b hb'')
  exact pack_wf (lval_wf h2 hb') (lfv_pack hnz h2 hb')

theorem wp_array_init_data_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {p i j n : Nat}
    {ai : arrayinst} {mt : Option «mut»} {zt : storagetype}
    (ht : ArrTy F.MODULE x mt zt) (hnz : numz zt = true) (hops : V.drop (V.length - 4) = sgI p i j n)
    (ha : S.ARRAYS[p]? = some ai) (hd : DataOk S F.MODULE y) (h1 : i + n ≤ ai.FIELDS.length) (h2 : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length)
    (h3 : i + n < 2 ^ 32) (h4 : j + n * zbn zt < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hk : (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (dflds zt n (dsl S F.MODULE y j (n * zbn zt)))⟩)[p]? = some ⟨ai.TYPE, rsplice ai.FIELDS i (dflds zt n (dsl S F.MODULE y j (n * zbn zt)))⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (dflds zt n (dsl S F.MODULE y j (n * zbn zt)))⟩) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (dflds zt n (dsl S F.MODULE y j (n * zbn zt)))⟩) S.EXNS) F) (V.take (V.length - 4) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.INIT_DATA» x y] ++ rest) := by
  refine seg_fin hops ha (dflds_wf hnz (dsl_len h2) (dsl_lt hz)) hz hVa hV (fun vals hvals hk' => ?_) hk
  refine wp_seg_run (o := .«ARRAY.INIT_DATA» x y) (w := zbn zt) (len := (sdbytes S F.MODULE y).length) (vs := fun j => lval zt (dsl S F.MODULE y j (zbn zt)))
    (fv := fun j => lfv zt (dsl S F.MODULE y j (zbn zt))) (I := fun S' => sdbytes S' F.MODULE y = sdbytes S F.MODULE y ∧ DataOk S' F.MODULE y) hR ht hx (.«ARRAY.INIT_DATA» hx hy) rfl (by simp) (by simp)
    (fun S V => by fp_none) (fun j hj => lval_wf (dsl_len hj) (dsl_lt hz)) (fun j hj => lfv_pack hnz (dsl_len hj) (dsl_lt hz))
    (fun h => ⟨by rw [arrPut_sdbytes]; exact h.1, arrPut_dataOk.mpr h.2⟩) ?_ ?_ n ⟨rfl, hd⟩ hz hvals hrest h3 h4 (by rw [af_get ha]; exact h1) h2 ?_
  · intro S' i j n hS hz hi hj h1 h2
    rw [← hS.1] at h2
    exact step_id ht hnz hz hx hy hS.2 hi hj h1 h2
  · intro S' i j n hS hz hi hj h1 h2 V2 z' l'' hb
    rw [← hS.1] at h2
    have := id_inv ht hnz hS.2 hi hj h1 h2 hb
    unfold dsl at this ⊢; rw [hS.1] at this; exact this
  · rw [dflds_slice]; exact hk'

/-! ## `array.new_data`, `array.new_elem` -/

theorem opt_dec' {α : Type} {P : Prop} {ip : Decidable P} {o : Option α} {a : α} {I : ∀ v, Decidable (a = v)}
    (h : ((if P then some () else none) >>= fun _ => o >>= fun v => some (@decide (a = v) (I v))) = some true) : P ∧ o = some a := by
  by_cases hP : P
  · rw [if_pos hP] at h; exact ⟨hP, opt_dec h⟩
  · rw [if_neg hP] at h; cases h
theorem if_bind {α : Type} {P : Prop} {ip : Decidable P} {o : Option α} {a : α}
    (h : ((if P then some () else none) >>= fun _ => o) = some a) : P ∧ o = some a := by
  by_cases hP : P
  · rw [if_pos hP] at h; exact ⟨hP, h⟩
  · rw [if_neg hP] at h; cases h
theorem two_dec {α : Type} {o1 o2 : Option α} {I : ∀ a b : α, Decidable (a = b)}
    (h : (o1 >>= fun a => o2 >>= fun b => some (@decide (a = b) (I a b))) = some true) : ∃ a, o1 = some a ∧ o2 = some a := by
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b => simp only [bind, Option.bind, Option.some.injEq] at h; exact ⟨a, rfl, by rw [ofDec h]⟩

abbrev n2I (i n : Nat) : List instr := [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» n)]
theorem n2I_ops {i n : Nat} (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) : AllVal (n2I i n) ∧ WfL (n2I i n) := by
  refine ⟨by simp [AllVal, isValI], ?_⟩
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ciwf hi, ciwf hn⟩

theorem lits_ex {zt : storagetype} (hnz : numz zt = true) : ∀ {ls : List (List byte)}, (∀ l ∈ ls, l.length = zbn zt ∧ ∀ b ∈ l, bval b < 256) →
    ∃ cs : List (lit_ zt), (∀ c ∈ cs, lit_.wf zt c) ∧ cs.map («$zbytes_» zt) = ls
  | [], _ => ⟨[], by simp, rfl⟩
  | l :: ls, h => by
    obtain ⟨c, h1, h2⟩ := lit_ex hnz (h l (by simp)).1 (h l (by simp)).2
    obtain ⟨cs, h3, h4⟩ := lits_ex hnz (ls := ls) (fun l' hl => h l' (by simp [hl]))
    exact ⟨c :: cs, by simpa using ⟨h1, h3⟩, by rw [List.map_cons, h2, h4]⟩
theorem lits_mapM {zt : storagetype} (hnz : numz zt = true) : ∀ {cs : List (lit_ zt)}, (∀ c ∈ cs, lit_.wf zt c) →
    cs.mapM (fun c => litI zt c) = some (((cs.map («$zbytes_» zt)).map (lval zt)).map val.to_instr)
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.mapM_cons, (lit_inv hnz (h c (by simp))).1, lits_mapM hnz (fun c' hc => h c' (by simp [hc]))]; rfl
theorem lits_dep {zt : storagetype} : ∀ {cs : List (lit_ zt)} {l : List instr}, cs.mapM (fun c => litI zt c) = some l → sdepth l = 0
  | [], l, h => by cases h; exact sdepth_nil
  | c :: cs, l, h => by
    rw [List.mapM_cons] at h
    cases h1 : litI zt c with
    | none => rw [h1] at h; cases h
    | some a =>
      cases h2 : cs.mapM (fun c => litI zt c) with
      | none => rw [h1, h2] at h; cases h
      | some b =>
        rw [h1, h2] at h; cases h
        rw [sdepth_cons, litI_dep h1, lits_dep h2]; rfl
theorem nd_dep {zt : storagetype} {cs : List (lit_ zt)} {n : Nat} {i : instr} {α : Type} {o : Option α} {l : List instr} (hi : sdepth [i] = 0)
    (h : (((((cs.mapM fun c => litI zt c) >>= fun v4 => (if v4.length = n then some () else none) >>= fun _ => some v4) >>= fun v5 => some v5) >>= fun v6 =>
      o >>= fun _ => some (List.append v6 [i])) >>= fun v7 => some v7) = some l) : sdepth l = 0 := by
  cases h1 : cs.mapM (fun c => litI zt c) with
  | none => rw [h1] at h; cases h
  | some v =>
    rw [h1] at h
    by_cases hn : v.length = n
    · cases o with
      | none => simp [hn, bind, Option.bind] at h
      | some b =>
        simp only [hn, if_true, bind, Option.bind, Option.some.injEq] at h; subst h
        show sdepth (v ++ [i]) = 0
        rw [sdepth_append, lits_dep h1, hi]; rfl
    · simp [hn, bind, Option.bind] at h

theorem step_nd {S : store} {F : frame} {x y : idx} {i n : Nat} {mt : Option «mut»} {zt : storagetype} (ht : ArrTy F.MODULE x mt zt) (hnz : numz zt = true)
    (hz : state.wf (.«%;%» S F)) (hx : idx.wf x) (hy : idx.wf y) (hd : DataOk S F.MODULE y) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32)
    (h2 : i + n * zbn zt ≤ (sdbytes S F.MODULE y).length) :
    ∃ r, Step (.«%;%» (.«%;%» S F) (n2I i n ++ [.«ARRAY.NEW_DATA» x y])) (.«%;%» (.«%;%» S F) r) ∧ WfL r := by
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 hn]; rfl
  obtain ⟨hzt, dt, hdt, hex⟩ := ht
  have e0 := type_mk (S := S) hdt
  obtain ⟨d, hd1, hd2⟩ := data_ex hd
  obtain ⟨b1, b2, b3⟩ := bsplit_props (w := zbn zt) (n := n) (dsl_len h2)
  have hlt := dsl_lt (F := F) (y := y) (j := i) (w := n * zbn zt) hz
  have hb : ∀ l ∈ bsplit (zbn zt) n (dsl S F.MODULE y i (n * zbn zt)), l.length = zbn zt ∧ ∀ b ∈ l, bval b < 256 :=
    fun l hl => ⟨(b3 l hl).1, fun b hb => hlt b ((b3 l hl).2 b hb)⟩
  obtain ⟨cs, h3, h4⟩ := lits_ex hnz hb
  have hm := lits_mapM hnz h3
  rw [h4] at hm
  have hw : WfL (n2I i n ++ [instr.«ARRAY.NEW_DATA» x y]) := wfL_append.mpr ⟨(n2I_ops hi hn).2, wfL_one (.«ARRAY.NEW_DATA» hx hy)⟩
  have hr : WfL (((bsplit (zbn zt) n (dsl S F.MODULE y i (n * zbn zt))).map (lval zt)).map val.to_instr ++ [instr.«ARRAY.NEW_FIXED» x (uN.«%» n)]) :=
    wfL_append.mpr ⟨wfL_vals (fun v hv => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      exact lval_wf (hb l hl).1 (hb l hl).2), wfL_one (.«ARRAY.NEW_FIXED» hx (u32wf _ hn))⟩
  have hne : n * (8 * zbn zt) = 8 * (n * zbn zt) := by rw [Nat.mul_left_comm]
  refine ⟨_, «Base.ARRAY.NEW_DATA.sound» (.«r_array.new_data-num» (zt := zt) («c*» := cs) («mut?» := mt) ?_ hok hz (u32wf _ hi) hx hy hzt h3
    (fun _ _ => mkDec (numz_iff.mp hnz)) (by rw [e0]; rfl) (fun d hd => by rw [e0] at hd; cases hd; exact hex) ?_ hz hw hr), hr⟩
  · unfold litI at hm; rw [hm]
    simp only [bind, Option.bind, List.length_map, b1, if_true, uok32 hn]
    rfl
  · rw [show List.map (fun c => «$zbytes_» zt c) cs = _ from h4]
    simp only [hd1, hd2, bind, Option.bind, zsize_lw hnz, hne, rat_div8, rat_toNat, lsl_get h2, b1, if_true,
      concatn_ok (fun l hl => (hb l hl).1), b2, decide_true]

theorem nd_inv {S : store} {F : frame} {z' : state} {x y : idx} {V2 l'' : List instr} {i n : Nat} {mt : Option «mut»} {zt : storagetype}
    (ht : ArrTy F.MODULE x mt zt) (hnz : numz zt = true) (hd : DataOk S F.MODULE y) (hn : n < 2 ^ 32)
    (h2 : i + n * zbn zt ≤ (sdbytes S F.MODULE y).length)
    (hb : BaseOf (.«ARRAY.NEW_DATA» x y) (.«%;%» (.«%;%» S F) (V2 ++ [.«ARRAY.NEW_DATA» x y])) (.«%;%» z' l'')) :
    V2.length = 2 ∧ sdepth l'' = 0 ∧ (V2 = n2I i n → z' = .«%;%» S F ∧
      l'' = ((bsplit (zbn zt) n (dsl S F.MODULE y i (n * zbn zt))).map (lval zt)).map val.to_instr ++ [instr.«ARRAY.NEW_FIXED» x (uN.«%» n)]) := by
  obtain ⟨hzt, dt, hdt, hex⟩ := ht
  have e0 := type_mk (S := S) hdt
  change «Base.ARRAY.NEW_DATA» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S F) (V2 ++ [instr.«ARRAY.NEW_DATA» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2); injection hl with hl hl2; subst hl hl2
             injection hc' with e3 e4; subst e3 e4
             refine ⟨rfl, ?_, fun he => ?_⟩
             · first | (simp [sdepth]; done) | (refine nd_dep ?_ (by assumption); simp [sdepth])
             simp only [n2I, List.cons.injEq, and_true] at he
             obtain ⟨g2, g4⟩ := he
             injection g2 with _ g2; injection g4 with _ g4; injection g4 with g4; subst g2
             obtain rfl := g4.symm)
  · obtain rfl := arr_inv hex (‹∀ v9, _ = some v9 → Expand v9 _› _ e0)
    exact (data_bad hnz h2 ‹_›).elim
  · refine ⟨rfl, ?_⟩
    obtain rfl := arr_inv hex (‹∀ v9, _ = some v9 → Expand v9 _› _ e0)
    obtain ⟨d, hd1, hd2⟩ := data_ex hd
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    obtain ⟨bs, hs1, hs2⟩ := two_dec (by assumption)
    have hcs := ‹∀ v1 ∈ _, lit_.wf zt v1›
    have hl : ∀ l ∈ List.map (fun c => «$zbytes_» zt c) _, l.length = zbn zt := fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl; exact (lit_inv hnz (hcs c hc)).2
    have hne : n * (8 * zbn zt) = 8 * (n * zbn zt) := by rw [Nat.mul_left_comm]
    simp only [hd1, hd2, bind, Option.bind, zsize_lw hnz, hne, rat_div8, rat_toNat, lsl_get h2, Option.some.injEq] at hs2
    subst hs2
    obtain ⟨hlen, hs1⟩ := if_bind hs1
    simp only [bind, Option.bind, zsize_lw hnz, rat_div8, rat_toNat, concatn_ok hl, Option.some.injEq] at hs1
    have h6 := bsplit_flatten hl
    rw [hlen, hs1] at h6
    have hm := lits_mapM hnz hcs
    unfold litI at hm; rw [hm] at heq
    rw [h6]
    rw [List.length_map] at hlen
    simp only [bind, Option.bind, List.length_map, hlen, if_true, uok32 hn] at heq
    exact (Option.some.inj heq).symm

theorem mapM_some' {α β γ : Type} {f : α → β} {p : β → Option γ} {q : α → γ} : ∀ {l : List α}, (∀ a ∈ l, p (f a) = some (q a)) → (l.map f).mapM p = some (l.map q)
  | [], _ => rfl
  | a :: l, h => by rw [List.map_cons, List.mapM_cons, h a (by simp), mapM_some' (fun b hb => h b (by simp [hb]))]; rfl

theorem wp_array_new_data_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {i n : Nat}
    {mt : Option «mut»} {zt : storagetype}
    (ht : ArrTy F.MODULE x mt zt) (hnz : numz zt = true) (hops : V.drop (V.length - 2) = n2I i n)
    (hd : DataOk S F.MODULE y) (h2 : i + n * zbn zt ≤ (sdbytes S F.MODULE y).length) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hk : ∀ a dt, a = S.ARRAYS.length → (S.ARRAYS ++ [⟨dt, dflds zt n (dsl S F.MODULE y i (n * zbn zt))⟩])[a]? = some ⟨dt, dflds zt n (dsl S F.MODULE y i (n * zbn zt))⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, dflds zt n (dsl S F.MODULE y i (n * zbn zt))⟩]) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, dflds zt n (dsl S F.MODULE y i (n * zbn zt))⟩]) S.EXNS) F) (V.take (V.length - 2) ++ [.«REF.ARRAY_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.NEW_DATA» x y] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 2))
  rw [e2] at e hk; rw [e]
  obtain ⟨o1, o2⟩ := n2I_ops hi hn
  have := wp_ops_v (R := R) (Φ := Φ) (ops := n2I i n) (i := .«ARRAY.NEW_DATA» x y) (rest := rest) hz hvals o1 o2 hrest rfl (by simp) (by simp)
    (.«ARRAY.NEW_DATA» hx hy) (step_nd ht hnz hz hx hy hd hi hn h2) (by
      intro V2 z' l'' hb
      obtain ⟨h3, h5, h4⟩ := nd_inv ht hnz hd hn h2 hb
      refine ⟨h3, h5, fun he => ?_⟩
      obtain ⟨rfl, rfl⟩ := h4 he
      refine ⟨rfl, ?_⟩
      obtain ⟨b1, b2, b3⟩ := bsplit_props (w := zbn zt) (n := n) (dsl_len h2)
      have hlt := dsl_lt (F := F) (y := y) (j := i) (w := n * zbn zt) hz
      have hb : ∀ l ∈ bsplit (zbn zt) n (dsl S F.MODULE y i (n * zbn zt)), l.length = zbn zt ∧ ∀ b ∈ l, bval b < 256 :=
        fun l hl => ⟨(b3 l hl).1, fun b hb => hlt b ((b3 l hl).2 b hb)⟩
      exact wp_new_fixed_after ht (by simpa using b1) (fun v hv => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
        exact lval_wf (hb l hl).1 (hb l hl).2) (mapM_some' (q := lfv zt) fun l hl => lfv_pack hnz (hb l hl).1 (hb l hl).2) hn hR hz (allVal_map _) (wfL_vals hvals) hrest hx hk) (by intro V; fp_none)
  simpa using this

theorem ne_len {S : store} {F : frame} {y : idx} {i n : Nat} (h2 : i + n ≤ (serefs S F.MODULE y).length) : (((serefs S F.MODULE y).drop i).take n).length = n := by
  simp; omega

theorem elem_ex {S : store} {F : frame} {y : idx} (h : ElemOk S F.MODULE y) :
    ∃ d, «$elem» (.«%;%» S F) y = some d ∧ d.REFS = serefs S F.MODULE y := by
  rw [elem_mk]; unfold ElemOk at h; unfold serefs
  cases hd : (F.MODULE.ELEMS[uval y]? >>= fun a => S.ELEMS[a]?) with
  | none => rw [hd] at h; cases h
  | some d => exact ⟨d, rfl, rfl⟩

theorem step_ne {S : store} {F : frame} {x y : idx} {i n : Nat}
    (hz : state.wf (.«%;%» S F)) (hx : idx.wf x) (hy : idx.wf y) (hd : ElemOk S F.MODULE y) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32)
    (h2 : i + n ≤ (serefs S F.MODULE y).length) :
    ∃ r, Step (.«%;%» (.«%;%» S F) (n2I i n ++ [.«ARRAY.NEW_ELEM» x y])) (.«%;%» (.«%;%» S F) r) ∧ WfL r := by
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 hn]; rfl
  obtain ⟨d, hd1, hd2⟩ := elem_ex hd
  have hl := ne_len h2
  have hrw : ∀ r ∈ ((serefs S F.MODULE y).drop i).take n, ref.wf r := fun r hr =>
    erefs_wf hz r (by rw [erefs_mk]; exact List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have hw : WfL (n2I i n ++ [instr.«ARRAY.NEW_ELEM» x y]) := wfL_append.mpr ⟨(n2I_ops hi hn).2, wfL_one (.«ARRAY.NEW_ELEM» hx hy)⟩
  have hr : WfL ((((serefs S F.MODULE y).drop i).take n).map (fun r => ref.to_instr r) ++ [instr.«ARRAY.NEW_FIXED» x (uN.«%» n)]) :=
    wfL_append.mpr ⟨fun v hv => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      exact ref_instr_wf (hrw r hr), wfL_one (.«ARRAY.NEW_FIXED» hx (u32wf _ hn))⟩
  refine ⟨_, «Base.ARRAY.NEW_ELEM.sound» (.«r_array.new_elem-alloc» («ref*» := ((serefs S F.MODULE y).drop i).take n) hok ?_ hz (u32wf _ hi) hx hy hrw ?_ hz hw hr), hr⟩
  · simp only [List.length_map, hl, if_true, bind, Option.bind, uok32 hn]; rfl
  · simp only [hd1, hd2, bind, Option.bind, hl, if_true, listSlice, if_pos h2, decide_true]

theorem ne_inv {S : store} {F : frame} {z' : state} {x y : idx} {V2 l'' : List instr} {i n : Nat} (hd : ElemOk S F.MODULE y)
    (h2 : i + n ≤ (serefs S F.MODULE y).length)
    (hb : BaseOf (.«ARRAY.NEW_ELEM» x y) (.«%;%» (.«%;%» S F) (V2 ++ [.«ARRAY.NEW_ELEM» x y])) (.«%;%» z' l'')) :
    V2.length = 2 ∧ sdepth l'' = 0 ∧ (V2 = n2I i n → z' = .«%;%» S F ∧
      l'' = (((serefs S F.MODULE y).drop i).take n).map (fun r => ref.to_instr r) ++ [instr.«ARRAY.NEW_FIXED» x (uN.«%» n)]) := by
  have hdp := base_sdepth (i := .«ARRAY.NEW_ELEM» x y) rfl hb
  change «Base.ARRAY.NEW_ELEM» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S F) (V2 ++ [instr.«ARRAY.NEW_ELEM» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2); injection hl with hl hl2; subst hl hl2
             injection hc' with e3 e4; subst e3 e4
             refine ⟨rfl, by simpa [sdepth] using hdp, fun he => ?_⟩
             simp only [n2I, List.cons.injEq, and_true] at he
             obtain ⟨g2, g4⟩ := he
             injection g2 with _ g2; injection g4 with _ g4; injection g4 with g4; subst g2
             obtain rfl := g4.symm)
  · exact (elem_bad h2 ‹_›).elim
  · refine ⟨rfl, ?_⟩
    obtain ⟨d, hd1, hd2⟩ := elem_ex hd
    have hs := opt_dec' (by assumption)
    obtain ⟨hlen, hs⟩ := hs
    simp only [hd1, hd2, bind, Option.bind, listSlice, if_pos h2, Option.some.injEq] at hs
    subst hs; rfl

theorem wp_array_new_elem_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {i n : Nat}
    {mt : Option «mut»} {a : Option null} {b : heaptype}
    (ht : ArrTy F.MODULE x mt (.REF a b)) (hops : V.drop (V.length - 2) = n2I i n)
    (hd : ElemOk S F.MODULE y) (h2 : i + n ≤ (serefs S F.MODULE y).length) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hk : ∀ a dt, a = S.ARRAYS.length → (S.ARRAYS ++ [⟨dt, eflds (((serefs S F.MODULE y).drop i).take n)⟩])[a]? = some ⟨dt, eflds (((serefs S F.MODULE y).drop i).take n)⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, eflds (((serefs S F.MODULE y).drop i).take n)⟩]) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, eflds (((serefs S F.MODULE y).drop i).take n)⟩]) S.EXNS) F) (V.take (V.length - 2) ++ [.«REF.ARRAY_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.NEW_ELEM» x y] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 2))
  rw [e2] at e hk; rw [e]
  obtain ⟨o1, o2⟩ := n2I_ops hi hn
  have := wp_ops_v (R := R) (Φ := Φ) (ops := n2I i n) (i := .«ARRAY.NEW_ELEM» x y) (rest := rest) hz hvals o1 o2 hrest rfl (by simp) (by simp)
    (.«ARRAY.NEW_ELEM» hx hy) (step_ne hz hx hy hd hi hn h2) (by
      intro V2 z' l'' hb
      obtain ⟨h3, h5, h4⟩ := ne_inv hd h2 hb
      refine ⟨h3, h5, fun he => ?_⟩
      obtain ⟨rfl, rfl⟩ := h4 he
      refine ⟨rfl, ?_⟩
      have e3 : (((serefs S F.MODULE y).drop i).take n).map (fun r => ref.to_instr r) = ((((serefs S F.MODULE y).drop i).take n).map ref.to_val).map val.to_instr := by
        rw [List.map_map]; apply List.map_congr_left; intro r _; simp
      rw [e3]
      exact wp_new_fixed_after ht (by simpa using ne_len h2) (fun v hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
        exact ref_val_wf (erefs_wf hz r (by rw [erefs_mk]; exact List.mem_of_mem_drop (List.mem_of_mem_take hr)))) (mapM_some' (q := fun r => (ref.to_val r).to_fieldval) fun r _ => rfl)
        hn hR hz (allVal_map _) (wfL_vals hvals) hrest hx hk) (by intro V; fp_none)
  simpa using this

/-! ## 칸들이 형에 맞음 (`FldsOk`): 배열을 만들고 고치는 일마다 이어진다 -/

theorem fldOk_i32 {c : num_ .I32} : FldOk .I32 .I32 (.CONST .I32 c) := ⟨_, rfl, rfl⟩
theorem fldOk_i64 {c : num_ .I64} : FldOk .I64 .I64 (.CONST .I64 c) := ⟨_, rfl, rfl⟩
theorem fldOk_f32 {c : num_ .F32} : FldOk .F32 .F32 (.CONST .F32 c) := ⟨_, rfl, rfl⟩
theorem fldOk_f64 {c : num_ .F64} : FldOk .F64 .F64 (.CONST .F64 c) := ⟨_, rfl, rfl⟩
theorem fldOk_v128 {c : vec_ .V128} : FldOk .V128 .V128 (.VCONST .V128 c) := ⟨_, rfl, rfl⟩
theorem extv_mod8 {k : Nat} (h : k < 2 ^ 8) : extv 8 32 .S k % 2 ^ 8 = k := by simp only [extv, sext]; split <;> omega
theorem extv_mod16 {k : Nat} (h : k < 2 ^ 16) : extv 16 32 .S k % 2 ^ 16 = k := by simp only [extv, sext]; split <;> omega
theorem fldOk_i8 {k : Nat} (h : k < 2 ^ 8) : FldOk .I8 .I8 (.PACK .I8 (uN.«%» k)) :=
  ⟨_, unpack_i8 (s := .S) h, by rw [pack_i8, extv_mod8 h]⟩
theorem fldOk_i16 {k : Nat} (h : k < 2 ^ 16) : FldOk .I16 .I16 (.PACK .I16 (uN.«%» k)) :=
  ⟨_, unpack_i16 (s := .S) h, by rw [pack_i16, extv_mod16 h]⟩
theorem fldOk_ref {a a' : Option null} {b b' : heaptype} {r : ref} : FldOk (.REF a b) (.REF a' b') (ref.to_val r).to_fieldval := by
  cases r <;> exact ⟨_, rfl, rfl⟩

theorem fldsOk_nil {zt zt' : storagetype} : FldsOk zt zt' [] := fun _ h => absurd h List.not_mem_nil
theorem fldsOk_cons {zt zt' : storagetype} {f : fieldval} {fs : List fieldval} (h : FldOk zt zt' f) (h' : FldsOk zt zt' fs) : FldsOk zt zt' (f :: fs) := by
  intro g hg; rcases List.mem_cons.mp hg with rfl | hg
  · exact h
  · exact h' g hg
theorem fldsOk_rep {zt zt' : storagetype} {f : fieldval} {n : Nat} (h : FldOk zt zt' f) : FldsOk zt zt' (List.replicate n f) :=
  fun g hg => by rw [(List.mem_replicate.mp hg).2]; exact h
theorem fldsOk_set {zt zt' : storagetype} {f : fieldval} {fs : List fieldval} {n : Nat} (h : FldsOk zt zt' fs) (h' : FldOk zt zt' f) : FldsOk zt zt' (fs.set n f) :=
  fun g hg => (List.mem_or_eq_of_mem_set hg).elim (h g) (fun e => e ▸ h')
theorem fldsOk_spl {zt zt' : storagetype} {fs gs : List fieldval} {n : Nat} (h : FldsOk zt zt' fs) (h' : FldsOk zt zt' gs) : FldsOk zt zt' (rsplice fs n gs) :=
  fun g hg => (rsplice_mem hg).elim (h g) (h' g)
theorem fldsOk_sub {zt zt' : storagetype} {fs : List fieldval} {i n : Nat} (h : FldsOk zt zt' fs) : FldsOk zt zt' ((fs.drop i).take n) :=
  fldsOk_mono h fun _ hf => List.mem_of_mem_drop (List.mem_of_mem_take hf)
theorem fldsOk_e {a a' : Option null} {b b' : heaptype} {rs : List ref} : FldsOk (.REF a b) (.REF a' b') (eflds rs) := by
  intro f hf; obtain ⟨r, -, rfl⟩ := List.mem_map.mp hf; exact fldOk_ref
theorem fldsOk_d {S : store} {F : frame} {y : idx} {j : Nat} {zt : storagetype} {n : Nat} (hz : state.wf (.«%;%» S F)) (hnz : numz zt = true)
    (h : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length) : FldsOk zt zt (dflds zt n (dsl S F.MODULE y j (n * zbn zt))) := by
  intro f hf
  obtain ⟨l, h1, rfl⟩ := List.mem_map.mp hf
  obtain ⟨h2, h3⟩ := (bsplit_props (dsl_len h)).2.2 l h1
  have h4 := ldv_lt l (fun b hb => dsl_lt hz b (h3 b hb))
  rw [h2] at h4
  cases zt with
  | I8 => exact fldOk_i8 h4
  | I16 => exact fldOk_i16 h4
  | I32 => exact fldOk_i32
  | I64 => exact fldOk_i64
  | F32 => exact fldOk_f32
  | F64 => exact fldOk_f64
  | V128 => exact fldOk_v128
  | REF a b => cases hnz
  | BOT => cases hnz

@[wpe_keep] theorem serefs_sheap (S : store) (a b c) (m : moduleinst) (y : idx) : serefs (sheap S a b c) m y = serefs S m y := rfl
@[wpe_keep] theorem sdbytes_sheap (S : store) (a b c) (m : moduleinst) (y : idx) : sdbytes (sheap S a b c) m y = sdbytes S m y := rfl
@[wpe_keep] theorem dsl_sheap (S : store) (a b c) (m : moduleinst) (y : idx) (i n : Nat) : dsl (sheap S a b c) m y i n = dsl S m y i n := rfl
@[wpe_keep] theorem dataOk_sheap (S : store) (a b c) (m : moduleinst) (y : idx) : DataOk (sheap S a b c) m y ↔ DataOk S m y := Iff.rfl
@[wpe_keep] theorem elemOk_sheap (S : store) (a b c) (m : moduleinst) (y : idx) : ElemOk (sheap S a b c) m y ↔ ElemOk S m y := Iff.rfl

end
end Jeongbon.Rules
