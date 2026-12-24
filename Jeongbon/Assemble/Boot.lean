import Jeongbon.Rules.InitTable
import Jeongbon.Assemble.CInst

/-!
# 부팅 명령 전체의 WP (무신뢰, design.md 단계 6 일반 조립)

인스턴스화가 남기는 부팅 명령을 항목(`Item`: 활성 데이터·원소 세그먼트, 선언 원소의 버리기)의 목록으로 보고,
항목마다 규칙(`wp_memory_init_run`, `wp_table_init_run`, `wp_data_drop`, `wp_elem_drop`)을 목록에 대한 귀납으로 잇는다
(`wp_items`). 끝 상태는 `runItems`이고, 메모리·테이블 내용은 덮어쓰기의 접기로 남는다(`mbytes_items`, `trefs_items`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

inductive Item where
  /-- 메모리 `x`의 `o`부터 데이터 세그먼트 `y`(`n`바이트) -/
  | data (x y : idx) (o n : Nat)
  /-- 테이블 `x`의 `o`부터 원소 세그먼트 `y`(`n`개) -/
  | elem (x y : idx) (o n : Nat)
  /-- 선언 원소 세그먼트 버리기 -/
  | drop (y : idx)
deriving DecidableEq

def Item.code : Item → List instr
  | .data x y o n => [.CONST .I32 (uN.«%» o), .CONST .I32 (uN.«%» 0), .CONST .I32 (uN.«%» n), .«MEMORY.INIT» x y,
      .«DATA.DROP» y]
  | .elem x y o n => [.CONST .I32 (uN.«%» o), .CONST .I32 (uN.«%» 0), .CONST .I32 (uN.«%» n), .«TABLE.INIT» x y,
      .«ELEM.DROP» y]
  | .drop y => [.«ELEM.DROP» y]

def Item.run (z : state) : Item → state
  | .data x y o _ => dataDrop (memSet z x o (segBytes z y)) y
  | .elem x y o _ => elemDrop (tabSet z x o (erefs z y)) y
  | .drop y => elemDrop z y

def runItems (z : state) (is : List Item) : state := is.foldl Item.run z

def Item.Ok (z : state) : Item → Prop
  | .data x y o n => idx.wf x ∧ idx.wf y ∧ o + n < 2 ^ 32 ∧ o + n ≤ (mbytes z x).length ∧
      (segBytes z y).length = n ∧ («$data» z y).isSome
  | .elem x y o n => idx.wf x ∧ idx.wf y ∧ o + n < 2 ^ 32 ∧ o + n ≤ (trefs z x).length ∧
      (erefs z y).length = n ∧ («$elem» z y).isSome
  | .drop y => idx.wf y ∧ («$elem» z y).isSome

/-- 같은 세그먼트를 건드리지 않는다 -/
def Item.Sep : Item → Item → Prop
  | .data _ y _ _, .data _ y' _ _ => y ≠ y'
  | .data .., _ => True
  | _, .data .. => True
  | .elem _ y _ _, .elem _ y' _ _ => y ≠ y'
  | .elem _ y _ _, .drop y' => y ≠ y'
  | .drop y, .elem _ y' _ _ => y ≠ y'
  | .drop y, .drop y' => y ≠ y'

instance : DecidableRel Item.Sep := fun a b => by
  cases a <;> cases b <;> unfold Item.Sep <;> infer_instance

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-! ## 상태 식의 성질 -/

def zmod : state → moduleinst | .«%;%» _ F => F.MODULE

@[simp] theorem zmod_memSet (z : state) (x ea bs) : zmod (memSet z x ea bs) = zmod z := by cases z; rfl
@[simp] theorem zmod_tabSet (z : state) (x ea bs) : zmod (tabSet z x ea bs) = zmod z := by cases z; rfl
@[simp] theorem zmod_dataDrop (z : state) (y) : zmod (dataDrop z y) = zmod z := by cases z; rfl
@[simp] theorem zmod_elemDrop (z : state) (y) : zmod (elemDrop z y) = zmod z := by cases z; rfl

/-- 두 번 쓰지 않은 주소 표 -/
structure SegInj (m : moduleinst) : Prop where
  datas : m.DATAS.Nodup
  elems : m.ELEMS.Nodup

theorem get_ne {l : List Nat} (h : l.Nodup) {i j : Nat} (hij : i ≠ j) (hi : i < l.length) : l[i]? ≠ l[j]? := by
  intro e
  exact hij ((List.Nodup.getElem?_inj hi h).mp e)

theorem idx_ne {y y' : idx} (h : y ≠ y') : y.1 ≠ y'.1 := by
  intro e; apply h; cases y; cases y'; simp at e; rw [e]

theorem data_isSome {z : state} {y : idx} :
    («$data» z y).isSome = true ↔ ∃ a, (zmod z).DATAS[y.1]? = some a ∧ a < («$sof» z).DATAS.length := by
  cases z with
  | «%;%» S F =>
  unfold «$data» zmod
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  cases ha : F.MODULE.DATAS[y.1]? with
  | none => simp
  | some a =>
    by_cases h : a < S.DATAS.length <;> simp [h]

theorem elem_isSome {z : state} {y : idx} :
    («$elem» z y).isSome = true ↔ ∃ a, (zmod z).ELEMS[y.1]? = some a ∧ a < («$sof» z).ELEMS.length := by
  cases z with
  | «%;%» S F =>
  unfold «$elem» zmod
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  cases ha : F.MODULE.ELEMS[y.1]? with
  | none => simp
  | some a =>
    by_cases h : a < S.ELEMS.length <;> simp [h]

section fields
variable (z : state) (x y : idx) (ea : Nat) (bs : List byte) (rs : List ref)

@[simp] theorem sof_memSet_DATAS : («$sof» (memSet z x ea bs)).DATAS = («$sof» z).DATAS := by
  cases z; exact smemSet_DATAS _ _ _ _ _
theorem smemSet_ELEMS (S : store) (m : moduleinst) : (smemSet S m x ea bs).ELEMS = S.ELEMS := by
  unfold smemSet; split <;> (try split) <;> rfl
@[simp] theorem sof_memSet_ELEMS : («$sof» (memSet z x ea bs)).ELEMS = («$sof» z).ELEMS := by
  cases z; exact smemSet_ELEMS _ _ _ _ _
@[simp] theorem sof_tabSet_DATAS : («$sof» (tabSet z x ea rs)).DATAS = («$sof» z).DATAS := by
  cases z; exact (stabSet_other _ _ _ _ _).2.1
@[simp] theorem sof_tabSet_ELEMS : («$sof» (tabSet z x ea rs)).ELEMS = («$sof» z).ELEMS := by
  cases z; exact (stabSet_other _ _ _ _ _).2.2.1
@[simp] theorem sof_dataDrop_DATAS : («$sof» (dataDrop z y)).DATAS.length = («$sof» z).DATAS.length := by
  cases z with | «%;%» S F => change (sdataDrop S F.MODULE y).DATAS.length = _; unfold sdataDrop; split <;> simp <;> rfl
@[simp] theorem sof_dataDrop_ELEMS : («$sof» (dataDrop z y)).ELEMS = («$sof» z).ELEMS := by
  cases z with | «%;%» S F => change (sdataDrop S F.MODULE y).ELEMS = _; unfold sdataDrop; split <;> rfl
@[simp] theorem sof_elemDrop_DATAS : («$sof» (elemDrop z y)).DATAS = («$sof» z).DATAS := by
  cases z with | «%;%» S F => change (selemDrop S F.MODULE y).DATAS = _; unfold selemDrop; split <;> (try split) <;> rfl
@[simp] theorem sof_elemDrop_ELEMS : («$sof» (elemDrop z y)).ELEMS.length = («$sof» z).ELEMS.length := by
  cases z with | «%;%» S F => change (selemDrop S F.MODULE y).ELEMS.length = _; unfold selemDrop; split <;> (try split) <;> simp <;> rfl

end fields

/-- 저장소의 어떤 부분만 보는 읽기 -/
theorem trefs_of_eq {z z' : state} {x : idx} (h1 : zmod z = zmod z') (h2 : («$sof» z).TABLES = («$sof» z').TABLES) :
    trefs z x = trefs z' x := by
  cases z; cases z'; simp only [zmod, «$sof», «$store»] at h1 h2
  unfold trefs «$table»; simp only [«$fof», «$frame», «$sof», «$store», h1, h2]

theorem erefs_of_eq {z z' : state} {x : idx} (h1 : zmod z = zmod z') (h2 : («$sof» z).ELEMS = («$sof» z').ELEMS) :
    erefs z x = erefs z' x := by
  cases z; cases z'; simp only [zmod, «$sof», «$store»] at h1 h2
  unfold erefs «$elem»; simp only [«$fof», «$frame», «$sof», «$store», h1, h2]

theorem segBytes_of_eq {z z' : state} {x : idx} (h1 : zmod z = zmod z') (h2 : («$sof» z).DATAS = («$sof» z').DATAS) :
    segBytes z x = segBytes z' x := by
  cases z; cases z'; simp only [zmod, «$sof», «$store»] at h1 h2
  unfold segBytes «$data»; simp only [«$fof», «$frame», «$sof», «$store», h1, h2]

theorem smemSet_TABLES (S : store) (m x ea bs) : (smemSet S m x ea bs).TABLES = S.TABLES := by
  unfold smemSet; split <;> (try split) <;> rfl
theorem sdataDrop_TABLES (S : store) (m y) : (sdataDrop S m y).TABLES = S.TABLES := by
  unfold sdataDrop; split <;> rfl
theorem selemDrop_TABLES (S : store) (m y) : (selemDrop S m y).TABLES = S.TABLES := by
  unfold selemDrop; split <;> (try split) <;> rfl

@[simp] theorem trefs_memSet (z : state) (x x' ea bs) : trefs (memSet z x ea bs) x' = trefs z x' :=
  trefs_of_eq (by simp) (by cases z; exact smemSet_TABLES _ _ _ _ _)
@[simp] theorem trefs_dataDrop (z : state) (x y) : trefs (dataDrop z y) x = trefs z x :=
  trefs_of_eq (by simp) (by cases z; exact sdataDrop_TABLES _ _ _)
@[simp] theorem trefs_elemDrop (z : state) (x y) : trefs (elemDrop z y) x = trefs z x :=
  trefs_of_eq (by simp) (by cases z; exact selemDrop_TABLES _ _ _)
@[simp] theorem erefs_memSet (z : state) (x y ea bs) : erefs (memSet z x ea bs) y = erefs z y :=
  erefs_of_eq (by simp) (by simp)
@[simp] theorem erefs_dataDrop (z : state) (y y') : erefs (dataDrop z y) y' = erefs z y' :=
  erefs_of_eq (by simp) (by simp)
@[simp] theorem segBytes_tabSet (z : state) (x y ea rs) : segBytes (tabSet z x ea rs) y = segBytes z y :=
  segBytes_of_eq (by simp) (by simp)
@[simp] theorem segBytes_elemDrop (z : state) (y y') : segBytes (elemDrop z y) y' = segBytes z y' :=
  segBytes_of_eq (by simp) (by simp)

theorem segBytes_dataDrop' {z : state} {y y' : idx} (hi : SegInj (zmod z)) (h : y ≠ y') (hy : («$data» z y).isSome) :
    segBytes (dataDrop z y) y' = segBytes z y' := by
  obtain ⟨a, ha, -⟩ := data_isSome.mp hy
  cases z with
  | «%;%» S F => exact segBytes_dataDrop_ne (get_ne hi.datas (idx_ne h) (List.getElem?_eq_some_iff.mp ha).1)

theorem erefs_elemDrop' {z : state} {y y' : idx} (hi : SegInj (zmod z)) (h : y ≠ y') (hy : («$elem» z y).isSome) :
    erefs (elemDrop z y) y' = erefs z y' := by
  obtain ⟨a, ha, -⟩ := elem_isSome.mp hy
  cases z with
  | «%;%» S F => exact erefs_elemDrop_ne (get_ne hi.elems (idx_ne h) (List.getElem?_eq_some_iff.mp ha).1)

/-! ## 길이의 보존 (다른 메모리·테이블까지) -/

theorem mbytes_len_memSet (z : state) (x x' ea bs) : (mbytes (memSet z x ea bs) x').length = (mbytes z x').length := by
  cases z with
  | «%;%» S F =>
  unfold mbytes «$mem» memSet smemSet
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  cases ha : F.MODULE.MEMS[uval x]? with
  | none => rfl
  | some a =>
    simp only
    cases hm : S.MEMS[a]? with
    | none => rfl
    | some mi =>
      cases hb : F.MODULE.MEMS[x'.1]? with
      | none => rfl
      | some b =>
        by_cases hab : a = b
        · subst hab
          have hlt : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp hm).1
          simp [List.getElem?_set_self hlt, hm, splice_length, rsplice_length]
        · simp [List.getElem?_set_ne hab]

theorem trefs_len_tabSet (z : state) (x x' ea rs) : (trefs (tabSet z x ea rs) x').length = (trefs z x').length := by
  cases z with
  | «%;%» S F =>
  unfold trefs «$table» tabSet stabSet
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  cases ha : F.MODULE.TABLES[uval x]? with
  | none => rfl
  | some a =>
    simp only
    cases hm : S.TABLES[a]? with
    | none => rfl
    | some mi =>
      cases hb : F.MODULE.TABLES[x'.1]? with
      | none => rfl
      | some b =>
        by_cases hab : a = b
        · subst hab
          have hlt : a < S.TABLES.length := (List.getElem?_eq_some_iff.mp hm).1
          simp [List.getElem?_set_self hlt, hm, splice_length, rsplice_length]
        · simp [List.getElem?_set_ne hab]

@[simp] theorem zmod_run (z : state) (i : Item) : zmod (i.run z) = zmod z := by
  cases i <;> simp [Item.run]

theorem ok_run {z : state} {i j : Item} (hi : SegInj (zmod z)) (hj : j.Ok z) (hs : j.Sep i) (h : i.Ok z) :
    i.Ok (j.run z) := by
  cases i with
  | data x y o n =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · cases j <;> simp [Item.run, mbytes_len_memSet] <;> exact h4
    · cases j with
      | data x' y' o' n' =>
        have hy' : («$data» (memSet z x' o' (segBytes z y')) y').isSome := by
          have := hj.2.2.2.2.2; rw [data_isSome] at this ⊢; simpa using this
        simp only [Item.run]
        rw [segBytes_dataDrop' (by simpa using hi) hs hy', segBytes_memSet]; exact h5
      | elem => simp [Item.run]; exact h5
      | drop => simp [Item.run]; exact h5
    · rw [data_isSome] at h6 ⊢; cases j <;> simpa [Item.run] using h6
  | elem x y o n =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · cases j <;> simp [Item.run, trefs_len_tabSet] <;> exact h4
    · cases j with
      | elem x' y' o' n' =>
        have hy' : («$elem» (tabSet z x' o' (erefs z y')) y').isSome := by
          have := hj.2.2.2.2.2; rw [elem_isSome] at this ⊢; simpa using this
        simp only [Item.run]
        rw [erefs_elemDrop' (by simpa using hi) hs hy', erefs_tabSet]; exact h5
      | data => simp [Item.run]; exact h5
      | drop y' => simp only [Item.run]; rw [erefs_elemDrop' hi hs hj.2]; exact h5
    · rw [elem_isSome] at h6 ⊢; cases j <;> simpa [Item.run] using h6
  | drop y =>
    refine ⟨h.1, ?_⟩
    have h6 := h.2
    rw [elem_isSome] at h6 ⊢; cases j <;> simpa [Item.run] using h6

/-! ## 부팅 WP -/

theorem run_wf {z : state} {i : Item} (hz : state.wf z) (h : i.Ok z) : state.wf (i.run z) := by
  cases i with
  | data x y o n => exact dataDrop_wf (memSet_wf hz (data_bytes_lt hz) (by rw [h.2.2.2.2.1]; exact h.2.2.2.1))
  | elem x y o n => exact elemDrop_wf (tabSet_wf hz (erefs_wf hz))
  | drop y => exact elemDrop_wf hz

theorem code_wf {z : state} {i : Item} (h : i.Ok z) : WfL i.code := by
  have hc : ∀ n < 2 ^ 32, instr.wf (.CONST .I32 (uN.«%» n)) := fun n hn => instr.wf.CONST (u32wf _ hn)
  cases i with
  | data x y o n =>
    obtain ⟨h1, h2, h3, -⟩ := h
    simp [WfL, Item.code, hc o (by omega), hc 0 (by decide), hc n (by omega), instr.wf.«MEMORY.INIT» h1 h2,
      instr.wf.«DATA.DROP» h2]
  | elem x y o n =>
    obtain ⟨h1, h2, h3, -⟩ := h
    simp [WfL, Item.code, hc o (by omega), hc 0 (by decide), hc n (by omega), instr.wf.«TABLE.INIT» h1 h2,
      instr.wf.«ELEM.DROP» h2]
  | drop y => simp [WfL, Item.code, instr.wf.«ELEM.DROP» h.1]

theorem wp_item {R : Foot} {Φ : state → List instr → Prop} {z : state} {rest : List instr} {i : Item}
    (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y) (hz : state.wf z) (h : i.Ok z) (hrest : WfL rest) (hk : WPK R Φ (i.run z) rest) :
    WPK R Φ z (i.code ++ rest) := by
  cases i with
  | data x y o n =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hz1 : state.wf (memSet z x o (segBytes z y)) := memSet_wf hz (data_bytes_lt hz) (by omega)
    have h6' : («$data» (memSet z x o (segBytes z y)) y).isSome := by rw [data_isSome] at h6 ⊢; simpa using h6
    have hd := wp_data_drop (vals := []) hR hz1 (by simp) hrest h2 h6' (by simpa [Item.run] using hk)
    have := wp_memory_init_run (Φ := Φ) (x := x) (y := y) hR hA h1 h2 n (vals := []) (i := o) (j := 0)
      (rest := [.«DATA.DROP» y] ++ rest) hz (by simp) (wfL_append.mpr ⟨by simp [WfL, instr.wf.«DATA.DROP» h2], hrest⟩)
      h3 (by omega) h4 (by omega) (by
        rw [List.drop_zero, List.take_of_length_le (by omega)]; simpa using hd)
    simpa [Item.code] using this
  | elem x y o n =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hz1 : state.wf (tabSet z x o (erefs z y)) := tabSet_wf hz (erefs_wf hz)
    have h6' : («$elem» (tabSet z x o (erefs z y)) y).isSome := by rw [elem_isSome] at h6 ⊢; simpa using h6
    have hd := wp_elem_drop (vals := []) hR hz1 (by simp) hrest h2 h6' (by simpa [Item.run] using hk)
    have := wp_table_init_run (Φ := Φ) (x := x) (y := y) hR h1 h2 n (vals := []) (i := o) (j := 0)
      (rest := [.«ELEM.DROP» y] ++ rest) hz (by simp) (wfL_append.mpr ⟨by simp [WfL, instr.wf.«ELEM.DROP» h2], hrest⟩)
      h3 (by omega) h4 (by omega) (by
        rw [List.drop_zero, List.take_of_length_le (by omega)]; simpa using hd)
    simpa [Item.code] using this
  | drop y =>
    simpa [Item.code] using wp_elem_drop (vals := []) hR hz (by simp) hrest h.1 h.2 (by simpa [Item.run] using hk)

/-- **부팅 명령 전체** -/
theorem wp_items {R : Foot} {Φ : state → List instr → Prop} {rest : List instr}
    (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y) (hrest : WfL rest) :
    ∀ (is : List Item) {z : state}, state.wf z → SegInj (zmod z) → (∀ i ∈ is, i.Ok z) → is.Pairwise Item.Sep →
      (state.wf (runItems z is) → WPK R Φ (runItems z is) rest) → WPK R Φ z (is.flatMap Item.code ++ rest)
  | [], z, hz, _, _, _, hk => by simpa [runItems] using hk hz
  | i :: is, z, hz, hi, hok, hp, hk => by
    have h0 := hok i (by simp)
    have hp' := List.pairwise_cons.mp hp
    have hok' : ∀ j ∈ is, j.Ok (i.run z) := fun j hj => ok_run hi h0 (hp'.1 j hj) (hok j (by simp [hj]))
    have hw : WfL (is.flatMap Item.code ++ rest) := by
      refine wfL_append.mpr ⟨?_, hrest⟩
      intro w hw
      obtain ⟨j, hj, hwj⟩ := List.mem_flatMap.mp hw
      exact code_wf (hok j (by simp [hj])) w hwj
    rw [List.flatMap_cons, List.append_assoc]
    exact wp_item hR hA hz h0 hw (wp_items hR hA hrest is (run_wf hz h0) (by simpa using hi) hok' hp'.2 hk)

end

end Jeongbon.Assemble
