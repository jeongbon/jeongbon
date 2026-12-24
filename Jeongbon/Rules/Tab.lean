import Jeongbon.Rules.InitTable
import Jeongbon.Rules.Fill
import Jeongbon.Rules.Grow
import Jeongbon.Rules.Out

/-!
# 표 명령 규칙 (무신뢰, design.md 8.8)

`table.size`는 읽는 명령, `table.grow`는 두 갈래, `table.fill`·`table.copy`는 한 원소씩 푸는
재귀(`TABLE.SET`·`TABLE.GET`으로)를 닫힌 꼴 `tabSet`으로 접는다. 결과 상태는 저장소 꼴
(`stabSet` 등)로 적어 `.FUNCS`가 그대로임을 엔진이 알게 한다 (`memory.grow` 방식).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-! ## 저장소 꼴 -/

/-- 저장소 `S`, 모듈 `m`에서 본 표 `x`의 참조 목록 (없으면 `[]`) -/
def strefs (S : store) (m : moduleinst) (x : idx) : List ref := ((stable S m x).map (·.REFS)).getD []

theorem trefs_mk (S : store) (F : frame) (x : idx) : trefs (.«%;%» S F) x = strefs S F.MODULE x := by
  unfold strefs trefs; rw [table_mk]; cases stable S F.MODULE x <;> rfl

/-- 표의 길이 -/
def stlen (S : store) (m : moduleinst) (x : idx) : Nat := (strefs S m x).length
/-- 표의 `i`번째 칸 -/
def sref (S : store) (m : moduleinst) (x : idx) (i : Nat) : ref := (strefs S m x)[i]?.getD .«REF.NULL_ADDR»

theorem sref_get {S : store} {m : moduleinst} {x : idx} {i : Nat} (h : i < stlen S m x) :
    (strefs S m x)[i]? = some (sref S m x i) := by
  unfold sref; rw [List.getElem?_eq_getElem h]; rfl

/-- 32비트 색인의 표 -/
def TabOk (S : store) (m : moduleinst) (x : idx) : Prop :=
  ∃ t lim rt, stable S m x = some t ∧ t.TYPE = .«%%%» .I32 lim rt ∧ t.REFS.length < 2 ^ 32

/-- 표를 새 표로 바꾼 저장소 -/
def stabPut (S : store) (m : moduleinst) (x : idx) (t : tableinst) : store :=
  match m.TABLES[uval x]? with
  | some a => { S with TABLES := S.TABLES.set a t }
  | none => S
/-- `n`칸 늘린 표 -/
def growt (t : tableinst) (n : Nat) (v : ref) : tableinst :=
  { TYPE := match t.TYPE with
      | .«%%%» a (.«[%..%]» _ j) rt => .«%%%» a (.«[%..%]» (uN.«%» (t.REFS.length + n)) j) rt
    REFS := t.REFS ++ List.replicate n v }
/-- 표 `x`를 `n`칸 늘린 저장소 -/
def sgrowt (S : store) (m : moduleinst) (x : idx) (n : Nat) (v : ref) : store :=
  match stable S m x with
  | some t => stabPut S m x (growt t n v)
  | none => S

theorem stabPut_other (S : store) (m : moduleinst) (x : idx) (t : tableinst) :
    (stabPut S m x t).MEMS = S.MEMS ∧ (stabPut S m x t).GLOBALS = S.GLOBALS ∧ (stabPut S m x t).FUNCS = S.FUNCS := by
  unfold stabPut; split <;> exact ⟨rfl, rfl, rfl⟩
theorem sgrowt_other (S : store) (m : moduleinst) (x : idx) (n : Nat) (v : ref) :
    (sgrowt S m x n v).MEMS = S.MEMS ∧ (sgrowt S m x n v).GLOBALS = S.GLOBALS ∧ (sgrowt S m x n v).FUNCS = S.FUNCS := by
  unfold sgrowt; split
  · exact stabPut_other ..
  · exact ⟨rfl, rfl, rfl⟩
theorem selemDrop_other (S : store) (m : moduleinst) (y : idx) :
    (selemDrop S m y).MEMS = S.MEMS ∧ (selemDrop S m y).GLOBALS = S.GLOBALS ∧ (selemDrop S m y).FUNCS = S.FUNCS ∧
    (selemDrop S m y).TABLES = S.TABLES := by
  unfold selemDrop; split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem stable_stabPut {S : store} {m : moduleinst} {x : idx} {t t' : tableinst} (h : stable S m x = some t) :
    stable (stabPut S m x t') m x = some t' := by
  unfold stable at h ⊢; unfold stabPut
  cases ha : m.TABLES[uval x]? with
  | none => simp [ha, bind, Option.bind] at h
  | some a =>
    simp only [ha, bind, Option.bind] at h ⊢
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]

@[wpe_ld] theorem smbytes_stabSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (rs : List ref) :
    smbytes (stabSet S m' y ea rs) m x = smbytes S m x := by simp only [smbytes, (stabSet_other S m' y ea rs).1]
@[wpe_ld] theorem smbytes_sgrowt (S : store) (m m' : moduleinst) (x y : idx) (n : Nat) (v : ref) :
    smbytes (sgrowt S m' y n v) m x = smbytes S m x := by simp only [smbytes, (sgrowt_other S m' y n v).1]
@[wpe_ld] theorem smbytes_selemDrop (S : store) (m m' : moduleinst) (x y : idx) :
    smbytes (selemDrop S m' y) m x = smbytes S m x := by simp only [smbytes, (selemDrop_other S m' y).1]
@[wpe_ld] theorem sld32_stabSet (S : store) (m m' : moduleinst) (x y : idx) (ea e : Nat) (rs : List ref) :
    sld32 (stabSet S m' y ea rs) m x e = sld32 S m x e := by simp only [sld32, sld, smbytes_stabSet]
@[wpe_ld] theorem sld32_sgrowt (S : store) (m m' : moduleinst) (x y : idx) (n e : Nat) (v : ref) :
    sld32 (sgrowt S m' y n v) m x e = sld32 S m x e := by simp only [sld32, sld, smbytes_sgrowt]
@[wpe_ld] theorem sld32_selemDrop (S : store) (m m' : moduleinst) (x y : idx) (e : Nat) :
    sld32 (selemDrop S m' y) m x e = sld32 S m x e := by simp only [sld32, sld, smbytes_selemDrop]
@[wpe_ld] theorem sld_stabSet (S : store) (m m' : moduleinst) (x y : idx) (k ea e : Nat) (rs : List ref) :
    sld k (stabSet S m' y ea rs) m x e = sld k S m x e := by simp only [sld, smbytes_stabSet]
@[wpe_ld] theorem sld_sgrowt (S : store) (m m' : moduleinst) (x y : idx) (k n e : Nat) (v : ref) :
    sld k (sgrowt S m' y n v) m x e = sld k S m x e := by simp only [sld, smbytes_sgrowt]
@[wpe_ld] theorem sld_selemDrop (S : store) (m m' : moduleinst) (x y : idx) (k e : Nat) :
    sld k (selemDrop S m' y) m x e = sld k S m x e := by simp only [sld, smbytes_selemDrop]
@[wpe_ld] theorem sgval_stabSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (rs : List ref) :
    sgval (stabSet S m' y ea rs) m x = sgval S m x := by simp only [sgval, (stabSet_other S m' y ea rs).2.2.2.1]
@[wpe_ld] theorem sgval_sgrowt (S : store) (m m' : moduleinst) (x y : idx) (n : Nat) (v : ref) :
    sgval (sgrowt S m' y n v) m x = sgval S m x := by simp only [sgval, (sgrowt_other S m' y n v).2.1]
@[wpe_ld] theorem sgval_selemDrop (S : store) (m m' : moduleinst) (x y : idx) :
    sgval (selemDrop S m' y) m x = sgval S m x := by simp only [sgval, (selemDrop_other S m' y).2.1]
@[wpe_ld, wpe_keep] theorem stabSet_FUNCS (S : store) (m : moduleinst) (x : idx) (ea : Nat) (rs : List ref) :
    (stabSet S m x ea rs).FUNCS = S.FUNCS := (stabSet_other S m x ea rs).2.2.2.2
@[wpe_ld, wpe_keep] theorem sgrowt_FUNCS (S : store) (m : moduleinst) (x : idx) (n : Nat) (v : ref) :
    (sgrowt S m x n v).FUNCS = S.FUNCS := (sgrowt_other S m x n v).2.2
@[wpe_ld, wpe_keep] theorem selemDrop_FUNCS (S : store) (m : moduleinst) (y : idx) : (selemDrop S m y).FUNCS = S.FUNCS :=
  (selemDrop_other S m y).2.2.1

@[wpe_ld] theorem strefs_stabSet (S : store) (m : moduleinst) (x : idx) (ea : Nat) (rs : List ref) :
    strefs (stabSet S m x ea rs) m x = rsplice (strefs S m x) ea rs := by
  have h : trefs (.«%;%» (stabSet S m x ea rs) ⟨[], m⟩) x = _ := trefs_tabSet (.«%;%» S ⟨[], m⟩) x ea rs
  rwa [trefs_mk, trefs_mk] at h
@[wpe_ld] theorem stlen_stabSet (S : store) (m : moduleinst) (x : idx) (ea : Nat) (rs : List ref) :
    stlen (stabSet S m x ea rs) m x = stlen S m x := by unfold stlen; rw [strefs_stabSet, rsplice_length]
@[wpe_ld] theorem stlen_selemDrop (S : store) (m : moduleinst) (x y : idx) : stlen (selemDrop S m y) m x = stlen S m x := by
  unfold stlen strefs stable; rw [(selemDrop_other S m y).2.2.2]
theorem strefs_sgrowt {S : store} {m : moduleinst} {x : idx} (n : Nat) (v : ref) (h : TabOk S m x) :
    strefs (sgrowt S m x n v) m x = strefs S m x ++ List.replicate n v := by
  obtain ⟨t, _, _, h, -⟩ := h
  unfold strefs sgrowt; rw [h]; simp only; rw [stable_stabPut h]; rfl
theorem stlen_sgrowt {S : store} {m : moduleinst} {x : idx} (n : Nat) (v : ref) (h : TabOk S m x) :
    stlen (sgrowt S m x n v) m x = stlen S m x + n := by unfold stlen; rw [strefs_sgrowt n v h]; simp

theorem tabOk_stabSet {S : store} {m : moduleinst} {x : idx} (ea : Nat) (rs : List ref) (h : TabOk S m x) :
    TabOk (stabSet S m x ea rs) m x := by
  obtain ⟨t, lim, rt, h1, h2, h3⟩ := h
  refine ⟨{ t with REFS := rsplice t.REFS ea rs }, lim, rt, ?_, h2, by simpa using h3⟩
  unfold stable at h1 ⊢; unfold stabSet
  cases ha : m.TABLES[uval x]? with
  | none => simp [ha, bind, Option.bind] at h1
  | some a =>
    simp only [ha, bind, Option.bind] at h1 ⊢
    simp [h1, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h1).1]
theorem tabOk_sgrowt {S : store} {m : moduleinst} {x : idx} {n : Nat} (v : ref) (h : TabOk S m x) (hn : stlen S m x + n < 2 ^ 32) :
    TabOk (sgrowt S m x n v) m x := by
  obtain ⟨t, lim, rt, h1, h2, h3⟩ := h
  have hl : t.REFS.length + n < 2 ^ 32 := by unfold stlen strefs at hn; rw [h1] at hn; exact hn
  have h4 : stable (sgrowt S m x n v) m x = some (growt t n v) := by unfold sgrowt; rw [h1]; exact stable_stabPut h1
  cases lim with
  | «[%..%]» i j =>
  exact ⟨_, _, _, h4, by unfold growt; rw [h2], by unfold growt; simpa using hl⟩
theorem tabOk_selemDrop {S : store} {m : moduleinst} {x : idx} (y : idx) (h : TabOk S m x) : TabOk (selemDrop S m y) m x := by
  unfold TabOk stable at *; rw [(selemDrop_other S m y).2.2.2]; exact h

theorem stabPut_wf {S : store} {F : frame} {x : idx} {t : tableinst} (hz : state.wf (.«%;%» S F)) (ht : tableinst.wf t) :
    state.wf (.«%;%» (stabPut S F.MODULE x t) F) := by
  cases hz with
  | «%;%» hS hF =>
  refine state.wf.«%;%» ?_ hF
  unfold stabPut
  split
  · cases S with
    | mk tb gl ms tbs fs ds es ss as xs =>
    cases hS with
    | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine store.wf.mk h0 h1 h2 ?_ h4 h5 h6 h7 h8 h9
    intro m hm
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact h3 m hm
    · exact ht
  · exact hS

theorem growtable_fin {t ti' : tableinst} {a0 : addrtype} {i0 i1 : u64} {j0 : Option u64} {lim : limits} {rt0 rt : reftype}
    {refs : List ref} {r : ref} {n : Nat}
    (hT : (tabletype.«%%%» a0 (.«[%..%]» i0 j0) rt0) = .«%%%» .I32 lim rt)
    (hi : i1.1 = refs.length + n) (hb : ((i1.1 : Nat) : Int) ≤ ((2 ^ «$size» a0.to_numtype : Nat) : Int) - ((1 : Nat) : Int))
    (ht : t = { TYPE := .«%%%» a0 (.«[%..%]» i0 j0) rt0, REFS := refs })
    (hm : ti' = { TYPE := .«%%%» a0 (.«[%..%]» i1 j0) rt0, REFS := refs.append (List.replicate n r) }) :
    ti' = growt t n r ∧ t.REFS.length + n < 2 ^ 32 := by
  cases hT; subst ht hm
  cases i1 with
  | «%» v =>
  simp only at hi hb
  subst hi
  refine ⟨rfl, ?_⟩
  have : «$size» addrtype.I32.to_numtype = 32 := rfl
  rw [this] at hb; simp only; omega

@[wpe_ld] theorem strefs_smemSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (bs : List byte) :
    strefs (smemSet S m' y ea bs) m x = strefs S m x := by simp only [strefs, stable_smemSet]
@[wpe_ld] theorem strefs_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) :
    strefs (sgSet S m' y v) m x = strefs S m x := by simp only [strefs, stable_sgSet]
@[wpe_ld] theorem stlen_smemSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (bs : List byte) :
    stlen (smemSet S m' y ea bs) m x = stlen S m x := by simp only [stlen, strefs_smemSet]
@[wpe_ld] theorem stlen_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) :
    stlen (sgSet S m' y v) m x = stlen S m x := by simp only [stlen, strefs_sgSet]
@[wpe_ld] theorem sref_smemSet (S : store) (m m' : moduleinst) (x y : idx) (ea i : Nat) (bs : List byte) :
    sref (smemSet S m' y ea bs) m x i = sref S m x i := by simp only [sref, strefs_smemSet]
@[wpe_ld] theorem sref_sgSet (S : store) (m m' : moduleinst) (x y : idx) (i : Nat) (v : val) :
    sref (sgSet S m' y v) m x i = sref S m x i := by simp only [sref, strefs_sgSet]
@[wpe_ld] theorem strefs_selemDrop (S : store) (m m' : moduleinst) (x y : idx) :
    strefs (selemDrop S m' y) m x = strefs S m x := by unfold strefs stable; rw [(selemDrop_other S m' y).2.2.2]
theorem tabOk_smemSet {S : store} {m : moduleinst} {x : idx} (m' : moduleinst) (y : idx) (ea : Nat) (bs : List byte) (h : TabOk S m x) :
    TabOk (smemSet S m' y ea bs) m x := by unfold TabOk; rw [stable_smemSet]; exact h
theorem tabOk_sgSet {S : store} {m : moduleinst} {x : idx} (m' : moduleinst) (y : idx) (v : val) (h : TabOk S m x) :
    TabOk (sgSet S m' y v) m x := by unfold TabOk; rw [stable_sgSet]; exact h
@[wpe_ld] theorem sref_stabSet_same {S : store} {m : moduleinst} {x : idx} {i : Nat} {r : ref} (h : i < stlen S m x) :
    sref (stabSet S m x i [r]) m x i = r := by
  unfold sref; rw [strefs_stabSet, rsplice_single h, List.getElem?_set_self h]; rfl
@[wpe_ld] theorem sref_stabSet_ne {S : store} {m : moduleinst} {x : idx} {i j : Nat} {r : ref} (h : i < stlen S m x) (hj : i ≠ j) :
    sref (stabSet S m x i [r]) m x j = sref S m x j := by
  unfold sref; rw [strefs_stabSet, rsplice_single h, List.getElem?_set_ne hj]
@[wpe_ld] theorem memOk_stabSet (S : store) (m m' : moduleinst) (x y : idx) (ea : Nat) (rs : List ref) :
    MemOk (stabSet S m' y ea rs) m x ↔ MemOk S m x := by unfold MemOk smem; rw [(stabSet_other S m' y ea rs).1]
@[wpe_ld] theorem memOk_sgrowt (S : store) (m m' : moduleinst) (x y : idx) (n : Nat) (v : ref) :
    MemOk (sgrowt S m' y n v) m x ↔ MemOk S m x := by unfold MemOk smem; rw [(sgrowt_other S m' y n v).1]
@[wpe_ld] theorem memOk_selemDrop (S : store) (m m' : moduleinst) (x y : idx) :
    MemOk (selemDrop S m' y) m x ↔ MemOk S m x := by unfold MemOk smem; rw [(selemDrop_other S m' y).1]

/-! ## 조각 (`elem`, `data`) -/

/-- 원소 조각 `y`의 내용. 버린 뒤에는 `[]` -/
def serefs (S : store) (m : moduleinst) (y : idx) : List ref :=
  ((m.ELEMS[uval y]? >>= fun a => S.ELEMS[a]?).map (·.REFS)).getD []
/-- 자료 조각 `y`의 내용. 버린 뒤에는 `[]` -/
def sdbytes (S : store) (m : moduleinst) (y : idx) : List byte :=
  ((m.DATAS[uval y]? >>= fun a => S.DATAS[a]?).map (·.BYTES)).getD []
/-- 원소 조각 `y`가 있다 -/
def ElemOk (S : store) (m : moduleinst) (y : idx) : Prop := (m.ELEMS[uval y]? >>= fun a => S.ELEMS[a]?).isSome
/-- 자료 조각 `y`가 있다 -/
def DataOk (S : store) (m : moduleinst) (y : idx) : Prop := (m.DATAS[uval y]? >>= fun a => S.DATAS[a]?).isSome
theorem elem_mk (S : store) (F : frame) (y : idx) : «$elem» (.«%;%» S F) y = (F.MODULE.ELEMS[uval y]? >>= fun a => S.ELEMS[a]?) := by
  cases y; simp [«$elem», «$fof», «$sof», «$store», «$frame», uval, bind]
theorem data_mk (S : store) (F : frame) (y : idx) : «$data» (.«%;%» S F) y = (F.MODULE.DATAS[uval y]? >>= fun a => S.DATAS[a]?) := by
  cases y; simp [«$data», «$fof», «$sof», «$store», «$frame», uval, bind]
theorem erefs_mk (S : store) (F : frame) (y : idx) : erefs (.«%;%» S F) y = serefs S F.MODULE y := by
  unfold erefs serefs; rw [elem_mk]; cases (F.MODULE.ELEMS[uval y]? >>= fun a => S.ELEMS[a]?) <;> rfl
theorem segBytes_mk (S : store) (F : frame) (y : idx) : segBytes (.«%;%» S F) y = sdbytes S F.MODULE y := by
  unfold segBytes sdbytes; rw [data_mk]; cases (F.MODULE.DATAS[uval y]? >>= fun a => S.DATAS[a]?) <;> rfl
theorem sdataDrop_other (S : store) (m : moduleinst) (y : idx) :
    (sdataDrop S m y).MEMS = S.MEMS ∧ (sdataDrop S m y).GLOBALS = S.GLOBALS ∧ (sdataDrop S m y).TABLES = S.TABLES := by
  unfold sdataDrop; split <;> exact ⟨rfl, rfl, rfl⟩
@[wpe_ld] theorem smbytes_sdataDrop (S : store) (m m' : moduleinst) (x y : idx) :
    smbytes (sdataDrop S m' y) m x = smbytes S m x := by simp only [smbytes, (sdataDrop_other S m' y).1]
@[wpe_ld] theorem sld32_sdataDrop (S : store) (m m' : moduleinst) (x y : idx) (e : Nat) :
    sld32 (sdataDrop S m' y) m x e = sld32 S m x e := by simp only [sld32, sld, smbytes_sdataDrop]
@[wpe_ld] theorem sld_sdataDrop (S : store) (m m' : moduleinst) (x y : idx) (k e : Nat) :
    sld k (sdataDrop S m' y) m x e = sld k S m x e := by simp only [sld, smbytes_sdataDrop]
@[wpe_ld] theorem sgval_sdataDrop (S : store) (m m' : moduleinst) (x y : idx) :
    sgval (sdataDrop S m' y) m x = sgval S m x := by simp only [sgval, (sdataDrop_other S m' y).2.1]
@[wpe_ld] theorem strefs_sdataDrop (S : store) (m m' : moduleinst) (x y : idx) :
    strefs (sdataDrop S m' y) m x = strefs S m x := by unfold strefs stable; rw [(sdataDrop_other S m' y).2.2]
@[wpe_ld] theorem memOk_sdataDrop (S : store) (m m' : moduleinst) (x y : idx) :
    MemOk (sdataDrop S m' y) m x ↔ MemOk S m x := by unfold MemOk smem; rw [(sdataDrop_other S m' y).1]

/-! ## `table.size` -/

theorem wp_table_size_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx}
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (ht : TabOk S F.MODULE x)
    (hk : stlen S F.MODULE x < 2 ^ 32 → WPK R Φ (.«%;%» S F) (V ++ [.CONST .I32 (uN.«%» (stlen S F.MODULE x))] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.SIZE» x] ++ rest) := by
  obtain ⟨t, lim, rt, ht1, ht2, hlt⟩ := ht
  have htab : «$table» (.«%;%» S F) x = some t := by rwa [table_mk]
  have hlen : stlen S F.MODULE x = t.REFS.length := by unfold stlen strefs; rw [ht1]; rfl
  obtain ⟨hlim, hrt⟩ : limits.wf lim ∧ reftype.wf rt := by
    have hw := table_wf hz htab
    cases hw with
    | mk h _ => simp only at ht2; subst ht2; cases h; exact ⟨‹_›, ‹_›⟩
  have hi : instr.wf (.«TABLE.SIZE» x) := .«TABLE.SIZE» hx
  rw [hlen] at hk
  refine wp_ops_e (ops := []) (k := 0) (by simp) rfl hz hVa hV hrest rfl (by simp) (by simp) hi ?_ ?_
  · refine ⟨_, [.CONST .I32 (uN.«%» t.REFS.length)], «Base.TABLE.SIZE.sound» (.«r_table.size_I32»
      (lim := lim) (rt := rt) ?_ hz hx hlim hrt ?_ ?_ hz ?_ ?_), hz, constwf (u32wf _ hlt)⟩
    · rw [uok hlt]; rfl
    · simp [htab, bind, Option.bind]
    · simp [htab, ht2, bind, Option.bind]
    · intro v hv; simp [cfgL] at hv; subst hv; exact hi
    · exact constwf (u32wf _ hlt)
  · intro V2 z' l'' hb
    change «Base.TABLE.SIZE» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«TABLE.SIZE» x]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«r_table.size_I32» _ _ n1 _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e2); cases hl
      injection hc' with e3 e4; subst e3 e4
      rw [htab] at a6
      simp only [bind, Option.bind, Option.some.injEq] at a6
      obtain rfl : n1 = t.REFS.length := (ofDec a6).symm
      refine ⟨rfl, fun _ => ⟨keep_refl _, ?_⟩⟩
      simp only [List.take_length, Nat.sub_zero, cfgS]
      exact hk hlt
    | «r_table.size_I64» a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e2); cases hl
      rw [htab] at a7; simp [bind, Option.bind, ht2] at a7

/-! ## `table.grow` -/

theorem growtable_inv {t ti' : tableinst} {lim : limits} {rt : reftype} {n : Nat} {r : ref}
    (hT : t.TYPE = .«%%%» .I32 lim rt) (h : «$growtable» t n r = some (some ti')) :
    ti' = growt t n r ∧ t.REFS.length + n < 2 ^ 32 := by
  unfold «$growtable» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, -, hk⟩ := guessC_some hv
    clear hv
    destr
    try simp only at hk
    peel hk
    simp only [Option.some.injEq, bind, Option.bind_eq_some_iff, decide_eq_true_eq] at *
    destr; undec; subst_vars
    exact growtable_fin hT ‹_› ‹_› rfl rfl

theorem wp_table_grow_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {n : Nat} {r : ref}
    (hops : V.drop (V.length - 2) = [ref.to_instr r, .CONST .I32 (uN.«%» n)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hn : n < 2 ^ 32)
    (hr : ref.wf r) (ht : TabOk S F.MODULE x)
    (hR : ∀ s s', R.keep s s')
    (hfail : WPK R Φ (.«%;%» S F) (V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» 4294967295)] ++ rest))
    (hk : stlen S F.MODULE x + n < 2 ^ 32 → state.wf (.«%;%» (sgrowt S F.MODULE x n r) F) →
      WPK R Φ (.«%;%» (sgrowt S F.MODULE x n r) F) (V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» (stlen S F.MODULE x))] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.GROW» x] ++ rest) := by
  obtain ⟨t, lim, rt, ht1, ht2, hlt⟩ := ht
  have htab : «$table» (.«%;%» S F) x = some t := by rwa [table_mk]
  have hlen : stlen S F.MODULE x = t.REFS.length := by unfold stlen strefs; rw [ht1]; rfl
  have hi : instr.wf (.«TABLE.GROW» x) := .«TABLE.GROW» hx
  have hw : ∀ t', «$with_tableinst» (.«%;%» S F) x t' = some (.«%;%» (stabPut S F.MODULE x t') F) := by
    intro t'
    cases x with
    | «%» xk =>
    unfold stable at ht1
    unfold «$with_tableinst» stabPut
    simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at ht1 ⊢
    cases ha : F.MODULE.TABLES[xk]? with
    | none => simp [ha] at ht1
    | some a =>
      simp only [ha] at ht1 ⊢
      simp [listModify, ht1]
  have hs : sgrowt S F.MODULE x n r = stabPut S F.MODULE x (growt t n r) := by unfold sgrowt; rw [ht1]
  refine wp_ops_d hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi ?_ ?_
  · exact ⟨_, [.CONST .I32 (uN.«%» 4294967295)], «Base.TABLE.GROW.sound» (.«s_table.grow-fail_I32» rfl (by rw [uok hn]; rfl) hz hr hx),
      hz, constwf (u32wf _ (by decide))⟩
  · intro V2 z' l'' hb
    change «Base.TABLE.GROW» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«TABLE.GROW» x]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | @«s_table.grow-succeed_I32» _ r1 n1 _ ti _ a1 a2 a3 a4 a5 a6 a7 a8 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2); cases hl
      subst hc'
      rw [htab, hw] at a1
      simp only [bind, Option.bind, uok hlt, Option.some.injEq, config.«%;%».injEq] at a1
      obtain ⟨rfl, rfl⟩ := a1
      refine ⟨rfl, by simp [sdepth], fun he => ?_⟩
      injection he with h1 h2; injection h2 with h2; injection h2 with _ h2; injection h2 with h2
      have h1 := ref_to_instr_inj h1; subst h1; subst h2
      rw [htab] at a8
      have hg : «$growtable» t n1 r1 = some (some ti) := by
        simp only [bind, Option.bind] at a8
        cases hg : «$growtable» t n1 r1 with
        | none => rw [hg] at a8; cases a8
        | some o =>
          cases o with
          | none => rw [hg] at a8; cases a8
          | some t2 => rw [hg] at a8; simp only [id, Option.some.injEq] at a8; rw [ofDec a8]
      obtain ⟨rfl, hb⟩ := growtable_inv ht2 hg
      rw [← hs, ← hlen]
      exact ⟨.inr (hR _ _), hk (by omega) (hs ▸ stabPut_wf hz a6)⟩
    | «s_table.grow-succeed_I64» a1 a2 a3 a4 a5 a6 a7 a8 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2); cases hl
      subst hc'
      refine ⟨rfl, ?_, fun he => by injection he with h1 h2; injection h2 with h2; injection h2 with h2; cases h2⟩
      rw [htab, hw] at a1
      simp only [bind, Option.bind] at a1
      cases hq : @uN.«%».ok? 64 t.REFS.length with
      | none => rw [hq] at a1; cases a1
      | some q => rw [hq] at a1; cases a1; simp [sdepth]
    | «s_table.grow-fail_I32» a1 a2 a3 a4 a5 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2); cases hl
      subst hc'
      cases (show some (config.«%;%» (state.«%;%» S F) [.CONST .I32 (uN.«%» 4294967295)]) = some _ from a1)
      exact ⟨rfl, by simp [sdepth], fun _ => ⟨keep_refl _, hfail⟩⟩
    | «s_table.grow-fail_I64» a1 a2 a3 a4 a5 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2); cases hl
      subst hc'
      cases (show some (config.«%;%» (state.«%;%» S F) [.CONST .I64 (uN.«%» 18446744073709551615)]) = some _ from a1)
      exact ⟨rfl, by simp [sdepth], fun he => by injection he with h1 h2; injection h2 with h2; injection h2 with h2; cases h2⟩

/-! ## `table.get`, `table.set` -/

theorem wp_table_get_s {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {i : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» i)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hi : i < 2 ^ 32)
    (hb : i < stlen S F.MODULE x)
    (hk : ref.wf (sref S F.MODULE x i) → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [ref.to_instr (sref S F.MODULE x i)] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.GET» x] ++ rest) := by
  have hb' : i < (trefs (.«%;%» S F) x).length := by rw [trefs_mk]; exact hb
  obtain ⟨t, ht, htr⟩ := table_of_trefs (z := .«%;%» S F) (x := x) (by omega)
  rw [trefs_mk] at htr hb'
  have hg : t.REFS[i]? = some (sref S F.MODULE x i) := by rw [htr]; exact sref_get hb
  have hrw : ref.wf (sref S F.MODULE x i) := by
    have hw := table_wf hz ht
    cases hw with
    | mk _ h => exact h _ (List.mem_of_getElem? hg)
  have hwi : instr.wf (.«TABLE.GET» x) := .«TABLE.GET» hx
  refine wp_out_e (fun r => r = [ref.to_instr (sref S F.MODULE x i)]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwi
    (by rintro _ rfl; simpa [WfL] using ref_instr_wf hrw) ⟨_, rfl, ?_⟩ ?_ (by rintro _ rfl; exact hk hrw)
  · refine «Base.TABLE.GET.sound» (.«r_table.get-val_I32» (by rw [ht]; simp only [bind, Option.bind]; rw [hg]) hz (u32wf _ hi) hx
      (by rw [ht]; simp only [bind, Option.bind]; rw [htr]; exact congrArg some (decide_eq_true hb')) hz ?_ ?_)
    · intro v hv; simp [cfgL] at hv; rcases hv with rfl | rfl
      · exact ciwf hi
      · exact hwi
    · simpa using ref_instr_wf hrw
  · intro V2 z' l'' hb2
    change «Base.TABLE.GET» _ _ at hb2
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«TABLE.GET» x]) = c at hb2
    generalize hc' : config.«%;%» z' l'' = c' at hb2
    cases hb2
    all_goals (injection hc with e1 e2; subst e1
               obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2); cases hl
               refine ⟨rfl, fun he => ?_⟩
               first | (injection he with he; injection he with he; cases he; done) | skip)
    · exfalso
      injection he with he; cases he
      have hh : (_ : Option Bool) = some true := ‹_›
      rw [ht] at hh; simp only [bind, Option.bind, Option.some.injEq] at hh
      have := ofDec hh; rw [htr] at this; omega
    · injection he with he; cases he
      injection hc' with e3 e4; subst e3 e4
      have hh : (_ : Option (List instr)) = some l'' := ‹_›
      rw [ht] at hh; simp only [bind, Option.bind] at hh; rw [hg] at hh
      exact ⟨rfl, (Option.some.inj hh).symm⟩

theorem wp_table_set_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {i : Nat} {r : ref}
    (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» i), ref.to_instr r])
    (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hi : i < 2 ^ 32) (hr : ref.wf r)
    (hb : i < stlen S F.MODULE x)
    (hk : state.wf (.«%;%» (stabSet S F.MODULE x i [r]) F) →
      WPK R Φ (.«%;%» (stabSet S F.MODULE x i [r]) F) (V.take (V.length - 2) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.SET» x] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 2))
  rw [e2] at e hk; rw [e]
  exact wp_table_set hR hz hvals hrest hi hr hx (by rw [trefs_mk]; exact hb)
    (hk (tabSet_wf hz (by simpa using hr) : state.wf (tabSet (.«%;%» S F) x i [r])))

/-! ## `table.init`, `elem.drop` -/

theorem wp_table_init_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {i j n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)])
    (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32)
    (h1 : i + n ≤ stlen S F.MODULE x) (h2 : j + n ≤ (serefs S F.MODULE y).length)
    (hk : state.wf (.«%;%» (stabSet S F.MODULE x i (((serefs S F.MODULE y).drop j).take n)) F) →
      WPK R Φ (.«%;%» (stabSet S F.MODULE x i (((serefs S F.MODULE y).drop j).take n)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.INIT» x y] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 3))
  rw [e2] at e hk; rw [e]
  simp only [← erefs_mk] at h2 hk
  exact wp_table_init_run hR hx hy n hz hvals hrest hi hj (by rw [trefs_mk]; exact h1) h2
    (hk (tabSet_wf hz (fun b hb => erefs_wf hz b (List.mem_of_mem_drop (List.mem_of_mem_take hb))) :
      state.wf (tabSet (.«%;%» S F) x i _)))

theorem wp_elem_drop_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {y : idx}
    (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hy : idx.wf y)
    (h : ElemOk S F.MODULE y)
    (hk : state.wf (.«%;%» (selemDrop S F.MODULE y) F) → WPK R Φ (.«%;%» (selemDrop S F.MODULE y) F) (V ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ELEM.DROP» y] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  exact wp_elem_drop hR hz hvals hrest hy (by rw [elem_mk]; exact h) (hk (elemDrop_wf hz : state.wf (elemDrop (.«%;%» S F) y)))

/-! ## `memory.init`, `data.drop` -/

theorem wp_memory_init_s {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {i j n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)])
    (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32)
    (h1 : i + n ≤ (smbytes S F.MODULE x).length) (h2 : j + n ≤ (sdbytes S F.MODULE y).length)
    (hk : state.wf (.«%;%» (smemSet S F.MODULE x i (((sdbytes S F.MODULE y).drop j).take n)) F) →
      WPK R Φ (.«%;%» (smemSet S F.MODULE x i (((sdbytes S F.MODULE y).drop j).take n)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.INIT» x y] ++ rest) := by
  simp only [← segBytes_mk] at h2 hk
  exact wp_memory_init_e hR hA hops hz hVa hV hrest hx hy hi hj h1 h2 hk

theorem wp_data_drop_s {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {y : idx}
    (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hy : idx.wf y) (h : DataOk S F.MODULE y)
    (hk : state.wf (.«%;%» (sdataDrop S F.MODULE y) F) → WPK R Φ (.«%;%» (sdataDrop S F.MODULE y) F) (V ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«DATA.DROP» y] ++ rest) :=
  wp_data_drop_e hR hz hVa hV hrest hy (by rw [data_mk]; exact h) hk

/-! ## `table.fill` -/

abbrev tfl (x : idx) (d : Nat) (r : ref) (n : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» n), .«TABLE.FILL» x]
abbrev tflS (x : idx) (d : Nat) (r : ref) (k : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .«TABLE.SET» x,
    .CONST .I32 (uN.«%» (d + 1)), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» k), .«TABLE.FILL» x]

theorem val_to_instr_inj {a b : val} (h : val.to_instr a = val.to_instr b) : a = b := by
  rcases a with _ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> rcases b with _ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [val.to_instr, instr.CONST.injEq, instr.VCONST.injEq, reduceCtorEq] at h ⊢ <;> first
    | (obtain ⟨rfl, h⟩ := h; cases h; rfl)
    | (obtain ⟨-, h⟩ := h; cases h; rfl)
    | (cases h; rfl)
    | rfl

set_option hygiene false in
/-- `Step_read.else…`의 부정: 피연산자 셋짜리 명령. 남는 것은 앞선 규칙들의 조건이다. -/
macro "else3 " t:term : tactic => `(tactic| (
  intro h
  generalize hc : config.«%;%» z $t = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | (injection e2 with e3 _; injection e3 with h'; cases h'; done)
               | (injection e2 with _ e2; injection e2 with e3 _; injection e3 with h'; cases h'; done)
               | (injection e2 with _ e2; injection e2 with _ e2; injection e2 with e3 _; injection e3 with h'; cases h'; done)
               | skip)
  all_goals (injection e2 with e3 e2; injection e3 with _ e3; cases e3
             injection e2 with e4 e2
             injection e2 with e5 e2; injection e5 with _ e5; injection e5 with e5
             injection e2 with e6 _; injection e6)
  all_goals (subst_vars)))

theorem tlen_bad {z : state} {x : idx} {a : Nat} (h1 : a ≤ (trefs z x).length)
    (h : ((((«$table» z x) >>= fun v1 => some v1.REFS) >>= fun v2 => some v2.length) >>= fun v3 => some v3) >>= (fun v4 => some (decide (a > v4))) = some true) : False := by
  unfold trefs at h1
  cases hm : «$table» z x with
  | none => rw [hm] at h; cases h
  | some t => rw [hm] at h h1; simp only [bind, Option.bind, Option.some.injEq] at h; have := ofDec h; simp only at h1; omega

theorem not_tf33 {z : state} {x : idx} {d n : Nat} {r : ref} (h1 : d + n ≤ (trefs z x).length) :
    ¬ «Step_read.else33» (.«%;%» z (tfl x d r n)) := by
  else3 (tfl x d r n)
  exact tlen_bad h1 ‹_›
theorem not_tf35 {z : state} {x : idx} {d n : Nat} {r : ref} (h1 : d + n ≤ (trefs z x).length) (hn : n ≠ 0) :
    ¬ «Step_read.else35» (.«%;%» z (tfl x d r n)) := by
  else3 (tfl x d r n)
  · exact tlen_bad h1 ‹_›
  · exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)

theorem tfill_inv {z z' : state} {x : idx} {V2 l'' : List instr} {d n : Nat} {r : ref} (hd : d + n < 2 ^ 32)
    (h1 : d + n ≤ (trefs z x).length)
    (hb : BaseOf (.«TABLE.FILL» x) (.«%;%» z (V2 ++ [.«TABLE.FILL» x])) (.«%;%» z' l'')) :
    V2.length = 3 ∧ (V2 = [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» n)] → z' = z ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ l'' = tflS x d r k))) := by
  change «Base.TABLE.FILL» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«TABLE.FILL» x]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2); cases hl
             refine ⟨rfl, fun he => ?_⟩
             first | (injection he with he; injection he with he; cases he; done) | skip)
  all_goals (simp only [List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3⟩ := he
             cases g1; obtain rfl := val_to_instr_inj g2; injection g3 with _ g3; injection g3 with g3; obtain rfl := g3.symm
             injection hc' with e3 e4; subst e3 e4)
  · exact (tlen_bad h1 ‹_›).elim
  · exact ⟨rfl, .inl ⟨of_decide_eq_true ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr ?_⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else35» _›
      exact .«table.fill-zero_I32» ‹_› ‹_› ‹_› ‹_› ‹_› (not_tf33 h1) (decide_eq_true h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : d + (k + 1) < 2 ^ 32 := hd
    simp only [bind, Option.bind, itn1, uok32 (show d + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm

theorem rvi_wf {r : ref} (h : ref.wf r) : instr.wf (val.to_instr (ref.to_val r)) := by rw [ref_to_val_instr]; exact ref_instr_wf h
theorem rvi_val (r : ref) : isValI (val.to_instr (ref.to_val r)) = true := isValI_to_instr _

theorem step_tfill {z : state} {x : idx} {d n : Nat} {r : ref} (hz : state.wf z) (hx : idx.wf x)
    (hd : d + n < 2 ^ 32) (hr : ref.wf r) (h1 : d + n ≤ (trefs z x).length) :
    ∃ l, Step (.«%;%» z (tfl x d r n)) (.«%;%» z l) ∧ WfL l := by
  have hf : instr.wf (.«TABLE.FILL» x) := .«TABLE.FILL» hx
  have hs : instr.wf (.«TABLE.SET» x) := .«TABLE.SET» hx
  have hw : WfL (tfl x d r n) := by
    simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ciwf (by omega), rvi_wf hr, ciwf (by omega), hf⟩
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.TABLE.FILL.sound» (.«r_table.fill-zero_I32» (val' := ref.to_val r) hok hz (u32wf _ (by omega)) (ref_val_wf hr) hx (not_tf33 h1)
      (by decide) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hrs : WfL (tflS x d r k) := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨ciwf (by omega), rvi_wf hr, hs, ciwf (by omega), rvi_wf hr, ciwf (by omega), hf⟩
    refine ⟨_, «Base.TABLE.FILL.sound» (.«r_table.fill-succ_I32» (val' := ref.to_val r) ?_ hok hz (u32wf _ (by omega)) (ref_val_wf hr) hx
      (not_tf35 h1 (by omega)) hz hw hrs), hrs⟩
    simp only [bind, Option.bind, itn1, uok32 (show d + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
    rfl

theorem wp_table_fill_run {Φ : state → List instr → Prop} {x : idx} (hR : ∀ s s', R.keep s s') (hx : idx.wf x) {r : ref} (hr : ref.wf r) :
    ∀ (n : Nat) {z : state} {vals : List val} {rest : List instr} {d : Nat},
      state.wf z → (∀ v ∈ vals, val.wf v) → WfL rest → d + n < 2 ^ 32 → d + n ≤ (trefs z x).length →
      WPK R Φ (tabSet z x d (List.replicate n r)) (vals.map val.to_instr ++ rest) →
      WPK R Φ z (vals.map val.to_instr ++ tfl x d r n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro z vals rest d hz hvals hrest hd h1 hk
    rw [show List.replicate 0 r = [] from rfl, tabSet_nil (by omega)] at hk
    have := wp_ops_e (R := R) (Φ := Φ) (V := vals.map val.to_instr ++ [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» 0)]) (rest := rest)
      (ops := [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» 0)]) (i := .«TABLE.FILL» x) (k := 3) (by simp) rfl hz
      (allVal_append.mpr ⟨allVal_map _, by simp only [AllVal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨rfl, rvi_val r, rfl⟩⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ciwf (by omega), rvi_wf hr, ciwf (by omega)⟩⟩)
      hrest rfl (by simp) (by simp) (.«TABLE.FILL» hx)
      (by obtain ⟨l, h, hl⟩ := step_tfill hz hx hd hr h1; exact ⟨_, l, h, hz, hl⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := tfill_inv (r := r) hd h1 hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, ⟨-, rfl⟩ | ⟨k', h, -⟩⟩ := h4 he
        · exact ⟨keep_refl _, by simpa using hk⟩
        · omega)
    simpa using this
  | succ k ih =>
    intro z vals rest d hz hvals hrest hd h1 hk
    have := wp_ops_e (R := R) (Φ := Φ) (V := vals.map val.to_instr ++ [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» (k + 1))]) (rest := rest)
      (ops := [.CONST .I32 (uN.«%» d), val.to_instr (ref.to_val r), .CONST .I32 (uN.«%» (k + 1))]) (i := .«TABLE.FILL» x) (k := 3) (by simp) rfl hz
      (allVal_append.mpr ⟨allVal_map _, by simp only [AllVal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨rfl, rvi_val r, rfl⟩⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ciwf (by omega), rvi_wf hr, ciwf (by omega)⟩⟩)
      hrest rfl (by simp) (by simp) (.«TABLE.FILL» hx)
      (by obtain ⟨l, h, hl⟩ := step_tfill hz hx hd hr h1; exact ⟨_, l, h, hz, hl⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := tfill_inv (r := r) hd h1 hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, ⟨h, -⟩ | ⟨k', h, rfl⟩⟩ := h4 he
        · omega
        obtain rfl : k' = k := by omega
        refine ⟨keep_refl _, ?_⟩
        have hz1 : state.wf (tabSet z' x d [r]) := tabSet_wf hz (by simpa using hr)
        have h5 := ih (z := tabSet z' x d [r]) (vals := vals) (rest := rest) (d := d + 1) hz1 hvals hrest (by omega)
          (by rw [trefs_tabSet, rsplice_length]; omega) (by rw [tabSet_cons (by simp; omega)]; exact hk)
        have h6 := wp_table_set (R := R) (Φ := Φ) hR hz hvals (rest := tfl x (d + 1) r k' ++ rest) (wfL_append.mpr ⟨by
            simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
            exact ⟨ciwf (by omega), rvi_wf hr, ciwf (by omega), .«TABLE.FILL» hx⟩, hrest⟩) (i := d) (by omega) hr hx (by omega) (by simpa using h5)
        rw [← ref_to_val_instr] at h6
        simpa using h6)
    simpa using this

theorem wp_table_fill_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {d n : Nat} {r : ref}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» d), ref.to_instr r, .CONST .I32 (uN.«%» n)])
    (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hr : ref.wf r)
    (hd : d + n < 2 ^ 32) (h1 : d + n ≤ stlen S F.MODULE x)
    (hk : state.wf (.«%;%» (stabSet S F.MODULE x d (List.replicate n r)) F) →
      WPK R Φ (.«%;%» (stabSet S F.MODULE x d (List.replicate n r)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.FILL» x] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 3))
  rw [e2] at e hk; rw [e, ← ref_to_val_instr]
  have := wp_table_fill_run (R := R) (Φ := Φ) hR hx hr n (z := .«%;%» S F) (rest := rest) (d := d) hz hvals hrest hd (by rw [trefs_mk]; exact h1)
    (hk (tabSet_wf hz (fun b hb => by rw [(List.mem_replicate.mp hb).2]; exact hr) : state.wf (tabSet (.«%;%» S F) x d _)))
  simpa using this

/-! ## `table.copy` -/

abbrev tcl (x y : idx) (d s n : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» n), .«TABLE.COPY» x y]
abbrev tcLe (x y : idx) (d s k : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .«TABLE.GET» y, .«TABLE.SET» x,
    .CONST .I32 (uN.«%» (d + 1)), .CONST .I32 (uN.«%» (s + 1)), .CONST .I32 (uN.«%» k), .«TABLE.COPY» x y]
abbrev tcGt (x y : idx) (d s k : Nat) : List instr :=
  [.CONST .I32 (uN.«%» (d + k)), .CONST .I32 (uN.«%» (s + k)), .«TABLE.GET» y, .«TABLE.SET» x,
    .CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» k), .«TABLE.COPY» x y]

theorem tlen2_bad {z : state} {x y : idx} {a b : Nat} (h1 : a ≤ (trefs z x).length) (h2 : b ≤ (trefs z y).length)
    (h : ((((«$table» z x) >>= fun v5 => some v5.REFS) >>= fun v6 => some v6.length) >>= fun v7 => some v7) >>= (fun v8 => some (decide (a > v8))) >>=
      (fun v9 => (((((«$table» z y) >>= fun v1 => some v1.REFS) >>= fun v2 => some v2.length) >>= fun v3 => some v3) >>= fun v4 => some (decide (b > v4))) >>=
        fun v10 => some (v9 || v10)) = some true) : False := by
  unfold trefs at h1 h2
  cases hm : «$table» z x with
  | none => rw [hm] at h; cases h
  | some t =>
    cases hn : «$table» z y with
    | none => rw [hm, hn] at h; cases h
    | some t' =>
      rw [hm, hn] at h; rw [hm] at h1; rw [hn] at h2
      simp only [bind, Option.bind, Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq] at h h1 h2; omega

theorem not_tc45 {z : state} {x y : idx} {d s n : Nat} (h1 : d + n ≤ (trefs z x).length) (h2 : s + n ≤ (trefs z y).length) :
    ¬ «Step_read.else45» (.«%;%» z (tcl x y d s n)) := by
  else3 (tcl x y d s n)
  injection e4 with _ e4; cases e4
  exact tlen2_bad h1 h2 ‹_›
theorem not_tc53 {z : state} {x y : idx} {d s n : Nat} (h1 : d + n ≤ (trefs z x).length) (h2 : s + n ≤ (trefs z y).length) (hn : n ≠ 0) :
    ¬ «Step_read.else53» (.«%;%» z (tcl x y d s n)) := by
  else3 (tcl x y d s n)
  · injection e4 with _ e4; cases e4
    exact tlen2_bad h1 h2 ‹_›
  · exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)
theorem not_tc61 {z : state} {x y : idx} {d s n : Nat} (h1 : d + n ≤ (trefs z x).length) (h2 : s + n ≤ (trefs z y).length) (hn : n ≠ 0)
    (hd : s < d) : ¬ «Step_read.else61» (.«%;%» z (tcl x y d s n)) := by
  else3 (tcl x y d s n)
  · injection e4 with _ e4; cases e4
    exact tlen2_bad h1 h2 ‹_›
  · exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)
  · injection e4 with _ e4; cases e4
    have := of_decide_eq_true ‹decide (_ ≤ _) = true›
    simp only at this; omega

theorem tcopy_inv {z z' : state} {x y : idx} {V2 l'' : List instr} {d s n : Nat} (hd : d + n < 2 ^ 32) (hs : s + n < 2 ^ 32)
    (h1 : d + n ≤ (trefs z x).length) (h2 : s + n ≤ (trefs z y).length)
    (hb : BaseOf (.«TABLE.COPY» x y) (.«%;%» z (V2 ++ [.«TABLE.COPY» x y])) (.«%;%» z' l'')) :
    V2.length = 3 ∧ (V2 = [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» n)] → z' = z ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ d ≤ s ∧ l'' = tcLe x y d s k) ∨
       (∃ k, n = k + 1 ∧ s < d ∧ l'' = tcGt x y d s k))) := by
  change «Base.TABLE.COPY» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«TABLE.COPY» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2); cases hl
             refine ⟨rfl, fun he => ?_⟩
             first | (cases he; done) | skip)
  all_goals (simp only [List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3⟩ := he
             cases g1; cases g2; injection g3 with _ g3; injection g3 with g3; obtain rfl := g3.symm
             injection hc' with e3 e4; subst e3 e4)
  · exact (tlen2_bad h1 h2 ‹_›).elim
  · exact ⟨rfl, .inl ⟨of_decide_eq_true ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr (.inl ?_)⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else53» _›
      exact .«table.copy-zero_I32_I32_I32» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_tc45 h1 h2) (decide_eq_true h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, of_decide_eq_true ‹decide (_ ≤ _) = true›, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : d + (k + 1) < 2 ^ 32 := hd
    have hs' : s + (k + 1) < 2 ^ 32 := hs
    simp only [bind, Option.bind, itn1, uok32 (show d + 1 < 2 ^ 32 by omega), uok32 (show s + 1 < 2 ^ 32 by omega),
      uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm
  · refine ⟨rfl, .inr (.inr ?_)⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else61» _›
      exact .«table.copy-zero_I32_I32_I32» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_tc45 h1 h2) (decide_eq_true h0)
    have hlt : s < d := Nat.lt_of_not_le fun hle => by
      refine absurd ?_ ‹¬ «Step_read.else61» _›
      exact .«table.copy-le_I32_I32_I32» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_tc53 h1 h2 hn) (decide_eq_true hle)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, hlt, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : d + (k + 1) < 2 ^ 32 := hd
    have hs' : s + (k + 1) < 2 ^ 32 := hs
    simp only [bind, Option.bind, ← Nat.add_assoc, itn1,
      uok32 (show d + k < 2 ^ 32 by omega), uok32 (show s + k < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm

theorem tcl_wf {x y : idx} {d s n : Nat} (hx : idx.wf x) (hy : idx.wf y) (hd : d < 2 ^ 32) (hs : s < 2 ^ 32) (hn : n < 2 ^ 32) :
    WfL (tcl x y d s n) := by
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ciwf hd, ciwf hs, ciwf hn, .«TABLE.COPY» hx hy⟩

theorem step_tcopy {z : state} {x y : idx} {d s n : Nat} (hz : state.wf z) (hx : idx.wf x) (hy : idx.wf y)
    (hd : d + n < 2 ^ 32) (hs : s + n < 2 ^ 32) (h1 : d + n ≤ (trefs z x).length) (h2 : s + n ≤ (trefs z y).length) :
    ∃ r, Step (.«%;%» z (tcl x y d s n)) (.«%;%» z r) ∧ WfL r := by
  have hw := tcl_wf hx hy (show d < 2 ^ 32 by omega) (show s < 2 ^ 32 by omega) (show n < 2 ^ 32 by omega)
  have hid := u32wf d (by omega)
  have his := u32wf s (by omega)
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.TABLE.COPY.sound» (.«r_table.copy-zero_I32_I32_I32» hok hz hid his hx hy (not_tc45 h1 h2)
      (by decide) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases Nat.lt_or_ge s d with hlt | hle
    · have hr : WfL (tcGt x y d s k) := by
        simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ciwf (by omega), ciwf (by omega), .«TABLE.GET» hy, .«TABLE.SET» hx, ciwf (by omega), ciwf (by omega), ciwf (by omega),
          .«TABLE.COPY» hx hy⟩
      refine ⟨_, «Base.TABLE.COPY.sound» (.«r_table.copy-gt_I32_I32_I32» ?_ hok hz hid his hx hy
        (not_tc61 h1 h2 (by omega) hlt) hz hw hr), hr⟩
      simp only [bind, Option.bind, ← Nat.add_assoc, itn1,
        uok32 (show d + k < 2 ^ 32 by omega), uok32 (show s + k < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl
    · have hr : WfL (tcLe x y d s k) := by
        simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ciwf (by omega), ciwf (by omega), .«TABLE.GET» hy, .«TABLE.SET» hx, ciwf (by omega), ciwf (by omega), ciwf (by omega),
          .«TABLE.COPY» hx hy⟩
      refine ⟨_, «Base.TABLE.COPY.sound» (.«r_table.copy-le_I32_I32_I32» ?_ hok hz hid his hx hy
        (not_tc53 h1 h2 (by omega)) (decide_eq_true hle) hz hw hr), hr⟩
      simp only [bind, Option.bind, itn1, uok32 (show d + 1 < 2 ^ 32 by omega),
        uok32 (show s + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl

/-- 표 `x`에 쓴 뒤 표 `y`의 내용: 같은 표이면 그 자리가 바뀌고, 아니면 그대로 -/
theorem trefs_tabSet_alias (z : state) (x y : idx) (ea : Nat) (rs : List ref) :
    trefs (tabSet z x ea rs) y = trefs z y ∨ trefs (tabSet z x ea rs) y = rsplice (trefs z y) ea rs := by
  cases z with
  | «%;%» S F =>
  unfold tabSet; rw [trefs_mk, trefs_mk]
  unfold strefs stable stabSet
  cases ha : F.MODULE.TABLES[uval x]? with
  | none => exact .inl rfl
  | some a =>
    simp only
    cases ht : S.TABLES[a]? with
    | none => exact .inl rfl
    | some t =>
      simp only
      cases hb : F.MODULE.TABLES[uval y]? with
      | none => exact .inl rfl
      | some b =>
        simp only [bind, Option.bind]
        by_cases hab : a = b
        · subst hab
          right; simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ht).1, ht]
        · left; rw [List.getElem?_set_ne hab]

/-- 읽을 구간 밖에 쓴 것은 읽을 구간을 바꾸지 않는다 -/
theorem win_keep {α : Type} {l l' : List α} {p s k : Nat} {b : α} (h : l' = l ∨ l' = rsplice l p [b]) (hp : p < l.length)
    (ho : p < s ∨ s + k ≤ p) : (l'.drop s).take k = (l.drop s).take k := by
  rcases h with rfl | rfl
  · rfl
  · rw [rsplice_single hp]
    apply List.ext_getElem?; intro j
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases h : j < k
    · rw [ite_eq_left h, ite_eq_left h, List.getElem?_set_ne (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]

theorem rsplice_snoc {α : Type} {l bs : List α} {d : Nat} {b : α} (h : d + bs.length + 1 ≤ l.length) :
    rsplice (rsplice l (d + bs.length) [b]) d bs = rsplice l d (bs ++ [b]) := by
  rw [rsplice_single (by omega)]
  unfold rsplice
  rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_set, List.length_singleton, List.getElem?_take, List.getElem?_drop]
  rw [show min d l.length = d by omega]
  by_cases c1 : j < d
  · simp only [c1, show j < d + bs.length by omega, show j < d + (bs.length + 1) by omega, ite_true]
    rw [List.getElem?_set_ne (by omega)]
  by_cases c2 : j < d + bs.length
  · simp only [c1, c2, show j < d + (bs.length + 1) by omega, show j - d < bs.length by omega, ite_true, ite_false]
  by_cases c3 : j = d + bs.length
  · subst c3
    simp only [c1, show d + bs.length < d + (bs.length + 1) by omega, show ¬ d + bs.length < d + bs.length by omega, show ¬ d + bs.length - d < bs.length by omega, ite_true, ite_false]
    rw [show d + bs.length + (d + bs.length - (d + bs.length)) = d + bs.length by omega, List.getElem?_set_self (by omega),
      show d + bs.length - d - bs.length = 0 by omega]; rfl
  · simp only [c2, show ¬ j < d + (bs.length + 1) by omega, ite_false]
    rw [List.getElem?_set_ne (by omega)]; congr 1; omega

theorem take_drop_last {α : Type} {l : List α} {s k : Nat} {b : α} (h : l[s + k]? = some b) :
    (l.drop s).take (k + 1) = (l.drop s).take k ++ [b] := by
  rw [List.take_succ, List.getElem?_drop, h]; rfl

/-- 상태에서 표 `x`를 두 번 바꾼 것끼리의 합성 -/
theorem tabSet_eq {z : state} {x : idx} {a b c : Nat} {as bs cs : List ref}
    (h : rsplice (rsplice (trefs z x) a as) b bs = rsplice (trefs z x) c cs) :
    tabSet (tabSet z x a as) x b bs = tabSet z x c cs := by
  cases z with
  | «%;%» S F =>
  rw [trefs_mk] at h
  unfold strefs stable at h
  unfold tabSet stabSet
  cases ha : F.MODULE.TABLES[uval x]? with
  | none => simp [ha]
  | some i =>
    simp only [ha, bind, Option.bind] at h ⊢
    cases ht : S.TABLES[i]? with
    | none => simp [ht]
    | some t =>
      simp only [ht, Option.map, Option.getD] at h ⊢
      simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ht).1, h]

/-- 한 칸 옮기기 -/
theorem tcopy_one {Φ : state → List instr → Prop} {x y : idx} (hR : ∀ s s', R.keep s s') (hx : idx.wf x) (hy : idx.wf y)
    {z : state} {vals : List val} {rest tl : List instr} {e p : Nat} {b : ref}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (htl : WfL (tl ++ rest)) (he : e < 2 ^ 32) (hp : p < 2 ^ 32)
    (hb : (trefs z y)[e]? = some b) (hpl : p < (trefs z x).length)
    (h : ref.wf b → state.wf (tabSet z x p [b]) → WPK R Φ (tabSet z x p [b]) (vals.map val.to_instr ++ (tl ++ rest))) :
    WPK R Φ z (vals.map val.to_instr ++ ([.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e), .«TABLE.GET» y, .«TABLE.SET» x] ++ tl) ++ rest) := by
  cases z with
  | «%;%» S F =>
  rw [trefs_mk] at hb hpl
  have hel : e < stlen S F.MODULE y := (List.getElem?_eq_some_iff.mp hb).1
  have hbe : sref S F.MODULE y e = b := by unfold sref; rw [hb]; rfl
  have h1 := wp_table_get_s (R := R) (Φ := Φ) (x := y) (i := e) (S := S) (F := F)
    (V := vals.map val.to_instr ++ [.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e)]) (rest := .«TABLE.SET» x :: (tl ++ rest))
    (by rw [List.drop_append]; simp [show vals.length + 1 - vals.length = 1 by omega]) hz
    (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩) (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, ciwf hp, ciwf he]⟩)
    (wfL_append.mpr ⟨(by simpa [WfL] using instr.wf.«TABLE.SET» hx : WfL [instr.«TABLE.SET» x]), htl⟩) hy he hel (by
      rw [hbe]; intro hbw
      have := wp_table_set (R := R) (Φ := Φ) hR hz hvals htl hp hbw hx (by rw [trefs_mk]; exact hpl)
        (h hbw (tabSet_wf hz (by simpa using hbw)))
      have e : (vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e)]).take
          ((vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e)]).length - 1) =
          vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» p)] := by
        rw [show vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e)] =
          (vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» p)]) ++ [.CONST .I32 (uN.«%» e)] by simp, List.length_append]
        exact List.take_left
      rw [e]; simpa using this)
  simpa using h1

theorem wp_table_copy_run {Φ : state → List instr → Prop} {x y : idx} (hR : ∀ s s', R.keep s s') (hx : idx.wf x) (hy : idx.wf y) :
    ∀ (n : Nat) {z : state} {vals : List val} {rest : List instr} {d s : Nat},
      state.wf z → (∀ v ∈ vals, val.wf v) → WfL rest → d + n < 2 ^ 32 → s + n < 2 ^ 32 →
      d + n ≤ (trefs z x).length → s + n ≤ (trefs z y).length →
      WPK R Φ (tabSet z x d (((trefs z y).drop s).take n)) (vals.map val.to_instr ++ rest) →
      WPK R Φ z (vals.map val.to_instr ++ tcl x y d s n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro z vals rest d s hz hvals hrest hd hs h1 h2 hk
    rw [List.take_zero, tabSet_nil (by omega)] at hk
    have := wp_ops_e (R := R) (Φ := Φ) (z := z) (V := vals.map val.to_instr ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» 0)])
      (rest := rest) (i := .«TABLE.COPY» x y) (k := 3) (ops := [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» 0)]) (by simp) rfl hz
      (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf (show s < 2 ^ 32 by omega), ciwf (show 0 < 2 ^ 32 by decide)]⟩)
      hrest rfl (by simp) (by simp) (.«TABLE.COPY» hx hy)
      (by obtain ⟨r, h, hr⟩ := step_tcopy hz hx hy hd hs h1 h2; exact ⟨z, r, h, hz, hr⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := tcopy_inv hd hs h1 h2 hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, ⟨-, rfl⟩ | ⟨k, h, -⟩ | ⟨k, h, -⟩⟩ := h4 he
        · exact ⟨keep_refl _, by simpa using hk⟩
        · omega
        · omega)
    simpa using this
  | succ k ih =>
    intro z vals rest d s hz hvals hrest hd hs h1 h2 hk
    have := wp_ops_e (R := R) (Φ := Φ) (z := z) (V := vals.map val.to_instr ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))])
      (rest := rest) (i := .«TABLE.COPY» x y) (k := 3) (ops := [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))]) (by simp) rfl hz
      (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf (show s < 2 ^ 32 by omega), ciwf (show k + 1 < 2 ^ 32 by omega)]⟩)
      hrest rfl (by simp) (by simp) (.«TABLE.COPY» hx hy)
      (by obtain ⟨r, h, hr⟩ := step_tcopy hz hx hy hd hs h1 h2; exact ⟨z, r, h, hz, hr⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := tcopy_inv hd hs h1 h2 hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, h⟩ := h4 he
        refine ⟨keep_refl _, ?_⟩
        have hV0 : (vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))]).take
            ((vals.map val.to_instr ++ [instr.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))]).length - 3) = vals.map val.to_instr := by simp
        rw [hV0]
        rcases h with ⟨h, -⟩ | ⟨k', h, hle, rfl⟩ | ⟨k', h, hlt, rfl⟩
        · omega
        · obtain rfl : k' = k := by omega
          have hbt := List.getElem?_eq_getElem (l := trefs z' y) (i := s) (by omega)
          refine tcopy_one (tl := tcl x y (d + 1) (s + 1) k') hR hx hy hz hvals (wfL_append.mpr ⟨tcl_wf hx hy (by omega) (by omega) (by omega), hrest⟩)
            (by omega) (by omega) hbt (by omega) fun hbw hz1 => ?_
          have h5 := ih (vals := vals) (rest := rest) (d := d + 1) (s := s + 1) hz1 hvals hrest (by omega) (by omega) (by rw [trefs_tabSet, rsplice_length]; omega)
            (by rcases trefs_tabSet_alias z' x y d [(trefs z' y)[s]] with h | h <;> rw [h] <;> (try rw [rsplice_length]) <;> omega) (by
              have hw : ((trefs (tabSet z' x d [(trefs z' y)[s]]) y).drop (s + 1)).take k' = ((trefs z' y).drop (s + 1)).take k' := by
                rcases trefs_tabSet_alias z' x y d [(trefs z' y)[s]] with h | h
                · rw [h]
                · exact win_keep (.inr h) (by omega) (.inl (by omega))
              rw [hw, tabSet_cons (by simp; omega), ← take_drop_succ' hbt]; exact hk)
          simpa using h5
        · obtain rfl : k' = k := by omega
          have hbt := List.getElem?_eq_getElem (l := trefs z' y) (i := s + k') (by omega)
          refine tcopy_one (tl := tcl x y d s k') hR hx hy hz hvals (wfL_append.mpr ⟨tcl_wf hx hy (by omega) (by omega) (by omega), hrest⟩)
            (by omega) (by omega) hbt (by omega) fun hbw hz1 => ?_
          have h5 := ih (vals := vals) (rest := rest) (d := d) (s := s) hz1 hvals hrest (by omega) (by omega) (by rw [trefs_tabSet, rsplice_length]; omega)
            (by rcases trefs_tabSet_alias z' x y (d + k') [(trefs z' y)[s + k']] with h | h <;> rw [h] <;> (try rw [rsplice_length]) <;> omega) (by
              have hw : ((trefs (tabSet z' x (d + k') [(trefs z' y)[s + k']]) y).drop s).take k' = ((trefs z' y).drop s).take k' := by
                rcases trefs_tabSet_alias z' x y (d + k') [(trefs z' y)[s + k']] with h | h
                · rw [h]
                · by_cases hpl : d + k' < (trefs z' y).length
                  · exact win_keep (.inr h) hpl (.inr (by omega))
                  · rw [h]; unfold rsplice; rw [ite_eq_right (by simp; omega)]
              have hlen : (((trefs z' y).drop s).take k').length = k' := by simp; omega
              have hc : tabSet (tabSet z' x (d + k') [(trefs z' y)[s + k']]) x d (((trefs z' y).drop s).take k') =
                  tabSet z' x d (((trefs z' y).drop s).take (k' + 1)) := by
                apply tabSet_eq
                rw [take_drop_last hbt]
                have := rsplice_snoc (l := trefs z' x) (bs := ((trefs z' y).drop s).take k') (d := d) (b := (trefs z' y)[s + k']) (by rw [hlen]; omega)
                rwa [hlen] at this
              rw [hw, hc]; exact hk)
          simpa using h5)
    simpa using this

theorem wp_table_copy_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {d s n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» n)])
    (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hd : d + n < 2 ^ 32) (hs : s + n < 2 ^ 32)
    (h1 : d + n ≤ stlen S F.MODULE x) (h2 : s + n ≤ stlen S F.MODULE y)
    (hk : state.wf (.«%;%» (stabSet S F.MODULE x d (((strefs S F.MODULE y).drop s).take n)) F) →
      WPK R Φ (.«%;%» (stabSet S F.MODULE x d (((strefs S F.MODULE y).drop s).take n)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«TABLE.COPY» x y] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 3))
  rw [e2] at e hk; rw [e]
  have hw : ∀ b ∈ ((strefs S F.MODULE y).drop s).take n, ref.wf b := fun b hb => by
    have hb' := List.mem_of_mem_drop (List.mem_of_mem_take hb)
    rw [← trefs_mk] at hb'
    obtain ⟨t, ht, htr⟩ := table_of_trefs (z := .«%;%» S F) (x := y) (List.length_pos_of_mem hb')
    have := table_wf hz ht
    cases this with
    | mk _ h => exact h b (by rw [← htr] at hb'; exact hb')
  have := wp_table_copy_run (R := R) (Φ := Φ) hR hx hy n (z := .«%;%» S F) (rest := rest) (d := d) (s := s) hz hvals hrest hd hs
    (by rw [trefs_mk]; exact h1) (by rw [trefs_mk]; exact h2)
    (by rw [trefs_mk]; exact hk (tabSet_wf hz hw : state.wf (tabSet (.«%;%» S F) x d _)))
  simpa using this

end
end Jeongbon.Rules
