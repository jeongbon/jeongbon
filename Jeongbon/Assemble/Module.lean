import Jeongbon.Assemble.Boot
import Jeongbon.Assemble.InstWf
import Jeongbon.Assemble.Invoke
import Jeongbon.Valid.Check
import Jeongbon.Decode.SndMod
import Jeongbon.Logic.KernelRfl

/-!
# 모듈 전체의 조립 (무신뢰, design.md 단계 6)

실제 바이너리의 모듈 항 `m`에서 최종 정리까지 가는 길을 모듈과 상관없이 증명한다. 모듈마다 할 일은
- 커널 계산 몇 개: `cinst`가 낸다, 부팅 명령은 항목 목록이다(`cI m = …`), `bootB m`, 함수 타입 표 `tysB`,
- 부팅 끝 상태가 명세의 첫 상태를 나타낸다(`J init`),
- export마다 함수 계약에서 `ExportOk`,
뿐이다. 메모리(수십 페이지)는 커널이 펼치지 않는다: 길이는 메모리 타입에서, 내용은 세그먼트에서 읽는다(`boot_mbytes`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid Jeongbon.Logic.Conc

/-! ## 모듈 하나의 인스턴스화 결과 -/

def importsOf : module → List «import» | .MODULE _ (list.«%» is) _ _ _ _ _ _ _ _ _ => is
def typesOf : module → List type | .MODULE (list.«%» ts) _ _ _ _ _ _ _ _ _ _ => ts

/-- import한 함수의 타입 -/
def impTy (dts : List deftype) : «import» → Option deftype
  | .IMPORT _ _ (.FUNC (._IDX x)) => dts[x.1]?
  | _ => none

/-- import한 함수들의 타입 (커널 계산) -/
def hostTys (m : module) : List deftype :=
  match importsOf m with
  | [] => []
  | is => is.filterMap (impTy ((calloctypes (typesOf m)).getD []))

/-- 호스트 함수 인스턴스들: 주소는 `k`부터 -/
def hostFns : Nat → List deftype → List funcinst
  | _, [] => []
  | k, t :: ts => { TYPE := t, MODULE := emptyInst, CODE := ._HOSTFUNC (toString k) } :: hostFns (k + 1) ts

/-- import가 함수뿐인 모듈의 인스턴스화 직전 저장소: 호스트 함수들만 있다 -/
def S0 (m : module) : store := { emptyStore with FUNCS := hostFns 0 (hostTys m) }
/-- import한 함수의 수 -/
def nI (m : module) : Nat := (hostTys m).length
def ixOf (m : module) : ImpAddrs := { funcs := List.range (nI m) }
def xsOf (m : module) : List externaddr := (List.range (nI m)).map .FUNC

theorem hostFns_len : ∀ (k : Nat) (ts : List deftype), (hostFns k ts).length = ts.length
  | _, [] => rfl
  | k, _ :: ts => by simp [hostFns, hostFns_len (k + 1) ts]

theorem S0_len (m : module) : (S0 m).FUNCS.length = nI m := hostFns_len _ _

theorem xa_funcs : ∀ l : List Nat, XA (l.map .FUNC) { funcs := l }
  | [] => .nil
  | a :: l => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := xa_funcs l
    constructor <;> simp only [List.map_cons]
    · unfold «$tagsxa»; simp [h1]
    · unfold «$globalsxa»; simp [h2]
    · unfold «$memsxa»; simp [h3]
    · unfold «$tablesxa»; simp [h4]
    · unfold «$funcsxa»; simp [h5, bind, Option.bind]

theorem xaOf (m : module) : XA (xsOf m) (ixOf m) := xa_funcs _

/-- import가 없으면 빈 저장소에서 시작한다 -/
theorem noImp {m : module} (h : importsOf m = []) : S0 m = emptyStore ∧ xsOf m = [] ∧ nI m = 0 := by
  have : hostTys m = [] := by unfold hostTys; rw [h]
  refine ⟨by unfold S0; rw [this]; rfl, by unfold xsOf nI; rw [this]; rfl, by unfold nI; rw [this]; rfl⟩

def cC (m : module) : config := (cinst (S0 m) (ixOf m) m).getD (mkConfig emptyStore ⟨[], emptyInst⟩ [])
def cS (m : module) : store := match cC m with | .«%;%» (.«%;%» s _) _ => s
def cF (m : module) : frame := match cC m with | .«%;%» (.«%;%» _ f) _ => f
def cI (m : module) : List instr := match cC m with | .«%;%» _ is => is
def cM (m : module) : moduleinst := (cF m).MODULE
/-- 부팅 전 상태 -/
def cZ (m : module) : state := .«%;%» (cS m) (cF m)

def funcsOf : module → List func | .MODULE _ _ _ _ _ _ (list.«%» fs) _ _ _ _ => fs
def startOf : module → Option start | .MODULE _ _ _ _ _ _ _ _ _ st _ => st

def offOf : expr → Option Nat
  | [.CONST .I32 (uN.«%» o)] => some o
  | _ => none

def dataItem (y : Nat) : data → List Item
  | .DATA bs (.ACTIVE x e) => match offOf e with | some o => [.data x (uN.«%» y) o bs.length] | none => []
  | _ => []
def elemItem (y : Nat) : elem → List Item
  | .ELEM _ es (.ACTIVE x e) => match offOf e with | some o => [.elem x (uN.«%» y) o es.length] | none => []
  | .ELEM _ _ .DECLARE => [.drop (uN.«%» y)]
  | _ => []

def itemsFrom {α : Type} (g : Nat → α → List Item) : Nat → List α → List Item
  | _, [] => []
  | k, a :: l => g k a ++ itemsFrom g (k + 1) l

/-- 모듈의 부팅 항목들 -/
def itemsOf : module → List Item
  | .MODULE _ _ _ _ _ _ _ (list.«%» datas) (list.«%» elems) _ _ =>
    itemsFrom elemItem 0 elems ++ itemsFrom dataItem 0 datas

/-- 부팅이 끝난 상태 -/
def bootZ (m : module) : state := runItems (cZ m) (itemsOf m)

/-- 메모리 타입의 처음 크기(페이지) -/
def pagesMin : memtype → Nat
  | .«%%PAGE%» _ (.«[%..%]» (.«%» i) _) _ => i

/-! ## 부팅 검사 (커널 계산) -/

def okB (m : module) : Item → Bool
  | .data x y o n => decide (x.1 < 2 ^ 32) && decide (y.1 < 2 ^ 32) && decide (o + n < 2 ^ 32) &&
      (match (cM m).MEMS[x.1]? with
       | some a => match (cS m).MEMS[a]? with
         | some mi => decide (o + n ≤ 65536 * pagesMin mi.TYPE)
         | none => false
       | none => false) &&
      decide ((segBytesS (cS m) (cM m) y).length = n) && (hasData (cS m) (cM m) y)
  | .elem x y o n => decide (x.1 < 2 ^ 32) && decide (y.1 < 2 ^ 32) && decide (o + n < 2 ^ 32) &&
      decide (o + n ≤ (trefsS (cS m) (cM m) x).length) &&
      decide ((erefsS (cS m) (cM m) y).length = n) && (hasElem (cS m) (cM m) y)
  | .drop y => decide (y.1 < 2 ^ 32) && (hasElem (cS m) (cM m) y)
where
  segBytesS (S : store) (M : moduleinst) (y : idx) : List byte :=
    match M.DATAS[y.1]? with
    | some a => match S.DATAS[a]? with | some d => d.BYTES | none => []
    | none => []
  hasData (S : store) (M : moduleinst) (y : idx) : Bool :=
    match M.DATAS[y.1]? with | some a => decide (a < S.DATAS.length) | none => false
  trefsS (S : store) (M : moduleinst) (y : idx) : List ref :=
    match M.TABLES[y.1]? with
    | some a => match S.TABLES[a]? with | some d => d.REFS | none => []
    | none => []
  erefsS (S : store) (M : moduleinst) (y : idx) : List ref :=
    match M.ELEMS[y.1]? with
    | some a => match S.ELEMS[a]? with | some d => d.REFS | none => []
    | none => []
  hasElem (S : store) (M : moduleinst) (y : idx) : Bool :=
    match M.ELEMS[y.1]? with | some a => decide (a < S.ELEMS.length) | none => false

def pairB : List Item → Bool
  | [] => true
  | i :: is => is.all (fun j => decide (i.Sep j)) && pairB is

def bootB (m : module) : Bool :=
  (itemsOf m).all (okB m) && pairB (itemsOf m) && (cS m).MEMS.all (fun mi => !isShared mi)

theorem pairB_sound : ∀ {is : List Item}, pairB is = true → is.Pairwise Item.Sep
  | [], _ => .nil
  | i :: is, h => by
    simp only [pairB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.pairwise_cons.mpr ⟨h.1, pairB_sound h.2⟩

theorem idx_wf {x : idx} (h : x.1 < 2 ^ 32) : idx.wf x := by
  cases x with | «%» k => exact u32wf k h

/-! ## `cinst`의 모양에서 나오는 일반 사실 -/

theorem addrs_nodup (n k : Nat) : (addrs n k).Nodup := by
  unfold addrs
  exact List.pairwise_map.mpr (List.nodup_range.imp fun h => by simpa using h)

structure CShape (m : module) : Prop where
  hsome : cinst (S0 m) (ixOf m) m = some (cC m)
  locals : (cF m).LOCALS = []
  datas : (cM m).DATAS.Nodup
  elems : (cM m).ELEMS.Nodup
  mems : (cM m).MEMS.Nodup
  mem : ∀ mi ∈ (cS m).MEMS, ∃ t, mi = memInit t
  func : ∀ (k : Nat) (fi : funcinst), (cS m).FUNCS[nI m + k]? = some fi → fi.MODULE = cM m ∧ ∃ f, (funcsOf m)[k]? = some f ∧ fi.CODE = fcode f

theorem cshape {m : module} (h : (cinst (S0 m) (ixOf m) m).isSome = true) : CShape m := by
  have hc : cinst (S0 m) (ixOf m) m = some (cC m) := by
    unfold cC; cases hh : cinst (S0 m) (ixOf m) m with
    | none => rw [hh] at h; cases h
    | some c => rfl
  match m, hc with
  | .MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start (list.«%» exports), hc =>
    have hc0 := hc
    simp only [cinst, bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨dts, hdt, tts, htg, gts, hgt, mts, hmt, tbts, htt, rts, hrt, fdts, hfx, vg, hvg, rt, hvt, re, hve,
      id, hid, ie, hie, xi, hxi, hc⟩ := hc
    refine ⟨hc0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cF; rw [← hc]
    · unfold cM cF; rw [← hc]; exact addrs_nodup _ _
    · unfold cM cF; rw [← hc]; exact addrs_nodup _ _
    · unfold cM cF; rw [← hc]; exact addrs_nodup _ _
    · unfold cS; rw [← hc]
      intro mi hm
      simp only [storeOf, tempGlobals, S0, emptyStore, List.nil_append, List.mem_map] at hm
      obtain ⟨t, -, rfl⟩ := hm; exact ⟨t, rfl⟩
    · intro k fi hk
      unfold cS at hk; rw [← hc] at hk
      unfold cM cF; rw [← hc]
      have hk : ((S0 _).FUNCS ++ _)[nI _ + k]? = some fi := hk
      rw [List.getElem?_append_right (by rw [S0_len]; omega), S0_len, Nat.add_sub_cancel_left] at hk
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hk
      obtain ⟨⟨⟨p1, p2⟩, p3⟩, hp, rfl⟩ := hk
      simp only [List.getElem?_zip_eq_some, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_replicate] at hp
      obtain ⟨⟨-, f, hf, rfl⟩, hr⟩ := hp
      split at hr
      · simp only [Option.some.injEq] at hr; subst hr
        exact ⟨rfl, f, hf, rfl⟩
      · cases hr

theorem memInit_len (t : memtype) : (memInit t).BYTES.length = 65536 * pagesMin (memInit t).TYPE := by
  match t with
  | .«%%PAGE%» at' (.«[%..%]» (.«%» i) j) sh =>
    simp only [memInit, List.length_replicate, pagesMin, «$Ki»]; omega

theorem memInit_get (t : memtype) {i : Nat} (h : i < (memInit t).BYTES.length) :
    (memInit t).BYTES[i]? = some (byte.«%» 0) := by
  match t with
  | .«%%PAGE%» at' (.«[%..%]» (.«%» k) j) sh =>
    simp only [memInit, List.length_replicate] at h ⊢
    simp [List.getElem?_replicate, h]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem okB_sound {m : module} (hs : CShape m) {i : Item} (h : okB m i = true) : i.Ok (cZ m) := by
  have hz : zmod (cZ m) = cM m := rfl
  have hso : «$sof» (cZ m) = cS m := rfl
  cases i with
  | data x y o n =>
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨idx_wf h1, idx_wf h2, h3, ?_, ?_, ?_⟩
    · split at h4
      · rename_i a ha
        split at h4
        · rename_i mi hm
          have h4 := of_decide_eq_true h4
          obtain ⟨t, rfl⟩ := hs.mem mi (List.mem_of_getElem? hm)
          have : mbytes (cZ m) x = (memInit t).BYTES := by
            unfold mbytes «$mem» cZ
            simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
            rw [show (cF m).MODULE.MEMS[x.1]? = some a from ha]; simp [hm]
          rw [this, memInit_len]; exact h4
        · cases h4
      · cases h4
    · rw [← h5]; congr 1
      unfold segBytes «$data» cZ okB.segBytesS
      simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
      change _ = match (cF m).MODULE.DATAS[y.1]? with | some a => _ | none => _
      cases (cF m).MODULE.DATAS[y.1]? with
      | none => rfl
      | some a => simp only; cases (cS m).DATAS[a]? <;> rfl
    · rw [data_isSome, hz, hso]
      unfold okB.hasData at h6; split at h6
      · exact ⟨_, ‹_›, of_decide_eq_true h6⟩
      · cases h6
  | elem x y o n =>
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨idx_wf h1, idx_wf h2, h3, ?_, ?_, ?_⟩
    · refine Nat.le_trans h4 (Nat.le_of_eq ?_); congr 1
      unfold trefs «$table» cZ okB.trefsS
      simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
      change (match (cF m).MODULE.TABLES[x.1]? with | some a => _ | none => _) = _
      cases (cF m).MODULE.TABLES[x.1]? with
      | none => rfl
      | some a => simp only; cases (cS m).TABLES[a]? <;> rfl
    · rw [← h5]; congr 1
      unfold erefs «$elem» cZ okB.erefsS
      simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
      change _ = match (cF m).MODULE.ELEMS[y.1]? with | some a => _ | none => _
      cases (cF m).MODULE.ELEMS[y.1]? with
      | none => rfl
      | some a => simp only; cases (cS m).ELEMS[a]? <;> rfl
    · rw [elem_isSome, hz, hso]
      unfold okB.hasElem at h6; split at h6
      · exact ⟨_, ‹_›, of_decide_eq_true h6⟩
      · cases h6
  | drop y =>
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨idx_wf h.1, ?_⟩
    have h6 := h.2
    rw [elem_isSome, hz, hso]
    unfold okB.hasElem at h6; split at h6
    · exact ⟨_, ‹_›, of_decide_eq_true h6⟩
    · cases h6

/-! ## 부팅 뒤의 내용 -/

theorem run_FUNCS (z : state) (i : Item) : («$sof» (i.run z)).FUNCS = («$sof» z).FUNCS := by
  cases z with
  | «%;%» S F =>
  cases i with
  | data x y o n =>
    change (sdataDrop (smemSet S F.MODULE x o _) F.MODULE y).FUNCS = S.FUNCS
    unfold sdataDrop smemSet; (repeat' split) <;> rfl
  | elem x y o n =>
    change (selemDrop (stabSet S F.MODULE x o _) F.MODULE y).FUNCS = S.FUNCS
    unfold selemDrop stabSet; (repeat' split) <;> rfl
  | drop y =>
    change (selemDrop S F.MODULE y).FUNCS = S.FUNCS
    unfold selemDrop; (repeat' split) <;> rfl

theorem runItems_FUNCS : ∀ (is : List Item) (z : state), («$sof» (runItems z is)).FUNCS = («$sof» z).FUNCS
  | [], _ => rfl
  | i :: is, z => (runItems_FUNCS is (i.run z)).trans (run_FUNCS z i)

theorem run_GLOBALS (z : state) (i : Item) : («$sof» (i.run z)).GLOBALS = («$sof» z).GLOBALS := by
  cases z with
  | «%;%» S F =>
  cases i with
  | data x y o n =>
    change (sdataDrop (smemSet S F.MODULE x o _) F.MODULE y).GLOBALS = S.GLOBALS
    unfold sdataDrop smemSet; (repeat' split) <;> rfl
  | elem x y o n =>
    change (selemDrop (stabSet S F.MODULE x o _) F.MODULE y).GLOBALS = S.GLOBALS
    unfold selemDrop stabSet; (repeat' split) <;> rfl
  | drop y =>
    change (selemDrop S F.MODULE y).GLOBALS = S.GLOBALS
    unfold selemDrop; (repeat' split) <;> rfl

theorem runItems_GLOBALS : ∀ (is : List Item) (z : state), («$sof» (runItems z is)).GLOBALS = («$sof» z).GLOBALS
  | [], _ => rfl
  | i :: is, z => (runItems_GLOBALS is (i.run z)).trans (run_GLOBALS z i)

@[simp] theorem zmod_runItems : ∀ (is : List Item) (z : state), zmod (runItems z is) = zmod z
  | [], _ => rfl
  | i :: is, z => (zmod_runItems is (i.run z)).trans (zmod_run z i)

/-- 세그먼트들이 메모리 `x`의 주소 `a`에 마지막으로 쓴 바이트 -/
def segAt (z : state) (x : idx) (a : Nat) : List Item → Option byte
  | [] => none
  | i :: is =>
    match segAt z x a is with
    | some b => some b
    | none =>
      match i with
      | .data x' y o n => if x'.1 = x.1 ∧ o ≤ a ∧ a < o + n then (segBytes z y)[a - o]? else none
      | _ => none

theorem mbytes_memSet_ne {z : state} {x x' : idx} {ea : Nat} {bs : List byte} (hn : (zmod z).MEMS.Nodup)
    (h : x'.1 ≠ x.1) : mbytes (memSet z x' ea bs) x = mbytes z x := by
  cases z with
  | «%;%» S F =>
  have hu : uval x' = x'.1 := by cases x'; rfl
  unfold mbytes «$mem» memSet smemSet
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind, hu]
  cases ha : F.MODULE.MEMS[x'.1]? with
  | none => rfl
  | some a =>
    simp only
    cases hm : S.MEMS[a]? with
    | none => rfl
    | some mi =>
      cases hb : F.MODULE.MEMS[x.1]? with
      | none => rfl
      | some b =>
        have hab : a ≠ b := by
          intro e; subst e
          exact get_ne hn h (List.getElem?_eq_some_iff.mp ha).1 (ha.trans hb.symm)
        simp [List.getElem?_set_ne hab]

theorem mbytes_of_eq {z z' : state} {x : idx} (h1 : zmod z = zmod z') (h2 : («$sof» z).MEMS = («$sof» z').MEMS) :
    mbytes z x = mbytes z' x := by
  cases z; cases z'; simp only [zmod, «$sof», «$store»] at h1 h2
  unfold mbytes «$mem»; simp only [«$fof», «$frame», «$sof», «$store», h1, h2]

theorem mbytes_elemDrop' (z : state) (x y : idx) : mbytes (elemDrop z y) x = mbytes z x :=
  mbytes_of_eq (by simp) (by
    cases z with | «%;%» S F => change (selemDrop S F.MODULE y).MEMS = _; unfold selemDrop; (repeat' split) <;> rfl)

theorem mbytes_tabSet' (z : state) (x x' : idx) (o : Nat) (rs : List ref) : mbytes (tabSet z x' o rs) x = mbytes z x :=
  mbytes_of_eq (by simp) (by
    cases z with | «%;%» S F => change (stabSet S F.MODULE x' o rs).MEMS = _; unfold stabSet; (repeat' split) <;> rfl)

theorem run_mbytes {z : state} {i : Item} {x : idx} {a : Nat} (hn : (zmod z).MEMS.Nodup) (h : i.Ok z) :
    (mbytes (i.run z) x)[a]? = match segAt z x a [i] with | some b => some b | none => (mbytes z x)[a]? := by
  cases i with
  | data x' y o n =>
    simp only [Item.run, segAt]
    have hd : ∀ z', mbytes (dataDrop z' y) x = mbytes z' x := fun z' => mbytes_dataDrop z' _ _
    rw [hd]
    by_cases hx : x'.1 = x.1
    · have : x' = x := by cases x; cases x'; simp at hx; rw [hx]
      subst this
      obtain ⟨-, -, -, h4, h5, -⟩ := h
      rw [mbytes_memSet, splice_get (by omega), h5]
      simp only [true_and]
      by_cases h1 : a < o
      · simp [h1, show ¬ o ≤ a by omega]
      · by_cases h2 : a < o + n
        · have : a - o < (segBytes z y).length := by omega
          simp [h1, h2, show o ≤ a by omega, List.getElem?_eq_getElem this]
        · simp [h1, h2]
    · rw [mbytes_memSet_ne hn hx]; simp [hx]
  | elem x' y o n => simp only [Item.run, segAt, mbytes_elemDrop', mbytes_tabSet']
  | drop y => simp only [Item.run, segAt, mbytes_elemDrop']

theorem segAt_run {z : state} {j : Item} {x : idx} {a : Nat} (hi : SegInj (zmod z)) (hj : j.Ok z) :
    ∀ {is : List Item}, (∀ i ∈ is, j.Sep i) → segAt (j.run z) x a is = segAt z x a is
  | [], _ => rfl
  | i :: is, h => by
    simp only [segAt, segAt_run hi hj (is := is) (fun i hi => h i (by simp [hi]))]
    cases i with
    | data x' y o n =>
      have hs := h _ (List.mem_cons_self ..)
      have : segBytes (j.run z) y = segBytes z y := by
        cases j with
        | data x'' y' o' n' =>
          have hy' : («$data» (memSet z x'' o' (segBytes z y')) y').isSome := by
            have := hj.2.2.2.2.2; rw [data_isSome] at this ⊢; simpa using this
          simp only [Item.run]
          rw [segBytes_dataDrop' (by simpa using hi) hs hy', segBytes_memSet]
        | elem => simp [Item.run]
        | drop => simp [Item.run]
      simp only [this]
    | elem => rfl
    | drop => rfl

theorem runItems_mbytes {x : idx} {a : Nat} : ∀ {is : List Item} {z : state}, SegInj (zmod z) →
    (zmod z).MEMS.Nodup → (∀ i ∈ is, i.Ok z) → is.Pairwise Item.Sep →
    (mbytes (runItems z is) x)[a]? = match segAt z x a is with | some b => some b | none => (mbytes z x)[a]?
  | [], z, _, _, _, _ => rfl
  | i :: is, z, hi, hn, hok, hp => by
    have h0 := hok i (by simp)
    have hp' := List.pairwise_cons.mp hp
    have hok' : ∀ j ∈ is, j.Ok (i.run z) := fun j hj => ok_run hi h0 (hp'.1 j hj) (hok j (by simp [hj]))
    have ih := runItems_mbytes (x := x) (a := a) (z := i.run z) (by simpa using hi) (by simpa using hn) hok' hp'.2
    change (mbytes (runItems (i.run z) is) x)[a]? = _
    rw [ih, segAt_run hi h0 hp'.1, run_mbytes hn h0]
    simp only [segAt]
    cases segAt z x a is <;> rfl

theorem run_mlen {z : state} {i : Item} {x : idx} : (mbytes (i.run z) x).length = (mbytes z x).length := by
  cases i with
  | data x' y o n => simp [Item.run, mbytes_dataDrop, mbytes_len_memSet]
  | elem x' y o n => simp only [Item.run, mbytes_elemDrop', mbytes_tabSet']
  | drop y => simp only [Item.run, mbytes_elemDrop']

theorem runItems_mlen {x : idx} : ∀ {is : List Item} {z : state},
    (mbytes (runItems z is) x).length = (mbytes z x).length
  | [], _ => rfl
  | i :: is, z => (runItems_mlen (is := is) (z := i.run z)).trans run_mlen

end

end Jeongbon.Assemble
