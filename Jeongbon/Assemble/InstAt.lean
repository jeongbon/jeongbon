import Jeongbon.Assemble.Verify
import Jeongbon.Assemble.ParDef
import Jeongbon.Rules.Tab

/-!
# 어느 저장소에서나의 인스턴스화 (무신뢰, design.md 8.12 스레드마다의 인스턴스)

메모리 하나를 import하고 자기 메모리는 정의하지 않는 모듈 `m`을 저장소 `A`에서 인스턴스화한 결과 `iS A m`, `iM A m`.
`A`는 모르는 저장소다(다른 인스턴스가 얼마나 있는지 모른다). 계산은 주소의 시작 `A.FUNCS.length` 따위를 기호로 둔 채
커널이 하고, 나머지는 여기서 증명한다: 새 인스턴스는 뒤에 덧붙을 뿐이고(`App`), 남의 것을 가리키지 않는다(`NewI`, `OwnC`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid Jeongbon.Logic.Conc Jeongbon.Decode

open Lean Meta Elab Tactic in
/-- `∀ x, a = b`를 커널 계산으로 닫는다: `x`는 기호로 남는다 -/
elab "kernel_rfl_all" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar || t.hasFVar then throwError "kernel_rfl_all: 닫힌 명제여야 한다"
  let pf ← forallTelescope t fun xs e => do
    let some (ty, a, _) := e.eq? | throwError "kernel_rfl_all: 등식이 아니다"
    mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty a)
  g.assign (mkConst (← mkAuxLemma [] t pf (cache := false)))
  replaceMainGoal []

/-- import는 주소 0의 메모리 하나 -/
def ix1 : ImpAddrs := { mems := [0] }

theorem xa1 : XA [.MEM 0] ix1 := by
  constructor
  · unfold «$tagsxa»; simp [tagsxa_nil, ix1]
  · unfold «$globalsxa»; simp [globalsxa_nil, ix1]
  · unfold «$memsxa»; simp [memsxa_nil, ix1, bind, Option.bind]
  · unfold «$tablesxa»; simp [tablesxa_nil, ix1]
  · unfold «$funcsxa»; simp [funcsxa_nil, ix1]

def iC (A : store) (m : module) : config := (cinst A ix1 m).getD (mkConfig emptyStore ⟨[], emptyInst⟩ [])
def iS (A : store) (m : module) : store := match iC A m with | .«%;%» (.«%;%» s _) _ => s
def iF (A : store) (m : module) : frame := match iC A m with | .«%;%» (.«%;%» _ f) _ => f
def iI (A : store) (m : module) : List instr := match iC A m with | .«%;%» _ is => is
def iM (A : store) (m : module) : moduleinst := (iF A m).MODULE

def memsOf : module → List mem | .MODULE _ _ _ _ (list.«%» x) _ _ _ _ _ _ => x
def globalsOf : module → List global | .MODULE _ _ _ (list.«%» x) _ _ _ _ _ _ _ => x
def datasOf : module → List data | .MODULE _ _ _ _ _ _ _ (list.«%» x) _ _ _ => x
def exportsOf : module → List «export» | .MODULE _ _ _ _ _ _ _ _ _ _ (list.«%» x) => x

/-- 함수마다의 타입 (모듈 문법에서) -/
def ftys (m : module) : List deftype :=
  ((calloctypes (typesOf m)).bind fun dts => ((funcsOf m).map fidx).mapM fun x => dts[x.1]?).getD []

/-! ## 본문에는 주소도, 할당하는 GC 명령도 없다 -/

mutual
def srcI : instr → Bool
  | .BLOCK _ b => srcB b
  | .LOOP _ b => srcB b
  | .«IF%%ELSE%» _ a b => srcB a && srcB b
  | .TRY_TABLE _ _ b => srcB b
  | .«LABEL_%{%}%» _ _ _ | .«HANDLER_%{%}%» _ _ _ | .«FRAME_%{%}%» _ _ _ | .«REF.FUNC_ADDR» _ | .«REF.STRUCT_ADDR» _ | .«REF.ARRAY_ADDR» _
  | .«REF.EXN_ADDR» _ | .«REF.EXTERN» _ | .«STRUCT.NEW» _ | .«STRUCT.NEW_DEFAULT» _ | .«ARRAY.NEW» _ | .«ARRAY.NEW_DEFAULT» _
  | .«ARRAY.NEW_FIXED» _ _ | .«ARRAY.NEW_DATA» _ _ | .«ARRAY.NEW_ELEM» _ _ | .THROW _ => false
  | _ => true
termination_by structural x => x
def srcB : List instr → Bool
  | [] => true
  | i :: r => srcI i && srcB r
termination_by structural x => x
end

mutual
theorem srcI_own {mi : moduleinst} : ∀ i : instr, srcI i = true → ownI mi i
  | .BLOCK _ b, h => by simp only [srcI] at h; simp only [ownI]; exact srcB_own b h
  | .LOOP _ b, h => by simp only [srcI] at h; simp only [ownI]; exact srcB_own b h
  | .«IF%%ELSE%» _ a b, h => by simp only [srcI, Bool.and_eq_true] at h; simp only [ownI]; exact ⟨srcB_own a h.1, srcB_own b h.2⟩
  | .TRY_TABLE _ _ b, h => by simp only [srcI] at h; simp only [ownI]; exact srcB_own b h
  | i, h => by cases i <;> first | (simp [srcI] at h; done) | (simp [ownI]; done) | (simp only [srcI, Bool.and_eq_true] at h; simp only [ownI]; first | exact srcB_own _ h | exact ⟨srcB_own _ h.1, srcB_own _ h.2⟩)
termination_by i => sizeOf i
theorem srcB_own {mi : moduleinst} : ∀ l : List instr, srcB l = true → ownB mi l
  | [], _ => by simp
  | i :: r, h => by simp only [srcB, Bool.and_eq_true] at h; exact ownB_cons.2 ⟨srcI_own i h.1, srcB_own r h.2⟩
termination_by l => sizeOf l
end

/-- 스레드마다 인스턴스를 만들 수 있는 모듈: 자기 메모리가 없고 코드가 자기 것만 본다 -/
def sepB (m : module) : Bool :=
  (memsOf m).isEmpty && (funcsOf m).all (fun f => srcB (fbody f)) && (globalsOf m).all (fun g => srcB (gexpr g))

/-! ## 새 인스턴스의 모양 -/

theorem mem_addrs {n k a : Nat} : a ∈ addrs n k ↔ n ≤ a ∧ a < n + k := by
  unfold addrs
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, h1, h2⟩ => by omega, fun h => ⟨a - n, by omega, by omega⟩⟩

theorem addrs_get {n k i : Nat} (h : i < k) : (addrs n k)[i]? = some (n + i) := by
  unfold addrs; simp [List.getElem?_range h]

theorem addrs_get' {n k i a : Nat} (h : (addrs n k)[i]? = some a) : i < k ∧ a = n + i := by
  have hi : i < k := by have := (List.getElem?_eq_some_iff.mp h).1; simpa [addrs] using this
  rw [addrs_get hi] at h; exact ⟨hi, by simpa using h.symm⟩

theorem cval_own {mi : moduleinst} {fa : List Nat} (hfa : ∀ a ∈ fa, a ∈ mi.FUNCS) {e : expr} {v : val} (hs : srcB e = true) (h : cval fa e = some v) : ownV mi v := by
  unfold cval at h
  split at h
  · rename_i i
    split at h
    · rename_i w hw
      cases h
      have := instrVal_eq hw
      subst this
      exact ownI_val.1 (srcI_own _ (by simpa [srcB] using hs))
    · split at h
      · cases h; simp [ownV]
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        exact hfa a (List.mem_of_getElem? ha)
      · cases h
  · cases h

theorem cref_own {mi : moduleinst} {fa : List Nat} (hfa : ∀ a ∈ fa, a ∈ mi.FUNCS) {e : expr} {v : ref} (h : cref fa e = some v) : ownR mi v := by
  unfold cref at h
  split at h
  · cases h; simp [ownR]
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact hfa a (List.mem_of_getElem? ha)
  · cases h

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by simp at h; subst h; cases hb
  | x :: l, r, h, b, hb => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨x, by simp, hy⟩
    · obtain ⟨a, h1, h2⟩ := mapM_mem hys b hb; exact ⟨a, by simp [h1], h2⟩

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ {k : Nat} {a : α}, l[k]? = some a → ∃ b, r[k]? = some b ∧ f a = some b
  | [], r, h, k, a, ha => by simp at ha
  | x :: l, r, h, k, a, ha => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    cases k with
    | zero => simp at ha; subst ha; exact ⟨y, rfl, hy⟩
    | succ k => simpa using mapM_get hys (by simpa using ha)

/-- 함수 export는 문법에 적힌 그 함수다 -/
theorem allocexports_func {mi : moduleinst} {es : List «export»} {xi : List exportinst} (h : «$allocexports» mi es = some xi) {e : exportinst} (he : e ∈ xi)
    {fa : Nat} (ha : e.ADDR = .FUNC fa) : ∃ x, «export».EXPORT e.NAME (.FUNC x) ∈ es ∧ mi.FUNCS[x.1]? = some fa := by
  unfold «$allocexports» at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, bind, exists_eq_right] at h
  obtain ⟨x, hx, h⟩ := mapM_mem h e he
  match x, hx, h with
  | .EXPORT n (.FUNC (.«%» x)), hx, h =>
    simp only [«$allocexport», bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at h
    obtain ⟨_, ⟨a, h1, rfl⟩, rfl⟩ := h
    simp only [externaddr.FUNC.injEq] at ha; subst ha
    exact ⟨_, hx, h1⟩
  | .EXPORT n (.TABLE x), hx, h | .EXPORT n (.MEM x), hx, h | .EXPORT n (.GLOBAL x), hx, h | .EXPORT n (.TAG x), hx, h =>
    simp only [«$allocexport», bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at h
    obtain ⟨_, ⟨a, h1, rfl⟩, rfl⟩ := h
    cases ha

structure IShape (m : module) (A : store) : Prop where
  hsome : cinst A ix1 m = some (iC A m)
  frame : iF A m = ⟨[], iM A m⟩
  app : App A (iS A m)
  new : NewI (iM A m) A
  rng : InR (iM A m) (iS A m)
  mems : (iM A m).MEMS = [0]
  funcs : (iM A m).FUNCS = addrs A.FUNCS.length (funcsOf m).length
  globs : (iM A m).GLOBALS.Nodup
  func : ∀ (k : Nat) (f : func), (funcsOf m)[k]? = some f → ∃ fi, (iS A m).FUNCS[A.FUNCS.length + k]? = some fi ∧ fi.MODULE = iM A m ∧ fi.CODE = fcode f ∧
    (ftys m)[k]? = some fi.TYPE
  own : OwnS (iM A m) (iS A m)
  exps : ∀ e ∈ (iM A m).EXPORTS, ∀ fa, e.ADDR = .FUNC fa → ∃ x, «export».EXPORT e.NAME (.FUNC x) ∈ exportsOf m ∧ fa = A.FUNCS.length + x.1
  glob : ∀ (j : Nat) (g : global) (v : val), (globalsOf m)[j]? = some g → cval [] (gexpr g) = some v → sgval (iS A m) (iM A m) (.«%» j) = some v
  data : ∀ (j : Nat) (d : data), (datasOf m)[j]? = some d → sdbytes (iS A m) (iM A m) (.«%» j) = dbytes d

theorem cval_nil {fa : List Nat} {e : expr} {v : val} (h : cval [] e = some v) : cval fa e = some v := by
  unfold cval at h ⊢
  split at h
  · split at h
    · exact h
    · split at h
      · exact h
      · simp at h
      · cases h
  · cases h

theorem ishape {m : module} {A : store} (h : (cinst A ix1 m).isSome = true) (hb : sepB m = true) : IShape m A := by
  have hc : cinst A ix1 m = some (iC A m) := by
    unfold iC; cases hh : cinst A ix1 m with
    | none => rw [hh] at h; cases h
    | some c => rfl
  match m, hc, hb with
  | .MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start (list.«%» exports), hc, hb =>
    have hc0 := hc
    simp only [sepB, Bool.and_eq_true, List.all_eq_true, memsOf, funcsOf, globalsOf, List.isEmpty_iff] at hb
    obtain ⟨⟨rfl, hb1⟩, hb2⟩ := hb
    simp only [cinst, bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨dts, hdt, tts, htg, gts, hgt, mts, hmt, tbts, htt, rts, hrt, fdts, hfx, vg, hvg, rt, hvt, re, hve,
      id, hid, ie, hie, xi, hxi, hc⟩ := hc
    have hmts : mts = [] := by simpa using hmt.symm
    subst hmts
    have l1 := mapM_length htg
    have l2 := mapM_length hgt
    have l4 := mapM_length htt
    have l5 := mapM_length hrt
    have l6 := mapM_length hfx
    have l7 := mapM_length hvg
    have l8 := mapM_length hvt
    have l9 := mapM_length hve
    simp only [List.length_map] at l1 l2 l4 l5 l6 l7 l8 l9
    have hft : ftys (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» []) (list.«%» tables) (list.«%» funcs) (list.«%» datas)
        (list.«%» elems) start (list.«%» exports)) = fdts := by
      simp only [ftys, typesOf, funcsOf, hdt, Option.bind_some, hfx, Option.getD_some]
    generalize hgm : module.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» []) (list.«%» tables) (list.«%» funcs) (list.«%» datas)
        (list.«%» elems) start (list.«%» exports) = m at *
    have hfs : funcsOf m = funcs := by rw [← hgm]; rfl
    have hgs : globalsOf m = globals := by rw [← hgm]; rfl
    have hds : datasOf m = datas := by rw [← hgm]; rfl
    have hes : exportsOf m = exports := by rw [← hgm]; rfl
    clear hgm
    have eS : iS A m = (match iC A m with | .«%;%» (.«%;%» s _) _ => s) := rfl
    have eF : iF A m = (match iC A m with | .«%;%» (.«%;%» _ f) _ => f) := rfl
    rw [← hc] at eS eF
    have eM : iM A m = (iF A m).MODULE := rfl
    rw [eF] at eM
    simp only [ix1, List.nil_append] at hvg hvt hve eS eF eM hxi
    simp only [ix1, List.nil_append, miOf] at eM
    have fg : ∀ (k : Nat) (f : func), funcs[k]? = some f → ∃ t, fdts[k]? = some t ∧
        (iS A m).FUNCS[A.FUNCS.length + k]? = some { TYPE := t, MODULE := iM A m, CODE := fcode f } := by
      intro k f hf
      have hk := (List.getElem?_eq_some_iff.mp hf).1
      obtain ⟨t, ht⟩ : ∃ t, fdts[k]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine ⟨t, ht, ?_⟩
      rw [eS, eM]
      simp only [storeOf, tempGlobals]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp only [List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨((t, fcode f), _), List.getElem?_zip_eq_some.2 ⟨List.getElem?_zip_eq_some.2 ⟨ht, by simp [hf]⟩, by rw [List.getElem?_replicate, if_pos hk]; rfl⟩, rfl⟩
    have eFn : (iM A m).FUNCS = addrs A.FUNCS.length funcs.length := by rw [eM]; rfl
    have hfa : ∀ a ∈ addrs A.FUNCS.length funcs.length, a ∈ (iM A m).FUNCS := by rw [eFn]; exact fun _ h => h
    refine { hsome := hc0, frame := by unfold iM; rw [eF], app := ?_, new := ?_, rng := ?_, mems := by rw [eM]; rfl, funcs := by rw [hfs]; exact eFn, globs := by rw [eM]; exact addrs_nodup _ _, func := ?_, own := ?_, exps := ?_, glob := ?_, data := ?_ }
    · rw [eS]
      simp only [storeOf, tempGlobals, List.map_nil, List.append_nil, List.append_assoc]
      exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl⟩
    · rw [eM]
      constructor <;> intro a ha <;> have := (mem_addrs.1 ha).1 <;> simp only [tempGlobals, List.length_append] at this <;> omega
    · rw [eM, eS]
      constructor <;> intro a ha <;> have := (mem_addrs.1 ha).2 <;>
        simp only [storeOf, tempGlobals, List.length_append, List.length_map, List.length_zip, List.length_replicate] at this ⊢ <;> exact Nat.lt_of_lt_of_le this (by omega)
    · intro k f hf
      rw [hfs] at hf
      obtain ⟨t, h1, h2⟩ := fg k f hf
      exact ⟨_, h2, rfl, rfl, by rw [hft]; exact h1⟩
    · constructor
      · intro a ha fi hfi
        rw [eFn] at ha
        obtain ⟨h1, h2⟩ := mem_addrs.1 ha
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
        obtain ⟨f, hf⟩ : ∃ f, funcs[k]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨t, -, h4⟩ := fg k f hf
        rw [h4] at hfi; cases hfi
        refine ⟨.refl _, fun x t b hb => ?_⟩
        have hw := hb1 f (List.mem_of_getElem? hf)
        cases f; simp only [fcode, funccode.FUNC.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        exact srcB_own _ hw
      · intro a ha g hg
        rw [eM] at ha
        obtain ⟨h1, h2⟩ := mem_addrs.1 ha
        rw [eS] at hg
        simp only [storeOf] at hg
        rw [List.getElem?_append_right h1] at hg
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hg
        obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := hg
        obtain ⟨-, hp⟩ := List.getElem?_zip_eq_some.1 hp
        obtain ⟨e, he, hv⟩ := mapM_mem hvg p2 (List.mem_of_getElem? hp)
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
        exact cval_own hfa (hb2 g hg) hv
      · intro a ha g hg r hr
        rw [eM] at ha
        obtain ⟨h1, h2⟩ := mem_addrs.1 ha
        rw [eS] at hg
        simp only [storeOf] at hg
        rw [List.getElem?_append_right h1] at hg
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hg
        obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := hg
        obtain ⟨-, hp⟩ := List.getElem?_zip_eq_some.1 hp
        obtain ⟨e, -, hv⟩ := mapM_mem hvt p2 (List.mem_of_getElem? hp)
        have : r = p2 := by
          obtain ⟨at', ⟨⟨i⟩, j⟩, rt⟩ := p1
          exact List.eq_of_mem_replicate hr
        subst this
        exact cref_own hfa hv
      · intro a ha g hg r hr
        rw [eM] at ha
        obtain ⟨h1, h2⟩ := mem_addrs.1 ha
        rw [eS] at hg
        simp only [storeOf] at hg
        rw [List.getElem?_append_right h1] at hg
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hg
        obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := hg
        obtain ⟨-, hp⟩ := List.getElem?_zip_eq_some.1 hp
        obtain ⟨es, -, hv⟩ := mapM_mem hve p2 (List.mem_of_getElem? hp)
        obtain ⟨e, -, hv⟩ := mapM_mem hv r hr
        exact cref_own hfa hv
    · intro e he fa ha
      rw [eM] at he
      obtain ⟨x, h1, h2⟩ := allocexports_func hxi he ha
      exact ⟨x, by rw [hes]; exact h1, (addrs_get' h2).2⟩
    · intro j g v hg hv
      rw [hgs] at hg
      have hj := (List.getElem?_eq_some_iff.mp hg).1
      obtain ⟨w, hw, hw'⟩ := mapM_get hvg (k := j) (a := gexpr g) (by simp [hg])
      rw [cval_nil hv] at hw'; cases hw'
      obtain ⟨t, ht⟩ : ∃ t, gts[j]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      unfold sgval
      rw [eM, eS]
      simp only [uval, addrs_get hj, storeOf, bind, Option.bind_some]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp only [List.getElem?_map, Option.map_map, Option.map_eq_some_iff]
      exact ⟨(t, v), List.getElem?_zip_eq_some.2 ⟨ht, hw⟩, rfl⟩
    · intro j d hd
      rw [hds] at hd
      have hj := (List.getElem?_eq_some_iff.mp hd).1
      unfold sdbytes
      rw [eM, eS]
      simp only [uval, addrs_get hj, storeOf, bind, Option.bind_some]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp [hd]

/-! ## 링크는 실패하지 않는다 -/

/-- 처음 저장소: 새 메모리 하나 -/
def B0 (mt : memtype) : store := { emptyStore with MEMS := [memInit mt] }

/-- 링크 검사 (저장소 `A`를 기호로 둔 채 커널 계산): import는 `mt` 꼴의 메모리 하나이고 성분들이 적격하다 -/
def linkI (mt : memtype) (mty : moduletype) (m : module) (A : store) : Bool :=
  match mty with
  | .«%->%» xt xe => decide (xt = [.MEM mt]) && wfB_externtype (.MEM mt) &&
    match m with
    | .MODULE (list.«%» types) (list.«%» _) (list.«%» tags) (list.«%» globals) (list.«%» mems)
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
        let fa := ix1.funcs ++ addrs A.FUNCS.length funcs.length
        let vg ← (globals.map gexpr).mapM (cval fa)
        let rt ← (tables.map texpr).mapM (cref fa)
        let re ← (elems.map eexprs).mapM fun es => es.mapM (cref fa)
        let _ ← dataInstrs datas
        let _ ← elemInstrs elems
        let xi ← «$allocexports» (mi0Of ix1 (tempGlobals A (globals.map gtype) vg) tags.length globals.length
          mems.length tables.length funcs.length) exports
        some (xe.all wfB_externtype && (dts.all wfB_deftype && (tts.all wfB_tagtype && (gts.all wfB_globaltype &&
          (mts.all wfB_memtype && (tbts.all wfB_tabletype && (rts.all wfB_reftype && (vg.all wfB_val && (rt.all wfB_ref &&
          (re.all (fun l => l.all wfB_ref) && (xi.all wfB_exportinst && fdts.all wfB_deftype)))))))))))) == some true

theorem memInit_ty (mt : memtype) : (memInit mt).TYPE = mt := by
  obtain ⟨at', ⟨⟨i⟩, j⟩, sh⟩ := mt; rfl

theorem link_at {I : Impl} {m : module} {mt : memtype} {mty : moduletype} (hok : Module_ok m mty) {A : store} (h : linkI mt mty m A = true)
    (hS : store.wf A) {mi : meminst} (h0 : A.MEMS[0]? = some mi) (ht : mi.TYPE = mt) : IInstantiate I A m [.MEM 0] ≠ none := by
  obtain ⟨xt, xe⟩ := mty
  simp only [linkI, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  have h1 := of_decide_eq_true h1
  subst h1
  have ho : ∀ i, i < [externaddr.MEM 0].length → ∀ a t, [externaddr.MEM 0][i]? = some a → [externtype.MEM mt][i]? = some t → Externaddr_ok A a t := by
    intro i hi a t ha ht'
    obtain rfl : i = 0 := by simpa using hi
    simp only [List.length_cons, List.getElem?_cons_zero, Option.some.injEq] at ha ht'
    subst ha; subst ht'
    rw [← ht]
    refine .mem hS (by cases hS with | mk _ _ hm => exact hm mi (List.mem_of_getElem? h0)) (decide_eq_true (List.getElem?_eq_some_iff.mp h0).1) (by rw [h0]; simp)
  match m, h, hok with
  | .MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) st (list.«%» exports), h, hok =>
    simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨dts, hdt, tts, htg, gts, hgt, mts, hmt, tbts, htt, rts, hrt, fdts, hfx, vg, hvg, rt, hvt, re, hve,
      id, hid, ie, hie, xi, hxi, hw⟩ := h
    simp only [Bool.and_eq_true] at hw
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hw
    have hm : ModWf tags globals mems tables funcs datas elems st := by
      cases hok; constructor <;> assumption
    unfold IInstantiate
    useI I, noHost
    obtain ⟨c, hc⟩ := instantiate_some xa1 hS (fun x hx => by rw [List.mem_singleton.1 hx]; exact wfB_externtype_sound h2) rfl ho hok (allL (fun _ => wfB_externtype_sound) b0) hm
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

/-- 저장소 `A`에서의 인스턴스화 결과 -/
theorem inst_at {I : Impl} {m : module} {A : store} (hs : IShape m A) (hl : IInstantiate I A m [.MEM 0] ≠ none) :
    IInstantiate I A m [.MEM 0] = some (mkConfig (iS A m) ⟨[], iM A m⟩ (iI A m)) ∧ store.wf (iS A m) ∧ frame.wf ⟨[], iM A m⟩ := by
  cases h : IInstantiate I A m [.MEM 0] with
  | none => exact absurd h hl
  | some c =>
    unfold IInstantiate at h
    useI I, noHost
    have hc := cinst_sound xa1 hs.hsome h
    obtain ⟨s', f', is', rfl, hw, hfw⟩ := instantiate_wf h
    have e1 : s' = iS A m := by unfold iS; rw [← hc]; rfl
    have e2 : f' = iF A m := by unfold iF; rw [← hc]; rfl
    have e3 : is' = iI A m := by unfold iI; rw [← hc]; rfl
    rw [hs.frame] at e2
    subst e1; subst e2; subst e3
    exact ⟨rfl, hw, hfw⟩

def importsLen : module → Nat | .MODULE _ (list.«%» x) _ _ _ _ _ _ _ _ _ => x.length

theorem resolve_mem {m : module} (h : importsLen m = 1) (mt : memtype) : resolve m [.mem mt] = [.mem mt] ∧ resolve m xs1 = [.addr (.MEM 0)] := by
  match m, h with
  | .MODULE _ (list.«%» [i]) _ _ _ _ _ _ _ _ _, _ => exact ⟨rfl, rfl⟩

theorem alloc_mem (mt : memtype) : allocExterns emptyStore (fun _ => none) [.mem mt] = some (B0 mt, fun _ => none, [.MEM 0]) := by
  obtain ⟨r, hr⟩ := allocmem_some emptyStore mt
  have := allocmem_eq hr
  subst this
  simp only [allocExterns, allocExtern, hr, bind, Option.bind, pure]
  rfl

/-! ## 인스턴스의 함수들 -/

/-- `mi`는 모듈 `m`의 인스턴스이고 `V`에서 그 함수들이 그대로다 -/
def IsI (m : module) (mi : moduleinst) (V : store) : Prop :=
  ∃ A, IShape m A ∧ mi = iM A m ∧ ∀ a ∈ mi.FUNCS, V.FUNCS[a]? = (iS A m).FUNCS[a]?

theorem IsI.mk0 {m : module} {A : store} (h : IShape m A) : IsI m (iM A m) (iS A m) := ⟨A, h, rfl, fun _ _ => rfl⟩

theorem IsI.keep {m : module} {mi : moduleinst} {V V' : store} (h : IsI m mi V) (e : V'.FUNCS = V.FUNCS) : IsI m mi V' := by
  obtain ⟨A, h1, h2, h3⟩ := h; exact ⟨A, h1, h2, by rw [e]; exact h3⟩

theorem IsI.mem0 {m : module} {mi : moduleinst} {V : store} (h : IsI m mi V) : mi.MEMS[0]? = some 0 := by
  obtain ⟨A, h1, rfl, -⟩ := h; rw [h1.mems]; rfl

/-- 함수마다의 타입 표가 `ts`다 (커널 계산) -/
def tysI (m : module) (ts : List (List valtype × List valtype)) : Bool :=
  tysAux ((ftys m).map fun t => { TYPE := t, MODULE := emptyInst, CODE := ._HOSTFUNC "" }) ts

theorem IsI.get {m : module} {mi : moduleinst} {V : store} (h : IsI m mi V) {k : Nat} {f : func} (hf : (funcsOf m)[k]? = some f) :
    ∃ a fi, mi.FUNCS[k]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ fi.CODE = fcode f ∧ (ftys m)[k]? = some fi.TYPE := by
  obtain ⟨A, hs, rfl, h3⟩ := h
  have hk := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, h1, h2⟩ := hs.func k f hf
  have ha : (iM A m).FUNCS[k]? = some (A.FUNCS.length + k) := by rw [hs.funcs]; exact addrs_get hk
  exact ⟨_, fi, ha, (h3 _ (List.mem_of_getElem? ha)).trans h1, h2⟩

/-- 인스턴스의 전역 변수들은 서로 다른 칸이다 -/
theorem IsI.globs {m : module} {mi : moduleinst} {V : store} (h : IsI m mi V) : mi.GLOBALS.Nodup := by
  obtain ⟨A, hs, rfl, -⟩ := h; exact hs.globs

theorem fnFacts_at {m : module} {ts : List (List valtype × List valtype)} (ht : tysI m ts = true)
    {k : Nat} {x : idx} {vts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    (hf : (funcsOf m)[k]? = some (.FUNC x (vts.map .LOCAL) body)) (hty : ts[k]? = some (t1, t2))
    (hds' : vts.mapM cdflt = some ds) (hfl : flatB body = true) {mi : moduleinst} {V : store} (hi : IsI m mi V) (hw : store.wf V) :
    ∃ a fi, mi.FUNCS[k]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi x vts body t1 t2 ds := by
  have hds := mapM_le (fun _ _ => cdflt_le) hds'
  obtain ⟨a, fi, h1, h2, h3, hcode, h5⟩ := hi.get hf
  obtain ⟨fi', hfi, hexp, hw1, hw2⟩ := tysAux_get ht hty
  simp only [List.getElem?_map, h5, Option.map_some, Option.some.injEq] at hfi
  subst hfi
  have hfiw : funcinst.wf fi := by cases hw with | mk _ _ _ _ hf => exact hf fi (List.mem_of_getElem? h2)
  refine ⟨a, fi, h1, h2, h3, ?_⟩
  have hc : funccode.wf fi.CODE := by cases hfiw; assumption
  rw [hcode] at hc
  have hct : comptype.wf (.«FUNC%->%» (list.«%» t1) (list.«%» t2)) := by cases hexp; assumption
  cases hc with
  | FUNC c1 c2 c3 =>
  cases hct with
  | «FUNC%->%» h1 h2 =>
  exact {
    hfiw := hfiw, hcode := hcode, hexp := hexp
    ht1 := hw1
    ht2 := hw2
    hts := fun t ht => by
      have := c2 (.LOCAL t) (List.mem_map.mpr ⟨t, ht, rfl⟩); cases this; assumption
    hx := c1, hbody := c3, hflat := sdepth_of_flat _ hfl
    h1 := by cases h1; simp_all
    h2 := by cases h2; simp_all
    hds := hds, hdsw := defaults_wf hds }

/-- 이름 `nm`의 함수 export는 함수 `k`뿐이다 (문법에서) -/
def expM (m : module) (nm : String) (k : Nat) : Bool :=
  (exportsOf m).all fun e => match e with
    | .EXPORT n (.FUNC x) => decide (x.1 = k) || !nameIs n nm
    | _ => true

theorem IShape.exp {m : module} {A : store} (hs : IShape m A) {nm : String} {k : Nat} (h : expM m nm k = true) {e : exportinst}
    (he : e ∈ (iM A m).EXPORTS) (hn : e.NAME = ilName nm) {fa : Nat} (ha : e.ADDR = .FUNC fa) : fa = A.FUNCS.length + k := by
  obtain ⟨x, h1, rfl⟩ := hs.exps e he fa ha
  have := List.all_eq_true.mp h _ h1
  have hi : nameIs e.NAME nm = true := by
    rw [hn]; simp [nameIs, ilName, List.map_map, Function.comp_def]
  simp [hi] at this
  rw [this]

end Jeongbon.Assemble
