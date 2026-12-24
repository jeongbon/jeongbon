import Jeongbon.Valid.Comp
import Jeongbon.Decode.Det

/-! # 부분 타입 판정 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 3)

`subH C ok f h₁ h₂ = true → Heaptype_sub C h₁ h₂` 꼴의 건전성만 보인다.
`f`는 연료(상위 타입 사슬과 이름 풀이의 깊이)다. 모자라면 `false`일 뿐 틀리지 않는다.
-/

namespace Jeongbon.Valid
open Jeongbon.Wasm Jeongbon.Decode

set_option maxHeartbeats 1000000

noncomputable section

/-! ## 펼침 -/

/-- 정의된 타입을 펼친 합성 타입(적격성까지 확인) -/
def expB (dt : deftype) : Option comptype :=
  match «cunrolldt» dt with
  | some (.SUB fin tus ct) => if (wfB_deftype dt && wfB_subtype (.SUB fin tus ct)) = true then some ct else none
  | none => none

theorem expB_sound {dt : deftype} {ct : comptype} (h : expB dt = some ct) : Expand dt ct := by
  unfold expB at h
  split at h
  · rename_i fin tus ct' hu
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := andT hw
      have hs := wfB_subtype_sound h2
      cases hs with
      | SUB ht hc =>
        refine Expand.rule0 («final?» := fin) (wfB_deftype_sound h1) hc ht ?_
        rw [opt_le_some («cunrolldt».le _) hu]
        simp
    · cases h
  · cases h

/-! ## 힙 타입 -/

def isStructC : Option comptype → Bool
  | some (.STRUCT (.«%» fts)) => fts.all wfB_fieldtype && decide (fts.length < 2 ^ 32)
  | _ => false

def isArrayC : Option comptype → Bool
  | some (.ARRAY ft) => wfB_fieldtype ft
  | _ => false

def isFuncC : Option comptype → Bool
  | some (.«FUNC%->%» (.«%» t1) (.«%» t2)) =>
    t1.all wfB_valtype && t2.all wfB_valtype && decide (t1.length < 2 ^ 32) && decide (t2.length < 2 ^ 32)
  | _ => false

/-- 펼쳐서 위 타입들을 본다 -/
def supers (dt : deftype) : List typeuse :=
  match «cunrolldt» dt with
  | some (.SUB _ tus _) => tus
  | none => []

/-- 정의된 타입이 왼쪽일 때. `sub`는 연료를 하나 줄인 `subH`. -/
def subD (C : context) (sub : heaptype → heaptype → Bool) (dt : deftype) : heaptype → Bool
  | .STRUCT => isStructC (expB dt)
  | .ARRAY => isArrayC (expB dt)
  | .FUNC => isFuncC (expB dt)
  | .EQ => isStructC (expB dt) || isArrayC (expB dt)
  | .ANY => isStructC (expB dt) || isArrayC (expB dt)
  | ._DEF rt j =>
    wfB_deftype dt && wfB_deftype (._DEF rt j) &&
      ((match «cclos_deftype» C dt, «cclos_deftype» C (._DEF rt j) with
        | some a, some b => decide (a = b)
        | _, _ => false) ||
       (match «cunrolldt» dt with
        | some (.SUB fin tus ct) =>
          wfB_subtype (.SUB fin tus ct) &&
            tus.any (fun tu => sub (typeuse.to_heaptype tu) (._DEF rt j))
        | none => false))
  | _ => false

/-- 상위가 없는 재귀 참조가 바로 닿는 추상 타입 -/
def recK (ct : comptype) : heaptype → Bool
  | .STRUCT => isStructC (some ct)
  | .ARRAY => isArrayC (some ct)
  | .FUNC => isFuncC (some ct)
  | .EQ => isStructC (some ct) || isArrayC (some ct)
  | .ANY => isStructC (some ct) || isArrayC (some ct)
  | _ => false

/-- 재귀 참조 `REC i`가 왼쪽일 때: 상위가 없으면 펼친 꼴의 추상 타입, 있으면 상위를 거친다.
상위를 거치는 이음(trans)에는 상위의 타입 적격이 필요하므로 `ok`(검사기가 주는 `Typeuse_ok` 판정)로 본다. -/
def subRec (C : context) (ok : typeuse → Bool) (sub : heaptype → heaptype → Bool) (i : Nat) (h2 : heaptype) : Bool :=
  match C.RECS[i]? with
  | some (.SUB fin tus ct) =>
    wfB_subtype (.SUB fin tus ct) &&
      ((tus.isEmpty && recK ct h2) ||
       tus.any (fun tu => wfB_typeuse tu && ok tu && sub (typeuse.to_heaptype tu) h2))
  | none => false

def subH (C : context) (ok : typeuse → Bool) : Nat → heaptype → heaptype → Bool
  | 0, _, _ => false
  | f + 1, h1, h2 =>
    (decide (h1 = h2) && wfB_heaptype h1) ||
    (match h1, h2 with
     | .BOT, h2 => wfB_heaptype h2
     | .NONE, h2 => decide (h2 ≠ .BOT) && wfB_heaptype h2 && subH C ok f h2 .ANY
     | .NOFUNC, h2 => decide (h2 ≠ .BOT) && wfB_heaptype h2 && subH C ok f h2 .FUNC
     | .NOEXN, h2 => decide (h2 ≠ .BOT) && wfB_heaptype h2 && subH C ok f h2 .EXN
     | .NOEXTERN, h2 => decide (h2 ≠ .BOT) && wfB_heaptype h2 && subH C ok f h2 .EXTERN
     | .EQ, .ANY => true
     | .I31, .EQ => true
     | .STRUCT, .EQ => true
     | .ARRAY, .EQ => true
     | .I31, .ANY => true
     | .STRUCT, .ANY => true
     | .ARRAY, .ANY => true
     | ._IDX x, h2 =>
       wfB_typeidx x && wfB_heaptype h2 &&
         (match C.TYPES[x.1]? with
          | some dt => subH C ok f (deftype.to_heaptype dt) h2
          | none => false)
     | h1, ._IDX x =>
       wfB_typeidx x && wfB_heaptype h1 &&
         (match C.TYPES[x.1]? with
          | some dt => subH C ok f h1 (deftype.to_heaptype dt)
          | none => false)
     | ._DEF rt i, h2 => wfB_deftype (._DEF rt i) && wfB_heaptype h2 && subD C (subH C ok f) (._DEF rt i) h2
     | .REC i, h2 => wfB_heaptype h2 && subRec C ok (subH C ok f) i h2
     | _, _ => false)

/-! ## 건전성 -/

theorem hwf_def {dt : deftype} (h : wfB_deftype dt = true) : heaptype.wf (deftype.to_heaptype dt) := by
  have := wfB_deftype_sound h
  cases this with
  | _DEF hr => exact heaptype.wf._DEF hr

theorem okAbs (C : context) (hC : context.wf C) (a : absheaptype) : Heaptype_ok C (absheaptype.to_heaptype a) :=
  Heaptype_ok.abs hC

theorem sub_struct {C : context} (hC : context.wf C) {dt : deftype} (hd : wfB_deftype dt = true)
    (h : isStructC (expB dt) = true) : Heaptype_sub C (deftype.to_heaptype dt) .STRUCT := by
  cases he : expB dt with
  | none => simp [he, isStructC] at h
  | some ct =>
    rw [he] at h
    match ct, h, he with
    | .STRUCT (.«%» fts), h, he =>
      simp only [isStructC] at h
      obtain ⟨h1, h2⟩ := andT h
      have hl := of_decide_eq_true h2
      refine Heaptype_sub.struct («fieldtype*» := fts) hC (wfB_deftype_sound hd)
        (allL (fun v hv => wfB_fieldtype_sound hv) h1) (by simp [list.«%».ok?, hl]) ?_
      intro v2 e
      simp only [list.«%».ok?, hl, decide_true, ↓reduceIte, bind_some_eq, Option.some.injEq] at e
      obtain ⟨_, rfl, rfl⟩ := e
      exact expB_sound he

theorem sub_array {C : context} (hC : context.wf C) {dt : deftype} (hd : wfB_deftype dt = true)
    (h : isArrayC (expB dt) = true) : Heaptype_sub C (deftype.to_heaptype dt) .ARRAY := by
  cases he : expB dt with
  | none => simp [he, isArrayC] at h
  | some ct =>
    rw [he] at h
    match ct, h, he with
    | .ARRAY ft, h, he =>
      simp only [isArrayC] at h
      exact Heaptype_sub.array hC (wfB_deftype_sound hd) (wfB_fieldtype_sound h) (expB_sound he)

theorem sub_func {C : context} (hC : context.wf C) {dt : deftype} (hd : wfB_deftype dt = true)
    (h : isFuncC (expB dt) = true) : Heaptype_sub C (deftype.to_heaptype dt) .FUNC := by
  cases he : expB dt with
  | none => simp [he, isFuncC] at h
  | some ct =>
    rw [he] at h
    match ct, h, he with
    | .«FUNC%->%» (.«%» t1) (.«%» t2), h, he =>
      simp only [isFuncC] at h
      obtain ⟨h, h4⟩ := andT h
      obtain ⟨h, h3⟩ := andT h
      obtain ⟨h1, h2⟩ := andT h
      have l1 := of_decide_eq_true h3
      have l2 := of_decide_eq_true h4
      refine Heaptype_sub.func («t_1*» := t1) («t_2*» := t2) hC (wfB_deftype_sound hd)
        (allL (fun v hv => wfB_valtype_sound hv) h1) (allL (fun v hv => wfB_valtype_sound hv) h2)
        (by simp [list.«%».ok?, l1, l2]) ?_
      intro v3 e
      simp only [list.«%».ok?, l1, l2, decide_true, ↓reduceIte, bind_some_eq, Option.some.injEq] at e
      obtain ⟨_, _, _, _, rfl⟩ := e
      exact expB_sound he

theorem sub_trans {C : context} (hC : context.wf C) {a b : heaptype} (m : absheaptype)
    (ha : heaptype.wf a) (hb : heaptype.wf b) (hm : heaptype.wf (absheaptype.to_heaptype m))
    (h1 : Heaptype_sub C a (absheaptype.to_heaptype m)) (h2 : Heaptype_sub C (absheaptype.to_heaptype m) b) :
    Heaptype_sub C a b :=
  Heaptype_sub.trans hC ha hb hm (okAbs C hC m) h1 h2

theorem subD_sound {C : context} (hC : context.wf C) {sub : heaptype → heaptype → Bool}
    (ih : ∀ a b, sub a b = true → Heaptype_sub C a b) {dt : deftype} (hd : wfB_deftype dt = true)
    {h2 : heaptype} (hw2 : wfB_heaptype h2 = true) (h : subD C sub dt h2 = true) :
    Heaptype_sub C (deftype.to_heaptype dt) h2 := by
  have hw1 := hwf_def hd
  match h2, h, hw2 with
  | .STRUCT, h, _ => exact sub_struct hC hd h
  | .ARRAY, h, _ => exact sub_array hC hd h
  | .FUNC, h, _ => exact sub_func hC hd h
  | .EQ, h, _ =>
    simp only [subD, Bool.or_eq_true] at h
    rcases h with h | h
    · exact sub_trans hC .STRUCT hw1 heaptype.wf.EQ heaptype.wf.STRUCT (sub_struct hC hd h) (Heaptype_sub.«struct-eq» hC)
    · exact sub_trans hC .ARRAY hw1 heaptype.wf.EQ heaptype.wf.ARRAY (sub_array hC hd h) (Heaptype_sub.«array-eq» hC)
  | .ANY, h, _ =>
    simp only [subD, Bool.or_eq_true] at h
    have hq : Heaptype_sub C (deftype.to_heaptype dt) .EQ := by
      rcases h with h | h
      · exact sub_trans hC .STRUCT hw1 heaptype.wf.EQ heaptype.wf.STRUCT (sub_struct hC hd h) (Heaptype_sub.«struct-eq» hC)
      · exact sub_trans hC .ARRAY hw1 heaptype.wf.EQ heaptype.wf.ARRAY (sub_array hC hd h) (Heaptype_sub.«array-eq» hC)
    exact sub_trans hC .EQ hw1 heaptype.wf.ANY heaptype.wf.EQ hq (Heaptype_sub.«eq-any» hC)
  | ._DEF rt j, h, _ =>
    simp only [subD] at h
    obtain ⟨h, h3⟩ := andT h
    obtain ⟨_, hd2⟩ := andT h
    have hdef : Deftype_sub C dt (._DEF rt j) := by
      simp only [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · split at h3
        · rename_i a b ea eb
          refine Deftype_sub.refl hC (wfB_deftype_sound hd) (wfB_deftype_sound hd2) ?_
          have := of_decide_eq_true h3
          subst this
          simp [opt_le_some («cclos_deftype».le _ _) ea, opt_le_some («cclos_deftype».le _ _) eb]
        · cases h3
      · split at h3
        · rename_i fin tus ct hu
          obtain ⟨hs, hany⟩ := andT h3
          have hs' := wfB_subtype_sound hs
          obtain ⟨tu, hm, htu⟩ := List.any_eq_true.mp hany
          obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp hm
          cases hs' with
          | SUB ht hc =>
            refine Deftype_sub.super («final?» := fin) («typeuse*» := tus) (ct := ct) (i := i) hC
              (wfB_deftype_sound hd) (wfB_deftype_sound hd2) ht hc (by simp [opt_le_some («cunrolldt».le _) hu]) (by simp [hi])
              (by simp [List.getElem?_eq_getElem hi]) ?_
            intro v5 e
            simp only [List.getElem?_eq_getElem hi, bind_some_eq, Option.some.injEq] at e
            obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := e
            rw [hti]
            exact ih _ _ htu
        · cases h3
    exact Heaptype_sub.«def» hC (wfB_deftype_sound hd) (wfB_deftype_sound hd2) hdef


theorem sub_idxl {C : context} (hC : context.wf C) {x : typeidx} {h2 : heaptype} {dt : deftype}
    (hx : wfB_typeidx x = true) (hw : wfB_heaptype h2 = true) (hdt : C.TYPES[x.1]? = some dt)
    (hs : Heaptype_sub C (deftype.to_heaptype dt) h2) : Heaptype_sub C (._IDX x) h2 := by
  cases x with
  | «%» n =>
    have hl : n < C.TYPES.length := (List.getElem?_eq_some_iff.mp hdt).1
    refine Heaptype_sub.«typeidx-l» hC (wfB_typeidx_sound hx) (wfB_heaptype_sound hw) (by simpa using hl) (by simp [hdt]) ?_
    intro v3 e
    simp [hdt] at e
    subst e
    exact hs

theorem sub_idxr {C : context} (hC : context.wf C) {x : typeidx} {h1 : heaptype} {dt : deftype}
    (hx : wfB_typeidx x = true) (hw : wfB_heaptype h1 = true) (hdt : C.TYPES[x.1]? = some dt)
    (hs : Heaptype_sub C h1 (deftype.to_heaptype dt)) : Heaptype_sub C h1 (._IDX x) := by
  cases x with
  | «%» n =>
    have hl : n < C.TYPES.length := (List.getElem?_eq_some_iff.mp hdt).1
    refine Heaptype_sub.«typeidx-r» hC (wfB_heaptype_sound hw) (wfB_typeidx_sound hx) (by simpa using hl) (by simp [hdt]) ?_
    intro v3 e
    simp [hdt] at e
    subst e
    exact hs

theorem tu_wf {tu : typeuse} (h : typeuse.wf tu) : heaptype.wf (typeuse.to_heaptype tu) := by
  cases h <;> simp only [typeuse.to_heaptype]
  · exact heaptype.wf._IDX (by assumption)
  · exact heaptype.wf._DEF (by assumption)
  · exact heaptype.wf.REC

theorem sub_recK {C : context} (hC : context.wf C) {i : Nat} {fin : Option final} {ct : comptype}
    (hr : C.RECS[i]? = some (.SUB fin [] ct)) :
    ∀ {h2 : heaptype}, recK ct h2 = true → Heaptype_sub C (.REC i) h2 := by
  have hi : i < C.RECS.length := (List.getElem?_eq_some_iff.mp hr).1
  have hS : isStructC (some ct) = true → Heaptype_sub C (.REC i) .STRUCT := by
    intro h
    match ct, h, hr with
    | .STRUCT (.«%» fts), h, hr =>
      simp only [isStructC] at h
      obtain ⟨h1, h2⟩ := andT h
      have hl := of_decide_eq_true h2
      exact Heaptype_sub.«rec-struct» («final?» := fin) («fieldtype*» := fts) hC
        (allL (fun v hv => wfB_fieldtype_sound hv) h1) (by simpa using hi) (by simp [hr, list.«%».ok?, hl])
  have hA : isArrayC (some ct) = true → Heaptype_sub C (.REC i) .ARRAY := by
    intro h
    match ct, h, hr with
    | .ARRAY ft, h, hr =>
      simp only [isArrayC] at h
      exact Heaptype_sub.«rec-array» («final?» := fin) hC (wfB_fieldtype_sound h) (by simpa using hi) (by simp [hr])
  have hF : isFuncC (some ct) = true → Heaptype_sub C (.REC i) .FUNC := by
    intro h
    match ct, h, hr with
    | .«FUNC%->%» (.«%» t1) (.«%» t2), h, hr =>
      simp only [isFuncC] at h
      obtain ⟨h, h4⟩ := andT h
      obtain ⟨h, h3⟩ := andT h
      obtain ⟨h1, h2⟩ := andT h
      have l1 := of_decide_eq_true h3
      have l2 := of_decide_eq_true h4
      exact Heaptype_sub.«rec-func» («final?» := fin) («t_1*» := t1) («t_2*» := t2) hC
        (allL (fun v hv => wfB_valtype_sound hv) h1) (allL (fun v hv => wfB_valtype_sound hv) h2)
        (by simpa using hi) (by simp [hr, list.«%».ok?, l1, l2])
  have hE : (isStructC (some ct) || isArrayC (some ct)) = true → Heaptype_sub C (.REC i) .EQ := by
    intro h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact sub_trans hC .STRUCT heaptype.wf.REC heaptype.wf.EQ heaptype.wf.STRUCT (hS h) (Heaptype_sub.«struct-eq» hC)
    · exact sub_trans hC .ARRAY heaptype.wf.REC heaptype.wf.EQ heaptype.wf.ARRAY (hA h) (Heaptype_sub.«array-eq» hC)
  intro h2 h
  match h2, h with
  | .STRUCT, h => exact hS h
  | .ARRAY, h => exact hA h
  | .FUNC, h => exact hF h
  | .EQ, h => exact hE h
  | .ANY, h => exact sub_trans hC .EQ heaptype.wf.REC heaptype.wf.ANY heaptype.wf.EQ (hE h) (Heaptype_sub.«eq-any» hC)

theorem sub_rec {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {sub : heaptype → heaptype → Bool}
    (ih : ∀ a b, sub a b = true → Heaptype_sub C a b) {i : Nat} {h2 : heaptype}
    (hw2 : wfB_heaptype h2 = true) (h : subRec C ok sub i h2 = true) : Heaptype_sub C (.REC i) h2 := by
  unfold subRec at h
  split at h
  · rename_i fin tus ct hr
    have hi : i < C.RECS.length := (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨hs, h⟩ := andT h
    have hs' := wfB_subtype_sound hs
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨he, hk⟩ := andT h
      have : tus = [] := List.isEmpty_iff.mp he
      subst this
      exact sub_recK hC hr hk
    · obtain ⟨tu, hm, htu⟩ := List.any_eq_true.mp h
      obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨h, hs2⟩ := andT htu
      obtain ⟨hwt, hokt⟩ := andT h
      have hwt' := wfB_typeuse_sound hwt
      cases hs' with
      | SUB ht hc =>
        have r : Heaptype_sub C (.REC i) (typeuse.to_heaptype tu) :=
          Heaptype_sub.«rec-sub» (j := j) («typeuse*» := tus) («final?» := fin) (ct := ct)
            (by simp [List.getElem?_eq_getElem hj, hjt]) hC ht hc (by simpa using hj) (by simpa using hi) (by simp [hr])
        exact Heaptype_sub.trans hC heaptype.wf.REC (wfB_heaptype_sound hw2) (tu_wf hwt')
          (Heaptype_ok.typeuse hC hwt' (hok _ hokt)) r (ih _ _ hs2)
  · cases h

theorem subH_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) :
    ∀ (f : Nat) (h1 h2 : heaptype), subH C ok f h1 h2 = true → Heaptype_sub C h1 h2
  | 0, _, _, h => by simp [subH] at h
  | f + 1, h1, h2, h => by
    have ih := subH_sound hC hok f
    unfold subH at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨he, hw⟩ := andT h
      have := of_decide_eq_true he
      subst this
      exact Heaptype_sub.refl hC (wfB_heaptype_sound hw)
    · split at h
      all_goals first
        | (cases h; done)
        | exact Heaptype_sub.bot hC (wfB_heaptype_sound h)
        | exact Heaptype_sub.«eq-any» hC
        | exact Heaptype_sub.«i31-eq» hC
        | exact Heaptype_sub.«struct-eq» hC
        | exact Heaptype_sub.«array-eq» hC
        | exact sub_trans hC .EQ heaptype.wf.I31 heaptype.wf.ANY heaptype.wf.EQ (Heaptype_sub.«i31-eq» hC) (Heaptype_sub.«eq-any» hC)
        | exact sub_trans hC .EQ heaptype.wf.STRUCT heaptype.wf.ANY heaptype.wf.EQ (Heaptype_sub.«struct-eq» hC) (Heaptype_sub.«eq-any» hC)
        | exact sub_trans hC .EQ heaptype.wf.ARRAY heaptype.wf.ANY heaptype.wf.EQ (Heaptype_sub.«array-eq» hC) (Heaptype_sub.«eq-any» hC)
        | (obtain ⟨h, h3⟩ := andT h
           obtain ⟨hb, hw⟩ := andT h
           exact Heaptype_sub.none hC (wfB_heaptype_sound hw) (ih _ _ h3) (by simp only [decide_to_cls] at hb ⊢; exact hb))
        | (obtain ⟨h, h3⟩ := andT h
           obtain ⟨hb, hw⟩ := andT h
           exact Heaptype_sub.nofunc hC (wfB_heaptype_sound hw) (ih _ _ h3) (by simp only [decide_to_cls] at hb ⊢; exact hb))
        | (obtain ⟨h, h3⟩ := andT h
           obtain ⟨hb, hw⟩ := andT h
           exact Heaptype_sub.noexn hC (wfB_heaptype_sound hw) (ih _ _ h3) (by simp only [decide_to_cls] at hb ⊢; exact hb))
        | (obtain ⟨h, h3⟩ := andT h
           obtain ⟨hb, hw⟩ := andT h
           exact Heaptype_sub.noextern hC (wfB_heaptype_sound hw) (ih _ _ h3) (by simp only [decide_to_cls] at hb ⊢; exact hb))
        | (obtain ⟨h, h3⟩ := andT h
           obtain ⟨hd, hw⟩ := andT h
           exact subD_sound hC ih hd hw h3)
        | (obtain ⟨hw, h3⟩ := andT h
           exact sub_rec hC hok ih hw h3)
        | (obtain ⟨h, h3⟩ := andT h
           obtain ⟨hx, hw⟩ := andT h
           split at h3
           · first
               | exact sub_idxl hC hx hw (by assumption) (ih _ _ h3)
               | exact sub_idxr hC hx hw (by assumption) (ih _ _ h3)
           · cases h3)


/-! ## 값 타입, 결과 타입, 저장 타입, 필드 타입, 합성 타입 -/

def allZ {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && allZ p as bs
  | _, _ => false

theorem allZ_sound {α : Type} {P : α → α → Prop} {p : α → α → Bool} (hp : ∀ a b, p a b = true → P a b) :
    ∀ {l1 l2 : List α}, allZ p l1 l2 = true →
      l1.length = l2.length ∧ ∀ i, i < l1.length → ∀ a b, l1[i]? = some a → l2[i]? = some b → P a b
  | [], [], _ => ⟨rfl, fun _ hi => by simp at hi⟩
  | a :: as, b :: bs, h => by
    simp only [allZ] at h
    obtain ⟨h1, h2⟩ := andT h
    obtain ⟨ihl, ihp⟩ := allZ_sound hp h2
    refine ⟨by simp [ihl], ?_⟩
    intro i hi x y ex ey
    cases i with
    | zero =>
      simp at ex ey
      subst ex; subst ey
      exact hp _ _ h1
    | succ i =>
      simp at ex ey hi
      exact ihp i hi x y ex ey
  | [], _ :: _, h => by simp [allZ] at h
  | _ :: _, [], h => by simp [allZ] at h

def subV (C : context) (ok : typeuse → Bool) (f : Nat) : valtype → valtype → Bool
  | .BOT, t => wfB_valtype t
  | .I32, .I32 => true
  | .I64, .I64 => true
  | .F32, .F32 => true
  | .F64, .F64 => true
  | .V128, .V128 => true
  | .REF n1 h1, .REF n2 h2 =>
    wfB_heaptype h1 && wfB_heaptype h2 && subH C ok f h1 h2 && (n1.isNone || n2.isSome)
  | _, _ => false

theorem nullok (n : Option null) : (decide (n = none) || decide (n = some null.NULL)) = true := by
  rcases n with _ | ⟨⟨⟩⟩ <;> simp

theorem subV_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} :
    ∀ {t1 t2 : valtype}, subV C ok f t1 t2 = true → Valtype_sub C t1 t2
  | .BOT, t, h => Valtype_sub.bot hC (wfB_valtype_sound h)
  | .I32, .I32, _ => Valtype_sub.num (numtype_1 := .I32) (numtype_2 := .I32) hC (Numtype_sub.rule0 hC)
  | .I64, .I64, _ => Valtype_sub.num (numtype_1 := .I64) (numtype_2 := .I64) hC (Numtype_sub.rule0 hC)
  | .F32, .F32, _ => Valtype_sub.num (numtype_1 := .F32) (numtype_2 := .F32) hC (Numtype_sub.rule0 hC)
  | .F64, .F64, _ => Valtype_sub.num (numtype_1 := .F64) (numtype_2 := .F64) hC (Numtype_sub.rule0 hC)
  | .V128, .V128, _ => Valtype_sub.vec (vectype_1 := .V128) (vectype_2 := .V128) hC (Vectype_sub.rule0 hC)
  | .REF n1 h1, .REF n2 h2, h => by
    simp only [subV] at h
    obtain ⟨h, hn⟩ := andT h
    obtain ⟨h, hs⟩ := andT h
    obtain ⟨w1, w2⟩ := andT h
    have hs' := subH_sound hC hok f h1 h2 hs
    have r1 : reftype.wf (.REF n1 h1) := wfB_reftype_sound (by simp [wfB_reftype, w1])
    have r2 : reftype.wf (.REF n2 h2) := wfB_reftype_sound (by simp [wfB_reftype, w2])
    have hr : Reftype_sub C (.REF n1 h1) (.REF n2 h2) := by
      rcases n2 with _ | ⟨⟨⟩⟩
      · rcases n1 with _ | ⟨⟨⟩⟩
        · exact Reftype_sub.nonnull hC (wfB_heaptype_sound w1) (wfB_heaptype_sound w2) hs'
        · simp at hn
      · exact Reftype_sub.null hC (wfB_heaptype_sound w1) (wfB_heaptype_sound w2) (by have hh := nullok n1; simp only [decide_to_cls] at hh ⊢; exact hh) hs'
    exact Valtype_sub.ref (reftype_1 := .REF n1 h1) (reftype_2 := .REF n2 h2) hC r1 r2 hr

def subR (C : context) (ok : typeuse → Bool) (f : Nat) : reftype → reftype → Bool
  | .REF n1 h1, .REF n2 h2 => subV C ok f (.REF n1 h1) (.REF n2 h2)

theorem subR_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} :
    ∀ {r1 r2 : reftype}, subR C ok f r1 r2 = true → Reftype_sub C r1 r2
  | .REF n1 h1, .REF n2 h2, h => by
    simp only [subR, subV] at h
    obtain ⟨h, hn⟩ := andT h
    obtain ⟨h, hs⟩ := andT h
    obtain ⟨w1, w2⟩ := andT h
    have hs' := subH_sound hC hok f h1 h2 hs
    rcases n2 with _ | ⟨⟨⟩⟩
    · rcases n1 with _ | ⟨⟨⟩⟩
      · exact Reftype_sub.nonnull hC (wfB_heaptype_sound w1) (wfB_heaptype_sound w2) hs'
      · simp at hn
    · exact Reftype_sub.null hC (wfB_heaptype_sound w1) (wfB_heaptype_sound w2)
        (by have hh := nullok n1; simp only [decide_to_cls] at hh ⊢; exact hh) hs'

/-- 결과 타입 `t1* <: t2*` -/
def subRT (C : context) (ok : typeuse → Bool) (f : Nat) (t1 t2 : List valtype) : Bool :=
  decide (t1.length < 2 ^ 32) && decide (t2.length < 2 ^ 32) &&
    t1.all wfB_valtype && t2.all wfB_valtype && allZ (subV C ok f) t1 t2

theorem subRT_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} {t1 t2 : List valtype}
    (h : subRT C ok f t1 t2 = true) : Resulttype_sub C (.«%» t1) (.«%» t2) := by
  simp only [subRT] at h
  obtain ⟨h, hz⟩ := andT h
  obtain ⟨h, w2⟩ := andT h
  obtain ⟨h, w1⟩ := andT h
  obtain ⟨l1, l2⟩ := andT h
  have l1 := of_decide_eq_true l1
  have l2 := of_decide_eq_true l2
  obtain ⟨hl, hp⟩ := allZ_sound (fun a b hab => subV_sound hC hok hab) hz
  exact Resulttype_sub.rule0 (by simp [list.«%».ok?, l1]) (by simp [list.«%».ok?, l2]) hC
    (allL (fun v hv => wfB_valtype_sound hv) w1) (allL (fun v hv => wfB_valtype_sound hv) w2)
    (by simp [hl]) hl hp

def subRTr (C : context) (ok : typeuse → Bool) (f : Nat) : resulttype → resulttype → Bool
  | .«%» a, .«%» b => subRT C ok f a b

theorem subRTr_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} :
    ∀ {a b : resulttype}, subRTr C ok f a b = true → Resulttype_sub C a b
  | .«%» _, .«%» _, h => subRT_sound hC hok h

def stv : storagetype → Option valtype
  | .I32 => some .I32
  | .I64 => some .I64
  | .F32 => some .F32
  | .F64 => some .F64
  | .V128 => some .V128
  | .REF n h => some (.REF n h)
  | .BOT => some .BOT
  | _ => none

theorem stv_eq {s : storagetype} {v : valtype} (h : stv s = some v) : s = valtype.to_storagetype v := by
  cases s <;> simp [stv] at h <;> subst h <;> rfl

def subS (C : context) (ok : typeuse → Bool) (f : Nat) (s1 s2 : storagetype) : Bool :=
  match s1, s2 with
  | .I8, .I8 => true
  | .I16, .I16 => true
  | _, _ =>
    match stv s1, stv s2 with
    | some a, some b => wfB_valtype a && wfB_valtype b && subV C ok f a b
    | _, _ => false

theorem subS_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} {s1 s2 : storagetype}
    (h : subS C ok f s1 s2 = true) : Storagetype_sub C s1 s2 := by
  unfold subS at h
  split at h
  · exact Storagetype_sub.pack (packtype_1 := .I8) (packtype_2 := .I8) hC (Packtype_sub.rule0 hC)
  · exact Storagetype_sub.pack (packtype_1 := .I16) (packtype_2 := .I16) hC (Packtype_sub.rule0 hC)
  · split at h
    · rename_i a b ea eb
      obtain ⟨h, hs⟩ := andT h
      obtain ⟨w1, w2⟩ := andT h
      rw [stv_eq ea, stv_eq eb]
      exact Storagetype_sub.val hC (wfB_valtype_sound w1) (wfB_valtype_sound w2) (subV_sound hC hok hs)
    · cases h

def subF (C : context) (ok : typeuse → Bool) (f : Nat) : fieldtype → fieldtype → Bool
  | .«%%» none z1, .«%%» none z2 => wfB_storagetype z1 && wfB_storagetype z2 && subS C ok f z1 z2
  | .«%%» (some .MUT) z1, .«%%» (some .MUT) z2 =>
    wfB_storagetype z1 && wfB_storagetype z2 && subS C ok f z1 z2 && subS C ok f z2 z1
  | _, _ => false

theorem subF_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} :
    ∀ {a b : fieldtype}, subF C ok f a b = true → Fieldtype_sub C a b
  | .«%%» none z1, .«%%» none z2, h => by
    simp only [subF] at h
    obtain ⟨h, hs⟩ := andT h
    obtain ⟨w1, w2⟩ := andT h
    exact Fieldtype_sub.const hC (wfB_storagetype_sound w1) (wfB_storagetype_sound w2) (subS_sound hC hok hs)
  | .«%%» (some .MUT) z1, .«%%» (some .MUT) z2, h => by
    simp only [subF] at h
    obtain ⟨h, hs2⟩ := andT h
    obtain ⟨h, hs⟩ := andT h
    obtain ⟨w1, w2⟩ := andT h
    exact Fieldtype_sub.var hC (wfB_storagetype_sound w1) (wfB_storagetype_sound w2) (subS_sound hC hok hs) (subS_sound hC hok hs2)
  | .«%%» none _, .«%%» (some .MUT) _, h => by simp [subF] at h
  | .«%%» (some .MUT) _, .«%%» none _, h => by simp [subF] at h

def subC (C : context) (ok : typeuse → Bool) (f : Nat) : comptype → comptype → Bool
  | .STRUCT (.«%» l1), .STRUCT (.«%» l2) =>
    decide (l1.length < 2 ^ 32) && decide (l2.length < 2 ^ 32) &&
      l1.all wfB_fieldtype && l2.all wfB_fieldtype && decide (l2.length ≤ l1.length) &&
      allZ (subF C ok f) (l1.take l2.length) l2
  | .ARRAY a, .ARRAY b => wfB_fieldtype a && wfB_fieldtype b && subF C ok f a b
  | .«FUNC%->%» (.«%» a1) (.«%» a2), .«FUNC%->%» (.«%» b1) (.«%» b2) =>
    subRT C ok f b1 a1 && subRT C ok f a2 b2
  | _, _ => false

theorem subRT_len {C : context} {ok : typeuse → Bool} {f : Nat} {t1 t2 : List valtype} (h : subRT C ok f t1 t2 = true) :
    t1.length < 2 ^ 32 ∧ t2.length < 2 ^ 32 ∧ (∀ v ∈ t1, valtype.wf v) ∧ (∀ v ∈ t2, valtype.wf v) := by
  simp only [subRT] at h
  obtain ⟨h, _⟩ := andT h
  obtain ⟨h, w2⟩ := andT h
  obtain ⟨h, w1⟩ := andT h
  obtain ⟨l1, l2⟩ := andT h
  exact ⟨of_decide_eq_true l1, of_decide_eq_true l2,
    allL (fun v hv => wfB_valtype_sound hv) w1, allL (fun v hv => wfB_valtype_sound hv) w2⟩

theorem subC_sound {C : context} (hC : context.wf C) {ok : typeuse → Bool}
    (hok : ∀ t, ok t = true → Typeuse_ok C t) {f : Nat} :
    ∀ {a b : comptype}, subC C ok f a b = true → Comptype_sub C a b
  | .STRUCT (.«%» l1), .STRUCT (.«%» l2), h => by
    simp only [subC] at h
    obtain ⟨h, hz⟩ := andT h
    obtain ⟨h, hle⟩ := andT h
    obtain ⟨h, w2⟩ := andT h
    obtain ⟨h, w1⟩ := andT h
    obtain ⟨n1, n2⟩ := andT h
    have n1 := of_decide_eq_true n1
    have n2 := of_decide_eq_true n2
    have hle := of_decide_eq_true hle
    obtain ⟨hl, hp⟩ := allZ_sound (fun a b hab => subF_sound hC hok hab) hz
    have w1' := allL (fun v hv => wfB_fieldtype_sound hv) w1
    have e : l1 = List.append (l1.take l2.length) (l1.drop l2.length) := by
      simp only [List.append_eq, List.take_append_drop]
    rw [e]
    exact Comptype_sub.struct (by simp only [List.append_eq, List.take_append_drop]; simp [list.«%».ok?, n1])
      (by simp [list.«%».ok?, n2]) hC (fun v hv => w1' v (List.mem_of_mem_take hv))
      (fun v hv => w1' v (List.mem_of_mem_drop hv)) (allL (fun v hv => wfB_fieldtype_sound hv) w2)
      (by simp [hl]) hl hp
  | .ARRAY a, .ARRAY b, h => by
    simp only [subC] at h
    obtain ⟨h, hs⟩ := andT h
    obtain ⟨w1, w2⟩ := andT h
    exact Comptype_sub.array hC (wfB_fieldtype_sound w1) (wfB_fieldtype_sound w2) (subF_sound hC hok hs)
  | .«FUNC%->%» (.«%» a1) (.«%» a2), .«FUNC%->%» (.«%» b1) (.«%» b2), h => by
    simp only [subC] at h
    obtain ⟨h1, h2⟩ := andT h
    obtain ⟨lb1, la1, wb1, wa1⟩ := subRT_len h1
    obtain ⟨la2, lb2, wa2, wb2⟩ := subRT_len h2
    refine Comptype_sub.func (by simp [list.«%».ok?, la1, la2]) (by simp [list.«%».ok?, lb1, lb2]) hC
      wa1 wa2 wb1 wb2 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | simp [list.«%».ok?, la1, la2, lb1, lb2]; done
      | (intro v e v' e'
         simp [list.«%».ok?, la1, la2, lb1, lb2] at e e'
         subst e; subst e'
         first
           | exact subRT_sound hC hok h1
           | exact subRT_sound hC hok h2)
  | .STRUCT (.«%» _), .ARRAY _, h | .STRUCT (.«%» _), .«FUNC%->%» _ _, h
  | .ARRAY _, .STRUCT _, h | .ARRAY _, .«FUNC%->%» _ _, h
  | .«FUNC%->%» _ _, .STRUCT _, h | .«FUNC%->%» _ _, .ARRAY _, h => by simp [subC] at h


/-- 부분 타입 판정의 연료 -/
def fuelC (C : context) : Nat := 2 * (C.TYPES.length + C.RECS.length) + 8

end

end Jeongbon.Valid
