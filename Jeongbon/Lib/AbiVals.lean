import Jeongbon.Lib.AbiFlat3

/-!
# 인자와 결과의 목록 (무신뢰, design.md 8.12.1의 1)

`typed_fits`: 바깥이 건네는 값(`Typed`)은 `Fits`이다. `lower_vals`·`lift_vals`: 인자 목록과 결과 목록을 통째로 옮긴다.
평탄 값이 정한 수를 넘어 메모리의 묶음으로 가는 경우까지 하나로 말한다(`ArgsAt`, `ResAt`).
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-! ## 타입에 맞는 값 -/

abbrev AnyH : StringHint → Prop := fun _ => True

theorem fitsF_of {P : StringHint → Prop} : ∀ {fs : List (String × ValType)} {vs : List (String × Val)}, vs.map (·.1) = fs.map (·.1) →
    (∀ i (h₁ : i < fs.length) (h₂ : i < vs.length), Fits P fs[i].2 vs[i].2) → FitsF P fs vs
  | [], [], _, _ => by simp only [FitsF]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (l, t) :: fs, (l', v) :: vs, h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [FitsF]
    exact ⟨h.1, h' 0 (by simp) (by simp), fitsF_of h.2 fun i h1 h2 => h' (i + 1) (by simpa using h1) (by simpa using h2)⟩

theorem fitsC_of {P : StringHint → Prop} {l : String} {t : Option ValType} {v : Option Val} (hv : FitsO P t v) : ∀ {cs : List (String × Option ValType)},
    nodupB (cs.map (·.1)) → (l, t) ∈ cs → FitsC P cs l v
  | [], _, h => by cases h
  | (l', t') :: cs, hn, h => by
    simp only [List.map_cons, nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    simp only [FitsC]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact .inl ⟨rfl, hv⟩
    · exact .inr ⟨fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h), fitsC_of hv hn.2 h⟩

theorem plainO_mem {l : String} {t : ValType} : ∀ {cs : List (String × Option ValType)}, PlainCs cs → (l, some t) ∈ cs → PlainT t
  | [], _, h => by cases h
  | (l', t') :: cs, hp, h => by
    simp only [PlainCs, Bool.and_eq_true] at hp
    rcases List.mem_cons.mp h with h | h
    · cases h; simpa [PlainO] using hp.1
    · exact plainO_mem hp.2 h
theorem plainF_at : ∀ {fs : List (String × ValType)}, PlainFs fs → ∀ i (h : i < fs.length), PlainT fs[i].2
  | (_, t) :: fs, hp, i, h => by
    simp only [PlainFs, Bool.and_eq_true] at hp
    cases i with
    | zero => exact hp.1
    | succ i => exact plainF_at hp.2 i (by simpa using h)
theorem plainT_at : ∀ {ts : List ValType}, PlainTs ts → ∀ i (h : i < ts.length), PlainT ts[i]
  | t :: ts, hp, i, h => by
    simp only [PlainTs, Bool.and_eq_true] at hp
    cases i with
    | zero => exact hp.1
    | succ i => exact plainT_at hp.2 i (by simpa using h)

/-- 번호를 이름으로 붙인 목록 -/
def nm {α : Type} : Nat → List α → List (String × α)
  | _, [] => []
  | i, a :: as => (toString i, a) :: nm (i + 1) as

theorem nm_eq {α : Type} (l : List α) : ((List.range l.length).zip l).map (fun (i, t) => (toString i, t)) = nm 0 l := by
  have go : ∀ (l : List α) (i : Nat), ((List.range' i l.length).zip l).map (fun (i, t) => (toString i, t)) = nm i l := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons a l ih => intro i; simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons, nm]; rw [ih]
  rw [List.range_eq_range']; exact go l 0

theorem nm_vals {α : Type} : ∀ (l : List α) (i : Nat), (nm i l).map (·.2) = l
  | [], _ => rfl
  | a :: l, i => by simp [nm, nm_vals l]

theorem nm_labels {α : Type} : ∀ (l : List α) (i : Nat), ∀ x ∈ (nm i l).map (·.1), ∃ j, i ≤ j ∧ x = toString j
  | [], _, _, h => by simp [nm] at h
  | a :: l, i, x, h => by
    simp only [nm, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, h1, h2⟩ := nm_labels l _ x h; exact ⟨j, by omega, h2⟩

theorem nm_nodup {α : Type} : ∀ (l : List α) (i : Nat), nodupB ((nm i l).map (·.1))
  | [], _ => rfl
  | a :: l, i => by
    simp only [nm, List.map_cons, nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    refine ⟨fun h => ?_, nm_nodup l _⟩
    obtain ⟨j, h1, h2⟩ := nm_labels l _ _ h
    have : i = j := Nat.repr_inj.mp h2
    omega

theorem nm_plain : ∀ {ts : List ValType} {i : Nat}, PlainTs ts → PlainFs (nm i ts)
  | [], _, _ => rfl
  | t :: ts, i, h => by simp only [PlainTs, Bool.and_eq_true] at h; simp only [nm, PlainFs, Bool.and_eq_true]; exact ⟨h.1, nm_plain h.2⟩

theorem fitsT_nm {P : StringHint → Prop} : ∀ {ts : List ValType} {i : Nat} {vs : List (String × Val)}, FitsF P (nm i ts) vs → FitsT P ts i vs
  | [], _, _, h => by simpa only [nm, FitsF, FitsT] using h
  | t :: ts, i, [], h => by simp only [nm, FitsF] at h
  | t :: ts, i, (l, v) :: vs, h => by simp only [nm, FitsF] at h; simp only [FitsT]; exact ⟨h.1, h.2.1, fitsT_nm h.2.2⟩

theorem nm_length {α : Type} : ∀ (l : List α) (i : Nat), (nm i l).length = l.length
  | [], _ => rfl
  | a :: l, i => by simp [nm, nm_length l]

theorem fitsC_enum {P : StringHint → Prop} {l : String} {v : Option Val} : ∀ {ls : List String}, FitsC P (ls.map fun l => (l, none)) l v → l ∈ ls ∧ v = none
  | [], h => by simp only [List.map_nil, FitsC] at h
  | l' :: ls, h => by
    simp only [List.map_cons, FitsC, FitsO] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp
    · have := fitsC_enum h; simp [this.1, this.2]

theorem plainC_enum : ∀ ls : List String, PlainCs (ls.map fun l => (l, none))
  | [] => rfl
  | _ :: ls => by simp only [List.map_cons, PlainCs, PlainO, Bool.true_and]; exact plainC_enum ls

/-- **바깥이 건네는 값은 내릴 수 있는 값이다** -/
theorem typed_fits {hs : HState} {t : ValType} {v : Val} (h : Typed hs t v) (hp : PlainT t) : Fits AnyH t v := by
  induction h with
  | bool | char => simp only [Fits]
  | @int t lo hi i h1 h2 h3 =>
    cases t <;> simp only [intRange, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp only [Fits] <;> exact ⟨h2, h3⟩
  | f32 b h1 h2 | f64 b h1 h2 => simp only [Fits]; exact ⟨h1, h2⟩
  | string s h n h1 => simp only [Fits]; exact ⟨h1, trivial⟩
  | errorContext | own | borrow | stream | future => simp [PlainT] at hp
  | list vs _ hl ih => simp only [PlainT, Bool.and_eq_true] at hp; simp only [Fits]; exact ⟨hl, fun v hv => ih v hv hp.2⟩
  | record vs h1 _ ih =>
    simp only [PlainT, Bool.and_eq_true] at hp; simp only [Fits]
    exact fitsF_of h1 fun i a b => ih i a b (plainF_at hp.2 i a)
  | variantNone l h1 =>
    simp only [PlainT, Bool.and_eq_true] at hp; simp only [Fits]
    exact fitsC_of (by simp only [FitsO]) hp.1.1 h1
  | variantSome l v h1 _ ih =>
    simp only [PlainT, Bool.and_eq_true] at hp; simp only [Fits]
    exact fitsC_of (by simp only [FitsO]; exact ih (plainO_mem hp.1.2 h1)) hp.1.1 h1
  | flags fs h1 => simp only [Fits]; exact h1
  | @special t v h1 _ ih =>
    cases t <;> first | exact absurd rfl h1 | skip
    case tuple ts =>
      simp only [PlainT, Bool.and_eq_true] at hp
      simp only [despecialize] at ih
      rw [nm_eq] at ih
      have := ih (by simp only [PlainT, Bool.and_eq_true, nm_length]; exact ⟨⟨nm_nodup _ _, hp.1⟩, nm_plain hp.2⟩)
      cases v <;> simp only [Fits] at this ⊢ <;> exact fitsT_nm this
    case enum ls =>
      simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [despecialize] at ih
      have := ih (by simp only [PlainT, Bool.and_eq_true, List.map_map, List.length_map, decide_eq_true_eq]; exact ⟨⟨by simpa [Function.comp_def] using hp.1, plainC_enum _⟩, hp.2⟩)
      cases v <;> simp only [Fits] at this ⊢ <;> exact fitsC_enum this
    case option t =>
      simp only [PlainT] at hp
      have := ih (by simp [despecialize, PlainT, PlainCs, PlainO, nodupB, hp])
      simp only [despecialize] at this
      cases v <;> simp only [Fits, FitsC, FitsO] at this ⊢
      rename_i l v
      cases v <;> simp_all
    case result a b =>
      simp only [PlainT, Bool.and_eq_true] at hp
      have := ih (by simp [despecialize, PlainT, PlainCs, nodupB, hp])
      simp only [despecialize] at this
      cases v <;> simp only [Fits, FitsC] at this ⊢
      rcases this with h | ⟨-, h | ⟨-, h⟩⟩
      · exact .inl h
      · exact .inr h
      · exact h.elim
    case map k w =>
      simp only [PlainT, Bool.and_eq_true] at hp
      have := ih (by simp [despecialize, PlainT, PlainFs, nodupB, hp])
      simp only [despecialize] at this
      cases v <;> simp only [Fits] at this ⊢
      intro e he
      have h2 := this.2 e he
      cases e <;> simp only [Fits] at h2
      rename_i vs
      match vs, h2 with
      | [], h2 => simp only [FitsF] at h2
      | [_], h2 => simp only [FitsF, and_false] at h2
      | [(_, a), (_, b)], h2 => simp only [FitsF, and_true] at h2; obtain ⟨rfl, h3, rfl, h4⟩ := h2; exact ⟨a, b, rfl, h3, h4⟩
      | _ :: _ :: _ :: _, h2 => simp [FitsF] at h2

/-- 값 목록이 타입 목록에 맞는다 -/
def FitsL (P : StringHint → Prop) : List ValType → List Val → Prop
  | [], [] => True
  | t :: ts, v :: vs => Fits P t v ∧ FitsL P ts vs
  | _, _ => False

theorem FitsL.tuple {P : StringHint → Prop} : ∀ {ts : List ValType} {vs : List Val} (i : Nat), FitsL P ts vs → FitsT P ts i (nm i vs)
  | [], [], _, _ => by simp only [nm, FitsT]
  | _ :: _, _ :: _, i, h => by simp only [nm, FitsT]; exact ⟨trivial, h.1, h.2.tuple (i + 1)⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem FitsL.of {P : StringHint → Prop} : ∀ {ts : List ValType} {vs : List Val}, vs.length = ts.length → (∀ i (h₁ : i < ts.length) (h₂ : i < vs.length), Fits P ts[i] vs[i]) → FitsL P ts vs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, h' => ⟨h' 0 (by simp) (by simp), .of (by simpa using h) fun i h1 h2 => h' (i + 1) (by simpa using h1) (by simpa using h2)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

theorem given_fits {hs : HState} {ts : List ValType} {vs : List Val} (h : Given hs ts vs) (hp : PlainTs ts) : FitsL AnyH ts vs :=
  .of h.1.1 fun i h1 h2 => typed_fits (h.1.2 i h1 h2) (plainT_at hp i h1)

theorem fitsC_ex {P : StringHint → Prop} {l : String} {v : Val} : ∀ {cs : List (String × Option ValType)}, FitsC P cs l (some v) → ∃ t, Fits P t v
  | [], h => by simp [FitsC] at h
  | (l', o) :: cs, h => by
    simp only [FitsC] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · cases o with
      | none => simp [FitsO] at h
      | some t => simp only [FitsO] at h; exact ⟨t, h⟩
    · exact fitsC_ex h

mutual
/-- 맞는 값에는 스트림도 퓨처도 없다 -/
theorem fit_ends {P : StringHint → Prop} : ∀ (v : Val) (t : ValType), Fits P t v → v.ends = []
  | .list vs, t, h => by
    simp only [Val.ends]
    cases t with
    | list t l => simp only [Fits] at h; exact fit_endsL vs fun v hv => ⟨t, h.2 v hv⟩
    | map k w =>
      simp only [Fits] at h
      exact fit_endsM vs k w h
    | _ => simp [Fits] at h
  | .record fs, t, h => by
    simp only [Val.ends]
    cases t with
    | record ts => simp only [Fits] at h; exact fit_endsF fs ts h
    | tuple ts => simp only [Fits] at h; exact fit_endsT fs ts 0 h
    | _ => simp [Fits] at h
  | .variant l none, _, _ => by simp only [Val.ends]
  | .variant l (some v), t, h => by
    simp only [Val.ends]
    cases t with
    | variant cs =>
      simp only [Fits] at h
      obtain ⟨t, h⟩ := fitsC_ex h
      exact fit_ends v t h
    | enum ls => simp [Fits] at h
    | option t => simp only [Fits] at h; exact fit_ends v t h.2
    | result a b =>
      simp only [Fits] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · cases a with
        | none => simp [FitsO] at h
        | some t => simp only [FitsO] at h; exact fit_ends v t h
      · cases b with
        | none => simp [FitsO] at h
        | some t => simp only [FitsO] at h; exact fit_ends v t h
    | _ => simp [Fits] at h
  | .stream _, t, h => by cases t <;> simp [Fits] at h
  | .future _, t, h => by cases t <;> simp [Fits] at h
  | .bool _, _, _ | .int _, _, _ | .float _, _, _ | .char _, _, _ | .string _ _ _, _, _ | .errorContext _, _, _ | .flags _, _, _ | .handle _, _, _ => by simp only [Val.ends]
theorem fit_endsL {P : StringHint → Prop} : ∀ (vs : List Val), (∀ v ∈ vs, ∃ t, Fits P t v) → Val.endsList vs = []
  | [], _ => rfl
  | v :: vs, h => by
    obtain ⟨t, h1⟩ := h v (.head _)
    simp only [Val.endsList, fit_ends v t h1, fit_endsL vs fun v hv => h v (.tail _ hv), List.nil_append]
theorem fit_endsM {P : StringHint → Prop} : ∀ (vs : List Val) (k w : ValType), (∀ e ∈ vs, ∃ a b, e = .record [("0", a), ("1", b)] ∧ Fits P k a ∧ Fits P w b) → Val.endsList vs = []
  | [], _, _, _ => rfl
  | .record [(_, a), (_, b)] :: vs, k, w, h => by
    obtain ⟨a', b', h1, h2, h3⟩ := h _ (.head _)
    simp only [Val.record.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at h1
    obtain ⟨⟨-, rfl⟩, -, rfl⟩ := h1
    simp only [Val.endsList, Val.ends, Val.endsFields, fit_ends a k h2, fit_ends b w h3, fit_endsM vs k w fun v hv => h v (.tail _ hv), List.nil_append]
  | v :: vs, k, w, h => by
    obtain ⟨a', b', h1, h2, h3⟩ := h _ (.head _)
    subst h1
    simp only [Val.endsList, Val.ends, Val.endsFields, fit_ends a' k h2, fit_ends b' w h3, fit_endsM vs k w fun v hv => h v (.tail _ hv), List.nil_append]
theorem fit_endsF {P : StringHint → Prop} : ∀ (vs : List (String × Val)) (ts : List (String × ValType)), FitsF P ts vs → Val.endsFields vs = []
  | [], _, _ => rfl
  | (l, v) :: vs, ts, h => by
    cases ts with
    | nil => simp [FitsF] at h
    | cons t ts => obtain ⟨l', t⟩ := t; simp only [FitsF] at h; simp only [Val.endsFields, fit_ends v t h.2.1, fit_endsF vs ts h.2.2, List.nil_append]
theorem fit_endsT {P : StringHint → Prop} : ∀ (vs : List (String × Val)) (ts : List ValType) (i : Nat), FitsT P ts i vs → Val.endsFields vs = []
  | [], _, _, _ => rfl
  | (l, v) :: vs, ts, i, h => by
    cases ts with
    | nil => simp [FitsT] at h
    | cons t ts => simp only [FitsT] at h; simp only [Val.endsFields, fit_ends v t h.2.1, fit_endsT vs ts _ h.2.2, List.nil_append]
end

theorem fits_ends {P : StringHint → Prop} : ∀ {ts : List ValType} {vs : List Val}, FitsL P ts vs → Val.endsList vs = []
  | [], [], _ => rfl
  | t :: _, v :: _, h => by simp only [Val.endsList, fit_ends v t h.1, fits_ends h.2, List.nil_append]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem flat_tuple (cx : Opts) : ∀ ts : List ValType, flattenTuple cx ts = flattenTypes cx ts
  | [] => rfl
  | t :: ts => by rw [flattenTuple, flat_tuple cx ts]; rfl

/-! ## 목록 옮기기 -/

/-- 묶음 `ts`가 `p`에 놓여 있다 -/
def TupAt (cx : Opts) (M : List Nat) (ts : List ValType) (p : Nat) (vs : List Val) (L : Blks) : Prop :=
  p = alignTo p (alignment cx (.tuple ts)) ∧ p + elemSize cx (.tuple ts) ≤ M.length ∧ HoldsTuple cx M ts p 0 (nm 0 vs) L

/-- 평탄 값 `vi`가 결과 `vs`이다: 넘치면 묶음의 주소다 (그 자리는 부르는 쪽이 정하지 않는다) -/
def ResAt (cx : Opts) (max : Nat) (M : List Nat) (e : Bool) (ts : List ValType) (vi : Iter) (vs : List Val) (L : Blks) : Prop :=
  if (flattenTypes cx ts).length > max then ∃ p, Cell vi cx.ptrType p ∧ TupAt cx M ts p vs L
  else HFTuple cx M e ts vi 0 (nm 0 vs) L

/-- 평탄 값 `vi`가 인자 `vs`이다: 넘치면 묶음은 새 블록에 있다 -/
def ArgsAt (cx : Opts) (max : Nat) (M : List Nat) (ts : List ValType) (vi : Iter) (vs : List Val) (L : Blks) : Prop :=
  if (flattenTypes cx ts).length > max then ∃ p L', Cell vi cx.ptrType p ∧ L = (p, elemSize cx (.tuple ts)) :: L' ∧ TupAt cx M ts p vs L'
  else HFTuple cx M true ts vi 0 (nm 0 vs) L

/-- 넘침까지 센 평탄 타입 -/
def flatN (cx : Opts) (max : Nat) (ts : List ValType) : List CoreValType := if (flattenTypes cx ts).length > max then [cx.ptrType] else flattenTypes cx ts

theorem sameF_vals : ∀ {vs : List Val} {i : Nat} {ws : List (String × Val)}, SameF (nm i vs) ws → SameL vs (ws.map (·.2))
  | [], _, ws, h => by simp only [nm, SameF] at h; subst h; exact .nil
  | v :: vs, i, ws, h => by
    simp only [nm, SameF] at h
    obtain ⟨w, ws', rfl, h1, h2⟩ := h
    exact .cons h1 (sameF_vals h2)

section
variable {cx : Opts} {M : List Nat} {X : Prop}

theorem ev_mapM (h0 : cx.mem = 0) {e : Bool} : ∀ (ts : List ValType) {vi r : Iter} {i : Nat} {vs : List Val} {L : Blks}, HFTuple cx M e ts vi i (nm i vs) L → X ∨ SmallB L →
    ∃ ws, evalR M (ts.mapM (liftFlat cx) (vi ++ r)) ⊑[X] some (some (ws, r)) ∧ SameL vs ws
  | [], vi, r, i, vs, L, h, _ => by
    simp only [HFTuple] at h
    obtain ⟨rfl, h, -⟩ := h
    cases vs <;> simp [nm] at h
    exact ⟨[], by rw [List.mapM_nil]; exact .rfl, .nil⟩
  | t :: ts, vi, r, i, [], L, h, _ => by simp only [nm, HFTuple] at h
  | t :: ts, vi, r, i, v :: vs, L, h, hS => by
    simp only [nm, HFTuple] at h
    obtain ⟨-, v1, v2, L1, L2, rfl, rfl, h1, h2⟩ := h
    obtain ⟨w, e1, s1⟩ := ev_flat (r := v2 ++ r) h0 t h1 (hS.imp_right SmallB.left)
    obtain ⟨ws, e2, s2⟩ := ev_mapM h0 ts (r := r) h2 (hS.imp_right SmallB.right)
    refine ⟨w :: ws, ?_, .cons s1 s2⟩
    rw [List.mapM_cons, List.append_assoc]
    exact (lv_bind e1).trans ((lv_bind e2).trans .rfl)

/-- **목록 들어올리기** -/
theorem ev_vals (h0 : cx.mem = 0) {max : Nat} {e : Bool} {ts : List ValType} {vi r : Iter} {vs : List Val} {L : Blks} (h : ResAt cx max M e ts vi vs L) (hS : X ∨ SmallB L) :
    ∃ ws, evalR M (liftFlatValues cx max ts (vi ++ r)) ⊑[X] some (some (ws, r)) ∧ SameL vs ws := by
  unfold ResAt at h; unfold liftFlatValues
  dsimp only
  split at h <;> rename_i hm
  · rw [if_pos hm]
    obtain ⟨p, h1, h2, h3, h4⟩ := h
    obtain ⟨ws, e1, s1⟩ := ev_tuple h0 ts h4 hS
    refine ⟨ws.map (·.2), ?_, sameF_vals s1⟩
    rw [h0]
    exact (lv_bind (lv_next h1)).trans (lv_lift ((ev_bind (ev_trap (fun h => h h2))).trans ((ev_bind ev_len).trans ((ev_bind (ev_trap (Nat.not_lt.mpr h3))).trans (ev_bind e1)))))
  · rw [if_neg hm]
    exact ev_mapM h0 ts h hS
end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop} {cx : Opts} {P : StringHint → Prop}

theorem lift_vals (hm : m.MEMS[0]? = some 0) (h0 : cx.mem = 0) {max : Nat} {e : Bool} {ts : List ValType} {vi : Iter} {vs : List Val} {L : Blks} {s : store}
    {Q : List Val × Iter → store → Prop} (h : ResAt cx max (membytes s m) e ts vi vs L) (hS : T ∨ SmallB L) (hQ : ∀ ws, SameL vs ws → Q (ws, []) s) :
    VWP K cn T (liftFlatValues cx max ts vi) Q s := by
  obtain ⟨ws, h1, h2⟩ := ev_vals (r := []) h0 h hS
  rw [List.append_nil] at h1
  rcases h1 with h1 | ⟨hT, h1⟩
  · exact vwp_eval hm h1 (fun h => by cases h) fun a ha => by cases ha; exact hQ ws h2
  · exact vwp_eval hm h1 (fun _ => hT) fun a ha => by cases ha

variable (A : Arena K cn T m W) (hc : CxOk cx cn) (hP : ∀ h, P h → (cx.stringEncoding = .utf8 ∧ h = .UTF8) ∨ Mover K cn T m W)
include A hc hP

theorem lmap_ok : ∀ (ts : List ValType) (_ : PlainTs ts) {i : Nat} {vs : List Val} (_ : FitsL P ts vs) {s : store} {L : Blks} (_ : W s L),
    VWP K cn T ((List.zip vs ts).flatMapM fun (v, t) => lowerFlat cx t v) (fun xs s' => Post m W s L 0 0 (LowP (flattenTypes cx ts) (fun M vi => HFTuple cx M true ts vi i (nm i vs)) xs) s') s
  | [], _, i, [], _, s, L, w => by
    simp only [nm, HFTuple]
    exact lower_nil (.ret w ⟨trivial, rfl, trivial, rfl⟩)
  | t :: ts, hp, i, v :: vs, hv, s, L, w => by
    simp only [PlainTs, Bool.and_eq_true] at hp
    rw [List.zip_cons_cons, List.flatMapM_cons]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (cat_step A hc hP (lower_ok A hc hP t hp.1 hv.1 w) (fun _ => flat_stab hp.1) fun s1 L1 w1 => lmap_ok ts hp.2 (i := i + 1) hv.2 w1)
    rintro M L' ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [nm, HFTuple]
    exact ⟨trivial, h2⟩
  | [], _, _, _ :: _, h, _, _, _ | _ :: _, _, _, [], h, _, _, _ => h.elim

/-- 묶음을 자리에 놓기 -/
theorem tup_ok {ts : List ValType} (hp : PlainTs ts) {vs : List Val} (hv : FitsL P ts vs) {p : Nat} (ha : alignment cx (.tuple ts) ∣ p) {s : store} {L : Blks} (w : W s L)
    (hin : In L p (elemSize cx (.tuple ts))) :
    VWP K cn T (storeTuple cx p 0 ts (nm 0 vs)) (fun _ s' => Post m W s L p (elemSize cx (.tuple ts)) (fun M => HoldsTuple cx M ts p 0 (nm 0 vs)) s') s := by
  rw [alignment] at ha; rw [elemSize] at hin ⊢
  have hle := le_alignTo (elemSizeTuple cx ts 0) _ (alTs (cx := cx) ts hp).pos
  exact vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (by omega) fun _ _ h => h)
    (tuple_ok A hc hP ts hp (hv.tuple 0) (lookup_mem (nm_nodup _ _)) (b := p) (o := 0) ha w (hin.sub (Nat.le_refl _) (by omega)))

/-- **목록 내리기** -/
theorem lower_vals {max : Nat} {ts : List ValType} (hp : PlainTs ts) {vs : List Val} (hv : FitsL P ts vs) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T (lowerFlatValues cx max vs ts) (fun xs s' => Post m W s L 0 0 (LowP (flatN cx max ts) (fun M vi => ArgsAt cx max M ts vi vs) xs) s') s := by
  unfold lowerFlatValues flatN ArgsAt
  dsimp only
  split
  · rw [nm_eq]
    have hal : Al (alignment cx (.tuple ts)) := by rw [alignment]; exact alTs ts hp
    refine A.fill hc (p := 0) (H := fun q M => HoldsTuple cx M ts q 0 (nm 0 vs)) w hal (fun q s1 w1 hq => tup_ok A hc hP hp hv hq w1 ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩) fun q s2 hq hN hd hpost => ?_
    refine vwp_ret (hpost.mono (Nat.le_refl _) (Nat.le_refl _) ?_)
    rintro M L' ⟨L2, h1, h2, h3⟩
    exact ⟨⟨by rw [ptr_wid]; exact hq, trivial⟩, q, L2, cell1, h1, (alignTo_self hal.pos hd).symm, h2, h3⟩
  · exact lmap_ok A hc hP ts hp hv w

/-- 결과를 정해진 자리에 놓기 (`lower`된 import의 결과). `q`는 평탄 값으로 온 주소이다. -/
theorem lower_out {max : Nat} {ts : List ValType} (hp : PlainTs ts) {vs : List Val} (hv : FitsL P ts vs) {s : store} {L : Blks} (w : W s L) {vi : Iter} {q : Nat}
    (hm : (flattenTypes cx ts).length > max) (hq : Cell vi cx.ptrType q) (ha : alignment cx (.tuple ts) ∣ q) (hin : In L q (elemSize cx (.tuple ts))) :
    VWP K cn T (lowerFlatValues cx max vs ts (some vi)) (fun xs s' => xs = [] ∧ Post m W s L q (elemSize cx (.tuple ts)) (fun M L' => TupAt cx M ts q vs L') s') s := by
  have hal : Al (alignment cx (.tuple ts)) := by rw [alignment]; exact alTs ts hp
  obtain ⟨h, x, rfl, -, rfl⟩ := hq
  unfold lowerFlatValues
  dsimp only
  rw [if_pos hm, nm_eq]
  have hb : coerce h cx.ptrType x + elemSize cx (.tuple ts) ≤ mlen s m := by
    obtain ⟨b, hb, h1, h2⟩ := hin; have := A.inb w hb; omega
  refine vwp_bind (p := .ret (coerce h cx.ptrType x, [])) (vwp_ret ?_)
  dsimp only
  refine vwp_bind (vwp_trapIf (fun h => absurd (alignTo_self hal.pos ha).symm h) fun _ => ?_)
  rw [hc.mem]
  refine vwp_size A.mem0 (vwp_rbind (vwp_bind (vwp_trapIf (fun h => absurd hb (Nat.not_le.mpr h)) fun _ => ?_)))
  refine vwp_bind (vwp_mono ?_ (tup_ok A hc hP hp hv ha w hin))
  rintro - s1 hpost
  refine vwp_ret ⟨rfl, ?_⟩
  obtain ⟨L1, w1, e1, u1, g1⟩ := hpost
  exact ⟨L1, w1, e1, u1, (alignTo_self hal.pos ha).symm, by rw [membytes_len]; omega, g1⟩
end
end Jeongbon.Lib
