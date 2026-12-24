import Jeongbon.Trusted.Wasm.Relaxed

/-!
# relaxed 메모리 모델의 검사기 (8.3, 신뢰 대상 아님)

유한 트레이스에서 신뢰 정의 `consistent`를 결정한다.
- `consistent hb (ofList l)`는 `hb`가 결정 가능하면 결정 가능하다 (`instDecConsistent`).
- `Allowed l`(프로그램 순서를 담은 어떤 hb로 일관)은 최소 hb 후보를 모두 시험해 결정한다.
  후보는 기본 간선(프로그램 순서, 초기화, 대기 큐) 위에 동기 쓰기→읽기 쌍의 부분집합을 더한 추이 닫힘이다.
  건전성과 완전성을 증명하므로 리트머스 결과는 신뢰 정의에 대한 결과다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Wasm.Relaxed

/-! ## 동작 수준의 결정 가능성 -/

instance (a : Act) : Decidable (reading a) := inferInstanceAs (Decidable (_ ≠ _))
instance (a : Act) : Decidable (writing a) := inferInstanceAs (Decidable (_ ≠ _))
instance (a1 a2 : Act) : Decidable (same a1 a2) := inferInstanceAs (Decidable (_ = _))
instance (a1 a2 : Act) : Decidable (sync a1 a2) := inferInstanceAs (Decidable (_ ∧ _))
instance (a : Act) : Decidable (tearfree a) := by
  cases a <;> unfold tearfree <;> infer_instance
instance (a1 a2 : Act) : Decidable (overlap a1 a2) :=
  decidable_of_iff (∃ k ∈ range a1, k ∈ range a2) (by simp [overlap])

theorem lift_iff (r : Reg) (P : Act → Prop) (e : Event) :
    lift r P e ↔ ∃ a ∈ (actAt r e).toList, P a := by
  simp [lift]

instance (r : Reg) (P : Act → Prop) [DecidablePred P] (e : Event) : Decidable (lift r P e) :=
  decidable_of_iff _ (lift_iff r P e).symm

theorem lift2_iff (r : Reg) (P : Act → Act → Prop) (e1 e2 : Event) :
    lift2 r P e1 e2 ↔ ∃ a1 ∈ (actAt r e1).toList, ∃ a2 ∈ (actAt r e2).toList, P a1 a2 := by
  simp [lift2]

instance (r : Reg) (P : Act → Act → Prop) [∀ a b, Decidable (P a b)] (e1 e2 : Event) :
    Decidable (lift2 r P e1 e2) :=
  decidable_of_iff _ (lift2_iff r P e1 e2).symm

/-! ## 유한 트레이스 -/

def ofList (l : List Event) : Trace := fun n => l[n]?

theorem mem_ofList (l : List Event) (e : Event) : (ofList l).mem e ↔ e ∈ l := by
  simp [Trace.mem, ofList, List.mem_iff_getElem?]

theorem prectot_ofList (l : List Event) (e1 e2 : Event) :
    prectot (ofList l) e1 e2 ↔
      ∃ j, j < l.length ∧ l[j]? = some e2 ∧ ∃ i, i < j ∧ l[i]? = some e1 := by
  constructor
  · rintro ⟨i, j, hij, h1, h2⟩
    have hj : j < l.length := by
      simp only [ofList] at h2; exact (List.getElem?_eq_some_iff.1 h2).1
    exact ⟨j, hj, h2, i, hij, h1⟩
  · rintro ⟨j, -, h2, i, hij, h1⟩; exact ⟨i, j, hij, h1, h2⟩

instance (l : List Event) (e1 e2 : Event) : Decidable (prectot (ofList l) e1 e2) :=
  decidable_of_iff _ (prectot_ofList l e1 e2).symm

theorem prefix_ofList (l : List Event) (n : Nat) : (ofList l).prefix n = l.take n := by
  induction n with
  | zero => simp [Trace.prefix]
  | succ n ih =>
    simp only [Trace.prefix, List.range_succ, List.filterMap_append] at ih ⊢
    rw [ih]
    simp only [ofList, List.filterMap_cons, List.filterMap_nil]
    by_cases h : n < l.length
    · rw [List.getElem?_eq_getElem h, List.take_add_one, List.getElem?_eq_getElem h]; rfl
    · have h' : l.length ≤ n := by omega
      rw [List.getElem?_eq_none h', List.take_of_length_le h',
        List.take_of_length_le (by omega)]
      simp

/-! ## 영역 하나의 조건 -/

section
variable (hb : HB) [hd : ∀ a b, Decidable (hb.rel a b)] (l : List Event) (r : Reg)

instance (e1 e2 : Event) : Decidable (prechb hb e1 e2) := hd _ _

theorem writingIn_ofList (e : Event) :
    writingIn (ofList l) r e ↔ e ∈ l ∧ lift r writing e := by
  simp [writingIn, mem_ofList]

instance (e : Event) : Decidable (writingIn (ofList l) r e) :=
  decidable_of_iff _ (writingIn_ofList l r e).symm

theorem readingIn_ofList (e : Event) :
    readingIn (ofList l) r e ↔ e ∈ l ∧ lift r reading e := by
  simp [readingIn, mem_ofList]

instance (k : Nat) (eR eW : Event) : Decidable (hbconsistent hb (ofList l) r k eR eW) :=
  decidable_of_iff (¬ prechb hb eR eW ∧
    (lift2 r sync eW eR → prechb hb eW eR) ∧
    (∀ eW' ∈ l, lift r writing eW' → prechb hb eW eW' → prechb hb eW' eR →
      ¬ lift r (fun a => k ∈ range a) eW')) (by
    simp only [hbconsistent, writingIn_ofList]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun e he a b => h3 e he.1 he.2 a b⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun e he a b => h3 e ⟨he, a⟩ b⟩)

instance (eR eW : Event) : Decidable (sclastvisible hb (ofList l) r eR eW) :=
  decidable_of_iff (∀ eW' ∈ l, lift r writing eW' → prechb hb eW eR →
    (prectot (ofList l) eW eW' → prectot (ofList l) eW' eR → lift2 r sync eW eR →
      ¬ lift2 r sync eW' eR) ∧
    (prechb hb eW eW' → prectot (ofList l) eW' eR → ¬ lift2 r sync eW' eR) ∧
    (prectot (ofList l) eW eW' → prechb hb eW' eR → ¬ lift2 r sync eW eW')) (by
    simp only [sclastvisible, writingIn_ofList]
    constructor
    · intro h e he; exact h e he.1 he.2
    · intro h e he hw; exact h e ⟨he, hw⟩)

theorem valueconsistent_iff (i k : Nat) (eR eW : Event) :
    valueconsistent r i k eR eW ↔
      ∃ aR ∈ (actAt r eR).toList, ∃ aW ∈ (actAt r eW).toList,
        ∃ j ∈ List.range (write aW).length, ∃ v ∈ (write aW)[j]?.toList,
          (read aR)[i]? = some v ∧ k = offset aR + i ∧ k = offset aW + j := by
  simp only [valueconsistent, Option.mem_toList, List.mem_range]
  constructor
  · rintro ⟨aR, aW, h1, h2, j, v, h3, h4, h5, h6⟩
    exact ⟨aR, h1, aW, h2, j, (List.getElem?_eq_some_iff.1 h4).1, v, h4, h3, h5, h6⟩
  · rintro ⟨aR, h1, aW, h2, j, -, v, h4, h3, h5, h6⟩
    exact ⟨aR, aW, h1, h2, j, v, h3, h4, h5, h6⟩

instance (i k : Nat) (eR eW : Event) : Decidable (valueconsistent r i k eR eW) :=
  decidable_of_iff _ (valueconsistent_iff r i k eR eW).symm

theorem readsfrom_iff (i : Nat) (eR eW : Event) :
    readsfrom hb (ofList l) r i eR eW ↔
      eR ≠ eW ∧ writingIn (ofList l) r eW ∧
      ∃ k ∈ (actAt r eR).toList.map (fun a => offset a + i),
        valueconsistent r i k eR eW ∧ hbconsistent hb (ofList l) r k eR eW ∧
        sclastvisible hb (ofList l) r eR eW := by
  simp only [readsfrom]
  constructor
  · rintro ⟨h1, h2, k, hv, hh, hs⟩
    refine ⟨h1, h2, k, ?_, hv, hh, hs⟩
    obtain ⟨aR, -, h, -, -, -, -, -, h5, -⟩ := hv
    simp [h, h5]
  · rintro ⟨h1, h2, k, -, hv, hh, hs⟩; exact ⟨h1, h2, k, hv, hh, hs⟩

instance (i : Nat) (eR eW : Event) : Decidable (readsfrom hb (ofList l) r i eR eW) :=
  decidable_of_iff _ (readsfrom_iff hb l r i eR eW).symm

instance (eR : Event) (eWs : List Event) : Decidable (notear r eR eWs) :=
  inferInstanceAs (Decidable (_ → _))

instance (eR : Event) (eWs : List Event) : Decidable (readseachfrom hb (ofList l) r eR eWs) :=
  decidable_of_iff ((∃ aR ∈ (actAt r eR).toList, eWs.length = (read aR).length) ∧
    (∀ i (h : i < eWs.length), readsfrom hb (ofList l) r i eR eWs[i]) ∧ notear r eR eWs) (by
    simp [readseachfrom])

/-- 길이 `Ls.length`의 목록 가운데 `i`번째 원소가 `Ls[i]`에 있는 것 모두 -/
def prod : List (List Event) → List (List Event)
  | [] => [[]]
  | L :: Ls => L.flatMap (fun x => (prod Ls).map (x :: ·))

theorem mem_prod : ∀ (Ls : List (List Event)) (xs : List Event),
    xs ∈ prod Ls ↔ ∃ h : xs.length = Ls.length, ∀ i (hi : i < xs.length), xs[i] ∈ Ls[i]
  | [], xs => by cases xs <;> simp [prod]
  | L :: Ls, [] => by simp [prod]
  | L :: Ls, x :: xs => by
    simp only [prod, List.mem_flatMap, List.mem_map, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨y, hy, ys, hys, he⟩
      cases he
      obtain ⟨h, hh⟩ := (mem_prod Ls xs).1 hys
      refine ⟨h, fun i hi => ?_⟩
      cases i with
      | zero => exact hy
      | succ i => exact hh i (by simpa using hi)
    · rintro ⟨h, hh⟩
      refine ⟨x, hh 0 (by simp), xs, (mem_prod Ls xs).2 ⟨h, fun i hi => ?_⟩, rfl⟩
      exact hh (i + 1) (by simpa using hi)

/-- `evt_R`가 `i`번째 원소를 읽을 수 있는 쓰기들 -/
def cands (eR : Event) (n : Nat) : List (List Event) :=
  (List.range n).map (fun i => l.filter (fun eW => decide (readsfrom hb (ofList l) r i eR eW)))

theorem exists_readseachfrom_iff (eR : Event) :
    (∃ eWs, readseachfrom hb (ofList l) r eR eWs) ↔
      ∃ aR ∈ (actAt r eR).toList, ∃ eWs ∈ prod (cands hb l r eR (read aR).length),
        notear r eR eWs := by
  constructor
  · rintro ⟨eWs, ⟨aR, haR, hlen⟩, hrf, hnt⟩
    refine ⟨aR, by simp [haR], eWs, (mem_prod _ _).2 ⟨by simp [cands, hlen], fun i hi => ?_⟩, hnt⟩
    have hrf' := hrf i hi
    simp only [cands, List.getElem_map, List.getElem_range, List.mem_filter, decide_eq_true_eq]
    exact ⟨(mem_ofList l _).1 hrf'.2.1.1, hrf'⟩
  · rintro ⟨aR, haR, eWs, hm, hnt⟩
    obtain ⟨hlen, hh⟩ := (mem_prod _ _).1 hm
    simp only [cands, List.length_map, List.length_range] at hlen
    refine ⟨eWs, ⟨aR, by simpa using haR, hlen⟩, fun i hi => ?_, hnt⟩
    have := hh i hi
    simp only [cands, List.getElem_map, List.getElem_range, List.mem_filter, decide_eq_true_eq]
      at this
    exact this.2

instance (eR : Event) : Decidable (∃ eWs, readseachfrom hb (ofList l) r eR eWs) :=
  decidable_of_iff _ (exists_readseachfrom_iff hb l r eR).symm

end

/-! ## 대기 큐 -/

section
variable (r : Reg) (i : Nat)

/-- `suspensionsconsistentwith`를 앞에서부터 돌린다. `f`는 남은 걸음 수다 (커널이 바로 계산하도록 구조 재귀로 쓴다) -/
def runSF : Nat → List Event → List Time → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | f + 1, e :: tr', q =>
    match suspAt r e with
    | some (.WAIT l _) => decide (l = ⟨r, i⟩) && runSF f tr' (time e :: q)
    | some (.TIMEOUT l) =>
      decide (l = ⟨r, i⟩) &&
        (List.range q.length).any (fun j => decide (q[j]? = some (time_p e)) && runSF f tr' (q.eraseIdx j))
    | some (.NOTIFY l n k) =>
      decide (l = ⟨r, i⟩) && decide (n ≤ tr'.length) && decide (n ≤ q.length) &&
        (tr'.take n).all (fun e' => decide (suspAt r e' = some (.WOKEN ⟨r, i⟩))) &&
        decide (q.drop (q.length - n) = (tr'.take n).map time_p) &&
        decide (n < k → q.take (q.length - n) = []) &&
        runSF f (tr'.drop n) (q.take (q.length - n))
    | _ => false

def runS (tr : List Event) (q : List Time) : Bool := runSF r i (tr.length + 1) tr q

theorem runSF_of (tr : List Event) (q : List Time) :
    suspensionsconsistentwith r i tr q → ∀ f, tr.length < f → runSF r i f tr q = true := by
  intro h
  induction h with
  | nil => intro f hf; cases f with
    | zero => cases hf
    | succ f => simp [runSF]
  | wait e tr' ts s ha _ ih =>
    intro f hf; cases f with
    | zero => cases hf
    | succ f => simp only [runSF, ha]; simp [ih f (by simp at hf; omega)]
  | timeout e tr' ts ts' ha _ ih =>
    intro f hf; cases f with
    | zero => cases hf
    | succ f =>
    simp only [runSF, ha]
    simp only [decide_true, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨ts.length, by simp, by simp, ?_⟩
    have : (ts ++ time_p e :: ts').eraseIdx ts.length = ts ++ ts' := by
      rw [List.eraseIdx_append_of_length_le (by simp)]; simp
    rw [this]; exact ih f (by simp at hf; omega)
  | notify eN es tr' ts n k hn hw ha hk _ ih =>
    intro f hf; cases f with
    | zero => cases hf
    | succ f =>
    simp only [List.cons_append, runSF, ha]
    subst hn
    have h1 : ((es ++ tr').take es.length) = es := by simp
    have h2 : ((es ++ tr').drop es.length) = tr' := by simp
    simp only [h1, h2, List.length_map, List.length_append, Nat.add_sub_cancel]
    simp only [decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, fun e he => hw e he⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.drop_append_of_le_length (by simp)]; simp
    · intro hl; rw [List.take_append_of_le_length (by simp)]; simp [hk hl]
    · simpa using ih f (by simp at hf; omega)

theorem of_runSF (f : Nat) : ∀ (tr : List Event) (q : List Time),
    runSF r i f tr q = true → suspensionsconsistentwith r i tr q := by
  induction f with
  | zero => intro tr q h; simp [runSF] at h
  | succ f ih =>
  intro tr q
  match tr with
  | [] => intro; exact .nil q
  | e :: tr' =>
    simp only [runSF]
    split
    · next l s ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨rfl, h⟩
      exact .wait e tr' q s ha (ih tr' _ h)
    · next l ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
      rintro ⟨rfl, j, hj, hq, h⟩
      have := ih tr' _ h
      have hsplit : q = q.take j ++ time_p e :: q.drop (j + 1) := by
        rw [List.getElem?_eq_getElem hj, Option.some_inj] at hq
        conv => lhs; rw [← List.take_append_drop j q]
        rw [List.drop_eq_getElem_cons hj, hq]
      rw [hsplit]
      refine .timeout e tr' (q.take j) (q.drop (j + 1)) ha ?_
      rw [List.eraseIdx_eq_take_drop_succ] at this; exact this
    · next l n k ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      rintro ⟨⟨⟨⟨⟨⟨rfl, hn1⟩, hn2⟩, hw⟩, hd⟩, hk⟩, h⟩
      have := ih (tr'.drop n) _ h
      have e1 : tr' = tr'.take n ++ tr'.drop n := (List.take_append_drop n tr').symm
      have e2 : q = q.take (q.length - n) ++ (tr'.take n).map time_p := by
        rw [← hd]; simp
      rw [e1, e2, ← List.cons_append]
      exact .notify e (tr'.take n) (tr'.drop n) _ n k (by simp; omega) hw ha hk this
    · intro h; simp at h

theorem runS_iff (tr : List Event) (q : List Time) :
    runS r i tr q = true ↔ suspensionsconsistentwith r i tr q :=
  ⟨of_runSF r i _ tr q, fun h => runSF_of r i tr q h _ (Nat.lt_succ_self _)⟩

end

/-! ## 전체 일관성 -/

/-- `reg[i]`의 대기 큐 사건인가 -/
def isSusp (r : Reg) (i : Nat) (e : Event) : Bool := ((suspAt r e).bind (suspension i)).isSome

theorem suspensions_ofList (l : List Event) (r : Reg) (i m : Nat) :
    suspensions (ofList l) r i m = (l.take m).filter (isSusp r i) := by
  simp only [suspensions, prefix_ofList]; rfl

theorem actAt_reg {r : Reg} {e : Event} {a : Act} (h : actAt r e = some a) :
    a ∈ e.acts ∧ (loc? a).map (·.reg) = some r := by
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2⟩

theorem suspAt_reg {r : Reg} {e : Event} {a : Act} (h : suspAt r e = some a) :
    a ∈ e.acts ∧ (loc? a).map (·.reg) = some r := by
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2⟩

theorem suspension_off {i : Nat} {a b : Act} (h : suspension i a = some b) :
    (loc? a).map (·.off) = some i := by
  cases a <;> simp only [suspension, Option.ite_none_right_eq_some, reduceCtorEq] at h <;>
    simp [loc?, h.1]

/-- 영역 `r`의 동작이 쓰는 위치 번호 -/
def soffs (r : Reg) (l : List Event) : List Nat :=
  l.filterMap (fun e => ((suspAt r e).bind loc?).map (·.off))

theorem isSusp_off {r : Reg} {i : Nat} {l : List Event} {e : Event} (he : e ∈ l)
    (h : isSusp r i e = true) : i ∈ soffs r l := by
  simp only [isSusp, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
  obtain ⟨b, a, ha, hs⟩ := h
  have := suspension_off hs
  simp only [soffs, List.mem_filterMap]
  refine ⟨e, he, ?_⟩
  simp only [ha, Option.bind_some]
  exact this

section
variable (hb : HB) [hd : ∀ a b, Decidable (hb.rel a b)] (l : List Event) (r : Reg)

theorem suspensionsconsistent_ofList (i : Nat) :
    suspensionsconsistent hb (ofList l) r i ↔
      suspensionsconsistentwith r i (l.filter (isSusp r i)) [] ∧
      ∀ e ∈ l.filter (isSusp r i), ∀ e' ∈ l.filter (isSusp r i),
        prectot (ofList l) e e' → prechb hb e e' := by
  simp only [suspensionsconsistent, suspensions_ofList]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm, h⟩ := h1 l.length
    rw [List.take_of_length_le hm] at h
    refine ⟨h, fun e he e' he' => h2 l.length e e' ?_ ?_⟩ <;> rwa [List.take_length]
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => ⟨max n l.length, by omega, ?_⟩, fun n e e' he he' => ?_⟩
    · rw [List.take_of_length_le (by omega)]; exact h1
    · have sub : ∀ x, x ∈ (l.take n).filter (isSusp r i) → x ∈ l.filter (isSusp r i) := by
        intro x hx
        simp only [List.mem_filter] at hx ⊢
        exact ⟨List.mem_of_mem_take hx.1, hx.2⟩
      exact h2 e (sub e he) e' (sub e' he')

instance (i : Nat) : Decidable (suspensionsconsistent hb (ofList l) r i) :=
  decidable_of_iff (runS r i (l.filter (isSusp r i)) [] = true ∧
      ∀ e ∈ l.filter (isSusp r i), ∀ e' ∈ l.filter (isSusp r i),
        prectot (ofList l) e e' → prechb hb e e')
    (by rw [runS_iff, suspensionsconsistent_ofList])

theorem filter_isSusp_nil (i : Nat) (h : i ∉ soffs r l) : l.filter (isSusp r i) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he hs
  exact h (isSusp_off he hs)

theorem consistentwith_ofList :
    consistentwith hb (ofList l) r ↔
      (∀ i ∈ soffs r l, suspensionsconsistent hb (ofList l) r i) ∧
      (∀ eR ∈ l, lift r reading eR → ∃ eWs, readseachfrom hb (ofList l) r eR eWs) ∧
      (∀ eI ∈ l, ∀ e ∈ l, lift r (fun a => ord? a = some .INIT) eI → eI ≠ e →
        lift2 r overlap eI e → prechb hb eI e) := by
  simp only [consistentwith, readingIn_ofList, mem_ofList]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i _ => h1 i, fun e he hr => h2 e ⟨he, hr⟩, fun a ha b hb => h3 a b ha hb⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, fun e he => h2 e he.1 he.2, fun a b ha hb => h3 a ha b hb⟩
    by_cases hi : i ∈ soffs r l
    · exact h1 i hi
    · rw [suspensionsconsistent_ofList, filter_isSusp_nil l r i hi]
      exact ⟨.nil [], by simp⟩

instance : Decidable (consistentwith hb (ofList l) r) :=
  decidable_of_iff _ (consistentwith_ofList hb l r).symm

/-- 트레이스에 나오는 영역 -/
def regs (l : List Event) : List Reg :=
  l.flatMap (fun e => e.acts.filterMap (fun a => (loc? a).map (·.reg)))

theorem consistentwith_triv (h : r ∉ regs l) : consistentwith hb (ofList l) r := by
  have hn : ∀ e ∈ l, actAt r e = none := by
    intro e he
    cases ha : actAt r e with
    | none => rfl
    | some a =>
      obtain ⟨h1, h2⟩ := actAt_reg ha
      exact absurd (List.mem_flatMap.2 ⟨e, he, List.mem_filterMap.2 ⟨a, h1, h2⟩⟩) h
  have hs : ∀ e ∈ l, suspAt r e = none := by
    intro e he
    cases ha : suspAt r e with
    | none => rfl
    | some a =>
      obtain ⟨h1, h2⟩ := suspAt_reg ha
      exact absurd (List.mem_flatMap.2 ⟨e, he, List.mem_filterMap.2 ⟨a, h1, h2⟩⟩) h
  rw [consistentwith_ofList]
  refine ⟨fun i hi => ?_, fun e he hr => ?_, fun e he _ _ hi => ?_⟩
  · rw [suspensionsconsistent_ofList]
    have : l.filter (isSusp r i) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he; simp [isSusp, hs e he]
    rw [this]; exact ⟨.nil [], by simp⟩
  · obtain ⟨a, ha, -⟩ := hr; rw [hn e he] at ha; cases ha
  · obtain ⟨a, ha, -⟩ := hi; rw [hn e he] at ha; cases ha

theorem consistent_ofList :
    consistent hb (ofList l) ↔ ∀ r ∈ regs l, consistentwith hb (ofList l) r := by
  constructor
  · intro h r _; exact h r
  · intro h r
    by_cases hr : r ∈ regs l
    · exact h r hr
    · exact consistentwith_triv hb l r hr

instance instDecConsistent : Decidable (consistent hb (ofList l)) :=
  decidable_of_iff _ (consistent_ofList hb l).symm

end

/-! ## hb가 작아져도 일관성이 유지되는 조건

공리에서 hb는 대부분 가정 쪽(부정, 전제)에 나온다. 결론 쪽에 나오는 것은
초기화 쓰기, 대기 큐 사건, 동기 읽기가 읽은 쓰기 세 가지뿐이다. 이 셋이 작은 hb에도 있으면 된다. -/

theorem consistent_mono (hb hb' : HB) (tr : Trace)
    (hsub : ∀ a b, hb'.rel a b → hb.rel a b)
    (hinit : ∀ r eI e, tr.mem eI → tr.mem e → lift r (fun a => ord? a = some .INIT) eI → eI ≠ e →
      lift2 r overlap eI e → prechb hb' eI e)
    (hsusp : ∀ r i n e e', e ∈ suspensions tr r i n → e' ∈ suspensions tr r i n →
      prectot tr e e' → prechb hb' e e')
    (hsync : ∀ r eW eR, tr.mem eW → tr.mem eR → lift r writing eW → lift r reading eR →
      lift2 r sync eW eR → prechb hb eW eR → prechb hb' eW eR)
    (h : consistent hb tr) : consistent hb' tr := by
  intro r
  obtain ⟨h1, h2, _⟩ := h r
  refine ⟨fun i => ⟨(h1 i).1, hsusp r i⟩, fun eR hR => ?_, hinit r⟩
  obtain ⟨eWs, hlen, hrf, hnt⟩ := h2 eR hR
  refine ⟨eWs, hlen, fun i hi => ?_, hnt⟩
  obtain ⟨hne, hw, k, hv, ⟨hc1, hc2, hc3⟩, hs⟩ := hrf i hi
  refine ⟨hne, hw, k, hv, ⟨fun h => hc1 (hsub _ _ h), fun hy => hsync r _ _ hw.1 hR.1 hw.2 hR.2 hy (hc2 hy),
    fun e he a b => hc3 e he (hsub _ _ a) (hsub _ _ b)⟩, fun e he hg => ?_⟩
  obtain ⟨s1, s2, s3⟩ := hs e he (hsub _ _ hg)
  exact ⟨s1, fun a b => s2 (hsub _ _ a) b, fun a b => s3 a (hsub _ _ b)⟩

/-! ## 유한 관계와 추이 닫힘 -/

abbrev Rel := List (Time × Time)

def insertAll (C : Rel) (ys : Rel) : Rel := ys.foldl (fun acc x => acc.insert x) C

theorem mem_insertAll (C ys : Rel) (x : Time × Time) : x ∈ insertAll C ys ↔ x ∈ C ∨ x ∈ ys := by
  induction ys generalizing C with
  | nil => simp [insertAll]
  | cons y ys ih =>
    simp only [insertAll, List.foldl_cons] at ih ⊢
    rw [ih, List.mem_insert_iff]; simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

def compose (C : Rel) : Rel :=
  C.flatMap (fun p => C.filterMap (fun q => if p.2 = q.1 then some (p.1, q.2) else none))

def close : Nat → Rel → Rel
  | 0, C => C
  | n + 1, C => close n (insertAll C (compose C))

theorem subset_close (n : Nat) (C : Rel) (x) (h : x ∈ C) : x ∈ close n C := by
  induction n generalizing C with
  | zero => exact h
  | succ n ih => exact ih _ ((mem_insertAll _ _ _).2 (.inl h))

theorem close_sub (R : Time → Time → Prop) (htr : ∀ a b c, R a b → R b c → R a c)
    (n : Nat) (C : Rel) (hC : ∀ x ∈ C, R x.1 x.2) : ∀ x ∈ close n C, R x.1 x.2 := by
  induction n generalizing C with
  | zero => exact hC
  | succ n ih =>
    apply ih
    intro x hx
    rcases (mem_insertAll _ _ _).1 hx with h | h
    · exact hC x h
    · simp only [compose, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at h
      obtain ⟨p, hp, q, hq, he, rfl⟩ := h
      exact htr _ _ _ (hC p hp) (he ▸ hC q hq)

def closedB (C : Rel) : Bool :=
  C.all (fun p => C.all (fun q => !(p.2 == q.1) || C.contains (p.1, q.2)))

def irreflB (C : Rel) : Bool := C.all (fun p => !(p.1 == p.2))

/-- 닫혀 있고 반사적이지 않은 유한 관계가 주는 hb -/
def mkHB (C : Rel) (h : closedB C = true ∧ irreflB C = true) : HB where
  rel a b := (a, b) ∈ C
  irrefl t ht := by
    have := h.2; simp only [irreflB, List.all_eq_true] at this
    simpa using this _ ht
  trans a b c h1 h2 := by
    have := h.1; simp only [closedB, List.all_eq_true] at this
    simpa using this _ h1 _ h2

instance (C : Rel) h (a b : Time) : Decidable ((mkHB C h).rel a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ C))

/-! ## 허용 판정 -/

/-- 트레이스 `l`이 공식 모델에서 관측 가능하다: 프로그램 순서(`tp ≺hb t`)를 담은 hb로 일관이다 -/
def Allowed (l : List Event) : Prop :=
  ∃ hb : HB, (∀ e ∈ l, hb.rel (time_p e) (time e)) ∧ consistent hb (ofList l)

def subs : List (Time × Time) → List Rel
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

theorem filter_mem_subs (p : Time × Time → Bool) : ∀ l, l.filter p ∈ subs l
  | [] => by simp [subs]
  | x :: xs => by
    simp only [subs, List.filter_cons, List.mem_append, List.mem_map]
    split
    · exact .inr ⟨_, filter_mem_subs p xs, rfl⟩
    · exact .inl (filter_mem_subs p xs)

section
variable (l : List Event)

/-- 기본 간선: 프로그램 순서, 초기화 쓰기, 대기 큐 사건의 전순서 -/
def baseRel : Rel :=
  l.map (fun e => (time_p e, time e)) ++
  (regs l).flatMap (fun r => l.flatMap (fun eI => l.filterMap (fun e =>
    if lift r (fun a => ord? a = some .INIT) eI ∧ eI ≠ e ∧ lift2 r overlap eI e
    then some (time eI, time e) else none))) ++
  (regs l).flatMap (fun r => (soffs r l).flatMap (fun i =>
    let F := l.filter (isSusp r i)
    F.flatMap (fun e => F.filterMap (fun e' =>
      if prectot (ofList l) e e' then some (time e, time e') else none))))

/-- 동기 쓰기→읽기 후보 -/
def syncPairs : Rel :=
  l.flatMap (fun eW => l.filterMap (fun eR =>
    if (regs l).any (fun r => decide (lift r writing eW ∧ lift r reading eR ∧ lift2 r sync eW eR))
    then some (time eW, time eR) else none))

def nodes : Nat := 2 * l.length

/-- 후보 하나를 시험한다. 닫힘이 덜 되었으면 `none` -/
def tryCand (S : Rel) : Option Bool :=
  let C := close (nodes l) (baseRel l ++ S)
  if h : closedB C = true ∧ irreflB C = true then
    some (decide (consistent (mkHB C h) (ofList l)))
  else if closedB C then some false else none

/-- 검사기. `some true`면 허용, `some false`면 금지 -/
def check : Option Bool :=
  let rs := (subs (syncPairs l)).map (tryCand l)
  if rs.all Option.isSome then some (rs.any (· == some true)) else none

theorem check_sound (h : check l = some true) : Allowed l := by
  simp only [check] at h
  split at h
  · simp only [Option.some.injEq, List.any_eq_true, List.mem_map, beq_iff_eq] at h
    obtain ⟨_, ⟨S, -, rfl⟩, hS⟩ := h
    simp only [tryCand] at hS
    split at hS
    · next hC =>
      simp only [Option.some.injEq, decide_eq_true_eq] at hS
      refine ⟨_, fun e he => ?_, hS⟩
      show (_, _) ∈ _
      apply subset_close
      simp only [baseRel, List.mem_append, List.mem_map]
      exact .inl (.inl (.inl ⟨e, he, rfl⟩))
    · split at hS <;> simp at hS
  · cases h

theorem mem_regs {r : Reg} {e : Event} {a : Act} (he : e ∈ l) (h : actAt r e = some a) :
    r ∈ regs l := by
  obtain ⟨h1, h2⟩ := actAt_reg h
  exact List.mem_flatMap.2 ⟨e, he, List.mem_filterMap.2 ⟨a, h1, h2⟩⟩

theorem mem_regs' {r : Reg} {e : Event} {a : Act} (he : e ∈ l) (h : suspAt r e = some a) :
    r ∈ regs l := by
  obtain ⟨h1, h2⟩ := suspAt_reg h
  exact List.mem_flatMap.2 ⟨e, he, List.mem_filterMap.2 ⟨a, h1, h2⟩⟩

theorem check_complete (h : check l = some false) : ¬ Allowed l := by
  rintro ⟨hb, hpo, hcons⟩
  classical
  let Sx := (syncPairs l).filter (fun p => decide (hb.rel p.1 p.2))
  let C := close (nodes l) (baseRel l ++ Sx)
  simp only [check] at h
  split at h
  · next hall =>
    simp only [Option.some.injEq, List.any_eq_false, List.mem_map, beq_iff_eq,
      forall_exists_index, and_imp] at h
    have hS : Sx ∈ subs (syncPairs l) := filter_mem_subs _ _
    have hsome := List.all_eq_true.1 hall _ (List.mem_map.2 ⟨Sx, hS, rfl⟩)
    have hnot := h _ Sx hS rfl
    -- 기본 간선은 hb 안에 있다
    have hbase : ∀ x ∈ baseRel l, hb.rel x.1 x.2 := by
      intro x hx
      simp only [baseRel, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
        Option.ite_none_right_eq_some, Option.some.injEq] at hx
      rcases hx with (⟨e, he, rfl⟩ | ⟨r, -, eI, hI, e, he, ⟨h1, h2, h3⟩, rfl⟩) |
        ⟨r, -, i, -, e, he, e', he', h1, rfl⟩
      · exact hpo e he
      · exact (hcons r).2.2 eI e ((mem_ofList _ _).2 hI) ((mem_ofList _ _).2 he) h1 h2 h3
      · have := ((suspensionsconsistent_ofList hb l r i).1 ((hcons r).1 i)).2
        exact this e he e' he' h1
    have hsub : ∀ x ∈ C, hb.rel x.1 x.2 := by
      apply close_sub _ hb.trans
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hbase x hx
      · simpa [Sx] using (List.mem_filter.1 hx).2
    have hirr : irreflB C = true := by
      simp only [irreflB, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro x hx heq
      have := hsub x hx; rw [heq] at this; exact hb.irrefl _ this
    have hcl : closedB C = true := by
      simp only [tryCand] at hsome
      split at hsome
      · next hh => exact hh.1
      · split at hsome
        · assumption
        · simp at hsome
    have hC : closedB C = true ∧ irreflB C = true := ⟨hcl, hirr⟩
    have heq : tryCand l Sx = some (decide (consistent (mkHB C hC) (ofList l))) := by
      simp only [tryCand]; split
      · rfl
      · contradiction
    rw [heq] at hnot
    simp only [Option.some.injEq, decide_eq_true_eq] at hnot
    apply hnot
    have inC : ∀ x ∈ baseRel l, x ∈ C := fun x hx =>
      subset_close _ _ _ (List.mem_append.2 (.inl hx))
    refine consistent_mono hb _ _ (fun a b h => hsub (a, b) h) ?_ ?_ ?_ hcons
    · intro r eI e hI he h1 h2 h3
      rw [mem_ofList] at hI he
      have hr : r ∈ regs l := by obtain ⟨a, ha, -⟩ := h1; exact mem_regs l hI ha
      apply inC
      simp only [baseRel, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        Option.ite_none_right_eq_some, Option.some.injEq]
      exact .inl (.inr ⟨r, hr, eI, hI, e, he, ⟨h1, h2, h3⟩, rfl⟩)
    · intro r i n e e' he he' ht
      rw [suspensions_ofList] at he he'
      have he1 := List.mem_filter.1 he
      have he1' := List.mem_filter.1 he'
      have hel := List.mem_of_mem_take he1.1
      have hel' := List.mem_of_mem_take he1'.1
      have hr : r ∈ regs l := by
        have := he1.2; simp only [isSusp, Option.isSome_iff_exists, Option.bind_eq_some_iff] at this
        obtain ⟨_, a, ha, -⟩ := this; exact mem_regs' l hel ha
      apply inC
      simp only [baseRel, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        Option.ite_none_right_eq_some, Option.some.injEq, List.mem_filter]
      exact .inr ⟨r, hr, i, isSusp_off hel he1.2, e, ⟨hel, he1.2⟩, e', ⟨hel', he1'.2⟩, ht, rfl⟩
    · intro r eW eR hW hR hw hrd hy hh
      rw [mem_ofList] at hW hR
      have hr : r ∈ regs l := by obtain ⟨a, -, ha, -⟩ := hy; exact mem_regs l hW ha
      show (time eW, time eR) ∈ C
      apply subset_close
      apply List.mem_append.2 (.inr _)
      simp only [Sx, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hh⟩
      simp only [syncPairs, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq, List.any_eq_true, decide_eq_true_eq]
      exact ⟨eW, hW, eR, hR, ⟨r, hr, hw, hrd, hy⟩, rfl⟩
  · cases h

theorem check_iff_true (h : (check l).isSome) : check l = some true ↔ Allowed l := by
  constructor
  · exact check_sound l
  · intro ha
    cases hc : check l with
    | none => rw [hc] at h; cases h
    | some b => cases b with
      | true => rfl
      | false => exact absurd ha (check_complete l hc)

end

end Jeongbon.Wasm.Relaxed
