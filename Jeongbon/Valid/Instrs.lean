import Jeongbon.Valid.Ok

/-! # 명령 열 기계 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 4')

`run`은 `Instrs_ok C is (BOT^k ++ s → x s')`를 증명과 함께 낸다.
-/

namespace Jeongbon.Valid
open Jeongbon.Wasm Jeongbon.Decode

set_option maxHeartbeats 2000000

noncomputable section

/-- 부분 타입의 이음에 쓰는 타입 사용 적격 판정 -/
def okT (C : context) (t : typeuse) : Bool := (sol_Typeuse_ok fuelT C t).isSome

theorem okT_sound {C : context} (hC : context.wf C) : ∀ t, okT C t = true → Typeuse_ok C t :=
  fun t ht => ((sol_Typeuse_ok fuelT C t).get ht).2 hC

abbrev IT (a : List valtype) (x : List idx) (b : List valtype) : instrtype := .«%->_%%» (.«%» a) x (.«%» b)

def bots (k : Nat) : List valtype := List.replicate k .BOT

theorem okL {X : Type} {l : List X} (h : l.length < 2 ^ 32) : list.«%».ok? X l = some (.«%» l) := by
  simp [list.«%».ok?, h]

/-! ## 실행 중 검사 묶음 -/

/-- 값 타입 목록: 적격, 길이 -/
def vB (l : List valtype) : Bool := l.all wfB_valtype && decide (l.length < 2 ^ 32)

theorem vB_sound {l : List valtype} (h : vB l = true) : (∀ v ∈ l, valtype.wf v) ∧ l.length < 2 ^ 32 := by
  unfold vB at h
  obtain ⟨h1, h2⟩ := andT h
  exact ⟨allL (fun v hv => wfB_valtype_sound hv) h1, of_decide_eq_true h2⟩

def xB (l : List idx) : Bool := l.all wfB_idx

theorem xB_sound {l : List idx} (h : xB l = true) : ∀ v ∈ l, idx.wf v :=
  allL (fun v hv => wfB_idx_sound hv) h

/-- 결과 타입 판정 -/
def rokB (C : context) (l : List valtype) : Bool := (sol_Resulttype_ok fuelT C (.«%» l)).isSome

theorem rokB_sound {C : context} {l : List valtype} (hC : context.wf C) (h : rokB C l = true) :
    Resulttype_ok C (.«%» l) := isSomeP h hC

/-- 값 타입 목록의 적격과 길이(명제). 커널이 계산하는 검사(`vB`)와 달리 증명 쪽에서만 쓴다. -/
abbrev VP (l : List valtype) : Prop := (∀ v ∈ l, valtype.wf v) ∧ l.length < 2 ^ 32

abbrev XP (l : List idx) : Prop := ∀ v ∈ l, idx.wf v

/-! ## 도출 보조 정리 -/

theorem der_one {C : context} {i : instr} {a b : List valtype} {x : List idx} (hC : context.wf C)
    (hi : instr.wf i) (ha : VP a) (hx : XP x) (hb : VP b)
    (h : Instr_ok C i (IT a x b)) : Instrs_ok C [i] (IT a x b) := by
  obtain ⟨wa, la⟩ := ha
  obtain ⟨wb, lb⟩ := hb
  refine Instrs_ok.instr (by simp [okL la, okL lb]) hC hi wa hx wb (by simp [okL la, okL lb]) ?_
  intro v e
  simp [okL la, okL lb] at e
  subst e
  exact h

theorem der_empty {C : context} (hC : context.wf C) : Instrs_ok C [] (IT [] [] []) :=
  Instrs_ok.empty (by simp [okL (l := ([] : List valtype)) (by decide)]) hC

theorem der_frame {C : context} {is : List instr} {t a b : List valtype} {x : List idx} (hC : context.wf C)
    (his : ∀ v ∈ is, instr.wf v) (ht : VP t) (ha : VP a) (hx : XP x) (hb : VP b)
    (lta : VP (t ++ a)) (ltb : VP (t ++ b)) (hr : Resulttype_ok C (.«%» t))
    (h : Instrs_ok C is (IT a x b)) : Instrs_ok C is (IT (t ++ a) x (t ++ b)) := by
  obtain ⟨wt, lt⟩ := ht
  obtain ⟨wa, la⟩ := ha
  obtain ⟨wb, lb⟩ := hb
  obtain ⟨_, lta⟩ := lta
  obtain ⟨_, ltb⟩ := ltb
  refine Instrs_ok.frame (by simp [List.append_eq, okL lta, okL ltb]) hC his wt wa hx wb
    (by simp [okL la, okL lb]) ?_ (by simp [okL lt]) ?_
  · intro v e
    simp [okL la, okL lb] at e
    subst e
    exact h
  · intro v e
    simp [okL lt] at e
    subst e
    exact hr


/-! ## 집합 빼기 -/

theorem setminus1_mem {X : Type} (w : X) : ∀ (ys : List X), w ∈ ys → «$setminus1_» X w ys = some []
  | [], h => by simp at h
  | y :: ys, h => by
    rw [«$setminus1_».eq_def]
    by_cases e : w = y
    · simp [e]
    · have : w ∈ ys := by simpa [e] using h
      simp [e, setminus1_mem w ys this]

theorem setminus_sub {X : Type} : ∀ (xs ys : List X), (∀ w ∈ xs, w ∈ ys) → «$setminus_» X xs ys = some []
  | [], ys, _ => by rw [«$setminus_».eq_def]
  | x :: xs, ys, h => by
    rw [«$setminus_».eq_def]
    have h1 := setminus1_mem x ys (h x (by simp))
    have h2 := setminus_sub xs ys (fun w hw => h w (by simp [hw]))
    simp [h1, h2]

/-- 부분 타입으로 넓히기: 입력은 반변, 출력은 공변, 초기화 목록은 줄이기만 -/
theorem der_sub {C : context} {is : List instr} {a a' b b' : List valtype} {x x' : List idx}
    (hC : context.wf C) (his : ∀ v ∈ is, instr.wf v) (ha : VP a) (ha' : VP a')
    (hb : VP b) (hb' : VP b') (hx : XP x) (hx' : XP x')
    (hxs : ∀ w ∈ x', w ∈ x)
    (s1 : subRT C (okT C) (fuelC C) a' a = true) (s2 : subRT C (okT C) (fuelC C) b b' = true)
    (hok : (sol_Instrtype_ok C (IT a' x' b')).isSome = true)
    (h : Instrs_ok C is (IT a x b)) : Instrs_ok C is (IT a' x' b') := by
  obtain ⟨wa, la⟩ := ha
  obtain ⟨wa', la'⟩ := ha'
  obtain ⟨wb, lb⟩ := hb
  obtain ⟨wb', lb'⟩ := hb'
  have hsm := setminus_sub x' x hxs
  have wx := hx
  have wx' := hx'
  have r1 := subRT_sound hC (okT_sound hC) s1
  have r2 := subRT_sound hC (okT_sound hC) s2
  refine Instrs_ok.sub hC his ?_ ?_ h ?_ (isSomeP hok hC)
  · exact instrtype.wf.«%->_%%» (list.wf.«%» (decide_eq_true la')) hx' (list.wf.«%» (decide_eq_true lb'))
  · exact instrtype.wf.«%->_%%» (list.wf.«%» (decide_eq_true la)) hx (list.wf.«%» (decide_eq_true lb))
  apply Instrtype_sub.rule0 («x*» := []) («t*» := [])
  all_goals first
    | exact hC
    | (simp [okL la, okL lb, okL la', okL lb']; done)
    | (intro v e v' e'; simp [okL la, okL lb, okL la', okL lb'] at e e'; subst e; subst e'; assumption)
    | (intro v e; simp [okL la, okL la', okL lb, okL lb']; done)
    | (simp [hsm]; done)
    | (intro i hi; simp at hi)
    | (intro v hv; simp at hv)
    | assumption
    | (simp; done)


/-! ## 지역 변수 초기화 -/

def lkOne (C : context) (x : idx) : Option (init × valtype) :=
  match C.LOCALS[x.1]? with
  | some (.«%%» i t) => some (i, t)
  | none => none

def lk (C : context) : List idx → Option (List (init × valtype))
  | [] => some []
  | x :: xs => match lkOne C x, lk C xs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

theorem lk_sound {C : context} : ∀ {xs : List idx} {ps : List (init × valtype)}, lk C xs = some ps →
    ps.length = xs.length ∧ ∀ i, i < xs.length → ∀ x p, xs[i]? = some x → ps[i]? = some p → lkOne C x = some p
  | [], ps, h => by simp [lk] at h; subst h; exact ⟨rfl, fun i hi => by simp at hi⟩
  | x :: xs, ps, h => by
    simp only [lk] at h
    split at h
    · rename_i p ps' e1 e2
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hl, hp⟩ := lk_sound e2
      refine ⟨by simp [hl], ?_⟩
      intro i hi y q ey eq
      cases i with
      | zero => simp at ey eq; subst ey; subst eq; exact e1
      | succ i => simp at ey eq hi; exact hp i hi y q ey eq
    · cases h

def withL (C : context) : List idx → List localtype → Option context
  | [], [] => some C
  | x :: xs, l :: ls =>
    -- 이미 그 값이면 문맥을 그대로 둔다(같은 문맥을 새로 만들지 않아 커널 메모리를 아낀다)
    if C.LOCALS[x.1]? = some l then withL C xs ls
    else (listModify C.LOCALS x.1 (fun _ => some l)).bind (fun L => withL { C with LOCALS := L } xs ls)
  | _, _ => none

theorem listModify_same {α : Type} {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) :
    listModify xs i (fun _ => some a) = some xs := by
  unfold listModify
  rw [h]
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  simp only [Option.map_some, Option.some.injEq]
  subst he
  exact List.set_getElem_self hi

theorem withL_eq : ∀ (C : context) (xs : List idx) (ls : List localtype), «$with_locals» C xs ls = withL C xs ls
  | C, [], [] => by rw [«$with_locals».eq_def]; rfl
  | C, x :: xs, l :: ls => by
    rw [«$with_locals».eq_def]
    simp only [withL]
    by_cases hs : C.LOCALS[x.1]? = some l
    · rw [if_pos hs]
      have hm := listModify_same hs
      have e : ({ C with LOCALS := C.LOCALS } : context) = C := by cases C; rfl
      cases x
      simp only at hm ⊢
      simp [hm, e, withL_eq]
    rw [if_neg hs]
    cases hm : listModify C.LOCALS x.1 (fun _ => some l) with
    | none =>
      cases x
      simp_all [Option.bind]
    | some L =>
      cases x
      simp only at hm ⊢
      simp [hm, withL_eq]
  | C, [], _ :: _ => by rw [«$with_locals».eq_def]; rfl
  | C, _ :: _, [] => by rw [«$with_locals».eq_def]; rfl

theorem withL_wf : ∀ {C C' : context} {xs : List idx} {ls : List localtype}, withL C xs ls = some C' →
    context.wf C → (∀ l ∈ ls, localtype.wf l) → context.wf C'
  | C, C', [], [], h, hC, _ => by simp [withL] at h; subst h; exact hC
  | C, C', x :: xs, l :: ls, h, hC, hl => by
    simp only [withL] at h
    by_cases hs : C.LOCALS[x.1]? = some l
    · rw [if_pos hs] at h
      exact withL_wf h hC (fun v hv => hl v (by simp [hv]))
    rw [if_neg hs] at h
    cases hm : listModify C.LOCALS x.1 (fun _ => some l) with
    | none => simp [hm] at h
    | some L =>
      simp only [hm, Option.bind_some] at h
      refine withL_wf h ?_ (fun v hv => hl v (by simp [hv]))
      cases hC with
      | mk a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 =>
        refine context.wf.mk a0 a1 a2 a3 a4 a5 a7 ?_ a9 a10 a11 a12
        intro v hv
        unfold listModify at hm
        split at hm
        · cases hm
        · simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          rcases List.mem_or_eq_of_mem_set hv with hv | hv
          · exact a8 v hv
          · subst hv; exact hl _ (by simp)
  | _, _, [], _ :: _, h, _, _ => by simp [withL] at h
  | _, _, _ :: _, [], h, _, _ => by simp [withL] at h


/-- 이어붙이기: 앞 열이 초기화한 지역 변수(`x1`)를 문맥에 반영한 뒤 뒤 열을 본다 -/
theorem der_seq {C C' : context} {is1 is2 : List instr} {a b c : List valtype} {x1 x2 : List idx}
    {ps : List (init × valtype)} (hC : context.wf C)
    (h1s : ∀ v ∈ is1, instr.wf v) (h2s : ∀ v ∈ is2, instr.wf v)
    (ha : VP a) (hb : VP b) (hc : VP c) (hx1 : XP x1) (hx2 : XP x2)
    (hts : VP (ps.map Prod.snd))
    (hl : lk C x1 = some ps) (hw : withL C x1 ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C')
    (h1 : Instrs_ok C is1 (IT a x1 b)) (h2 : Instrs_ok C' is2 (IT b x2 c)) :
    Instrs_ok C (is1 ++ is2) (IT a (x1 ++ x2) c) := by
  obtain ⟨wa, la⟩ := ha
  obtain ⟨wb, lb⟩ := hb
  obtain ⟨wc, lc⟩ := hc
  obtain ⟨wt, _⟩ := hts
  obtain ⟨hpl, hpp⟩ := lk_sound hl
  have hw' : «$with_locals» C x1 ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C' := by
    rw [withL_eq]; exact hw
  refine Instrs_ok.seq («init*» := ps.map Prod.fst) («t*» := ps.map Prod.snd) («t_2*» := b)
    (by simp [okL la, okL lc]) hC h1s h2s wa hx1 hx2 wc wb wt
    (by simp [okL la, okL lb]) ?_ (by simp) (by simp [hpl]) ?_ (by simp) (by simp [hpl]) ?_
    (by rw [hw']; rfl) ?_ ?_
  · intro v e; simp [okL la, okL lb] at e; subst e; exact h1
  · intro i hi y ey
    have hi' : i < ps.length := by omega
    obtain ⟨p, ep⟩ : ∃ p, ps[i]? = some p := ⟨ps[i], List.getElem?_eq_getElem hi'⟩
    have := hpp i hi y p ey ep
    unfold lkOne at this
    split at this
    · rename_i e
      have := (List.getElem?_eq_some_iff.mp e).1
      cases y; simpa using this
    · cases this
  · intro i hi it t y ei et ey
    simp only [List.length_map] at hi
    have hi' : i < x1.length := by omega
    obtain ⟨p, ep⟩ : ∃ p, ps[i]? = some p := ⟨ps[i], List.getElem?_eq_getElem hi⟩
    have := hpp i hi' y p ey ep
    simp only [List.getElem?_map, ep, Option.map_some, Option.some.injEq] at ei et
    unfold lkOne at this
    split at this
    · rename_i i0 t0 e
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      subst ei; subst et
      cases y
      simp_all
    · cases this
  · intro v e; rw [hw'] at e; simp at e; subst e; simp [okL lb, okL lc]
  · intro v e it eit; rw [hw'] at e; simp at e; subst e; simp [okL lb, okL lc] at eit; subst eit; exact h2


/-! ## 도출에서 거꾸로 읽기 -/

theorem len_of_ok2 {a b : List valtype}
    (h : ((list.«%».ok? valtype a) >>= fun _ => list.«%».ok? valtype b).isSome = true) :
    a.length < 2 ^ 32 ∧ b.length < 2 ^ 32 := by
  unfold list.«%».ok? at h
  by_cases ha : a.length < 2 ^ 32 <;> by_cases hb : b.length < 2 ^ 32 <;> simp_all

/-- 도출이 있으면 그 타입은 적격이다. 검사기는 안쪽 재귀가 돌려준 값을 다시 검사하지 않고 이것으로 얻는다
(커널은 돌려받은 값을 쓸 때마다 다시 계산하므로, 매 층에서 검사하면 전체가 제곱이 된다). -/
theorem instrs_inv {C : context} {is : List instr} {it : instrtype} (h : Instrs_ok C is it) :
    match it with
    | .«%->_%%» (.«%» a) x (.«%» b) => VP a ∧ XP x ∧ VP b := by
  cases h with
  | empty => simp [VP, XP]
  | instr h0 _ _ w1 wx w2 => exact ⟨⟨w1, (len_of_ok2 h0).1⟩, wx, ⟨w2, (len_of_ok2 h0).2⟩⟩
  | seq h0 _ _ _ w1 wx1 wx2 w3 =>
    exact ⟨⟨w1, (len_of_ok2 h0).1⟩, fun v hv => (List.mem_append.mp hv).elim (wx1 v) (wx2 v), ⟨w3, (len_of_ok2 h0).2⟩⟩
  | sub _ _ _ _ _ _ hok =>
    cases hok with
    | rule0 h0 _ w1 wx w2 => exact ⟨⟨w1, (len_of_ok2 h0).1⟩, wx, ⟨w2, (len_of_ok2 h0).2⟩⟩
  | frame h0 _ _ wt w1 wx w2 =>
    refine ⟨⟨fun v hv => (List.mem_append.mp hv).elim (wt v) (w1 v), (len_of_ok2 h0).1⟩, wx,
      ⟨fun v hv => (List.mem_append.mp hv).elim (wt v) (w2 v), (len_of_ok2 h0).2⟩⟩

theorem instrs_inv' {C : context} {is : List instr} {a b : List valtype} {x : List idx}
    (h : Instrs_ok C is (IT a x b)) : VP a ∧ XP x ∧ VP b := instrs_inv h

theorem VP_left {a b : List valtype} (h : VP (a ++ b)) : VP a :=
  ⟨fun v hv => h.1 v (List.mem_append_left _ hv), by have := h.2; simp at this; omega⟩

theorem VP_right {a b : List valtype} (h : VP (a ++ b)) : VP b :=
  ⟨fun v hv => h.1 v (List.mem_append_right _ hv), by have := h.2; simp at this; omega⟩

theorem VP_app {a b : List valtype} (ha : ∀ v ∈ a, valtype.wf v) (hb : ∀ v ∈ b, valtype.wf v)
    (hl : a.length + b.length < 2 ^ 32) : VP (a ++ b) :=
  ⟨fun v hv => (List.mem_append.mp hv).elim (ha v) (hb v), by simpa using hl⟩

theorem bots_wf (k : Nat) : ∀ v ∈ bots k, valtype.wf v := by
  intro v hv
  simp only [bots, List.mem_replicate] at hv
  rw [hv.2]
  exact valtype.wf.BOT

theorem rok_bots {C : context} (hC : context.wf C) {l : List valtype} (k : Nat) (hr : Resulttype_ok C (.«%» l))
    (hl : (bots k ++ l).length < 2 ^ 32) : Resulttype_ok C (.«%» (bots k ++ l)) := by
  cases hr with
  | rule0 _ _ wl hv =>
    refine Resulttype_ok.rule0 (by simp only [List.length_append] at hl; simp [list.«%».ok?, hl]) hC
      (fun v hv' => (List.mem_append.mp hv').elim (bots_wf k v) (wl v)) ?_
    intro i hi t et
    by_cases h : i < k
    · have : t = .BOT := by
        rw [List.getElem?_append_left (by simpa [bots] using h)] at et
        simp only [bots, List.getElem?_replicate, h, if_true, Option.some.injEq] at et
        exact et.symm
      subst this
      exact Valtype_ok.bot hC
    · rw [List.getElem?_append_right (by simp [bots]; omega)] at et
      simp only [bots, List.length_replicate] at et
      exact hv (i - k) (by simp at hi; simp [bots] at hi; omega) t et

theorem topN_len (s : List valtype) (n : Nat) : (topN s n).length = n := by
  unfold topN
  simp
  omega

/-! ## 스택 목록 -/

theorem take_topN (s : List valtype) (n : Nat) :
    s.take (s.length - n) ++ topN s n = bots (n - s.length) ++ s := by
  unfold topN bots
  by_cases h : n ≤ s.length
  · have : n - s.length = 0 := by omega
    simp [this, List.take_append_drop]
  · have h1 : s.length - n = 0 := by omega
    simp [h1]

theorem bots_add (a b : Nat) : bots a ++ bots b = bots (a + b) := by
  induction a with
  | zero => simp [bots]
  | succ a ih => simp only [bots, List.replicate_succ, List.cons_append] at ih ⊢; rw [ih, Nat.succ_add]; rfl

/-- 라벨 하나를 앞에 더한 문맥 (명세의 식 그대로) -/
def lblC0 (t : List valtype) : context :=
  { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [@list.«%» (valtype) (t)], RETURN := none, REFS := [], RECS := [] }

def lblE (C : context) (t : List valtype) : Option context :=
  (@list.«%».ok? (valtype) (t)) >>= fun _ => (optCat ((lblC0 t).RETURN) ((C).RETURN)) >>= fun v6 =>
    some ({ TYPES := (List.append ((lblC0 t).TYPES) ((C).TYPES)), TAGS := (List.append ((lblC0 t).TAGS) ((C).TAGS)), GLOBALS := (List.append ((lblC0 t).GLOBALS) ((C).GLOBALS)), MEMS := (List.append ((lblC0 t).MEMS) ((C).MEMS)), TABLES := (List.append ((lblC0 t).TABLES) ((C).TABLES)), FUNCS := (List.append ((lblC0 t).FUNCS) ((C).FUNCS)), DATAS := (List.append ((lblC0 t).DATAS) ((C).DATAS)), ELEMS := (List.append ((lblC0 t).ELEMS) ((C).ELEMS)), LOCALS := (List.append ((lblC0 t).LOCALS) ((C).LOCALS)), LABELS := (List.append ((lblC0 t).LABELS) ((C).LABELS)), RETURN := v6, REFS := (List.append ((lblC0 t).REFS) ((C).REFS)), RECS := (List.append ((lblC0 t).RECS) ((C).RECS)) } : context)

theorem lblE_wf {C C' : context} {t : List valtype} (hC : context.wf C) (h0 : wfB_context (lblC0 t) = true)
    (e : lblE C t = some C') : context.wf C' :=
  ctx_cat hC (wfB_context_sound h0) (bind_snd (b := optCat (lblC0 t).RETURN C.RETURN >>= _) e)

def ipoly : instr → Bool
  | .UNREACHABLE | .BR _ | .BR_TABLE _ _ | .RETURN | .RETURN_CALL _ | .RETURN_CALL_REF _
  | .RETURN_CALL_INDIRECT _ _ | .THROW _ | .THROW_REF => true
  | _ => false

def fuelR : Nat := 2 ^ 40


theorem topN_ge {s : List valtype} {n : Nat} (h : s.length ≤ n) : topN s n = bots (n - s.length) ++ s := by
  unfold topN bots
  have : s.length - n = 0 := by omega
  simp [this]

def inLen : instrtype → Nat
  | .«%->_%%» (.«%» a) _ _ => a.length

def ltB (C : context) (l : List localtype) : Bool := l.all wfB_localtype

/-! ## 블록 규칙 -/

theorem lem_block {C C' : context} {bt : blocktype} {is : List instr} {t1 t2 : List valtype} {xs : List idx}
    (hC : context.wf C) (h1 : vB t1 = true) (h2 : vB t2 = true) (h3 : xB xs = true) (h4 : wfB_blocktype bt = true)
    (hbt : Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t2 = some C')
    (hbody : Instrs_ok C' is (IT t1 xs t2)) (hwb : ∀ v ∈ is, instr.wf v) :
    Instr_ok C (.BLOCK bt is) (IT t1 [] t2) := by
  obtain ⟨w1, l1⟩ := vB_sound h1
  obtain ⟨w2, l2⟩ := vB_sound h2
  apply Instr_ok.block («x*» := xs)
  all_goals first
    | exact hC
    | exact wfB_blocktype_sound h4
    | exact xB_sound h3
    | assumption
    | (simp [okL l1, okL l2]; done)
    | (intro v e; simp [okL l1, okL l2] at e; subst e; exact hbt)
    | (show (lblE C t2 >>= fun v7 => some v7).isSome = true; rw [hl]; rfl)
    | (intro v e v' e'; have e2 : lblE C t2 = some v := bind_id_eq e; rw [hl] at e2; cases e2
       simp [okL l1, okL l2] at e'; subst e'; exact hbody)
    | (intro v e; have e' : lblE C t2 = some v := bind_id_eq e; rw [hl] at e'; cases e'; simp [okL l1, okL l2]; done)

theorem lem_loop {C C' : context} {bt : blocktype} {is : List instr} {t1 t2 : List valtype} {xs : List idx}
    (hC : context.wf C) (h1 : vB t1 = true) (h2 : vB t2 = true) (h3 : xB xs = true) (h4 : wfB_blocktype bt = true)
    (hbt : Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t1 = some C')
    (hbody : Instrs_ok C' is (IT t1 xs t2)) (hwb : ∀ v ∈ is, instr.wf v) :
    Instr_ok C (.LOOP bt is) (IT t1 [] t2) := by
  obtain ⟨w1, l1⟩ := vB_sound h1
  obtain ⟨w2, l2⟩ := vB_sound h2
  apply Instr_ok.loop («x*» := xs)
  all_goals first
    | exact hC
    | exact wfB_blocktype_sound h4
    | exact xB_sound h3
    | assumption
    | (simp [okL l1, okL l2]; done)
    | (intro v e; simp [okL l1, okL l2] at e; subst e; exact hbt)
    | (show (lblE C t1 >>= fun v7 => some v7).isSome = true; rw [hl]; rfl)
    | (intro v e v' e'; have e2 : lblE C t1 = some v := bind_id_eq e; rw [hl] at e2; cases e2
       simp [okL l1, okL l2] at e'; subst e'; exact hbody)
    | (intro v e; have e' : lblE C t1 = some v := bind_id_eq e; rw [hl] at e'; cases e'; simp [okL l1, okL l2]; done)

theorem lem_if {C C' : context} {bt : blocktype} {is1 is2 : List instr} {t1 t2 : List valtype} {xs1 xs2 : List idx}
    (hC : context.wf C) (h1 : vB t1 = true) (h2 : vB t2 = true) (h3 : xB xs1 = true) (h6 : xB xs2 = true)
    (h4 : wfB_blocktype bt = true) (h7 : vB (t1 ++ [.I32]) = true)
    (hbt : Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t2 = some C')
    (hb1 : Instrs_ok C' is1 (IT t1 xs1 t2)) (hb2 : Instrs_ok C' is2 (IT t1 xs2 t2))
    (hw1 : ∀ v ∈ is1, instr.wf v) (hw2 : ∀ v ∈ is2, instr.wf v) :
    Instr_ok C (.«IF%%ELSE%» bt is1 is2) (IT (t1 ++ [.I32]) [] t2) := by
  obtain ⟨w1, l1⟩ := vB_sound h1
  obtain ⟨w2, l2⟩ := vB_sound h2
  obtain ⟨_, l7⟩ := vB_sound h7
  apply Instr_ok.«if» («x_1*» := xs1) («x_2*» := xs2)
  all_goals first
    | exact hC
    | exact wfB_blocktype_sound h4
    | exact xB_sound h3
    | exact xB_sound h6
    | assumption
    | (simp [okL l1, okL l2, okL l7]; done)
    | (intro v e; simp [okL l1, okL l2] at e; subst e; exact hbt)
    | (show (lblE C t2 >>= fun v7 => some v7).isSome = true; rw [hl]; rfl)
    | (intro v e v' e'; have e2 : lblE C t2 = some v := bind_id_eq e; rw [hl] at e2; cases e2
       simp [okL l1, okL l2] at e'; subst e'; first | exact hb1 | exact hb2)
    | (intro v e; have e' : lblE C t2 = some v := bind_id_eq e; rw [hl] at e'; cases e'; simp [okL l1, okL l2]; done)

theorem lem_try {C C' : context} {bt : blocktype} {cs : List «catch»} {is : List instr} {t1 t2 : List valtype}
    {xs : List idx}
    (hC : context.wf C) (h1 : vB t1 = true) (h2 : vB t2 = true) (h3 : xB xs = true) (h4 : wfB_blocktype bt = true)
    (lc : cs.length < 2 ^ 32) (wc : ∀ c ∈ cs, «catch».wf c) (okc : ∀ c ∈ cs, Catch_ok C c)
    (hbt : Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t2 = some C')
    (hbody : Instrs_ok C' is (IT t1 xs t2)) (hwb : ∀ v ∈ is, instr.wf v) :
    Instr_ok C (.TRY_TABLE bt (.«%» cs) is) (IT t1 [] t2) := by
  obtain ⟨w1, l1⟩ := vB_sound h1
  obtain ⟨w2, l2⟩ := vB_sound h2
  apply Instr_ok.try_table («x*» := xs)
  all_goals first
    | exact hC
    | exact wfB_blocktype_sound h4
    | exact xB_sound h3
    | assumption
    | (simp [okL l1, okL l2]; done)
    | (simp [okL lc]; done)
    | (intro v e; simp [okL l1, okL l2] at e; subst e; exact hbt)
    | (show (lblE C t2 >>= fun v7 => some v7).isSome = true; rw [hl]; rfl)
    | (intro v e v' e'; have e2 : lblE C t2 = some v := bind_id_eq e; rw [hl] at e2; cases e2
       simp [okL l1, okL l2] at e'; subst e'; exact hbody)
    | (intro v e; have e' : lblE C t2 = some v := bind_id_eq e; rw [hl] at e'; cases e'; simp [okL l1, okL l2]; done)
    | (intro i hi c e; exact okc c (List.mem_of_getElem? e))

/-! ## 기계 -/

/-! ## 맨 위가 앞인 스택과 스택 불변식 -/

theorem takePad_eq : ∀ (r : List valtype) (n : Nat), takePad r n = r.take n ++ bots (n - r.length)
  | _, 0 => by simp [takePad, bots]
  | [], n + 1 => by simp [takePad, takePad_eq [] n, bots, List.replicate_succ]
  | x :: r, n + 1 => by simp [takePad, takePad_eq r n]

theorem topR_eq (r : List valtype) (n : Nat) : topR r n = topN r.reverse n := by
  unfold topR topN
  rw [takePad_eq, List.reverse_append]
  simp only [bots, List.reverse_replicate, List.length_reverse]
  congr 1
  rw [List.drop_reverse]
  by_cases h : n ≤ r.length
  · congr 2; omega
  · rw [List.take_of_length_le (by omega)]
    have : r.length - (r.length - n) = r.length := by omega
    rw [this, List.take_of_length_le (Nat.le_refl _)]

theorem drop_rev (r : List valtype) (m : Nat) : (r.drop m).reverse = r.reverse.take (r.reverse.length - m) := by
  rw [List.take_reverse]
  simp only [List.length_reverse]
  by_cases h : m ≤ r.length
  · congr 2; omega
  · have : r.length - (r.length - m) = r.length := by omega
    rw [this, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

def noChg (C : context) : List idx → List localtype → Bool
  | [], [] => true
  | x :: xs, l :: ls => decide (C.LOCALS[x.1]? = some l) && noChg C xs ls
  | _, _ => false

theorem noChg_withL {C : context} : ∀ {xs : List idx} {ls : List localtype}, noChg C xs ls = true → withL C xs ls = some C
  | [], [], _ => rfl
  | x :: xs, l :: ls, h => by
    simp only [noChg, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [withL, h.1, if_true]
    exact noChg_withL h.2
  | [], _ :: _, h => by simp [noChg] at h
  | _ :: _, [], h => by simp [noChg] at h

theorem rok_to {C : context} {l : List valtype} (h : Resulttype_ok C (.«%» l)) :
    l.length < 2 ^ 32 ∧ ∀ t ∈ l, valtype.wf t ∧ Valtype_ok C t := by
  cases h with
  | rule0 h0 _ wl hv =>
    refine ⟨?_, fun t ht => ⟨wl t ht, ?_⟩⟩
    · unfold list.«%».ok? at h0
      by_cases hl : l.length < 2 ^ 32 <;> simp_all
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem ht
      exact hv i hi t (by rw [List.getElem?_eq_getElem hi, e])

theorem rok_of {C : context} {l : List valtype} (hC : context.wf C) (hl : l.length < 2 ^ 32)
    (h : ∀ t ∈ l, valtype.wf t ∧ Valtype_ok C t) : Resulttype_ok C (.«%» l) :=
  Resulttype_ok.rule0 (by simp [list.«%».ok?, hl]) hC (fun v hv => (h v hv).1)
    (fun _ _ t et => (h t (List.mem_of_getElem? et)).2)

theorem rok_VP {C : context} {l : List valtype} (h : Resulttype_ok C (.«%» l)) : VP l :=
  ⟨fun v hv => ((rok_to h).2 v hv).1, (rok_to h).1⟩

theorem rok_take {C : context} {l : List valtype} (hC : context.wf C) (k : Nat) (h : Resulttype_ok C (.«%» l)) :
    Resulttype_ok C (.«%» (l.take k)) :=
  rok_of hC (by have := (rok_to h).1; simp; omega) (fun t ht => (rok_to h).2 t (List.mem_of_mem_take ht))

theorem rok_app {C : context} {a b : List valtype} (hC : context.wf C) (ha : Resulttype_ok C (.«%» a))
    (hb : Resulttype_ok C (.«%» b)) (hl : (a ++ b).length < 2 ^ 32) : Resulttype_ok C (.«%» (a ++ b)) :=
  rok_of hC hl (fun t ht => (List.mem_append.mp ht).elim ((rok_to ha).2 t) ((rok_to hb).2 t))

theorem rok_nil {C : context} (hC : context.wf C) : Resulttype_ok C (.«%» []) :=
  rok_of hC (by simp) (fun t ht => by simp at ht)

theorem ito_rok {C : context} {a b : List valtype} {x : List idx} (h : Instrtype_ok C (IT a x b)) :
    Resulttype_ok C (.«%» a) ∧ Resulttype_ok C (.«%» b) := by
  cases h with
  | rule0 h0 _ _ _ _ _ _ r1 _ r2 =>
    obtain ⟨la, lb⟩ := len_of_ok2 h0
    exact ⟨r1 _ (by simp [okL la]), r2 _ (by simp [okL lb])⟩

/-- `run`의 보통 명령 한 걸음의 도출. 안쪽 재귀의 결과(`k2`, `xs2`, `out2`)에 관한 사실은 검사하지 않고
안쪽 도출 `h2`에서 거꾸로 읽는다(`instrs_inv`). `k2 + |tk| + |I|`의 길이 조건만 수로 받는다. -/
theorem run_step {C C' : context} {i : instr} {rest : List instr} {s I O out2 : List valtype}
    {x xs2 : List idx} {ps : List (init × valtype)} {k2 : Nat} (hC : context.wf C)
    (hw : ∀ v ∈ i :: rest, instr.wf v) (hI : Instr_ok C i (IT I x O))
    (hl : lk C x = some ps) (hwl : withL C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C')
    (c1 : vB I = true) (c2 : vB O = true) (c3 : vB (topN s I.length) = true) (c4 : xB x = true)
    (c5 : vB (ps.map Prod.snd) = true) (c6 : ltB C ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = true)
    (c7 : VP (s.take (s.length - I.length))) (c8 : Resulttype_ok C (.«%» (s.take (s.length - I.length))))
    (c9 : k2 + (s.take (s.length - I.length)).length + I.length < 2 ^ 32)
    (c10 : subRT C (okT C) (fuelC C) (topN s I.length) I = true) (c11 : subRT C (okT C) (fuelC C) O O = true)
    (c12 : (sol_Instrtype_ok C (IT (topN s I.length) x O)).isSome = true)
    (h2 : context.wf C' → (∀ v ∈ rest, instr.wf v) →
      Instrs_ok C' rest (IT (bots k2 ++ (s.take (s.length - I.length) ++ O)) xs2 out2)) :
    Instrs_ok C (i :: rest) (IT (bots (k2 + (I.length - s.length)) ++ s) (x ++ xs2) out2) := by
  have hwi : instr.wf i := hw i (by simp)
  have hwr : ∀ v ∈ rest, instr.wf v := fun v hv => hw v (by simp [hv])
  have hws : ∀ v ∈ [i], instr.wf v := by simpa using hwi
  have hC' := withL_wf hwl hC (allL (fun v hv => wfB_localtype_sound hv) c6)
  have d4 := h2 hC' hwr
  obtain ⟨vin, vxs, vout⟩ := instrs_inv' d4
  have vtk := c7
  have vtop := vB_sound c3
  have ltop := topN_len s I.length
  have vt : VP (bots k2 ++ s.take (s.length - I.length)) :=
    VP_app (bots_wf k2) vtk.1 (by simp only [bots, List.length_replicate]; omega)
  have vtt : VP ((bots k2 ++ s.take (s.length - I.length)) ++ topN s I.length) :=
    VP_app vt.1 vtop.1 (by simp only [List.length_append, bots, List.length_replicate, ltop]; omega)
  have vto : VP ((bots k2 ++ s.take (s.length - I.length)) ++ O) := by
    simpa [List.append_assoc] using vin
  have rt := rok_bots hC k2 c8 vt.2
  have d1 := der_one hC hwi (vB_sound c1) (xB_sound c4) (vB_sound c2) hI
  have d2 := der_sub hC hws (vB_sound c1) vtop (vB_sound c2) (vB_sound c2) (xB_sound c4) (xB_sound c4)
    (fun w hw => hw) c10 c11 c12 d1
  have d3 := der_frame hC hws vt vtop (xB_sound c4) (vB_sound c2) vtt vto rt d2
  have d5 := der_seq hC hws hwr vtt vto vout (xB_sound c4) vxs (vB_sound c5) hl hwl d3
    (by simpa [List.append_assoc] using d4)
  rw [List.append_assoc, take_topN, ← List.append_assoc, bots_add] at d5
  exact d5

theorem run_core {C C' : context} {i : instr} {rest : List instr} {r I O out2 : List valtype}
    {x xs2 : List idx} {ps : List (init × valtype)} {k2 n : Nat} (hC : context.wf C) (hn : n = r.length)
    (hr : Resulttype_ok C (.«%» r.reverse)) (hw : ∀ v ∈ i :: rest, instr.wf v)
    (hI : context.wf C → instr.wf i → Instr_ok C i (IT I x O))
    (hl : lk C x = some ps) (hwl : withL C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C')
    (hc : (vB I && vB O && vB (topR r I.length) && xB x &&
                  vB (ps.map Prod.snd) && ltB C ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) &&
                  decide (k2 + n + I.length < 2 ^ 32) && decide (n - I.length + O.length < 2 ^ 32) &&
                  subRT C (okT C) (fuelC C) (topR r I.length) I && subRT C (okT C) (fuelC C) O O &&
                  (sol_Instrtype_ok C (IT (topR r I.length) x O)).isSome &&
                  (noChg C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) ||
                    rokB C' ((r.drop I.length).reverse ++ O))) = true)
    (h2 : context.wf C' → n - I.length + O.length = (O.reverse ++ r.drop I.length).length →
      Resulttype_ok C' (.«%» (O.reverse ++ r.drop I.length).reverse) → (∀ v ∈ rest, instr.wf v) →
      Instrs_ok C' rest (IT (bots k2 ++ (O.reverse ++ r.drop I.length).reverse) xs2 out2)) :
    Instrs_ok C (i :: rest) (IT (bots (k2 + (I.length - r.length)) ++ r.reverse) (x ++ xs2) out2) := by
  obtain ⟨hc, c13⟩ := andT hc
  obtain ⟨hc, c12⟩ := andT hc
  obtain ⟨hc, c11⟩ := andT hc
  obtain ⟨hc, c10⟩ := andT hc
  obtain ⟨hc, c9b⟩ := andT hc
  obtain ⟨hc, c9⟩ := andT hc
  obtain ⟨hc, c6⟩ := andT hc
  obtain ⟨hc, c5⟩ := andT hc
  obtain ⟨hc, c4⟩ := andT hc
  obtain ⟨hc, c3⟩ := andT hc
  obtain ⟨c1, c2⟩ := andT hc
  have c9 := of_decide_eq_true c9
  have c9b := of_decide_eq_true c9b
  rw [topR_eq] at c3 c10 c12
  have eTk := drop_rev r I.length
  have eNew : (O.reverse ++ r.drop I.length).reverse = r.reverse.take (r.reverse.length - I.length) ++ O := by
    rw [List.reverse_append, List.reverse_reverse, eTk]
  have hr' := rok_take hC (r.reverse.length - I.length) hr
  have hO := (ito_rok (isSomeP c12 hC)).2
  have hlen : (r.reverse.take (r.reverse.length - I.length) ++ O).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_take, List.length_reverse]; omega
  have h2' : context.wf C' → (∀ v ∈ rest, instr.wf v) →
      Instrs_ok C' rest (IT (bots k2 ++ (r.reverse.take (r.reverse.length - I.length) ++ O)) xs2 out2) := by
    intro hC' hwr
    have hrok : Resulttype_ok C' (.«%» (r.reverse.take (r.reverse.length - I.length) ++ O)) := by
      rcases Bool.or_eq_true_iff.mp c13 with e | e
      · have := noChg_withL e
        rw [hwl] at this
        cases this
        exact rok_app hC hr' hO hlen
      · rw [eTk] at e
        exact rokB_sound hC' e
    have := h2 hC' (by simp; omega) (by rw [eNew]; exact hrok) hwr
    rwa [eNew] at this
  have := run_step (s := r.reverse) hC hw (hI hC (hw i (by simp))) hl hwl c1 c2 c3 c4 c5 c6 (rok_VP hr') hr'
    (by simp only [List.length_take, List.length_reverse]; omega) c10 c11 c12 h2'
  simpa using this

/-! 증명은 따로 둔다: 정의 본문에 들어 있으면 커널이 펼칠 때마다 함께 복사한다(커널 비용 원칙 ⑧). -/

theorem W_block {C C' : context} {bt : blocktype} {is : List instr} {t1 t2 : List valtype} {xs : List idx}
    (hc : (vB t1 && vB t2 && xB xs && wfB_blocktype bt && wfB_context (lblC0 t2)) = true)
    (hbt : context.wf C → Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t2 = some C')
    (hb : context.wf C' → (∀ v ∈ is, instr.wf v) → Instrs_ok C' is (IT t1 xs t2)) :
    context.wf C → instr.wf (.BLOCK bt is) → Instr_ok C (.BLOCK bt is) (IT t1 [] t2) := fun hC hi => by
  obtain ⟨hc, h5⟩ := andT hc; obtain ⟨hc, h4⟩ := andT hc; obtain ⟨hc, h3⟩ := andT hc
  obtain ⟨h1, h2⟩ := andT hc
  have hwb : ∀ v ∈ is, instr.wf v := by cases hi; assumption
  exact lem_block hC h1 h2 h3 h4 (hbt hC) hl (hb (lblE_wf hC h5 hl) hwb) hwb

theorem W_loop {C C' : context} {bt : blocktype} {is : List instr} {t1 t2 : List valtype} {xs : List idx}
    (hc : (vB t1 && vB t2 && xB xs && wfB_blocktype bt && wfB_context (lblC0 t1)) = true)
    (hbt : context.wf C → Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t1 = some C')
    (hb : context.wf C' → (∀ v ∈ is, instr.wf v) → Instrs_ok C' is (IT t1 xs t2)) :
    context.wf C → instr.wf (.LOOP bt is) → Instr_ok C (.LOOP bt is) (IT t1 [] t2) := fun hC hi => by
  obtain ⟨hc, h5⟩ := andT hc; obtain ⟨hc, h4⟩ := andT hc; obtain ⟨hc, h3⟩ := andT hc
  obtain ⟨h1, h2⟩ := andT hc
  have hwb : ∀ v ∈ is, instr.wf v := by cases hi; assumption
  exact lem_loop hC h1 h2 h3 h4 (hbt hC) hl (hb (lblE_wf hC h5 hl) hwb) hwb

theorem W_if {C C' : context} {bt : blocktype} {is1 is2 : List instr} {t1 t2 : List valtype} {xs1 xs2 : List idx}
    (hc : (vB t1 && vB t2 && xB xs1 && xB xs2 && wfB_blocktype bt && wfB_context (lblC0 t2) &&
                vB (t1 ++ [.I32])) = true)
    (hbt : context.wf C → Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t2 = some C')
    (hb1 : context.wf C' → (∀ v ∈ is1, instr.wf v) → Instrs_ok C' is1 (IT t1 xs1 t2))
    (hb2 : context.wf C' → (∀ v ∈ is2, instr.wf v) → Instrs_ok C' is2 (IT t1 xs2 t2)) :
    context.wf C → instr.wf (.«IF%%ELSE%» bt is1 is2) → Instr_ok C (.«IF%%ELSE%» bt is1 is2) (IT (t1 ++ [.I32]) [] t2) := fun hC hi => by
  obtain ⟨hc, h7⟩ := andT hc; obtain ⟨hc, h5⟩ := andT hc; obtain ⟨hc, h4⟩ := andT hc
  obtain ⟨hc, h6⟩ := andT hc; obtain ⟨hc, h3⟩ := andT hc
  obtain ⟨h1, h2⟩ := andT hc
  have hw1 : ∀ v ∈ is1, instr.wf v := by cases hi; assumption
  have hw2 : ∀ v ∈ is2, instr.wf v := by cases hi; assumption
  have hC' := lblE_wf hC h5 hl
  exact lem_if hC h1 h2 h3 h6 h4 h7 (hbt hC) hl (hb1 hC' hw1) (hb2 hC' hw2) hw1 hw2

theorem W_try {C C' : context} {bt : blocktype} {cs : List «catch»} {is : List instr} {t1 t2 : List valtype}
    {xs : List idx}
    (hc : (vB t1 && vB t2 && xB xs && wfB_blocktype bt && wfB_context (lblC0 t2) &&
                decide (cs.length < 2 ^ 32) && cs.all wfB_catch && cs.all (fun c => (sol_Catch_ok C c).isSome)) = true)
    (hbt : context.wf C → Blocktype_ok C bt (IT t1 [] t2)) (hl : lblE C t2 = some C')
    (hb : context.wf C' → (∀ v ∈ is, instr.wf v) → Instrs_ok C' is (IT t1 xs t2)) :
    context.wf C → instr.wf (.TRY_TABLE bt (.«%» cs) is) → Instr_ok C (.TRY_TABLE bt (.«%» cs) is) (IT t1 [] t2) := fun hC hi => by
  obtain ⟨hc, h8⟩ := andT hc; obtain ⟨hc, h7⟩ := andT hc; obtain ⟨hc, h6⟩ := andT hc
  obtain ⟨hc, h5⟩ := andT hc; obtain ⟨hc, h4⟩ := andT hc; obtain ⟨hc, h3⟩ := andT hc
  obtain ⟨h1, h2⟩ := andT hc
  have hwb : ∀ v ∈ is, instr.wf v := by cases hi; assumption
  exact lem_try hC h1 h2 h3 h4 (of_decide_eq_true h6) (allL (fun v hv => wfB_catch_sound hv) h7)
    (fun c hc => isSomeP (List.all_eq_true.mp h8 c hc) hC) (hbt hC) hl (hb (lblE_wf hC h5 hl) hwb) hwb

theorem W_body {C : context} {is : List instr} {a b out : List valtype} {xs : List idx}
    (hc : (vB a && vB out && vB b && xB xs && subRT C (okT C) (fuelC C) a a && subRT C (okT C) (fuelC C) out b &&
          (sol_Instrtype_ok C (IT a [] b)).isSome) = true)
    (h : context.wf C → a.length = a.reverse.length → Resulttype_ok C (.«%» a.reverse.reverse) → (∀ v ∈ is, instr.wf v) →
      Instrs_ok C is (IT (bots 0 ++ a.reverse.reverse) xs out)) :
    context.wf C → (∀ v ∈ is, instr.wf v) → Instrs_ok C is (IT a [] b) := fun hC hw => by
  obtain ⟨hc, h7⟩ := andT hc
  obtain ⟨hc, h6⟩ := andT hc
  obtain ⟨hc, h5⟩ := andT hc
  obtain ⟨hc, h4⟩ := andT hc
  obtain ⟨hc, h3⟩ := andT hc
  obtain ⟨h1, h2⟩ := andT hc
  have hh := h hC (by simp) (by rw [List.reverse_reverse]; exact (ito_rok (isSomeP h7 hC)).1) hw
  rw [List.reverse_reverse] at hh
  exact der_sub hC hw (vB_sound h1) (vB_sound h1) (vB_sound h2) (vB_sound h3) (xB_sound h4) (fun v hv => by simp at hv)
    (fun w hw => by simp at hw) h5 h6 h7 hh

theorem W_nil {C : context} {r : List valtype} :
    context.wf C → Resulttype_ok C (.«%» r.reverse) → Instrs_ok C [] (IT (bots 0 ++ r.reverse) [] r.reverse) := fun hC hr => by
  have v := rok_VP hr
  have := der_frame hC (by simp) v ⟨fun v hv => by simp at hv, by simp⟩ (fun v hv => by simp at hv)
    ⟨fun v hv => by simp at hv, by simp⟩ (by simpa using v) (by simpa using v) hr (der_empty hC)
  simpa [bots] using this

theorem W_step1 {C C' : context} {i : instr} {rest : List instr} {r I O out2 : List valtype}
    {x xs2 : List idx} {ps : List (init × valtype)} {k2 n : Nat} (hle : I.length ≤ n) (hC : context.wf C) (hn : n = r.length)
    (hr : Resulttype_ok C (.«%» r.reverse)) (hw : ∀ v ∈ i :: rest, instr.wf v)
    (hI : context.wf C → instr.wf i → Instr_ok C i (IT I x O))
    (hl : lk C x = some ps) (hwl : withL C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C')
    (hc : (vB I && vB O && vB (topR r I.length) && xB x &&
                  vB (ps.map Prod.snd) && ltB C ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) &&
                  decide (k2 + n + I.length < 2 ^ 32) && decide (n - I.length + O.length < 2 ^ 32) &&
                  subRT C (okT C) (fuelC C) (topR r I.length) I && subRT C (okT C) (fuelC C) O O &&
                  (sol_Instrtype_ok C (IT (topR r I.length) x O)).isSome &&
                  (noChg C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) ||
                    rokB C' ((r.drop I.length).reverse ++ O))) = true)
    (h2 : context.wf C' → n - I.length + O.length = (O.reverse ++ r.drop I.length).length →
      Resulttype_ok C' (.«%» (O.reverse ++ r.drop I.length).reverse) → (∀ v ∈ rest, instr.wf v) →
      Instrs_ok C' rest (IT (bots k2 ++ (O.reverse ++ r.drop I.length).reverse) xs2 out2)) :
    Instrs_ok C (i :: rest) (IT (bots k2 ++ r.reverse) (x ++ xs2) out2) := by
  have := run_core hC hn hr hw hI hl hwl hc h2
  simpa [hn ▸ hle] using this

theorem W_step2 {C C' : context} {i : instr} {rest : List instr} {r I O out2 : List valtype}
    {x xs2 : List idx} {ps : List (init × valtype)} {k2 n : Nat} (hC : context.wf C) (hn : n = r.length)
    (hr : Resulttype_ok C (.«%» r.reverse)) (hw : ∀ v ∈ i :: rest, instr.wf v)
    (hI : context.wf C → instr.wf i → Instr_ok C i (IT I x O))
    (hl : lk C x = some ps) (hwl : withL C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C')
    (hc : (vB I && vB O && vB (topR r I.length) && xB x &&
                  vB (ps.map Prod.snd) && ltB C ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) &&
                  decide (k2 + n + I.length < 2 ^ 32) && decide (n - I.length + O.length < 2 ^ 32) &&
                  subRT C (okT C) (fuelC C) (topR r I.length) I && subRT C (okT C) (fuelC C) O O &&
                  (sol_Instrtype_ok C (IT (topR r I.length) x O)).isSome &&
                  (noChg C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) ||
                    rokB C' ((r.drop I.length).reverse ++ O))) = true)
    (h2 : context.wf C' → n - I.length + O.length = (O.reverse ++ r.drop I.length).length →
      Resulttype_ok C' (.«%» (O.reverse ++ r.drop I.length).reverse) → (∀ v ∈ rest, instr.wf v) →
      Instrs_ok C' rest (IT (bots k2 ++ (O.reverse ++ r.drop I.length).reverse) xs2 out2)) :
    Instrs_ok C (i :: rest) (IT (bots (k2 + (I.length - n)) ++ r.reverse) (x ++ xs2) out2) := by
  have := run_core hC hn hr hw hI hl hwl hc h2
  simpa [hn] using this

theorem W_poly {C : context} {i : instr} {rest : List instr} {r p I O out2 : List valtype} {x xs2 : List idx} {k2 : Nat}
    (hc : (decide (O = p ++ bots k2) && decide (r.reverse.length ≤ I.length) && vB I && vB O &&
                vB (topN r.reverse I.length) && xB x && vB out2 && xB xs2 &&
                subRT C (okT C) (fuelC C) (topN r.reverse I.length) I && subRT C (okT C) (fuelC C) O O &&
                (sol_Instrtype_ok C (IT (topN r.reverse I.length) [] O)).isSome &&
                vB p && vB (bots k2) && vB (p ++ out2) && rokB C p) = true)
    (hI : context.wf C → instr.wf i → Instr_ok C i (IT I x O))
    (h2 : context.wf C → 0 = ([] : List valtype).length → Resulttype_ok C (.«%» ([] : List valtype).reverse) →
      (∀ v ∈ rest, instr.wf v) → Instrs_ok C rest (IT (bots k2 ++ ([] : List valtype).reverse) xs2 out2)) :
    context.wf C → (∀ v ∈ i :: rest, instr.wf v) →
      Instrs_ok C (i :: rest) (IT (bots (I.length - r.reverse.length) ++ r.reverse) xs2 (p ++ out2)) := fun hC hw => by
  obtain ⟨hc, h15⟩ := andT hc
  obtain ⟨hc, h14⟩ := andT hc
  obtain ⟨hc, h13⟩ := andT hc
  obtain ⟨hc, h12⟩ := andT hc
  obtain ⟨hc, h11⟩ := andT hc
  obtain ⟨hc, h10⟩ := andT hc
  obtain ⟨hc, h9⟩ := andT hc
  obtain ⟨hc, h8⟩ := andT hc
  obtain ⟨hc, h7⟩ := andT hc
  obtain ⟨hc, h6⟩ := andT hc
  obtain ⟨hc, h5⟩ := andT hc
  obtain ⟨hc, h4⟩ := andT hc
  obtain ⟨hc, h3⟩ := andT hc
  obtain ⟨h1, h2'⟩ := andT hc
  have eO := of_decide_eq_true h1
  have hle := of_decide_eq_true h2'
  have hwi : instr.wf i := hw i (by simp)
  have hwr : ∀ v ∈ rest, instr.wf v := fun v hv => hw v (by simp [hv])
  have hws : ∀ v ∈ [i], instr.wf v := by simpa using hwi
  have d1 := der_one hC hwi (vB_sound h3) (xB_sound h6) (vB_sound h4) (hI hC hwi)
  have d2 := der_sub (x' := []) hC hws (vB_sound h3) (vB_sound h5) (vB_sound h4) (vB_sound h4)
    (xB_sound h6) (fun v hv => by simp at hv) (fun w hw => by simp at hw) h9 h10 h11 d1
  have d4 := der_frame hC hwr (vB_sound h12) (vB_sound h13) (xB_sound h8) (vB_sound h7)
    (by rw [← eO]; exact vB_sound h4) (vB_sound h14) (rokB_sound hC h15) (by simpa using h2 hC rfl (rok_nil hC) hwr)
  rw [← eO] at d4
  have d5 := der_seq (ps := []) (C' := C) hC hws hwr (vB_sound h5) (vB_sound h4) (vB_sound h14)
    (fun v hv => by simp at hv) (xB_sound h8) ⟨fun v hv => by simp at hv, by simp⟩ rfl rfl d2 d4
  rw [topN_ge hle] at d5
  exact d5

mutual

def stepI : (d : Nat) → (C : context) → (i : instr) → (stk t1h t2h : List valtype) →
    Option {it : instrtype // context.wf C → instr.wf i → Instr_ok C i it}
  | 0, _, _, _, _, _ => none
  | d + 1, C, i, stk, t1h, t2h =>
    match i with
    | .BLOCK bt is =>
      match sol_Blocktype_ok C bt with
      | some ⟨.«%->_%%» (.«%» t1) [] (.«%» t2), hbt⟩ =>
        match hl : lblE C t2 with
        | some C' =>
          match bodyS d C' is t1 t2 with
          | some ⟨xs, hb⟩ =>
            if hc : (vB t1 && vB t2 && xB xs && wfB_blocktype bt && wfB_context (lblC0 t2)) = true then
              some ⟨IT t1 [] t2, W_block hc hbt hl hb⟩
            else none
          | none => none
        | none => none
      | _ => none
    | .LOOP bt is =>
      match sol_Blocktype_ok C bt with
      | some ⟨.«%->_%%» (.«%» t1) [] (.«%» t2), hbt⟩ =>
        match hl : lblE C t1 with
        | some C' =>
          match bodyS d C' is t1 t2 with
          | some ⟨xs, hb⟩ =>
            if hc : (vB t1 && vB t2 && xB xs && wfB_blocktype bt && wfB_context (lblC0 t1)) = true then
              some ⟨IT t1 [] t2, W_loop hc hbt hl hb⟩
            else none
          | none => none
        | none => none
      | _ => none
    | .«IF%%ELSE%» bt is1 is2 =>
      match sol_Blocktype_ok C bt with
      | some ⟨.«%->_%%» (.«%» t1) [] (.«%» t2), hbt⟩ =>
        match hl : lblE C t2 with
        | some C' =>
          match bodyS d C' is1 t1 t2, bodyS d C' is2 t1 t2 with
          | some ⟨xs1, hb1⟩, some ⟨xs2, hb2⟩ =>
            if hc : (vB t1 && vB t2 && xB xs1 && xB xs2 && wfB_blocktype bt && wfB_context (lblC0 t2) &&
                vB (t1 ++ [.I32])) = true then
              some ⟨IT (t1 ++ [.I32]) [] t2, W_if hc hbt hl hb1 hb2⟩
            else none
          | _, _ => none
        | none => none
      | _ => none
    | .TRY_TABLE bt (.«%» cs) is =>
      match sol_Blocktype_ok C bt with
      | some ⟨.«%->_%%» (.«%» t1) [] (.«%» t2), hbt⟩ =>
        match hl : lblE C t2 with
        | some C' =>
          match bodyS d C' is t1 t2 with
          | some ⟨xs, hb⟩ =>
            if hc : (vB t1 && vB t2 && xB xs && wfB_blocktype bt && wfB_context (lblC0 t2) &&
                decide (cs.length < 2 ^ 32) && cs.all wfB_catch && cs.all (fun c => (sol_Catch_ok C c).isSome)) = true then
              some ⟨IT t1 [] t2, W_try hc hbt hl hb⟩
            else none
          | none => none
        | none => none
      | _ => none
    | i => match sol_Instr_ok C i stk t1h t2h with
      | some ⟨it, h⟩ => some ⟨it, fun hC _ => h hC⟩
      | none => none

def bodyS : (d : Nat) → (C : context) → (is : List instr) → (a b : List valtype) →
    Option {x : List idx // context.wf C → (∀ v ∈ is, instr.wf v) → Instrs_ok C is (IT a x b)}
  | 0, _, _, _, _ => none
  | d + 1, C, is, a, b =>
    match run d C is a.reverse a.length b with
    | some ⟨(0, xs, out), h⟩ =>
      if hc : (vB a && vB out && vB b && xB xs && subRT C (okT C) (fuelC C) a a && subRT C (okT C) (fuelC C) out b &&
          (sol_Instrtype_ok C (IT a [] b)).isSome) = true then
        some ⟨[], W_body hc h⟩
      else none
    | _ => none

def run : (d : Nat) → (C : context) → (is : List instr) → (r : List valtype) → (n : Nat) → (g : List valtype) →
    Option {res : Nat × List idx × List valtype //
      context.wf C → n = r.length → Resulttype_ok C (.«%» r.reverse) → (∀ v ∈ is, instr.wf v) →
      Instrs_ok C is (IT (bots res.1 ++ r.reverse) res.2.1 res.2.2)}
  | 0, _, _, _, _, _ => none
  | _ + 1, C, [], r, _, _ =>
    -- 스택의 적격(`Resulttype_ok`)은 앞조건이다: 다시 검사하지 않는다
    some ⟨(0, [], r.reverse), fun hC _ hr _ => W_nil hC hr⟩
  | d + 1, C, i :: rest, r, n, g =>
    if ipoly i then
      match stepI d C i r [] [] with
      | none => none
      | some ⟨it0, _⟩ =>
        match run d C rest [] 0 g with
        | none => none
        | some ⟨(k2, xs2, out2), h2⟩ =>
          -- 도달 불가 뒤: 남은 열의 바닥(`p`)은 목표 출력에서 채운다
          let p := g.take (g.length - out2.length)
          match stepI d C i r (r.reverse.take (r.reverse.length - inLen it0)) (p ++ bots k2) with
          | some ⟨.«%->_%%» (.«%» I) x (.«%» O), hI⟩ =>
            if hc : (decide (O = p ++ bots k2) && decide (r.reverse.length ≤ I.length) && vB I && vB O &&
                vB (topN r.reverse I.length) && xB x && vB out2 && xB xs2 &&
                subRT C (okT C) (fuelC C) (topN r.reverse I.length) I && subRT C (okT C) (fuelC C) O O &&
                (sol_Instrtype_ok C (IT (topN r.reverse I.length) [] O)).isSome &&
                vB p && vB (bots k2) && vB (p ++ out2) && rokB C p) = true then
              some ⟨(I.length - r.reverse.length, xs2, p ++ out2), fun hC _ _ hw => W_poly hc hI h2 hC hw⟩
            else none
          | _ => none
    else
      -- 스택 `r`은 맨 위가 앞이고 길이는 `n`으로 따로 든다: 한 걸음의 비용은 명령의 입출력 길이에만 비례한다.
      -- 아래쪽 스택의 적격은 앞조건에서 오고, 새로 얹는 출력 `O`의 적격은 명령 타입 검사(`Instrtype_ok`)에서 온다.
      -- 문맥이 바뀌는 드문 걸음(지역 변수 초기화)에서만 새 스택 전체를 다시 검사한다.
      match stepI d C i r [] [] with
      | some ⟨.«%->_%%» (.«%» I) x (.«%» O), hI⟩ =>
        match hl : lk C x with
        | some ps =>
          match hwl : withL C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) with
          | some C' =>
            match run d C' rest (O.reverse ++ r.drop I.length) (n - I.length + O.length) g with
            | some ⟨(k2, xs2, out2), h2⟩ =>
              if hc : (vB I && vB O && vB (topR r I.length) && xB x &&
                  vB (ps.map Prod.snd) && ltB C ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) &&
                  decide (k2 + n + I.length < 2 ^ 32) && decide (n - I.length + O.length < 2 ^ 32) &&
                  subRT C (okT C) (fuelC C) (topR r I.length) I && subRT C (okT C) (fuelC C) O O &&
                  (sol_Instrtype_ok C (IT (topR r I.length) x O)).isSome &&
                  (noChg C x ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) ||
                    rokB C' ((r.drop I.length).reverse ++ O))) = true then
                if hle : I.length ≤ n then
                  some ⟨(k2, x ++ xs2, out2), fun hC hn hr hw => W_step1 hle hC hn hr hw hI hl hwl hc h2⟩
                else
                  some ⟨(k2 + (I.length - n), x ++ xs2, out2), fun hC hn hr hw => W_step2 hC hn hr hw hI hl hwl hc h2⟩
              else none
            | none => none
          | none => none
        | none => none
      | _ => none

end


/-! ## 식 -/

def exprS (C : context) (e : List instr) : (rt : resulttype) → Option {u : Unit // context.wf C → Expr_ok C e rt}
  | .«%» t =>
    match run fuelR C e [] 0 t with
    | some ⟨(0, xs, out), h⟩ =>
      if hc : (vB out && vB t && xB xs && e.all wfB_instr && subRT C (okT C) (fuelC C) out t &&
          (sol_Instrtype_ok C (IT [] [] t)).isSome) = true then
        some ⟨(), fun hC => by
          obtain ⟨hc, h6⟩ := andT hc
          obtain ⟨hc, h5⟩ := andT hc
          obtain ⟨hc, h4⟩ := andT hc
          obtain ⟨hc, h3⟩ := andT hc
          obtain ⟨h1, h2⟩ := andT hc
          have hwe : ∀ v ∈ e, instr.wf v := allL (fun v hv => wfB_instr_sound hv) h4
          have d := h hC rfl (rok_nil hC) hwe
          have d2 := der_sub (a := []) (a' := []) (x' := []) hC hwe ⟨fun v hv => by simp at hv, by simp⟩ ⟨fun v hv => by simp at hv, by simp⟩ (vB_sound h1) (vB_sound h2) (xB_sound h3) (fun v hv => by simp at hv)
            (fun w hw => by simp at hw) (by simp [subRT, allZ]) h5 h6 d
          obtain ⟨w2, l2⟩ := vB_sound h2
          refine Expr_ok.rule0 (by simp [okL l2]) hC hwe w2 (by simp [okL l2, okL (l := ([] : List valtype)) (by decide)]) ?_
          intro v ev
          simp [okL l2, okL (l := ([] : List valtype)) (by decide)] at ev
          subst ev
          exact d2⟩
      else none
    | _ => none

def exprB (C : context) (e : List instr) (rt : resulttype) : Bool := (exprS C e rt).isSome

theorem exprB_sound {C : context} {e : List instr} {rt : resulttype} (hC : context.wf C) (h : exprB C e rt = true) :
    Expr_ok C e rt := isSomeP h hC


/-! ## 타입 사용 펼치기 -/

def expU (C : context) : typeuse → Option comptype
  | ._IDX x => (C.TYPES[x.1]?).bind expF
  | ._DEF r n => expF (._DEF r n)
  | .REC _ => none

def expUB (C : context) (tu : typeuse) (ct : comptype) : Bool :=
  match tu with
  | ._IDX x => wfB_typeidx x && decide (x.1 < C.TYPES.length) && wfB_comptype ct &&
      (match C.TYPES[x.1]? with | some dt => expC dt ct | none => false)
  | ._DEF r n => wfB_deftype (._DEF r n) && wfB_comptype ct && expC (._DEF r n) ct
  | .REC _ => false

theorem expUB_sound {C : context} {tu : typeuse} {ct : comptype} (hC : context.wf C) (h : expUB C tu ct = true) :
    Expand_use tu C ct := by
  cases tu with
  | _IDX x =>
    simp only [expUB] at h
    obtain ⟨h, h4⟩ := andT h
    obtain ⟨h, h3⟩ := andT h
    obtain ⟨h1, h2⟩ := andT h
    split at h4
    · rename_i dt e
      refine Expand_use.typeidx (wfB_typeidx_sound h1) hC (wfB_comptype_sound h3) h2 (by simp [e]) ?_
      intro v ev
      simp [e] at ev
      subst ev
      exact expC_sound h4
    · cases h4
  | _DEF r n =>
    simp only [expUB] at h
    obtain ⟨h, h3⟩ := andT h
    obtain ⟨h1, h2⟩ := andT h
    exact Expand_use.deftype (deftype' := ._DEF r n) (wfB_deftype_sound h1) hC (wfB_comptype_sound h2) (expC_sound h3)
  | REC _ => simp [expUB] at h

end

end Jeongbon.Valid
