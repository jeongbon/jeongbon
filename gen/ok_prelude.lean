/-! ## 머리말 (gen/ok_prelude.lean, 손으로 씀) -/

theorem isSomeP {P : Prop} {s : Option {_o : Unit // P}} (h : s.isSome = true) : P := by
  cases s with
  | none => cases h
  | some x => exact x.2

theorem allL2 {α : Type} {xs : List α} {B : α → Bool} {Q : α → Prop} (h : xs.all B = true)
    (hB : ∀ v, B v = true → Q v) : ∀ v ∈ xs, Q v := allL hB h

theorem optAll2 {α : Type} {o : Option α} {B : α → Bool} {Q : α → Prop} (h : optB o B = true)
    (hB : ∀ v, B v = true → Q v) : ∀ v, o = some v → Q v := optAll hB h

/-- 같은 자리 원소들에 대한 판정을 목록을 한 번 훑어 한다(색인 접근의 제곱 시간을 피한다) -/
def zall1 {α : Type} (xs : List α) (p : α → Bool) : Bool := xs.all p

def zall2 {α β : Type} : List α → List β → (α → β → Bool) → Bool
  | a :: as, b :: bs, p => p a b && zall2 as bs p
  | _, _, _ => true

def zall3 {α β γ : Type} : List α → List β → List γ → (α → β → γ → Bool) → Bool
  | a :: as, b :: bs, c :: cs, p => p a b c && zall3 as bs cs p
  | _, _, _, _ => true

theorem zall1_sound {α : Type} {xs : List α} {p : α → Bool} (h : zall1 xs p = true) :
    ∀ (i : Nat) (a : α), xs[i]? = some a → p a = true := by
  intro i a e
  exact List.all_eq_true.mp h a (List.mem_of_getElem? e)

theorem zall2_sound {α β : Type} : ∀ {xs : List α} {ys : List β} {p : α → β → Bool}, zall2 xs ys p = true →
    ∀ (i : Nat) (a : α) (b : β), xs[i]? = some a → ys[i]? = some b → p a b = true
  | a' :: as, b' :: bs, p, h, i, a, b, e0, e1 => by
    simp only [zall2, Bool.and_eq_true] at h
    cases i with
    | zero => simp at e0 e1; subst e0 e1; exact h.1
    | succ i => simp only [List.getElem?_cons_succ] at e0 e1; exact zall2_sound h.2 i a b e0 e1
  | [], _, _, _, i, a, b, e0, _ => by simp at e0
  | _ :: _, [], _, _, i, a, b, _, e1 => by simp at e1

theorem zall3_sound {α β γ : Type} : ∀ {xs : List α} {ys : List β} {zs : List γ} {p : α → β → γ → Bool},
    zall3 xs ys zs p = true →
    ∀ (i : Nat) (a : α) (b : β) (c : γ), xs[i]? = some a → ys[i]? = some b → zs[i]? = some c → p a b c = true
  | a' :: as, b' :: bs, c' :: cs, p, h, i, a, b, c, e0, e1, e2 => by
    simp only [zall3, Bool.and_eq_true] at h
    cases i with
    | zero => simp at e0 e1 e2; subst e0 e1 e2; exact h.1
    | succ i => simp only [List.getElem?_cons_succ] at e0 e1 e2; exact zall3_sound h.2 i a b c e0 e1 e2
  | [], _, _, _, _, i, a, b, c, e0, _, _ => by simp at e0
  | _ :: _, [], _, _, _, i, a, b, c, _, e1, _ => by simp at e1
  | _ :: _, _ :: _, [], _, _, i, a, b, c, _, _, e2 => by simp at e2

def optEqS {α : Type} [DecidableEq α] {P : α → Prop} (s : Option {o : α // P o}) (v : α) : Bool :=
  match s with
  | some x => decide (x.1 = v)
  | none => false

theorem optEqS_sound {α : Type} [DecidableEq α] {P : α → Prop} {s : Option {o : α // P o}} {v : α}
    (h : optEqS s v = true) : P v := by
  cases s with
  | none => cases h
  | some x =>
    have e := of_decide_eq_true h
    exact e ▸ x.2

def solV {α : Type} {P : α → Prop} (s : Option {o : α // P o}) : Option α := s.map Subtype.val

theorem optB_some {α : Type} {o : Option α} {B : α → Bool} {v : α} (h : optB o B = true) (e : o = some v) :
    B v = true := by
  subst e; exact h

theorem bind_snd {α β : Type} {a : Option α} {b : Option β} {v : β} (h : (a >>= fun _ => b) = some v) :
    b = some v := by
  cases a with
  | none => cases h
  | some _ => exact h

theorem bind_id_eq {α : Type} {a : Option α} {v : α} (h : (a >>= fun x => some x) = some v) : a = some v := by
  cases a with
  | none => cases h
  | some _ => exact h

theorem ctx_cat {C c0 v : context} (hC : context.wf C) (h0 : context.wf c0)
    (e : (optCat c0.RETURN C.RETURN >>= fun r => some ({ TYPES := List.append c0.TYPES C.TYPES, TAGS := List.append c0.TAGS C.TAGS, GLOBALS := List.append c0.GLOBALS C.GLOBALS, MEMS := List.append c0.MEMS C.MEMS, TABLES := List.append c0.TABLES C.TABLES, FUNCS := List.append c0.FUNCS C.FUNCS, DATAS := List.append c0.DATAS C.DATAS, ELEMS := List.append c0.ELEMS C.ELEMS, LOCALS := List.append c0.LOCALS C.LOCALS, LABELS := List.append c0.LABELS C.LABELS, RETURN := r, REFS := List.append c0.REFS C.REFS, RECS := List.append c0.RECS C.RECS } : context)) = some v) :
    context.wf v := by
  cases hC with
  | mk a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 =>
  cases h0 with
  | mk b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 =>
  simp only at e
  generalize hr : optCat _ _ = r at e
  cases r with
  | none => cases e
  | some r =>
    simp only [bind_some_eq, Option.some.injEq] at e
    obtain ⟨_, rfl, rfl⟩ := e
    refine context.wf.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (intro x hx; simp only [List.append_eq, List.mem_append] at hx; rcases hx with hx | hx <;> solve_by_elim)
      | (intro x hx
         unfold optCat at hr
         split at hr <;> first | (cases hr; done) | (simp only [Option.some.injEq] at hr; subst hr; solve_by_elim))

/-- 문맥 이어붙이기 (C가 앞) -/
theorem ctx_cat' {C c0 v : context} (hC : context.wf C) (h0 : context.wf c0)
    (e : (optCat C.RETURN c0.RETURN >>= fun r => some ({ TYPES := List.append C.TYPES c0.TYPES, TAGS := List.append C.TAGS c0.TAGS, GLOBALS := List.append C.GLOBALS c0.GLOBALS, MEMS := List.append C.MEMS c0.MEMS, TABLES := List.append C.TABLES c0.TABLES, FUNCS := List.append C.FUNCS c0.FUNCS, DATAS := List.append C.DATAS c0.DATAS, ELEMS := List.append C.ELEMS c0.ELEMS, LOCALS := List.append C.LOCALS c0.LOCALS, LABELS := List.append C.LABELS c0.LABELS, RETURN := r, REFS := List.append C.REFS c0.REFS, RECS := List.append C.RECS c0.RECS } : context)) = some v) :
    context.wf v := by
  cases hC with
  | mk a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 =>
  cases h0 with
  | mk b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 =>
  simp only at e
  generalize hr : optCat _ _ = r at e
  cases r with
  | none => cases e
  | some r =>
    simp only [bind_some_eq, Option.some.injEq] at e
    obtain ⟨_, rfl, rfl⟩ := e
    refine context.wf.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (intro x hx; simp only [List.append_eq, List.mem_append] at hx; rcases hx with hx | hx <;> solve_by_elim)
      | (intro x hx
         unfold optCat at hr
         split at hr <;> first | (cases hr; done) | (simp only [Option.some.injEq] at hr; subst hr; solve_by_elim))

/-- `$disjoint_`의 계산되는 판정(명세는 원소 타입에 같음 판정이 없어 고전 판정을 쓴다) -/
def disjB {X : Type} [DecidableEq X] : List X → Bool
  | [] => true
  | w :: ws => !(decide (w ∈ ws)) && disjB ws

theorem disj_eq {X : Type} [DecidableEq X] : ∀ l : List X, «$disjoint_» X l = disjB l
  | [] => by rw [«$disjoint_».eq_def]; rfl
  | w :: ws => by
    rw [«$disjoint_».eq_def, disjB, ← disj_eq ws]
    simp only []
    grind

/-! 이름 목록의 서로 다름: 정렬(병합) 뒤 이웃끼리만 비교 (n log n). 병합은 순열이기만 하면 되고
(정렬이 틀려도 마지막 검사가 실패할 뿐), 건전성은 "이웃이 엄격히 오름 → 모두 다름"에 있다. -/

/-- 수 목록의 사전식 엄격 순서 -/
def ltL : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.blt a b || (Nat.beq a b && ltL as bs)

theorem ltL_irrefl : ∀ a : List Nat, ltL a a = false
  | [] => rfl
  | a :: as => by
    have : Nat.blt a a = false := by
      cases h : Nat.blt a a
      · rfl
      · have := Nat.blt_eq.mp h; omega
    simp [ltL, ltL_irrefl as, this]

theorem ltL_trans : ∀ a b c : List Nat, ltL a b = true → ltL b c = true → ltL a c = true
  | [], [], _, h, _ => by simp [ltL] at h
  | [], _ :: _, [], _, h => by simp [ltL] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [ltL] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltL] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [ltL, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨rfl, ltL_trans as bs cs h1 h2⟩

def mergeK : Nat → List (List Nat) → List (List Nat) → List (List Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    match ltL x y with
    | true => x :: mergeK n xs (y :: ys)
    | false => y :: mergeK n (x :: xs) ys

theorem mergeK_perm : ∀ n xs ys, (mergeK n xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => List.Perm.refl _
  | _ + 1, _ :: _, [] => by simp [mergeK]
  | n + 1, x :: xs, y :: ys => by
    unfold mergeK
    cases ltL x y
    · exact ((mergeK_perm n (x :: xs) ys).cons y).trans List.perm_middle.symm
    · exact (mergeK_perm n xs (y :: ys)).cons x

def mergePairs (n : Nat) : List (List (List Nat)) → List (List (List Nat))
  | a :: b :: r => mergeK n a b :: mergePairs n r
  | r => r

theorem mergePairs_perm (n : Nat) : ∀ l, (mergePairs n l).flatten.Perm l.flatten
  | a :: b :: r => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mergeK_perm n a b).append (mergePairs_perm n r)
  | [] => by simp [mergePairs]
  | [_] => by simp [mergePairs]

def mergeAll (n : Nat) : Nat → List (List (List Nat)) → List (List Nat)
  | _, [] => []
  | _, [a] => a
  | 0, l => l.flatten
  | k + 1, l => mergeAll n k (mergePairs n l)

theorem mergeAll_perm (n : Nat) : ∀ k l, (mergeAll n k l).Perm l.flatten
  | _, [] => by simp [mergeAll]
  | _, [_] => by simp [mergeAll]
  | 0, _ :: _ :: _ => by simp only [mergeAll]; exact List.Perm.refl _
  | k + 1, a :: b :: r => by
    simp only [mergeAll]
    exact (mergeAll_perm n k _).trans (mergePairs_perm n _)

def sortK (l : List (List Nat)) : List (List Nat) :=
  mergeAll l.length l.length (l.map fun x => [x])

theorem sortK_perm (l : List (List Nat)) : (sortK l).Perm l := by
  unfold sortK
  refine (mergeAll_perm _ _ _).trans ?_
  induction l with
  | nil => simp
  | cons a l ih => simpa using ih

def chainLt : List (List Nat) → Bool
  | a :: b :: r => ltL a b && chainLt (b :: r)
  | _ => true

theorem chainLt_head : ∀ (a : List Nat) (l : List (List Nat)), chainLt (a :: l) = true → ∀ c ∈ l, ltL a c = true
  | _, [], _, c, hc => by simp at hc
  | a, b :: r, h, c, hc => by
    simp only [chainLt, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ltL_trans _ _ _ h.1 (chainLt_head b r h.2 c hc)

theorem chainLt_nodup : ∀ l : List (List Nat), chainLt l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: r, h => by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, chainLt_nodup (b :: r) (by simp only [chainLt, Bool.and_eq_true] at h; exact h.2)⟩
    have := chainLt_head a (b :: r) h a hm
    rw [ltL_irrefl] at this
    cases this

def nkey : name → List Nat
  | .«%» cs => cs.map fun | .«%» i => i

theorem nkey_inj {a b : name} (h : nkey a = nkey b) : a = b := by
  cases a with | «%» xs => cases b with | «%» ys =>
  simp only [nkey] at h
  have hi : Function.Injective (fun (c : char) => match c with | .«%» i => i) := by
    intro c d e; cases c; cases d; simp_all
  rw [List.map_inj_right hi] at h
  rw [h]

def disjN (l : List name) : Bool := chainLt (sortK (l.map nkey))

theorem disjB_of_nodup {X : Type} [DecidableEq X] : ∀ l : List X, l.Nodup → disjB l = true
  | [], _ => rfl
  | w :: ws, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    simp [disjB, h1, disjB_of_nodup ws h2]

theorem nodup_of_map {X Y : Type} {f : X → Y} : ∀ {l : List X}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_map h.2⟩

theorem disjN_sound {l : List name} (h : disjN l = true) : disjB l = true := by
  apply disjB_of_nodup
  have h1 := ((sortK_perm _).nodup_iff).mp (chainLt_nodup _ h)
  exact nodup_of_map h1


/-- 정의된 타입을 펼친 합성 타입 -/
def expF (dt : deftype) : Option comptype :=
  match «cunrolldt» dt with
  | some (.SUB _ _ ct) => some ct
  | none => none

def expC (dt : deftype) (ct : comptype) : Bool :=
  match «cunrolldt» dt with
  | some (.SUB fin tus ct') => decide (ct' = ct) && wfB_deftype dt && wfB_comptype ct && tus.all wfB_typeuse
  | none => false

theorem expC_sound {dt : deftype} {ct : comptype} (h : expC dt ct = true) : Expand dt ct := by
  unfold expC at h
  split at h
  · rename_i fin tus ct' hu
    obtain ⟨h, h4⟩ := andT h
    obtain ⟨h, h3⟩ := andT h
    obtain ⟨h1, h2⟩ := andT h
    have e := of_decide_eq_true h1
    subst e
    exact Expand.rule0 («final?» := fin) (wfB_deftype_sound h2) (wfB_comptype_sound h3)
      (allL (fun v hv => wfB_typeuse_sound hv) h4) (by rw [opt_le_some («cunrolldt».le _) hu]; simp)
  · cases h

/-- 순환 타입 관계의 연료 -/
def fuelT : Nat := 100000

/-- 참조 타입 항목을 패턴 꼴로: 주어진 부분은 패턴의 것, 나머지는 항목의 것(BOT은 가장 작은 것) -/
def refFit (n : Option (Option null)) (h : Option heaptype) : valtype → valtype
  | .REF n0 h0 => .REF (n.getD n0) (h.getD h0)
  | .BOT => .REF (n.getD none) (h.getD .BOT)
  | x => x

/-- 스택 항목마다 맞춤 함수를 적용한다 -/
def fitL : List valtype → List (valtype → valtype) → List valtype
  | x :: xs, f :: fs => f x :: fitL xs fs
  | xs, _ => xs

/-- 역변환이 없는 BOT 항목은 주어진 값으로(도달 불가 뒤의 다형 스택) -/
def invBot {α : Type} (o : Option α) (q : valtype) (d : α) : Option α :=
  match o with
  | some w => some w
  | none => match q with
    | .BOT => some d
    | _ => none

/-- 후보를 차례로 시도해 처음 값을 내는 것 -/
def firstSome {α β : Type} : List α → (α → Option β) → Option β
  | [], _ => none
  | a :: as, f => match f a with
    | some b => some b
    | none => firstSome as f

/-- 참조 타입 계층의 꼭대기들 -/
def topRefs : List reftype :=
  [.REF (some .NULL) .ANY, .REF (some .NULL) .FUNC, .REF (some .NULL) .EXTERN, .REF (some .NULL) .EXN]

/-- 스택 맨 위 n개(모자라면 바닥을 BOT으로) -/
def topN (s : List valtype) (n : Nat) : List valtype :=
  List.replicate (n - s.length) .BOT ++ s.drop (s.length - n)

def unsnoc {α : Type} (l : List α) : Option (List α × α) :=
  match l.reverse with
  | [] => none
  | x :: r => some (r.reverse, x)

/-- 맨 위가 앞인 스택(`r`)에서 위 `n`개를 바닥부터 순서로(모자라면 바닥을 BOT으로). 비용은 `n`에만 비례. -/
def takePad : List valtype → Nat → List valtype
  | _, 0 => []
  | [], n + 1 => .BOT :: takePad [] n
  | x :: r, n + 1 => x :: takePad r n

def topR (r : List valtype) (n : Nat) : List valtype := (takePad r n).reverse

def selT (stk : List valtype) : valtype :=
  match topR stk 3 with
  | [a, b, _] => if a = .BOT then b else a
  | _ => .BOT

def selT' (t : valtype) : valtype :=
  match t with
  | .BOT => .I32
  | t => t

def numOf : valtype → numtype
  | .I64 => .I64
  | .F32 => .F32
  | .F64 => .F64
  | _ => .I32

def stFts (C : context) (x : idx) : List fieldtype :=
  match (C.TYPES[x.1]?).bind expF with
  | some (.STRUCT (.«%» fts)) => fts
  | _ => []

def stMuts (C : context) (x : idx) : List (Option «mut») :=
  (stFts C x).map (fun ft => match ft with | .«%%» m _ => m)

def stZts (C : context) (x : idx) : List storagetype :=
  (stFts C x).map (fun ft => match ft with | .«%%» _ z => z)

