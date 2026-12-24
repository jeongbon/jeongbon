import Jeongbon.Valid.Sub

/-! # 타입 판정기 (생성됨: gen/okgen.py, 무신뢰) -/

namespace Jeongbon.Valid
open Jeongbon.Wasm Jeongbon.Decode Lean.Order

set_option match.ignoreUnusedAlts true
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

noncomputable section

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


def inv_numtype_to_lanetype : lanetype → Option numtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | _ => none

def inv_packtype_to_lanetype : lanetype → Option packtype
  | .I8  => some (.I8 )
  | .I16  => some (.I16 )
  | _ => none

def inv_numtype_to_storagetype : storagetype → Option numtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | _ => none

def inv_vectype_to_storagetype : storagetype → Option vectype
  | .V128  => some (.V128 )
  | _ => none

def inv_packtype_to_storagetype : storagetype → Option packtype
  | .I8  => some (.I8 )
  | .I16  => some (.I16 )
  | _ => none

def inv_Inn_to_numtype : numtype → Option Inn
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | _ => none

def inv_Jnn_to_lanetype : lanetype → Option Jnn
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .I8  => some (.I8 )
  | .I16  => some (.I16 )
  | _ => none

def inv_Fnn_to_numtype : numtype → Option Fnn
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | _ => none

def inv_Inn_to_Jnn : Jnn → Option Inn
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | _ => none

def inv_valtype_to_storagetype : storagetype → Option valtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | .V128  => some (.V128 )
  | .REF x0 x1 => some (.REF x0 x1)
  | .BOT  => some (.BOT )
  | _ => none

def inv_consttype_to_storagetype : storagetype → Option consttype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | .V128  => some (.V128 )
  | _ => none

def inv_lanetype_to_storagetype : storagetype → Option lanetype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | .I8  => some (.I8 )
  | .I16  => some (.I16 )
  | _ => none

def inv_numtype_to_consttype : consttype → Option numtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | _ => none

def inv_addrtype_to_numtype : numtype → Option addrtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | _ => none

def inv_deftype_to_typeuse : typeuse → Option deftype
  | ._DEF x0 x1 => some (._DEF x0 x1)
  | _ => none

def inv_typevar_to_typeuse : typeuse → Option typevar
  | ._IDX x0 => some (._IDX x0)
  | .REC x0 => some (.REC x0)
  | _ => none

def inv_typevar_to_heaptype : heaptype → Option typevar
  | ._IDX x0 => some (._IDX x0)
  | .REC x0 => some (.REC x0)
  | _ => none

def inv_deftype_to_heaptype : heaptype → Option deftype
  | ._DEF x0 x1 => some (._DEF x0 x1)
  | _ => none

def inv_typeuse_to_heaptype : heaptype → Option typeuse
  | ._IDX x0 => some (._IDX x0)
  | ._DEF x0 x1 => some (._DEF x0 x1)
  | .REC x0 => some (.REC x0)
  | _ => none

def inv_numtype_to_valtype : valtype → Option numtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | _ => none

def inv_vectype_to_valtype : valtype → Option vectype
  | .V128  => some (.V128 )
  | _ => none

def inv_reftype_to_valtype : valtype → Option reftype
  | .REF x0 x1 => some (.REF x0 x1)
  | _ => none

def inv_vectype_to_consttype : consttype → Option vectype
  | .V128  => some (.V128 )
  | _ => none

def inv_absheaptype_to_heaptype : heaptype → Option absheaptype
  | .ANY  => some (.ANY )
  | .EQ  => some (.EQ )
  | .I31  => some (.I31 )
  | .STRUCT  => some (.STRUCT )
  | .ARRAY  => some (.ARRAY )
  | .NONE  => some (.NONE )
  | .FUNC  => some (.FUNC )
  | .NOFUNC  => some (.NOFUNC )
  | .EXN  => some (.EXN )
  | .NOEXN  => some (.NOEXN )
  | .EXTERN  => some (.EXTERN )
  | .NOEXTERN  => some (.NOEXTERN )
  | .BOT  => some (.BOT )
  | _ => none

def inv_Fnn_to_lanetype : lanetype → Option Fnn
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | _ => none

def inv_Vnn_to_vectype : vectype → Option Vnn
  | .V128  => some (.V128 )
  | _ => none

def inv_vectype_to_Vnn : Vnn → Option vectype
  | .V128  => some (.V128 )
  | _ => none

def inv_Inn_to_lanetype : lanetype → Option Inn
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | _ => none

def inv_addrtype_to_valtype : valtype → Option addrtype
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | _ => none

def inv_reftype_to_storagetype : storagetype → Option reftype
  | .REF x0 x1 => some (.REF x0 x1)
  | _ => none

def inv_Inn_to_valtype : valtype → Option Inn
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | _ => none

def inv_Cnn_to_storagetype : storagetype → Option Cnn
  | .I32  => some (.I32 )
  | .I64  => some (.I64 )
  | .F32  => some (.F32 )
  | .F64  => some (.F64 )
  | .V128  => some (.V128 )
  | _ => none

def inv_val_to_fieldval : fieldval → Option val
  | .CONST x0 x1 => some (.CONST x0 x1)
  | .VCONST x0 x1 => some (.VCONST x0 x1)
  | .«REF.I31_NUM» x0 => some (.«REF.I31_NUM» x0)
  | .«REF.NULL_ADDR»  => some (.«REF.NULL_ADDR» )
  | .«REF.STRUCT_ADDR» x0 => some (.«REF.STRUCT_ADDR» x0)
  | .«REF.ARRAY_ADDR» x0 => some (.«REF.ARRAY_ADDR» x0)
  | .«REF.FUNC_ADDR» x0 => some (.«REF.FUNC_ADDR» x0)
  | .«REF.EXN_ADDR» x0 => some (.«REF.EXN_ADDR» x0)
  | .«REF.HOST_ADDR» x0 => some (.«REF.HOST_ADDR» x0)
  | .«REF.EXTERN» x0 => some (.«REF.EXTERN» x0)
  | _ => none

def inv_val_to_instr : instr → Option val
  | .CONST x0 x1 => some (.CONST x0 x1)
  | .VCONST x0 x1 => some (.VCONST x0 x1)
  | .«REF.I31_NUM» x0 => some (.«REF.I31_NUM» x0)
  | .«REF.NULL_ADDR»  => some (.«REF.NULL_ADDR» )
  | .«REF.STRUCT_ADDR» x0 => some (.«REF.STRUCT_ADDR» x0)
  | .«REF.ARRAY_ADDR» x0 => some (.«REF.ARRAY_ADDR» x0)
  | .«REF.FUNC_ADDR» x0 => some (.«REF.FUNC_ADDR» x0)
  | .«REF.EXN_ADDR» x0 => some (.«REF.EXN_ADDR» x0)
  | .«REF.HOST_ADDR» x0 => some (.«REF.HOST_ADDR» x0)
  | .«REF.EXTERN» x0 => some (.«REF.EXTERN» x0)
  | _ => none

def inv_num_to_val : val → Option num
  | .CONST x0 x1 => some (.CONST x0 x1)
  | _ => none

def inv_vec_to_val : val → Option vec
  | .VCONST x0 x1 => some (.VCONST x0 x1)
  | _ => none

def inv_ref_to_val : val → Option ref
  | .«REF.I31_NUM» x0 => some (.«REF.I31_NUM» x0)
  | .«REF.NULL_ADDR»  => some (.«REF.NULL_ADDR» )
  | .«REF.STRUCT_ADDR» x0 => some (.«REF.STRUCT_ADDR» x0)
  | .«REF.ARRAY_ADDR» x0 => some (.«REF.ARRAY_ADDR» x0)
  | .«REF.FUNC_ADDR» x0 => some (.«REF.FUNC_ADDR» x0)
  | .«REF.EXN_ADDR» x0 => some (.«REF.EXN_ADDR» x0)
  | .«REF.HOST_ADDR» x0 => some (.«REF.HOST_ADDR» x0)
  | .«REF.EXTERN» x0 => some (.«REF.EXTERN» x0)
  | _ => none

def inv_packval_to_fieldval : fieldval → Option packval
  | .PACK x0 x1 => some (.PACK x0 x1)
  | _ => none

def inv_ref_to_instr : instr → Option ref
  | .«REF.I31_NUM» x0 => some (.«REF.I31_NUM» x0)
  | .«REF.NULL_ADDR»  => some (.«REF.NULL_ADDR» )
  | .«REF.STRUCT_ADDR» x0 => some (.«REF.STRUCT_ADDR» x0)
  | .«REF.ARRAY_ADDR» x0 => some (.«REF.ARRAY_ADDR» x0)
  | .«REF.FUNC_ADDR» x0 => some (.«REF.FUNC_ADDR» x0)
  | .«REF.EXN_ADDR» x0 => some (.«REF.EXN_ADDR» x0)
  | .«REF.HOST_ADDR» x0 => some (.«REF.HOST_ADDR» x0)
  | .«REF.EXTERN» x0 => some (.«REF.EXTERN» x0)
  | _ => none

def inv_func_to_funccode : funccode → Option func
  | .FUNC x0 x1 x2 => some (.FUNC x0 x1 x2)
  | _ => none

def inv_ref_to_fieldval : fieldval → Option ref
  | .«REF.I31_NUM» x0 => some (.«REF.I31_NUM» x0)
  | .«REF.NULL_ADDR»  => some (.«REF.NULL_ADDR» )
  | .«REF.STRUCT_ADDR» x0 => some (.«REF.STRUCT_ADDR» x0)
  | .«REF.ARRAY_ADDR» x0 => some (.«REF.ARRAY_ADDR» x0)
  | .«REF.FUNC_ADDR» x0 => some (.«REF.FUNC_ADDR» x0)
  | .«REF.EXN_ADDR» x0 => some (.«REF.EXN_ADDR» x0)
  | .«REF.HOST_ADDR» x0 => some (.«REF.HOST_ADDR» x0)
  | .«REF.EXTERN» x0 => some (.«REF.EXTERN» x0)
  | _ => none

def sol_Numtype_ok (C : context) (a1 : numtype) : Option {o : Unit // context.wf C → Numtype_ok C a1} :=
    (match a1 with
      | numtype' =>
        if hc : true = true then some ⟨(), by intro hC; exact Numtype_ok.rule0 (C := C) (numtype' := numtype') hC⟩ else none
      | _ => none)

def sol_Vectype_ok (C : context) (a1 : vectype) : Option {o : Unit // context.wf C → Vectype_ok C a1} :=
    (match a1 with
      | vectype' =>
        if hc : true = true then some ⟨(), by intro hC; exact Vectype_ok.rule0 (C := C) (vectype' := vectype') hC⟩ else none
      | _ => none)

def sol_Packtype_ok (C : context) (a1 : packtype) : Option {o : Unit // context.wf C → Packtype_ok C a1} :=
    (match a1 with
      | packtype' =>
        if hc : true = true then some ⟨(), by intro hC; exact Packtype_ok.rule0 (C := C) (packtype' := packtype') hC⟩ else none
      | _ => none)

mutual
def sol_Comptype_ok : (f : Nat) → (C : context) → (a1 : comptype) → Option {o : Unit // context.wf C → Comptype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | (@comptype.STRUCT (@list.«%» _ «fieldtype*»)) =>
        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (fieldtype) («fieldtype*»))).isSome = true) && ((«fieldtype*»).all (fun v1 => (wfB_fieldtype (v1))) && (zall1 ((«fieldtype*»)) (fun fieldtype' => (sol_Fieldtype_ok f (C) (fieldtype')).isSome)))) = true then some ⟨(), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Comptype_ok.struct (C := C) («fieldtype*» := «fieldtype*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_fieldtype_sound hv2))) (fun v2 hi fieldtype' e0 => by have hq2 := zall1_sound h3 v2 fieldtype' e0; (try simp only [] at hq2); exact (isSomeP hq2 hC))⟩ else none
      | _ => none)
    <|> (match a1 with
      | (@comptype.ARRAY fieldtype') =>
        if hc : ((wfB_fieldtype (fieldtype')) && (sol_Fieldtype_ok f (C) (fieldtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Comptype_ok.array (C := C) (fieldtype' := fieldtype') hC (wfB_fieldtype_sound h1) (isSomeP h2 hC)⟩ else none
      | _ => none)
    <|> (match a1 with
      | (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => some (@list.«%» (valtype) («t_1*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => some (@list.«%» (valtype) («t_1*»)))) (fun v3 => (sol_Resulttype_ok f (C) (v3)).isSome)) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»))).isSome = true) && (optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v4 => (sol_Resulttype_ok f (C) (v4)).isSome)))))))) = true then some ⟨(), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Comptype_ok.func (C := C) («t_1*» := «t_1*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h3 (fun v2 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h4; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h5 (fun v3 hp2 => (isSomeP hp2 hC))) (by have hh := of_decide_eq_true h6; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v4 hp2 => (isSomeP hp2 hC)))⟩ else none
      | _ => none)

def sol_Deftype_ok : (f : Nat) → (C : context) → (a1 : deftype) → Option {o : Unit // context.wf C → Deftype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | (@deftype._DEF rectype' i) =>
        (match id rectype' with
         | (@rectype.REC (@list.«%» _ «subtype*»)) =>
           let n' := List.length («subtype*»)
           if hc : ((wfB_rectype (rectype')) && ((«subtype*»).all (fun v1 => (wfB_subtype (v1))) && (decide ((((((if List.length («subtype*») = n' then some () else none))) >>= fun _ => (optCat ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).RETURN) ((C).RETURN)) >>= fun v2 => some (({ TYPES := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).TYPES) ((C).TYPES)), TAGS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).TAGS) ((C).TAGS)), GLOBALS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).GLOBALS) ((C).GLOBALS)), MEMS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).MEMS) ((C).MEMS)), TABLES := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).TABLES) ((C).TABLES)), FUNCS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).FUNCS) ((C).FUNCS)), DATAS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).DATAS) ((C).DATAS)), ELEMS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).ELEMS) ((C).ELEMS)), LOCALS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).LOCALS) ((C).LOCALS)), LABELS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).LABELS) ((C).LABELS)), RETURN := v2, REFS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).REFS) ((C).REFS)), RECS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).RECS) ((C).RECS)) } : context))) >>= fun v3 => some (v3)).isSome = true) && ((wfB_context (({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)) && (optB ((((((if List.length («subtype*») = n' then some () else none))) >>= fun _ => (optCat ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).RETURN) ((C).RETURN)) >>= fun v2 => some (({ TYPES := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).TYPES) ((C).TYPES)), TAGS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).TAGS) ((C).TAGS)), GLOBALS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).GLOBALS) ((C).GLOBALS)), MEMS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).MEMS) ((C).MEMS)), TABLES := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).TABLES) ((C).TABLES)), FUNCS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).FUNCS) ((C).FUNCS)), DATAS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).DATAS) ((C).DATAS)), ELEMS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).ELEMS) ((C).ELEMS)), LOCALS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).LOCALS) ((C).LOCALS)), LABELS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).LABELS) ((C).LABELS)), RETURN := v2, REFS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).REFS) ((C).REFS)), RECS := (List.append ((({ TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := «subtype*» } : context)).RECS) ((C).RECS)) } : context))) >>= fun v3 => some (v3))) (fun v4 => (sol_Rectype_ok2 f (v4) (rectype') (@oktypenat.OK ((0 : Nat)))).isSome))) && (decide (((((((if List.length («subtype*») = n' then some () else none)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (subtype) («subtype*»))))) >>= fun _ => some (decide (rectype' = @rectype.REC (@list.«%» (subtype) («subtype*»))))) = some true) && decide ((decide (i < n')) = true)))))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Deftype_ok.rule0 (C := C) (rectype' := rectype') (i := i) (n' := n') («subtype*» := «subtype*») hC (wfB_rectype_sound h1) (allL2 h2 (fun v1 hv2 => (wfB_subtype_sound hv2))) (by have hh := of_decide_eq_true h3; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by obtain ⟨hw2, hh2⟩ := andT h4; exact fun v4 ho2 => by have hc_v4 : context.wf v4 := (by first | exact ctx_cat hC (wfB_context_sound hw2) (by first | exact bind_snd ho2 | exact bind_snd (bind_id_eq ho2) | exact bind_id_eq ho2 | exact ho2) | exact ctx_cat' hC (wfB_context_sound hw2) (by first | exact bind_snd ho2 | exact bind_snd (bind_id_eq ho2) | exact bind_id_eq ho2 | exact ho2)); have hp2 := optB_some hh2 ho2; exact (isSomeP hp2 hc_v4)) (by have hh := of_decide_eq_true h5; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
         | _ => none)
      | _ => none)

def sol_Fieldtype_ok : (f : Nat) → (C : context) → (a1 : fieldtype) → Option {o : Unit // context.wf C → Fieldtype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | (@fieldtype.«%%» «o?2» storagetype') =>
        if hc : ((wfB_storagetype (storagetype')) && (decide (((decide («o?2» = none) || decide («o?2» = some (@«mut».MUT)))) = true) && (sol_Storagetype_ok f (C) (storagetype')).isSome)) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Fieldtype_ok.rule0 (C := C) (storagetype' := storagetype') («o?2» := «o?2») hC (wfB_storagetype_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h3 hC)⟩ else none
      | _ => none)

def sol_Heaptype_ok : (f : Nat) → (C : context) → (a1 : heaptype) → Option {o : Unit // context.wf C → Heaptype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | .ANY =>
        let absheaptype' := absheaptype.ANY
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .EQ =>
        let absheaptype' := absheaptype.EQ
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .I31 =>
        let absheaptype' := absheaptype.I31
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .STRUCT =>
        let absheaptype' := absheaptype.STRUCT
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .ARRAY =>
        let absheaptype' := absheaptype.ARRAY
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .NONE =>
        let absheaptype' := absheaptype.NONE
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .FUNC =>
        let absheaptype' := absheaptype.FUNC
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .NOFUNC =>
        let absheaptype' := absheaptype.NOFUNC
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .EXN =>
        let absheaptype' := absheaptype.EXN
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .NOEXN =>
        let absheaptype' := absheaptype.NOEXN
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .EXTERN =>
        let absheaptype' := absheaptype.EXTERN
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .NOEXTERN =>
        let absheaptype' := absheaptype.NOEXTERN
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | .BOT =>
        let absheaptype' := absheaptype.BOT
            if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.abs (C := C) (absheaptype' := absheaptype') hC⟩ else none
      | _ => none)
    <|> (match a1 with
      | (._IDX x0) =>
        let typeuse' := (typeuse._IDX x0)
            if hc : ((wfB_typeuse (typeuse')) && (sol_Typeuse_ok f (C) (typeuse')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Heaptype_ok.typeuse (C := C) (typeuse' := typeuse') hC (wfB_typeuse_sound h1) (isSomeP h2 hC)⟩ else none
      | (._DEF x0 x1) =>
        let typeuse' := (typeuse._DEF x0 x1)
            if hc : ((wfB_typeuse (typeuse')) && (sol_Typeuse_ok f (C) (typeuse')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Heaptype_ok.typeuse (C := C) (typeuse' := typeuse') hC (wfB_typeuse_sound h1) (isSomeP h2 hC)⟩ else none
      | (.REC x0) =>
        let typeuse' := (typeuse.REC x0)
            if hc : ((wfB_typeuse (typeuse')) && (sol_Typeuse_ok f (C) (typeuse')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Heaptype_ok.typeuse (C := C) (typeuse' := typeuse') hC (wfB_typeuse_sound h1) (isSomeP h2 hC)⟩ else none
      | _ => none)
    <|> (match a1 with
      | @heaptype.BOT =>
        if hc : true = true then some ⟨(), by intro hC; exact Heaptype_ok.bot (C := C) hC⟩ else none
      | _ => none)

def sol_Rectype_ok2 : (f : Nat) → (C : context) → (a1 : rectype) → (a2 : oktypenat) → Option {o : Unit // context.wf C → Rectype_ok2 C a1 a2}
  | 0, _, _, _ => none
  | f + 1, C, a1, a2 =>
    (match a1, a2 with
      | (@rectype.REC (@list.«%» _ [])), (@oktypenat.OK i) =>
        if hc : decide (((Jeongbon.Decode.okc_list___ok_ (subtype) ([]))).isSome = true) = true then some ⟨(), by intro hC; have h0 := hc; exact Rectype_ok2.empty (C := C) (i := i) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => none)
    <|> (match a1, a2 with
      | (@rectype.REC (@list.«%» _ (subtype_1 :: «subtype*»))), (@oktypenat.OK i) =>
        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (subtype) ((List.append ([subtype_1]) («subtype*»))))).isSome = true) && ((wfB_subtype (subtype_1)) && ((«subtype*»).all (fun v1 => (wfB_subtype (v1))) && ((sol_Subtype_ok2 f (C) (subtype_1) (@oktypenat.OK (i))).isSome && (decide ((((Jeongbon.Decode.okc_list___ok_ (subtype) («subtype*»))) >>= fun _ => some (@rectype.REC (@list.«%» (subtype) («subtype*»)))).isSome = true) && (optB ((((@list.«%».ok? (subtype) («subtype*»))) >>= fun _ => some (@rectype.REC (@list.«%» (subtype) («subtype*»))))) (fun v2 => (sol_Rectype_ok2 f (C) (v2) (@oktypenat.OK ((i + (1 : Nat))))).isSome))))))) = true then some ⟨(), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Rectype_ok2.cons (C := C) (subtype_1 := subtype_1) («subtype*» := «subtype*») (i := i) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_subtype_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_subtype_sound hv2))) (isSomeP h4 hC) (by have hh := of_decide_eq_true h5; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v2 hp2 => (isSomeP hp2 hC)))⟩ else none
      | _, _ => none)

def sol_Reftype_ok : (f : Nat) → (C : context) → (a1 : reftype) → Option {o : Unit // context.wf C → Reftype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | (@reftype.REF «o?1» heaptype') =>
        if hc : ((wfB_heaptype (heaptype')) && (decide (((decide («o?1» = none) || decide («o?1» = some (@null.NULL)))) = true) && (sol_Heaptype_ok f (C) (heaptype')).isSome)) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Reftype_ok.rule0 (C := C) (heaptype' := heaptype') («o?1» := «o?1») hC (wfB_heaptype_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h3 hC)⟩ else none
      | _ => none)

def sol_Resulttype_ok : (f : Nat) → (C : context) → (a1 : resulttype) → Option {o : Unit // context.wf C → Resulttype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | (@list.«%» _ «t*») =>
        if hc : (decide ((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)).isSome = true) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && (zall1 ((«t*»)) (fun t => (sol_Valtype_ok f (C) (t)).isSome)))) = true then some ⟨(), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Resulttype_ok.rule0 (C := C) («t*» := «t*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_valtype_sound hv2))) (fun v2 hi t e0 => by have hq2 := zall1_sound h3 v2 t e0; (try simp only [] at hq2); exact (isSomeP hq2 hC))⟩ else none
      | _ => none)

def sol_Storagetype_ok : (f : Nat) → (C : context) → (a1 : storagetype) → Option {o : Unit // context.wf C → Storagetype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | .I32 =>
        let valtype' := valtype.I32
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | .I64 =>
        let valtype' := valtype.I64
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | .F32 =>
        let valtype' := valtype.F32
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | .F64 =>
        let valtype' := valtype.F64
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | .V128 =>
        let valtype' := valtype.V128
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | (.REF x0 x1) =>
        let valtype' := (valtype.REF x0 x1)
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | .BOT =>
        let valtype' := valtype.BOT
            if hc : ((wfB_valtype (valtype')) && (sol_Valtype_ok f (C) (valtype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Storagetype_ok.val (C := C) (valtype' := valtype') hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | _ => none)
    <|> (match a1 with
      | .I8 =>
        let packtype' := packtype.I8
            if hc : (sol_Packtype_ok (C) (packtype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Storagetype_ok.pack (C := C) (packtype' := packtype') hC (isSomeP h1 hC)⟩ else none
      | .I16 =>
        let packtype' := packtype.I16
            if hc : (sol_Packtype_ok (C) (packtype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Storagetype_ok.pack (C := C) (packtype' := packtype') hC (isSomeP h1 hC)⟩ else none
      | _ => none)

def sol_Subtype_ok2 : (f : Nat) → (C : context) → (a1 : subtype) → (a2 : oktypenat) → Option {o : Unit // context.wf C → Subtype_ok2 C a1 a2}
  | 0, _, _, _ => none
  | f + 1, C, a1, a2 =>
    (match a1, a2 with
      | (@subtype.SUB «o?3» «typeuse*» comptype'), (@oktypenat.OK i) =>
        let «comptype'*» := «typeuse*».filterMap (fun t => match «cunrollht_» C (typeuse.to_heaptype t) with | some (.SUB _ _ c) => some c | none => none)
        let «typeuse'**» := «typeuse*».filterMap (fun t => match «cunrollht_» C (typeuse.to_heaptype t) with | some (.SUB _ us _) => some us | none => none)
        if hc : ((«typeuse*»).all (fun v1 => (wfB_typeuse (v1))) && ((wfB_comptype (comptype')) && ((«comptype'*»).all (fun v2 => (wfB_comptype (v2))) && ((«typeuse'**»).all (fun v3 => (v3).all (fun v4 => (wfB_typeuse (v4)))) && (decide (((decide («o?3» = none) || decide («o?3» = some (@final.FINAL)))) = true) && (decide ((decide (List.length («typeuse*») ≤ (1 : Nat))) = true) && ((zall1 ((«typeuse*»)) (fun typeuse' => (sol_Typeuse_ok f (C) (typeuse')).isSome)) && ((zall1 ((«typeuse*»)) (fun typeuse' => decide ((«cbefore» (typeuse') (i)) = some true))) && (decide ((decide (List.length («comptype'*») = List.length («typeuse*»))) = true) && (decide ((decide (List.length («comptype'*») = List.length («typeuse'**»))) = true) && (decide (List.length («comptype'*») = List.length («typeuse*»)) && (decide (List.length («comptype'*») = List.length («typeuse'**»)) && ((zall3 ((«comptype'*»)) ((«typeuse*»)) ((«typeuse'**»)) (fun comptype'' typeuse' «typeuse'*» => decide (((«cunrollht_» (C) (typeuse.to_heaptype (typeuse'))) >>= fun v7 => some (decide (v7 = @subtype.SUB (none) («typeuse'*») (comptype'')))) = some true))) && ((sol_Comptype_ok f (C) (comptype')).isSome && (zall1 ((«comptype'*»)) (fun comptype'' => subC (C) (fun t => (sol_Typeuse_ok f (C) t).isSome) (fuelC (C)) (comptype') (comptype''))))))))))))))))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; obtain ⟨h13, hr12⟩ := andT hr11; obtain ⟨h14, hr13⟩ := andT hr12; have h15 := hr13; exact Subtype_ok2.rule0 (C := C) («typeuse*» := «typeuse*») (comptype' := comptype') (i := i) («comptype'*» := «comptype'*») («typeuse'**» := «typeuse'**») («o?3» := «o?3») hC (allL2 h1 (fun v1 hv2 => (wfB_typeuse_sound hv2))) (wfB_comptype_sound h2) (allL2 h3 (fun v2 hv2 => (wfB_comptype_sound hv2))) (allL2 h4 (fun v3 hv2 => (allL2 hv2 (fun v4 hv3 => (wfB_typeuse_sound hv3))))) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (fun v5 hi typeuse' e0 => by have hq2 := zall1_sound h7 v5 typeuse' e0; (try simp only [] at hq2); exact (isSomeP hq2 hC)) (fun v6 hi typeuse' e0 => by have hq2 := zall1_sound h8 v6 typeuse' e0; (try simp only [] at hq2); exact (by have hh := of_decide_eq_true hq2; simp only [«cbefore».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h12; (try simp only [decide_to_cls] at hh ⊢); exact hh) (fun v8 hi comptype'' typeuse' «typeuse'*» e0 e1 e2 => by have hq3 := zall3_sound h13 v8 comptype'' typeuse' «typeuse'*» e0 e1 e2; (try simp only [] at hq3); exact (by have hh := of_decide_eq_true hq3; have hh := mono_some (F := fun (g_tw : (context' : context) → (heaptype' : heaptype) → Option (subtype)) => ((g_tw (C) (typeuse.to_heaptype (typeuse'))) >>= fun v7 => some (decide (v7 = @subtype.SUB (none) («typeuse'*») (comptype''))))) (by repeat' monotonicity) «cunrollht_».le hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)) (isSomeP h14 hC) (fun v9 hi comptype'' e0 => by have hq3 := zall1_sound h15 v9 comptype'' e0; (try simp only [] at hq3); exact (subC_sound hC (fun t ht => ((sol_Typeuse_ok f (C) t).get ht).2 hC) hq3))⟩ else none
      | _, _ => none)

def sol_Typeuse_ok : (f : Nat) → (C : context) → (a1 : typeuse) → Option {o : Unit // context.wf C → Typeuse_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | (@typeuse._IDX typeidx') =>
        (match (((C).TYPES)[((match typeidx' with | uN.«%» x0 => x0))]?) with
         | some dt =>
           if hc : ((wfB_typeidx (typeidx')) && ((wfB_deftype (dt)) && (decide ((decide (((typeidx').1) < List.length ((C).TYPES))) = true) && decide (((((C).TYPES)[((typeidx').1)]?) >>= fun v1 => some (decide (v1 = dt))) = some true)))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Typeuse_ok.typeidx (C := C) (typeidx' := typeidx') (dt := dt) hC (wfB_typeidx_sound h1) (wfB_deftype_sound h2) (by have hh := of_decide_eq_true h3; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
         | _ => none)
      | _ => none)
    <|> (match a1 with
      | (@typeuse.REC i) =>
        (match (((C).RECS)[i]?) with
         | some st =>
           if hc : ((wfB_subtype (st)) && (decide ((decide (i < List.length ((C).RECS))) = true) && decide (((((C).RECS)[i]?) >>= fun v1 => some (decide (v1 = st))) = some true))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Typeuse_ok.rec_ (C := C) (i := i) (st := st) hC (wfB_subtype_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h3; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
         | _ => none)
      | _ => none)
    <|> (match a1 with
      | (._DEF x0 x1) =>
        let deftype' := (deftype._DEF x0 x1)
            if hc : ((wfB_deftype (deftype')) && (sol_Deftype_ok f (C) (deftype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Typeuse_ok.deftype (C := C) (deftype' := deftype') hC (wfB_deftype_sound h1) (isSomeP h2 hC)⟩ else none
      | _ => none)

def sol_Valtype_ok : (f : Nat) → (C : context) → (a1 : valtype) → Option {o : Unit // context.wf C → Valtype_ok C a1}
  | 0, _, _ => none
  | f + 1, C, a1 =>
    (match a1 with
      | .I32 =>
        let numtype' := numtype.I32
            if hc : (sol_Numtype_ok (C) (numtype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Valtype_ok.num (C := C) (numtype' := numtype') hC (isSomeP h1 hC)⟩ else none
      | .I64 =>
        let numtype' := numtype.I64
            if hc : (sol_Numtype_ok (C) (numtype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Valtype_ok.num (C := C) (numtype' := numtype') hC (isSomeP h1 hC)⟩ else none
      | .F32 =>
        let numtype' := numtype.F32
            if hc : (sol_Numtype_ok (C) (numtype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Valtype_ok.num (C := C) (numtype' := numtype') hC (isSomeP h1 hC)⟩ else none
      | .F64 =>
        let numtype' := numtype.F64
            if hc : (sol_Numtype_ok (C) (numtype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Valtype_ok.num (C := C) (numtype' := numtype') hC (isSomeP h1 hC)⟩ else none
      | _ => none)
    <|> (match a1 with
      | .V128 =>
        let vectype' := vectype.V128
            if hc : (sol_Vectype_ok (C) (vectype')).isSome = true then some ⟨(), by intro hC; have h1 := hc; exact Valtype_ok.vec (C := C) (vectype' := vectype') hC (isSomeP h1 hC)⟩ else none
      | _ => none)
    <|> (match a1 with
      | (.REF x0 x1) =>
        let reftype' := (reftype.REF x0 x1)
            if hc : ((wfB_reftype (reftype')) && (sol_Reftype_ok f (C) (reftype')).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Valtype_ok.ref (C := C) (reftype' := reftype') hC (wfB_reftype_sound h1) (isSomeP h2 hC)⟩ else none
      | _ => none)
    <|> (match a1 with
      | @valtype.BOT =>
        if hc : true = true then some ⟨(), by intro hC; exact Valtype_ok.bot (C := C) hC⟩ else none
      | _ => none)

end

def sol_Instrtype_ok (C : context) (a1 : instrtype) : Option {o : Unit // context.wf C → Instrtype_ok C a1} :=
    (match a1 with
      | (@instrtype.«%->_%%» (@list.«%» _ «t_1*») «x*» (@list.«%» _ «t_2*»)) =>
        let «lct*» := «x*».filterMap (fun x => (C).LOCALS[(match x with | uN.«%» x0 => x0)]?)
        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«x*»).all (fun v2 => (wfB_idx (v2))) && ((«t_2*»).all (fun v3 => (wfB_valtype (v3))) && ((«lct*»).all (fun v4 => (wfB_localtype (v4))) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => some (@list.«%» (valtype) («t_1*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => some (@list.«%» (valtype) («t_1*»)))) (fun v5 => (sol_Resulttype_ok fuelT (C) (v5)).isSome)) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v6 => (sol_Resulttype_ok fuelT (C) (v6)).isSome)) && (decide ((decide (List.length («lct*») = List.length («x*»))) = true) && ((zall1 ((«x*»)) (fun x => decide ((decide (((x).1) < List.length ((C).LOCALS))) = true))) && (decide (List.length («lct*») = List.length («x*»)) && (zall2 ((«lct*»)) ((«x*»)) (fun lct x => decide (((((C).LOCALS)[((x).1)]?) >>= fun v8 => some (decide (v8 = lct))) = some true))))))))))))))) = true then some ⟨(), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; have h13 := hr11; exact Instrtype_ok.rule0 (C := C) («t_1*» := «t_1*») («x*» := «x*») («t_2*» := «t_2*») («lct*» := «lct*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h3 (fun v2 hv2 => (wfB_idx_sound hv2))) (allL2 h4 (fun v3 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v4 hv2 => (wfB_localtype_sound hv2))) (by have hh := of_decide_eq_true h6; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v5 hp2 => (isSomeP hp2 hC))) (by have hh := of_decide_eq_true h8; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h9 (fun v6 hp2 => (isSomeP hp2 hC))) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (fun v7 hi x e0 => by have hq3 := zall1_sound h11 v7 x e0; (try simp only [] at hq3); exact (by have hh := of_decide_eq_true hq3; (try simp only [decide_to_cls] at hh ⊢); exact hh)) (by have hh := of_decide_eq_true h12; (try simp only [decide_to_cls] at hh ⊢); exact hh) (fun v9 hi lct x e0 e1 => by have hq3 := zall2_sound h13 v9 lct x e0 e1; (try simp only [] at hq3); exact (by have hh := of_decide_eq_true hq3; (try simp only [decide_to_cls] at hh ⊢); exact hh))⟩ else none
      | _ => none)

def sol_Localtype_ok (C : context) (a1 : localtype) : Option {o : Unit // context.wf C → Localtype_ok C a1} :=
    (match a1 with
      | (@localtype.«%%» init' t) =>
        if hc : ((wfB_valtype (t)) && (sol_Valtype_ok fuelT (C) (t)).isSome) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; have h2 := hr0; exact Localtype_ok.rule0 (C := C) (init' := init') (t := t) hC (wfB_valtype_sound h1) (isSomeP h2 hC)⟩ else none
      | _ => none)

def sol_Memarg_ok (a0 : memarg) (a1 : addrtype) (a2 : N) : Option {o : Unit // Memarg_ok a0 a1 a2} :=
    (match a0, a1, a2 with
      | { ALIGN := (@uN.«%» _ n'), OFFSET := (@uN.«%» _ m') }, «at», N' =>
        if hc : (decide (((Jeongbon.Decode.okc_uN___ok_ ((32 : Nat)) (n')) >>= fun _ => (Jeongbon.Decode.okc_uN___ok_ ((64 : Nat)) (m'))).isSome = true) && (decide ((((ratDiv (((N' : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v1 => some (v1)) >>= fun v2 => some (decide (((((2 : Nat) ^ n') : Nat) : Rat) ≤ v2))) = some true) && decide ((decide (m' < ((2 : Nat) ^ «$size» (addrtype.to_numtype («at»))))) = true))) = true then some ⟨(), by obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; have h2 := hr1; exact Memarg_ok.rule0 (n' := n') (m' := m') («at» := «at») (N' := N') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_uN___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _, _, _ => none)

def sol_Blocktype_ok (C : context) (a1 : blocktype) : Option {o : instrtype // context.wf C → Blocktype_ok C a1 o} :=
    (match a1 with
      | (@blocktype._RESULT «valtype?») =>
        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) (Option.toList («valtype?»)))).isSome = true) && ((optB («valtype?») (fun v1 => (wfB_valtype (v1)))) && (optB ((«valtype?»)) (fun valtype' => (sol_Valtype_ok fuelT (C) (valtype')).isSome)))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) (Option.toList («valtype?»))), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Blocktype_ok.valtype (C := C) («valtype?» := «valtype?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (optAll2 h2 (fun v1 hp2 => (wfB_valtype_sound hp2))) (optAll2 h3 (fun valtype' hp2 => (isSomeP hp2 hC)))⟩ else none
      | _ => none)
    <|> (match a1 with
      | (@blocktype._IDX typeidx') =>
        (match ((((C).TYPES)[((match typeidx' with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3)) with
         | some VAL =>
           (match expF (VAL) with
            | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
              if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((wfB_typeidx (typeidx')) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && (decide ((decide (((typeidx').1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((typeidx').1)]?) >>= fun v3 => some (v3)).isSome = true) && ((optB (((((C).TYPES)[((match typeidx' with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && (optB (((((C).TYPES)[((match typeidx' with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v5 => expC (v4) (v5)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Blocktype_ok.typeidx (C := C) (typeidx' := typeidx') («t_1*» := «t_1*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_typeidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v4 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h8 (fun v4 hp2 => (optAll2 hp2 (fun v5 hp3 => (expC_sound hp3)))))⟩ else none
            | _ => none)
         | _ => none)
      | _ => none)

def sol_Catch_ok (C : context) (a1 : «catch») : Option {o : Unit // context.wf C → Catch_ok C a1} :=
    (match a1 with
      | (@«catch».CATCH x l) =>
        (match ((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4)) with
         | some VAL =>
           (match expF (VAL) with
            | some (@comptype.«FUNC%->%» (@list.«%» _ «t*») (@list.«%» _ [])) =>
              if hc : ((wfB_idx (x)) && ((wfB_labelidx (l)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && (decide ((decide (((x).1) < List.length ((C).TAGS))) = true) && (decide (((((((C).TAGS)[((x).1)]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4)).isSome = true) && ((optB (((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4))) (fun v5 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t*»)) (@list.«%» (valtype) ([])))).isSome = true))) && ((optB (((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4))) (fun v5 => (optB ((((@list.«%».ok? (valtype) («t*»)) >>= fun _ => (@list.«%».ok? (valtype) ([]))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t*»)) (@list.«%» (valtype) ([]))))) (fun v6 => expC (v5) (v6))))) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»)))) (fun v8 => decide (((((C).LABELS)[((l).1)]?) >>= fun v7 => some (v7)).isSome = true))) && (optB (((@list.«%».ok? (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»)))) (fun v8 => (optB (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v7 => some (v7))) (fun v9 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v8) (v9))))))))))))))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Catch_ok.«catch» (C := C) (x := x) (l := l) («t*» := «t*») hC (wfB_idx_sound h1) (wfB_labelidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v5 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h7 (fun v5 hp2 => (optAll2 hp2 (fun v6 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h10 (fun v8 hp3 => (by have hh := of_decide_eq_true hp3; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h11 (fun v8 hp3 => (optAll2 hp3 (fun v9 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))))⟩ else none
            | _ => none)
         | _ => none)
      | _ => none)
    <|> (match a1 with
      | (@«catch».CATCH_REF x l) =>
        (match ((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4)) with
         | some VAL =>
           (match expF (VAL) with
            | some (@comptype.«FUNC%->%» (@list.«%» _ «t*») (@list.«%» _ [])) =>
              if hc : ((wfB_idx (x)) && ((wfB_labelidx (l)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && (decide ((decide (((x).1) < List.length ((C).TAGS))) = true) && (decide (((((((C).TAGS)[((x).1)]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4)).isSome = true) && ((optB (((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4))) (fun v5 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t*»)) (@list.«%» (valtype) ([])))).isSome = true))) && ((optB (((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) >>= fun v3 => «$as_deftype» (v3)) >>= fun v4 => some (v4))) (fun v5 => (optB ((((@list.«%».ok? (valtype) («t*»)) >>= fun _ => (@list.«%».ok? (valtype) ([]))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t*»)) (@list.«%» (valtype) ([]))))) (fun v6 => expC (v5) (v6))))) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([@valtype.REF (none) (@heaptype.EXN)])))) >>= fun _ => some (@list.«%» (valtype) ((List.append («t*») ([@valtype.REF (none) (@heaptype.EXN)]))))).isSome = true) && ((optB (((@list.«%».ok? (valtype) ((List.append («t*») ([@valtype.REF (none) (@heaptype.EXN)])))) >>= fun _ => some (@list.«%» (valtype) ((List.append («t*») ([@valtype.REF (none) (@heaptype.EXN)])))))) (fun v8 => decide (((((C).LABELS)[((l).1)]?) >>= fun v7 => some (v7)).isSome = true))) && (optB (((@list.«%».ok? (valtype) ((List.append («t*») ([@valtype.REF (none) (@heaptype.EXN)])))) >>= fun _ => some (@list.«%» (valtype) ((List.append («t*») ([@valtype.REF (none) (@heaptype.EXN)])))))) (fun v8 => (optB (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v7 => some (v7))) (fun v9 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v8) (v9))))))))))))))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Catch_ok.catch_ref (C := C) (x := x) (l := l) («t*» := «t*») hC (wfB_idx_sound h1) (wfB_labelidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v5 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h7 (fun v5 hp2 => (optAll2 hp2 (fun v6 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h10 (fun v8 hp3 => (by have hh := of_decide_eq_true hp3; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h11 (fun v8 hp3 => (optAll2 hp3 (fun v9 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))))⟩ else none
            | _ => none)
         | _ => none)
      | _ => none)
    <|> (match a1 with
      | (@«catch».CATCH_ALL l) =>
        if hc : ((wfB_labelidx (l)) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => some (@list.«%» (valtype) ([]))).isSome = true) && ((optB (((@list.«%».ok? (valtype) ([])) >>= fun _ => some (@list.«%» (valtype) ([])))) (fun v2 => decide (((((C).LABELS)[((l).1)]?) >>= fun v1 => some (v1)).isSome = true))) && (optB (((@list.«%».ok? (valtype) ([])) >>= fun _ => some (@list.«%» (valtype) ([])))) (fun v2 => (optB (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v3 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v2) (v3))))))))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Catch_ok.catch_all (C := C) (l := l) hC (wfB_labelidx_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h4 (fun v2 hp2 => (by have hh := of_decide_eq_true hp2; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h5 (fun v2 hp2 => (optAll2 hp2 (fun v3 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))))⟩ else none
      | _ => none)
    <|> (match a1 with
      | (@«catch».CATCH_ALL_REF l) =>
        if hc : ((wfB_labelidx (l)) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype.EXN)])) >>= fun _ => some (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype.EXN)]))).isSome = true) && ((optB (((@list.«%».ok? (valtype) ([@valtype.REF (none) (@heaptype.EXN)])) >>= fun _ => some (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype.EXN)])))) (fun v2 => decide (((((C).LABELS)[((l).1)]?) >>= fun v1 => some (v1)).isSome = true))) && (optB (((@list.«%».ok? (valtype) ([@valtype.REF (none) (@heaptype.EXN)])) >>= fun _ => some (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype.EXN)])))) (fun v2 => (optB (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v3 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v2) (v3))))))))) = true then some ⟨(), by intro hC; obtain ⟨h1, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Catch_ok.catch_all_ref (C := C) (l := l) hC (wfB_labelidx_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h4 (fun v2 hp2 => (by have hh := of_decide_eq_true hp2; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h5 (fun v2 hp2 => (optAll2 hp2 (fun v3 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))))⟩ else none
      | _ => none)

def sol_Defaultable (a0 : valtype) : Option {o : Unit // Defaultable a0} :=
    (match a0 with
      | t =>
        if hc : ((wfB_valtype (t)) && decide (((«cdefault_» (t)) >>= fun v1 => some (decide (v1 ≠ none))) = some true)) = true then some ⟨(), by obtain ⟨h0, hr0⟩ := andT hc; have h1 := hr0; exact Defaultable.rule0 (t := t) (wfB_valtype_sound h0) (by have hh := of_decide_eq_true h1; simp only [«cdefault_».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _ => none)

def sol_Nondefaultable (a0 : valtype) : Option {o : Unit // Nondefaultable a0} :=
    (match a0 with
      | t =>
        if hc : ((wfB_valtype (t)) && decide (((«cdefault_» (t)) >>= fun v1 => some (decide (v1 = none))) = some true)) = true then some ⟨(), by obtain ⟨h0, hr0⟩ := andT hc; have h1 := hr0; exact Nondefaultable.rule0 (t := t) (wfB_valtype_sound h0) (by have hh := of_decide_eq_true h1; simp only [«cdefault_».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _ => none)

def sol_I_NOP_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.NOP o} :=
    (fun C stk t1h t2h => if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([])), by intro hC; have h0 := hc; exact Instr_ok.nop (C := C) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none)

def sol_I_NOP (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.NOP o} :=
    sol_I_NOP_0  C stk t1h t2h

def sol_I_UNREACHABLE_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.UNREACHABLE o} :=
    (fun C stk t1h t2h => let «t_1*» := t1h
    let «t_2*» := t2h
    if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»))))) (fun v3 => (sol_Instrtype_ok (C) (v3)).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.unreachable (C := C) («t_1*» := «t_1*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h3 (fun v2 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h4; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h5 (fun v3 hp2 => (isSomeP hp2 hC)))⟩ else none)

def sol_I_UNREACHABLE (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.UNREACHABLE o} :=
    sol_I_UNREACHABLE_0  C stk t1h t2h

def sol_I_DROP_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.DROP o} :=
    (fun C stk t1h t2h => (match topR stk 1 with
     | [t] =>
       if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([t])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_valtype (t)) && (sol_Valtype_ok fuelT (C) (t)).isSome)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([t])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.drop (C := C) (t := t) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_valtype_sound h2) (isSomeP h3 hC)⟩ else none
     | _ => none))

def sol_I_DROP (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.DROP o} :=
    sol_I_DROP_0  C stk t1h t2h

def sol_I_SELECT_0 : (f0 : Option (List (valtype))) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.SELECT f0) o} :=
    fun f0 => (match f0 with
      | (some [t]) =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([t, t, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([t]))).isSome = true) && ((wfB_valtype (t)) && (sol_Valtype_ok fuelT (C) (t)).isSome)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([t, t, @valtype.I32])) ([]) (@list.«%» (valtype) ([t])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.«select-expl» (C := C) (t := t) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_valtype_sound h2) (isSomeP h3 hC)⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_SELECT_1 : (f0 : Option (List (valtype))) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.SELECT f0) o} :=
    fun f0 => (match f0 with
      | none =>
        fun C stk t1h t2h =>
            let t := selT stk
            let t' := selT' (selT stk)
            let numtype' := numOf (selT' (selT stk))
            let vectype' := vectype.V128
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([t, t, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([t]))).isSome = true) && ((wfB_valtype (t)) && ((wfB_valtype (t')) && ((sol_Valtype_ok fuelT (C) (t)).isSome && (subV (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (t) (t') && decide (((decide (t' = numtype.to_valtype (numtype')) || decide (t' = vectype.to_valtype (vectype')))) = true)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([t, t, @valtype.I32])) ([]) (@list.«%» (valtype) ([t])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«select-impl» (C := C) (t := t) (t' := t') (numtype' := numtype') (vectype' := vectype') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_valtype_sound h2) (wfB_valtype_sound h3) (isSomeP h4 hC) (subV_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_SELECT (C : context) (f0 : Option (List (valtype))) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.SELECT f0) o} :=
    sol_I_SELECT_0 f0 C stk t1h t2h
    <|> sol_I_SELECT_1 f0 C stk t1h t2h

def sol_I_BR_0 : (f0 : labelidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR f0) o} :=
    fun f0 => (match f0 with
      | l =>
        fun C stk t1h t2h =>
            (match (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v4 => some ((match v4 with | list.«%» x0 => x0))) >>= fun v5 => some ((v5))) with
             | some «t*» =>
               let «t_1*» := t1h
               let «t_2*» := t2h
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») («t*»)))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((wfB_labelidx (l)) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t*»).all (fun v2 => (wfB_valtype (v2))) && ((«t_2*»).all (fun v3 => (wfB_valtype (v3))) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((((((C).LABELS)[((l).1)]?) >>= fun v4 => some ((match v4 with | list.«%» x0 => x0))) >>= fun v5 => some ((v5))) >>= fun v6 => some (decide (v6 = «t*»))) = some true) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»))))) (fun v7 => (sol_Instrtype_ok (C) (v7)).isSome)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») («t*»)))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; have h9 := hr7; exact Instr_ok.br (C := C) (l := l) («t_1*» := «t_1*») («t*» := «t*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_labelidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v3 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h9 (fun v7 hp2 => (isSomeP hp2 hC)))⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_BR (C : context) (f0 : labelidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR f0) o} :=
    sol_I_BR_0 f0 C stk t1h t2h

def sol_I_BR_IF_0 : (f0 : labelidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_IF f0) o} :=
    fun f0 => (match f0 with
      | l =>
        fun C stk t1h t2h =>
            (match (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v2 => some ((match v2 with | list.«%» x0 => x0))) >>= fun v3 => some ((v3))) with
             | some «t*» =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([@valtype.I32])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t*»))).isSome = true) && ((wfB_labelidx (l)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && decide (((((((C).LABELS)[((l).1)]?) >>= fun v2 => some ((match v2 with | list.«%» x0 => x0))) >>= fun v3 => some ((v3))) >>= fun v4 => some (decide (v4 = «t*»))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t*») ([@valtype.I32])))) ([]) (@list.«%» (valtype) («t*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.br_if (C := C) (l := l) («t*» := «t*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_labelidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_BR_IF (C : context) (f0 : labelidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_IF f0) o} :=
    sol_I_BR_IF_0 f0 C stk t1h t2h

def sol_I_BR_TABLE_0 : (f0 : List (labelidx)) → (f1 : labelidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_TABLE f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | «l*», l' =>
        fun C stk t1h t2h =>
            let «t*» := ((topR stk ((match ((((C).LABELS)[((match l' with | uN.«%» x0 => x0))]?) >>= fun v10 => some (v10)) with | some (@list.«%» _ ts) => ts.length | none => 0) + 1)).take (match ((((C).LABELS)[((match l' with | uN.«%» x0 => x0))]?) >>= fun v10 => some (v10)) with | some (@list.«%» _ ts) => ts.length | none => 0))
            let «t_1*» := t1h
            let «t_2*» := t2h
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») ((List.append («t*») ([@valtype.I32])))))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((«l*»).all (fun v1 => (wfB_labelidx (v1))) && ((wfB_labelidx (l')) && ((«t_1*»).all (fun v2 => (wfB_valtype (v2))) && ((«t*»).all (fun v3 => (wfB_valtype (v3))) && ((«t_2*»).all (fun v4 => (wfB_valtype (v4))) && ((zall1 ((«l*»)) (fun l => decide ((decide (((l).1) < List.length ((C).LABELS))) = true))) && ((zall1 ((«l*»)) (fun l => decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»))).isSome = true))) && ((zall1 ((«l*»)) (fun l => (optB (((@list.«%».ok? (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»)))) (fun v7 => decide (((((C).LABELS)[((l).1)]?) >>= fun v6 => some (v6)).isSome = true))))) && ((zall1 ((«l*»)) (fun l => (optB (((@list.«%».ok? (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»)))) (fun v7 => (optB (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6))) (fun v8 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v7) (v8))))))) && (decide ((decide (((l').1) < List.length ((C).LABELS))) = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»)))) (fun v11 => decide (((((C).LABELS)[((l').1)]?) >>= fun v10 => some (v10)).isSome = true))) && ((optB (((@list.«%».ok? (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»)))) (fun v11 => (optB (((((C).LABELS)[((match l' with | uN.«%» x0 => x0))]?) >>= fun v10 => some (v10))) (fun v12 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v11) (v12))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») ((List.append («t*») ([@valtype.I32])))))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») ((List.append («t*») ([@valtype.I32])))))) ([]) (@list.«%» (valtype) («t_2*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) ((List.append («t_1*») ((List.append («t*») ([@valtype.I32])))))) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») ((List.append («t*») ([@valtype.I32])))))) ([]) (@list.«%» (valtype) («t_2*»))))) (fun v13 => (sol_Instrtype_ok (C) (v13)).isSome))))))))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») ((List.append («t*») ([@valtype.I32])))))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; obtain ⟨h13, hr12⟩ := andT hr11; obtain ⟨h14, hr13⟩ := andT hr12; obtain ⟨h15, hr14⟩ := andT hr13; have h16 := hr14; exact Instr_ok.br_table (C := C) («l*» := «l*») (l' := l') («t_1*» := «t_1*») («t*» := «t*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_labelidx_sound hv2))) (wfB_labelidx_sound h3) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v3 hv2 => (wfB_valtype_sound hv2))) (allL2 h6 (fun v4 hv2 => (wfB_valtype_sound hv2))) (fun v5 hi l e0 => by have hq2 := zall1_sound h7 v5 l e0; (try simp only [] at hq2); exact (by have hh := of_decide_eq_true hq2; (try simp only [decide_to_cls] at hh ⊢); exact hh)) (fun v9 hi l e0 => by have hq2 := zall1_sound h8 v9 l e0; (try simp only [] at hq2); exact (by have hh := of_decide_eq_true hq2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)) (fun v9 hi l e0 => by have hq2 := zall1_sound h9 v9 l e0; (try simp only [] at hq2); exact (optAll2 hq2 (fun v7 hp3 => (by have hh := of_decide_eq_true hp3; (try simp only [decide_to_cls] at hh ⊢); exact hh)))) (fun v9 hi l e0 => by have hq3 := zall1_sound h10 v9 l e0; (try simp only [] at hq3); exact (optAll2 hq3 (fun v7 hp3 => (optAll2 hp3 (fun v8 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))))) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h12; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h13 (fun v11 hp3 => (by have hh := of_decide_eq_true hp3; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h14 (fun v11 hp3 => (optAll2 hp3 (fun v12 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3))))) (by have hh := of_decide_eq_true h15; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h16 (fun v13 hp3 => (isSomeP hp3 hC)))⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_BR_TABLE (C : context) (f0 : List (labelidx)) (f1 : labelidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_TABLE f0 f1) o} :=
    sol_I_BR_TABLE_0 f0 f1 C stk t1h t2h

def sol_I_BR_ON_NULL_0 : (f0 : labelidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_NULL f0) o} :=
    fun f0 => (match f0 with
      | l =>
        fun C stk t1h t2h =>
            (match (((((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) >>= fun v2 => some ((match v2 with | list.«%» x0 => x0))) >>= fun v3 => some ((v3))) with
             | some «t*» =>
               (match fitL (topR stk 1) [(refFit (some (some @null.NULL)) none)] with
                | [(@valtype.REF (some @null.NULL) ht)] =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([@valtype.REF (some (@null.NULL)) (ht)])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([@valtype.REF (none) (ht)]))))).isSome = true) && ((wfB_labelidx (l)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && ((wfB_heaptype (ht)) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((((((C).LABELS)[((l).1)]?) >>= fun v2 => some ((match v2 with | list.«%» x0 => x0))) >>= fun v3 => some ((v3))) >>= fun v4 => some (decide (v4 = «t*»))) = some true) && (sol_Heaptype_ok fuelT (C) (ht)).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t*») ([@valtype.REF (some (@null.NULL)) (ht)])))) ([]) (@list.«%» (valtype) ((List.append («t*») ([@valtype.REF (none) (ht)])))), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.br_on_null (C := C) (l := l) («t*» := «t*») (ht := ht) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_labelidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (wfB_heaptype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7 hC)⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_BR_ON_NULL (C : context) (f0 : labelidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_NULL f0) o} :=
    sol_I_BR_ON_NULL_0 f0 C stk t1h t2h

def sol_I_BR_ON_NON_NULL_0 : (f0 : labelidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_NON_NULL f0) o} :=
    fun f0 => (match f0 with
      | l =>
        fun C stk t1h t2h =>
            (match (((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) with
             | some (@list.«%» _ q1) =>
               (match unsnoc q1 with
                | some («t*», (@valtype.REF «o?7» ht)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([@valtype.REF (some (@null.NULL)) (ht)])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t*»))).isSome = true) && ((wfB_labelidx (l)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && ((wfB_heaptype (ht)) && (decide (((decide («o?7» = none) || decide («o?7» = some (@null.NULL)))) = true) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && decide (((((C).LABELS)[((l).1)]?) >>= fun v2 => (Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([@valtype.REF («o?7») (ht)])))) >>= fun _ => some (decide (v2 = @list.«%» (valtype) ((List.append («t*») ([@valtype.REF («o?7») (ht)])))))) = some true))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t*») ([@valtype.REF (some (@null.NULL)) (ht)])))) ([]) (@list.«%» (valtype) («t*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.br_on_non_null (C := C) (l := l) («t*» := «t*») (ht := ht) («o?7» := «o?7») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_labelidx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (wfB_heaptype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_BR_ON_NON_NULL (C : context) (f0 : labelidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_NON_NULL f0) o} :=
    sol_I_BR_ON_NON_NULL_0 f0 C stk t1h t2h

def sol_I_BR_ON_CAST_0 : (f0 : labelidx) → (f1 : reftype) → (f2 : reftype) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_CAST f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | l, rt_1, rt_2 =>
        fun C stk t1h t2h =>
            (match (((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) with
             | some (@list.«%» _ q1) =>
               (match unsnoc q1 with
                | some («t*», q2) =>
                  (match inv_reftype_to_valtype q2 with
                   | some rt =>
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([reftype.to_valtype (rt_1)])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([reftype.to_valtype («$diffrt» (rt_1) (rt_2))]))))).isSome = true) && ((wfB_labelidx (l)) && ((wfB_reftype (rt_1)) && ((wfB_reftype (rt_2)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && ((wfB_reftype (rt)) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((((C).LABELS)[((l).1)]?) >>= fun v2 => (Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([reftype.to_valtype (rt)])))) >>= fun _ => some (decide (v2 = @list.«%» (valtype) ((List.append («t*») ([reftype.to_valtype (rt)])))))) = some true) && ((sol_Reftype_ok fuelT (C) (rt_1)).isSome && ((sol_Reftype_ok fuelT (C) (rt_2)).isSome && (subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt_2) (rt_1) && subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt_2) (rt)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t*») ([reftype.to_valtype (rt_1)])))) ([]) (@list.«%» (valtype) ((List.append («t*») ([reftype.to_valtype («$diffrt» (rt_1) (rt_2))])))), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; have h12 := hr10; exact Instr_ok.br_on_cast (C := C) (l := l) (rt_1 := rt_1) (rt_2 := rt_2) («t*» := «t*») (rt := rt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_labelidx_sound h2) (wfB_reftype_sound h3) (wfB_reftype_sound h4) (allL2 h5 (fun v1 hv2 => (wfB_valtype_sound hv2))) (wfB_reftype_sound h6) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h9 hC) (isSomeP h10 hC) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h11) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h12)⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_BR_ON_CAST (C : context) (f0 : labelidx) (f1 : reftype) (f2 : reftype) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_CAST f0 f1 f2) o} :=
    sol_I_BR_ON_CAST_0 f0 f1 f2 C stk t1h t2h

def sol_I_BR_ON_CAST_FAIL_0 : (f0 : labelidx) → (f1 : reftype) → (f2 : reftype) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_CAST_FAIL f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | l, rt_1, rt_2 =>
        fun C stk t1h t2h =>
            (match (((C).LABELS)[((match l with | uN.«%» x0 => x0))]?) with
             | some (@list.«%» _ q1) =>
               (match unsnoc q1 with
                | some («t*», q2) =>
                  (match inv_reftype_to_valtype q2 with
                   | some rt =>
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([reftype.to_valtype (rt_1)])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([reftype.to_valtype (rt_2)]))))).isSome = true) && ((wfB_labelidx (l)) && ((wfB_reftype (rt_1)) && ((wfB_reftype (rt_2)) && ((«t*»).all (fun v1 => (wfB_valtype (v1))) && ((wfB_reftype (rt)) && (decide ((decide (((l).1) < List.length ((C).LABELS))) = true) && (decide (((((C).LABELS)[((l).1)]?) >>= fun v2 => (Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t*») ([reftype.to_valtype (rt)])))) >>= fun _ => some (decide (v2 = @list.«%» (valtype) ((List.append («t*») ([reftype.to_valtype (rt)])))))) = some true) && ((sol_Reftype_ok fuelT (C) (rt_1)).isSome && ((sol_Reftype_ok fuelT (C) (rt_2)).isSome && (subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt_2) (rt_1) && subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) («$diffrt» (rt_1) (rt_2)) (rt)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t*») ([reftype.to_valtype (rt_1)])))) ([]) (@list.«%» (valtype) ((List.append («t*») ([reftype.to_valtype (rt_2)])))), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; have h12 := hr10; exact Instr_ok.br_on_cast_fail (C := C) (l := l) (rt_1 := rt_1) (rt_2 := rt_2) («t*» := «t*») (rt := rt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_labelidx_sound h2) (wfB_reftype_sound h3) (wfB_reftype_sound h4) (allL2 h5 (fun v1 hv2 => (wfB_valtype_sound hv2))) (wfB_reftype_sound h6) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h9 hC) (isSomeP h10 hC) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h11) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h12)⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_BR_ON_CAST_FAIL (C : context) (f0 : labelidx) (f1 : reftype) (f2 : reftype) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BR_ON_CAST_FAIL f0 f1 f2) o} :=
    sol_I_BR_ON_CAST_FAIL_0 f0 f1 f2 C stk t1h t2h

def sol_I_CALL_0 : (f0 : funcidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CALL f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((wfB_idx (x)) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && (decide ((decide (((x).1) < List.length ((C).FUNCS))) = true) && (decide (((((C).FUNCS)[((x).1)]?) >>= fun v3 => some (v3)).isSome = true) && ((optB (((((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && (optB (((((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v5 => expC (v4) (v5)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.call (C := C) (x := x) («t_1*» := «t_1*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v4 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h8 (fun v4 hp2 => (optAll2 hp2 (fun v5 hp3 => (expC_sound hp3)))))⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_CALL (C : context) (f0 : funcidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.CALL f0) o} :=
    sol_I_CALL_0 f0 C stk t1h t2h

def sol_I_CALL_REF_0 : (f0 : typeuse) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CALL_REF f0) o} :=
    fun f0 => (match f0 with
      | (@typeuse._IDX x) =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x))])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((wfB_idx (x)) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v3 => some (v3)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && (optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v5 => expC (v4) (v5)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x))])))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.call_ref (C := C) (x := x) («t_1*» := «t_1*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v4 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h8 (fun v4 hp2 => (optAll2 hp2 (fun v5 hp3 => (expC_sound hp3)))))⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_CALL_REF (C : context) (f0 : typeuse) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.CALL_REF f0) o} :=
    sol_I_CALL_REF_0 f0 C stk t1h t2h

def sol_I_CALL_INDIRECT_0 : (f0 : tableidx) → (f1 : typeuse) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CALL_INDIRECT f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, (@typeuse._IDX y) =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               (match ((((C).TYPES)[((match y with | uN.«%» x0 => x0))]?) >>= fun v4 => some (v4)) with
                | some VAL =>
                  (match expF (VAL) with
                   | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») ([addrtype.to_valtype («at»)])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && ((wfB_limits (lim)) && ((wfB_reftype (rt)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && (decide (((((C).TABLES)[((x).1)]?) >>= fun v3 => some (decide (v3 = @tabletype.«%%%» («at») (lim) (rt)))) = some true) && (subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt) (@reftype.REF (some (@null.NULL)) (@heaptype.FUNC)) && (decide ((decide (((y).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((y).1)]?) >>= fun v4 => some (v4)).isSome = true) && ((optB (((((C).TYPES)[((match y with | uN.«%» x0 => x0))]?) >>= fun v4 => some (v4))) (fun v5 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && (optB (((((C).TYPES)[((match y with | uN.«%» x0 => x0))]?) >>= fun v4 => some (v4))) (fun v5 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v6 => expC (v5) (v6)))))))))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») ([addrtype.to_valtype («at»)])))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; obtain ⟨h13, hr12⟩ := andT hr11; have h14 := hr12; exact Instr_ok.call_indirect (C := C) (x := x) (y := y) («t_1*» := «t_1*») («at» := «at») («t_2*» := «t_2*») (lim := lim) (rt := rt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (allL2 h4 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v2 hv2 => (wfB_valtype_sound hv2))) (wfB_limits_sound h6) (wfB_reftype_sound h7) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h10) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h12; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h13 (fun v5 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h14 (fun v5 hp3 => (optAll2 hp3 (fun v6 hp3 => (expC_sound hp3)))))⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_CALL_INDIRECT (C : context) (f0 : tableidx) (f1 : typeuse) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.CALL_INDIRECT f0 f1) o} :=
    sol_I_CALL_INDIRECT_0 f0 f1 C stk t1h t2h

def sol_I_RETURN_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.RETURN o} :=
    (fun C stk t1h t2h => (match (C).RETURN with
     | (some (@list.«%» _ «t*»)) =>
       let «t_1*» := t1h
       let «t_2*» := t2h
       if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») («t*»)))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t*»).all (fun v2 => (wfB_valtype (v2))) && ((«t_2*»).all (fun v3 => (wfB_valtype (v3))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»))) >>= fun _ => some (decide ((C).RETURN = some (@list.«%» (valtype) («t*»))))) = some true) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»))))) (fun v4 => (sol_Instrtype_ok (C) (v4)).isSome)))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») («t*»)))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«return» (C := C) («t_1*» := «t_1*») («t*» := «t*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h3 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v3 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h5; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v4 hp2 => (isSomeP hp2 hC)))⟩ else none
     | _ => none))

def sol_I_RETURN (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.RETURN o} :=
    sol_I_RETURN_0  C stk t1h t2h

def sol_I_RETURN_CALL_0 : (f0 : funcidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RETURN_CALL f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
                  (match (C).RETURN with
                   | (some (@list.«%» _ «t'_2*»)) =>
                     let «t_3*» := t1h
                     let «t_4*» := t2h
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_3*») («t_1*»)))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_4*»))).isSome = true) && ((wfB_idx (x)) && ((«t_3*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_1*»).all (fun v2 => (wfB_valtype (v2))) && ((«t_4*»).all (fun v3 => (wfB_valtype (v3))) && ((«t_2*»).all (fun v4 => (wfB_valtype (v4))) && ((«t'_2*»).all (fun v5 => (wfB_valtype (v5))) && (decide ((decide (((x).1) < List.length ((C).FUNCS))) = true) && (decide (((((C).FUNCS)[((x).1)]?) >>= fun v6 => some (v6)).isSome = true) && ((optB (((((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6))) (fun v7 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && ((optB (((((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6))) (fun v7 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v8 => expC (v7) (v8))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t'_2*»))) >>= fun _ => some (decide ((C).RETURN = some (@list.«%» (valtype) («t'_2*»))))) = some true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v9 => decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t'_2*»)) >>= fun _ => some (@list.«%» (valtype) («t'_2*»))).isSome = true))) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v9 => (optB (((@list.«%».ok? (valtype) («t'_2*»)) >>= fun _ => some (@list.«%» (valtype) («t'_2*»)))) (fun v10 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v9) (v10))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_3*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_4*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_3*»)) ([]) (@list.«%» (valtype) («t_4*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_3*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_4*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_3*»)) ([]) (@list.«%» (valtype) («t_4*»))))) (fun v11 => (sol_Instrtype_ok (C) (v11)).isSome)))))))))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_3*») («t_1*»)))) ([]) (@list.«%» (valtype) («t_4*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; obtain ⟨h13, hr12⟩ := andT hr11; obtain ⟨h14, hr13⟩ := andT hr12; obtain ⟨h15, hr14⟩ := andT hr13; obtain ⟨h16, hr15⟩ := andT hr14; have h17 := hr15; exact Instr_ok.return_call (C := C) (x := x) («t_3*» := «t_3*») («t_1*» := «t_1*») («t_4*» := «t_4*») («t_2*» := «t_2*») («t'_2*» := «t'_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v3 hv2 => (wfB_valtype_sound hv2))) (allL2 h6 (fun v4 hv2 => (wfB_valtype_sound hv2))) (allL2 h7 (fun v5 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h10 (fun v7 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h11 (fun v7 hp3 => (optAll2 hp3 (fun v8 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h12; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h13; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h14 (fun v9 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h15 (fun v9 hp3 => (optAll2 hp3 (fun v10 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3))))) (by have hh := of_decide_eq_true h16; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h17 (fun v11 hp3 => (isSomeP hp3 hC)))⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_RETURN_CALL (C : context) (f0 : funcidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.RETURN_CALL f0) o} :=
    sol_I_RETURN_CALL_0 f0 C stk t1h t2h

def sol_I_RETURN_CALL_REF_0 : (f0 : typeuse) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RETURN_CALL_REF f0) o} :=
    fun f0 => (match f0 with
      | (@typeuse._IDX x) =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
                  (match (C).RETURN with
                   | (some (@list.«%» _ «t'_2*»)) =>
                     let «t_3*» := t1h
                     let «t_4*» := t2h
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_3*») ((List.append («t_1*») ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x))])))))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_4*»))).isSome = true) && ((wfB_idx (x)) && ((«t_3*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_1*»).all (fun v2 => (wfB_valtype (v2))) && ((«t_4*»).all (fun v3 => (wfB_valtype (v3))) && ((«t_2*»).all (fun v4 => (wfB_valtype (v4))) && ((«t'_2*»).all (fun v5 => (wfB_valtype (v5))) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v6 => some (v6)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6))) (fun v7 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v6 => some (v6))) (fun v7 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v8 => expC (v7) (v8))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t'_2*»))) >>= fun _ => some (decide ((C).RETURN = some (@list.«%» (valtype) («t'_2*»))))) = some true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v9 => decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t'_2*»)) >>= fun _ => some (@list.«%» (valtype) («t'_2*»))).isSome = true))) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v9 => (optB (((@list.«%».ok? (valtype) («t'_2*»)) >>= fun _ => some (@list.«%» (valtype) («t'_2*»)))) (fun v10 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v9) (v10))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_3*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_4*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_3*»)) ([]) (@list.«%» (valtype) («t_4*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_3*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_4*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_3*»)) ([]) (@list.«%» (valtype) («t_4*»))))) (fun v11 => (sol_Instrtype_ok (C) (v11)).isSome)))))))))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_3*») ((List.append («t_1*») ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x))])))))) ([]) (@list.«%» (valtype) («t_4*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; obtain ⟨h13, hr12⟩ := andT hr11; obtain ⟨h14, hr13⟩ := andT hr12; obtain ⟨h15, hr14⟩ := andT hr13; obtain ⟨h16, hr15⟩ := andT hr14; have h17 := hr15; exact Instr_ok.return_call_ref (C := C) (x := x) («t_3*» := «t_3*») («t_1*» := «t_1*») («t_4*» := «t_4*») («t_2*» := «t_2*») («t'_2*» := «t'_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v3 hv2 => (wfB_valtype_sound hv2))) (allL2 h6 (fun v4 hv2 => (wfB_valtype_sound hv2))) (allL2 h7 (fun v5 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h10 (fun v7 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h11 (fun v7 hp3 => (optAll2 hp3 (fun v8 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h12; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h13; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h14 (fun v9 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h15 (fun v9 hp3 => (optAll2 hp3 (fun v10 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3))))) (by have hh := of_decide_eq_true h16; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h17 (fun v11 hp3 => (isSomeP hp3 hC)))⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_RETURN_CALL_REF (C : context) (f0 : typeuse) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.RETURN_CALL_REF f0) o} :=
    sol_I_RETURN_CALL_REF_0 f0 C stk t1h t2h

def sol_I_RETURN_CALL_INDIRECT_0 : (f0 : tableidx) → (f1 : typeuse) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RETURN_CALL_INDIRECT f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, (@typeuse._IDX y) =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               (match ((((C).TYPES)[((match y with | uN.«%» x0 => x0))]?) >>= fun v7 => some (v7)) with
                | some VAL =>
                  (match expF (VAL) with
                   | some (@comptype.«FUNC%->%» (@list.«%» _ «t_1*») (@list.«%» _ «t_2*»)) =>
                     (match (C).RETURN with
                      | (some (@list.«%» _ «t'_2*»)) =>
                        let «t_3*» := t1h
                        let «t_4*» := t2h
                        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_3*») ((List.append («t_1*») ([addrtype.to_valtype («at»)])))))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_4*»))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((«t_3*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_1*»).all (fun v2 => (wfB_valtype (v2))) && ((«t_4*»).all (fun v3 => (wfB_valtype (v3))) && ((wfB_limits (lim)) && ((wfB_reftype (rt)) && ((«t_2*»).all (fun v4 => (wfB_valtype (v4))) && ((«t'_2*»).all (fun v5 => (wfB_valtype (v5))) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && (decide (((((C).TABLES)[((x).1)]?) >>= fun v6 => some (decide (v6 = @tabletype.«%%%» («at») (lim) (rt)))) = some true) && (subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt) (@reftype.REF (some (@null.NULL)) (@heaptype.FUNC)) && (decide ((decide (((y).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((y).1)]?) >>= fun v7 => some (v7)).isSome = true) && ((optB (((((C).TYPES)[((match y with | uN.«%» x0 => x0))]?) >>= fun v7 => some (v7))) (fun v8 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))).isSome = true))) && ((optB (((((C).TYPES)[((match y with | uN.«%» x0 => x0))]?) >>= fun v7 => some (v7))) (fun v8 => (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»))))) (fun v9 => expC (v8) (v9))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t'_2*»))) >>= fun _ => some (decide ((C).RETURN = some (@list.«%» (valtype) («t'_2*»))))) = some true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»))).isSome = true) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v10 => decide (((Jeongbon.Decode.okc_list___ok_ (valtype) («t'_2*»)) >>= fun _ => some (@list.«%» (valtype) («t'_2*»))).isSome = true))) && ((optB (((@list.«%».ok? (valtype) («t_2*»)) >>= fun _ => some (@list.«%» (valtype) («t_2*»)))) (fun v10 => (optB (((@list.«%».ok? (valtype) («t'_2*»)) >>= fun _ => some (@list.«%» (valtype) («t'_2*»)))) (fun v11 => subRTr (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v10) (v11))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_3*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_4*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_3*»)) ([]) (@list.«%» (valtype) («t_4*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_3*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_4*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_3*»)) ([]) (@list.«%» (valtype) («t_4*»))))) (fun v12 => (sol_Instrtype_ok (C) (v12)).isSome)))))))))))))))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_3*») ((List.append («t_1*») ([addrtype.to_valtype («at»)])))))) ([]) (@list.«%» (valtype) («t_4*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; obtain ⟨h12, hr11⟩ := andT hr10; obtain ⟨h13, hr12⟩ := andT hr11; obtain ⟨h14, hr13⟩ := andT hr12; obtain ⟨h15, hr14⟩ := andT hr13; obtain ⟨h16, hr15⟩ := andT hr14; obtain ⟨h17, hr16⟩ := andT hr15; obtain ⟨h18, hr17⟩ := andT hr16; obtain ⟨h19, hr18⟩ := andT hr17; obtain ⟨h20, hr19⟩ := andT hr18; obtain ⟨h21, hr20⟩ := andT hr19; obtain ⟨h22, hr21⟩ := andT hr20; have h23 := hr21; exact Instr_ok.return_call_indirect (C := C) (x := x) (y := y) («t_3*» := «t_3*») («t_1*» := «t_1*») («at» := «at») («t_4*» := «t_4*») (lim := lim) (rt := rt) («t_2*» := «t_2*») («t'_2*» := «t'_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (allL2 h4 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h6 (fun v3 hv2 => (wfB_valtype_sound hv2))) (wfB_limits_sound h7) (wfB_reftype_sound h8) (allL2 h9 (fun v4 hv2 => (wfB_valtype_sound hv2))) (allL2 h10 (fun v5 hv3 => (wfB_valtype_sound hv3))) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h12; (try simp only [decide_to_cls] at hh ⊢); exact hh) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h13) (by have hh := of_decide_eq_true h14; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h15; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h16 (fun v8 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h17 (fun v8 hp3 => (optAll2 hp3 (fun v9 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h18; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h19; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h20 (fun v10 hp3 => (by have hh := of_decide_eq_true hp3; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h21 (fun v10 hp3 => (optAll2 hp3 (fun v11 hp3 => (subRTr_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3))))) (by have hh := of_decide_eq_true h22; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h23 (fun v12 hp3 => (isSomeP hp3 hC)))⟩ else none
                      | _ => none)
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_RETURN_CALL_INDIRECT (C : context) (f0 : tableidx) (f1 : typeuse) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.RETURN_CALL_INDIRECT f0 f1) o} :=
    sol_I_RETURN_CALL_INDIRECT_0 f0 f1 C stk t1h t2h

def sol_I_THROW_0 : (f0 : tagidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.THROW f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v4 => some (v4)) >>= fun v5 => «$as_deftype» (v5)) >>= fun v6 => some (v6)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.«FUNC%->%» (@list.«%» _ «t*») (@list.«%» _ [])) =>
                  let «t_1*» := t1h
                  let «t_2*» := t2h
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») («t*»)))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((wfB_idx (x)) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t*»).all (fun v2 => (wfB_valtype (v2))) && ((«t_2*»).all (fun v3 => (wfB_valtype (v3))) && (decide ((decide (((x).1) < List.length ((C).TAGS))) = true) && (decide (((((((C).TAGS)[((x).1)]?) >>= fun v4 => some (v4)) >>= fun v5 => «$as_deftype» (v5)) >>= fun v6 => some (v6)).isSome = true) && ((optB (((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v4 => some (v4)) >>= fun v5 => «$as_deftype» (v5)) >>= fun v6 => some (v6))) (fun v7 => decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t*»)) (@list.«%» (valtype) ([])))).isSome = true))) && ((optB (((((((C).TAGS)[((match x with | uN.«%» x0 => x0))]?) >>= fun v4 => some (v4)) >>= fun v5 => «$as_deftype» (v5)) >>= fun v6 => some (v6))) (fun v7 => (optB ((((@list.«%».ok? (valtype) («t*»)) >>= fun _ => (@list.«%».ok? (valtype) ([]))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t*»)) (@list.«%» (valtype) ([]))))) (fun v8 => expC (v7) (v8))))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»))))) (fun v9 => (sol_Instrtype_ok (C) (v9)).isSome)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») («t*»)))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.throw (C := C) (x := x) («t_1*» := «t_1*») («t*» := «t*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h4 (fun v2 hv2 => (wfB_valtype_sound hv2))) (allL2 h5 (fun v3 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun v7 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h9 (fun v7 hp2 => (optAll2 hp2 (fun v8 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h10; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h11 (fun v9 hp3 => (isSomeP hp3 hC)))⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_THROW (C : context) (f0 : tagidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.THROW f0) o} :=
    sol_I_THROW_0 f0 C stk t1h t2h

def sol_I_THROW_REF_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.THROW_REF o} :=
    (fun C stk t1h t2h => let «t_1*» := t1h
    let «t_2*» := t2h
    if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ((List.append («t_1*») ([@valtype.REF (some (@null.NULL)) (@heaptype.EXN)])))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))).isSome = true) && ((«t_1*»).all (fun v1 => (wfB_valtype (v1))) && ((«t_2*»).all (fun v2 => (wfB_valtype (v2))) && (decide ((((Jeongbon.Decode.okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»)))).isSome = true) && (optB ((((@list.«%».ok? (valtype) («t_1*»)) >>= fun _ => (@list.«%».ok? (valtype) («t_2*»))) >>= fun _ => some (@instrtype.«%->_%%» (@list.«%» (valtype) («t_1*»)) ([]) (@list.«%» (valtype) («t_2*»))))) (fun v3 => (sol_Instrtype_ok (C) (v3)).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ((List.append («t_1*») ([@valtype.REF (some (@null.NULL)) (@heaptype.EXN)])))) ([]) (@list.«%» (valtype) («t_2*»)), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.throw_ref (C := C) («t_1*» := «t_1*») («t_2*» := «t_2*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (allL2 h2 (fun v1 hv2 => (wfB_valtype_sound hv2))) (allL2 h3 (fun v2 hv2 => (wfB_valtype_sound hv2))) (by have hh := of_decide_eq_true h4; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h5 (fun v3 hp2 => (isSomeP hp2 hC)))⟩ else none)

def sol_I_THROW_REF (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.THROW_REF o} :=
    sol_I_THROW_REF_0  C stk t1h t2h

def sol_I_REF_NULL_0 : (f0 : heaptype) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.NULL» f0) o} :=
    fun f0 => (match f0 with
      | ht =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (ht)]))).isSome = true) && ((wfB_heaptype (ht)) && (sol_Heaptype_ok fuelT (C) (ht)).isSome)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (ht)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.«ref.null» (C := C) (ht := ht) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_heaptype_sound h2) (isSomeP h3 hC)⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_REF_NULL (C : context) (f0 : heaptype) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.NULL» f0) o} :=
    sol_I_REF_NULL_0 f0 C stk t1h t2h

def sol_I_REF_FUNC_0 : (f0 : funcidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.FUNC» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).FUNCS)[((match x with | uN.«%» x0 => x0))]?) with
             | some dt =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (deftype.to_heaptype (dt))]))).isSome = true) && ((wfB_idx (x)) && ((wfB_deftype (dt)) && (decide ((decide (((x).1) < List.length ((C).FUNCS))) = true) && (decide (((((C).FUNCS)[((x).1)]?) >>= fun v1 => some (decide (v1 = dt))) = some true) && (decide ((decide (List.length ((C).REFS) > (0 : Nat))) = true) && decide ((decide (x ∈ (C).REFS)) = true))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (deftype.to_heaptype (dt))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«ref.func» (C := C) (x := x) (dt := dt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_deftype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_REF_FUNC (C : context) (f0 : funcidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.FUNC» f0) o} :=
    sol_I_REF_FUNC_0 f0 C stk t1h t2h

def sol_I_REF_I31_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.I31» o} :=
    (fun C stk t1h t2h => if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype.I31)]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype.I31)])), by intro hC; have h0 := hc; exact Instr_ok.«ref.i31» (C := C) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none)

def sol_I_REF_I31 (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.I31» o} :=
    sol_I_REF_I31_0  C stk t1h t2h

def sol_I_REF_IS_NULL_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.IS_NULL» o} :=
    (fun C stk t1h t2h => (match fitL (topR stk 1) [(refFit (some (some @null.NULL)) none)] with
     | [(@valtype.REF (some @null.NULL) ht)] =>
       if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (ht)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) && ((wfB_heaptype (ht)) && (sol_Heaptype_ok fuelT (C) (ht)).isSome)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (ht)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.«ref.is_null» (C := C) (ht := ht) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_heaptype_sound h2) (isSomeP h3 hC)⟩ else none
     | _ => none))

def sol_I_REF_IS_NULL (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.IS_NULL» o} :=
    sol_I_REF_IS_NULL_0  C stk t1h t2h

def sol_I_REF_AS_NON_NULL_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.AS_NON_NULL» o} :=
    (fun C stk t1h t2h => (match fitL (topR stk 1) [(refFit (some (some @null.NULL)) none)] with
     | [(@valtype.REF (some @null.NULL) ht)] =>
       if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (ht)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (ht)]))).isSome = true) && ((wfB_heaptype (ht)) && (sol_Heaptype_ok fuelT (C) (ht)).isSome)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (ht)])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (ht)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.«ref.as_non_null» (C := C) (ht := ht) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_heaptype_sound h2) (isSomeP h3 hC)⟩ else none
     | _ => none))

def sol_I_REF_AS_NON_NULL (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.AS_NON_NULL» o} :=
    sol_I_REF_AS_NON_NULL_0  C stk t1h t2h

def sol_I_REF_EQ_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.EQ» o} :=
    (fun C stk t1h t2h => if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype.EQ), @valtype.REF (some (@null.NULL)) (@heaptype.EQ)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype.EQ), @valtype.REF (some (@null.NULL)) (@heaptype.EQ)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.«ref.eq» (C := C) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none)

def sol_I_REF_EQ (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«REF.EQ» o} :=
    sol_I_REF_EQ_0  C stk t1h t2h

def sol_I_REF_TEST_0 : (f0 : reftype) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.TEST» f0) o} :=
    fun f0 => (match f0 with
      | rt =>
        fun C stk t1h t2h =>
            (match topR stk 1 with
             | [q1] =>
               (firstSome ((inv_reftype_to_valtype q1).toList ++ topRefs) (fun rt' =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([reftype.to_valtype (rt')])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) && ((wfB_reftype (rt)) && ((wfB_reftype (rt')) && ((sol_Reftype_ok fuelT (C) (rt)).isSome && ((sol_Reftype_ok fuelT (C) (rt')).isSome && subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt) (rt')))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([reftype.to_valtype (rt')])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«ref.test» (C := C) (rt := rt) (rt' := rt') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_reftype_sound h2) (wfB_reftype_sound h3) (isSomeP h4 hC) (isSomeP h5 hC) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h6)⟩ else none))
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_REF_TEST (C : context) (f0 : reftype) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.TEST» f0) o} :=
    sol_I_REF_TEST_0 f0 C stk t1h t2h

def sol_I_REF_CAST_0 : (f0 : reftype) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.CAST» f0) o} :=
    fun f0 => (match f0 with
      | rt =>
        fun C stk t1h t2h =>
            (match topR stk 1 with
             | [q1] =>
               (firstSome ((inv_reftype_to_valtype q1).toList ++ topRefs) (fun rt' =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([reftype.to_valtype (rt')])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([reftype.to_valtype (rt)]))).isSome = true) && ((wfB_reftype (rt)) && ((wfB_reftype (rt')) && ((sol_Reftype_ok fuelT (C) (rt)).isSome && ((sol_Reftype_ok fuelT (C) (rt')).isSome && subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt) (rt')))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([reftype.to_valtype (rt')])) ([]) (@list.«%» (valtype) ([reftype.to_valtype (rt)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«ref.cast» (C := C) (rt := rt) (rt' := rt') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_reftype_sound h2) (wfB_reftype_sound h3) (isSomeP h4 hC) (isSomeP h5 hC) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h6)⟩ else none))
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_REF_CAST (C : context) (f0 : reftype) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«REF.CAST» f0) o} :=
    sol_I_REF_CAST_0 f0 C stk t1h t2h

def sol_I_I31_GET_0 : (f0 : sx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«I31.GET» f0) o} :=
    fun f0 => (match f0 with
      | sx' =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype.I31)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype.I31)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.«i31.get» (C := C) (sx' := sx') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_I31_GET (C : context) (f0 : sx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«I31.GET» f0) o} :=
    sol_I_I31_GET_0 f0 C stk t1h t2h

def sol_I_STRUCT_NEW_0 : (f0 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.NEW» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            let «mut?*» := stMuts C x
            let «zt*» := stZts C x
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) (List.map (fun zt => «$unpack» (zt)) («zt*»))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((«zt*»).all (fun v1 => (wfB_storagetype (v1))) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v2 => some (v2)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v8 => decide (((((((zipMapM2 (fun «mut?» zt => some (@fieldtype.«%%» («mut?») (zt))) («mut?*») («zt*»)) >>= fun v3 => some (v3)) >>= fun v4 => (Jeongbon.Decode.okc_list___ok_ (fieldtype) (v4)) >>= fun _ => some (@list.«%» (fieldtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => some (@comptype.STRUCT (v6))) >>= fun v7 => some (v7)).isSome = true))) && (optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v8 => (optB (((((((zipMapM2 (fun «mut?» zt => some (@fieldtype.«%%» («mut?») (zt))) («mut?*») («zt*»)) >>= fun v3 => some (v3)) >>= fun v4 => (@list.«%».ok? (fieldtype) (v4)) >>= fun _ => some (@list.«%» (fieldtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => some (@comptype.STRUCT (v6))) >>= fun v7 => some (v7))) (fun v9 => expC (v8) (v9))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) (List.map (fun zt => «$unpack» (zt)) («zt*»))) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«struct.new» (C := C) (x := x) («zt*» := «zt*») («mut?*» := «mut?*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_storagetype_sound hv2))) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v8 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h7 (fun v8 hp2 => (optAll2 hp2 (fun v9 hp3 => (expC_sound hp3)))))⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_STRUCT_NEW (C : context) (f0 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.NEW» f0) o} :=
    sol_I_STRUCT_NEW_0 f0 C stk t1h t2h

def sol_I_STRUCT_NEW_DEFAULT_0 : (f0 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.NEW_DEFAULT» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            let «mut?*» := stMuts C x
            let «zt*» := stZts C x
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((«zt*»).all (fun v1 => (wfB_storagetype (v1))) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v2 => some (v2)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v8 => decide (((((((zipMapM2 (fun «mut?» zt => some (@fieldtype.«%%» («mut?») (zt))) («mut?*») («zt*»)) >>= fun v3 => some (v3)) >>= fun v4 => (Jeongbon.Decode.okc_list___ok_ (fieldtype) (v4)) >>= fun _ => some (@list.«%» (fieldtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => some (@comptype.STRUCT (v6))) >>= fun v7 => some (v7)).isSome = true))) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v8 => (optB (((((((zipMapM2 (fun «mut?» zt => some (@fieldtype.«%%» («mut?») (zt))) («mut?*») («zt*»)) >>= fun v3 => some (v3)) >>= fun v4 => (@list.«%».ok? (fieldtype) (v4)) >>= fun _ => some (@list.«%» (fieldtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => some (@comptype.STRUCT (v6))) >>= fun v7 => some (v7))) (fun v9 => expC (v8) (v9))))) && (zall1 ((«zt*»)) (fun zt => (sol_Defaultable («$unpack» (zt))).isSome))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«struct.new_default» (C := C) (x := x) («mut?*» := «mut?*») («zt*» := «zt*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (allL2 h3 (fun v1 hv2 => (wfB_storagetype_sound hv2))) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v8 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h7 (fun v8 hp2 => (optAll2 hp2 (fun v9 hp3 => (expC_sound hp3))))) (fun v10 hi zt e0 => by have hq2 := zall1_sound h8 v10 zt e0; (try simp only [] at hq2); exact (isSomeP hq2))⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_STRUCT_NEW_DEFAULT (C : context) (f0 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.NEW_DEFAULT» f0) o} :=
    sol_I_STRUCT_NEW_DEFAULT_0 f0 C stk t1h t2h

def sol_I_STRUCT_GET_0 : (f0 : Option (sx)) → (f1 : typeidx) → (f2 : fieldidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.GET» f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | «sx?», x, i =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.STRUCT (@list.«%» _ «ft*»)) =>
                  (match ((«ft*»)[((match i with | uN.«%» x0 => x0))]?) with
                   | some (@fieldtype.«%%» «mut?» zt) =>
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x))])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([«$unpack» (zt)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_fieldidx (i)) && ((wfB_storagetype (zt)) && ((«ft*»).all (fun v1 => (wfB_fieldtype (v1))) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v2 => some (v2)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v3 => decide ((((Jeongbon.Decode.okc_list___ok_ (fieldtype) («ft*»))) >>= fun _ => some (@comptype.STRUCT (@list.«%» (fieldtype) («ft*»)))).isSome = true))) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v3 => (optB ((((@list.«%».ok? (fieldtype) («ft*»))) >>= fun _ => some (@comptype.STRUCT (@list.«%» (fieldtype) («ft*»))))) (fun v4 => expC (v3) (v4))))) && (decide ((decide (((i).1) < List.length («ft*»))) = true) && (decide ((((«ft*»)[((i).1)]?) >>= fun v5 => some (decide (v5 = @fieldtype.«%%» («mut?») (zt)))) = some true) && decide ((decide (decide («sx?» ≠ none) = «cis_packtype» (zt))) = true)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x))])) ([]) (@list.«%» (valtype) ([«$unpack» (zt)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; have h12 := hr10; exact Instr_ok.«struct.get» (C := C) («sx?» := «sx?») (x := x) (i := i) (zt := zt) («ft*» := «ft*») («mut?» := «mut?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_fieldidx_sound h3) (wfB_storagetype_sound h4) (allL2 h5 (fun v1 hv2 => (wfB_fieldtype_sound hv2))) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun v3 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h9 (fun v3 hp2 => (optAll2 hp2 (fun v4 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h12; simp only [«cis_packtype».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_STRUCT_GET (C : context) (f0 : Option (sx)) (f1 : typeidx) (f2 : fieldidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.GET» f0 f1 f2) o} :=
    sol_I_STRUCT_GET_0 f0 f1 f2 C stk t1h t2h

def sol_I_STRUCT_SET_0 : (f0 : typeidx) → (f1 : fieldidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.SET» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, i =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.STRUCT (@list.«%» _ «ft*»)) =>
                  (match ((«ft*»)[((match i with | uN.«%» x0 => x0))]?) with
                   | some (@fieldtype.«%%» (some @«mut».MUT) zt) =>
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), «$unpack» (zt)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_fieldidx (i)) && ((wfB_storagetype (zt)) && ((«ft*»).all (fun v1 => (wfB_fieldtype (v1))) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v2 => some (v2)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v3 => decide ((((Jeongbon.Decode.okc_list___ok_ (fieldtype) («ft*»))) >>= fun _ => some (@comptype.STRUCT (@list.«%» (fieldtype) («ft*»)))).isSome = true))) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v2 => some (v2))) (fun v3 => (optB ((((@list.«%».ok? (fieldtype) («ft*»))) >>= fun _ => some (@comptype.STRUCT (@list.«%» (fieldtype) («ft*»))))) (fun v4 => expC (v3) (v4))))) && (decide ((decide (((i).1) < List.length («ft*»))) = true) && decide ((((«ft*»)[((i).1)]?) >>= fun v5 => some (decide (v5 = @fieldtype.«%%» (some (@«mut».MUT)) (zt)))) = some true))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), «$unpack» (zt)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.«struct.set» (C := C) (x := x) (i := i) (zt := zt) («ft*» := «ft*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_fieldidx_sound h3) (wfB_storagetype_sound h4) (allL2 h5 (fun v1 hv2 => (wfB_fieldtype_sound hv2))) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun v3 hp2 => (by have hh := of_decide_eq_true hp2; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (optAll2 h9 (fun v3 hp2 => (optAll2 hp2 (fun v4 hp3 => (expC_sound hp3))))) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_STRUCT_SET (C : context) (f0 : typeidx) (f1 : fieldidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«STRUCT.SET» f0 f1) o} :=
    sol_I_STRUCT_SET_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_NEW_0 : (f0 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([«$unpack» (zt), @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && (optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (zt)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([«$unpack» (zt), @valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«array.new» (C := C) (x := x) (zt := zt) («mut?» := «mut?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_storagetype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v2 hp2 => (expC_sound hp2)))⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_ARRAY_NEW (C : context) (f0 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW» f0) o} :=
    sol_I_ARRAY_NEW_0 f0 C stk t1h t2h

def sol_I_ARRAY_NEW_DEFAULT_0 : (f0 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_DEFAULT» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (zt))))) && (sol_Defaultable («$unpack» (zt))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«array.new_default» (C := C) (x := x) («mut?» := «mut?») (zt := zt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_storagetype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v2 hp2 => (expC_sound hp2))) (isSomeP h7)⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_ARRAY_NEW_DEFAULT (C : context) (f0 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_DEFAULT» f0) o} :=
    sol_I_ARRAY_NEW_DEFAULT_0 f0 C stk t1h t2h

def sol_I_ARRAY_NEW_FIXED_0 : (f0 : typeidx) → (f1 : u32) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_FIXED» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, (@uN.«%» _ n') =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_uN___ok_ ((32 : Nat)) (n'))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) (List.replicate (n') («$unpack» (zt)))) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && (optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (zt))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) (List.replicate (n') («$unpack» (zt)))) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«array.new_fixed» (C := C) (x := x) (n' := n') (zt := zt) («mut?» := «mut?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_uN___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_storagetype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v2 hp2 => (expC_sound hp2)))⟩ else none
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_NEW_FIXED (C : context) (f0 : typeidx) (f1 : u32) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_FIXED» f0 f1) o} :=
    sol_I_ARRAY_NEW_FIXED_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_NEW_ELEM_0 : (f0 : typeidx) → (f1 : elemidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_ELEM» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, y =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» q1)) =>
                  (match inv_reftype_to_storagetype q1 with
                   | some rt =>
                     if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((wfB_reftype (rt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (reftype.to_storagetype (rt)))))) && (decide ((decide (((y).1) < List.length ((C).ELEMS))) = true) && (decide (((((C).ELEMS)[((y).1)]?) >>= fun v3 => some (v3)).isSome = true) && (optB (((((C).ELEMS)[((match y with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v4) (rt)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; have h10 := hr8; exact Instr_ok.«array.new_elem» (C := C) (x := x) (y := y) («mut?» := «mut?») (rt := rt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_reftype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v2 hp2 => (expC_sound hp2))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h10 (fun v4 hp3 => (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_NEW_ELEM (C : context) (f0 : typeidx) (f1 : elemidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_ELEM» f0 f1) o} :=
    sol_I_ARRAY_NEW_ELEM_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_NEW_DATA_0 : (f0 : typeidx) → (f1 : dataidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_DATA» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, y =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» zt)) =>
                  let numtype' := (match inv_numtype_to_valtype («$unpack» (zt)) with | some w => w | none => @numtype.I32)
                  let vectype' := (match inv_vectype_to_valtype («$unpack» (zt)) with | some w => w | none => @vectype.V128)
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))]))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (zt))))) && (decide (((decide («$unpack» (zt) = numtype.to_valtype (numtype')) || decide («$unpack» (zt) = vectype.to_valtype (vectype')))) = true) && (decide ((decide (((y).1) < List.length ((C).DATAS))) = true) && decide (((((C).DATAS)[((y).1)]?) >>= fun v3 => some (decide (v3 = @datatype.OK))) = some true)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.REF (none) (@heaptype._IDX (x))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; have h10 := hr8; exact Instr_ok.«array.new_data» (C := C) (x := x) (y := y) («mut?» := «mut?») (zt := zt) (numtype' := numtype') (vectype' := vectype') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_storagetype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v2 hp2 => (expC_sound hp2))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_NEW_DATA (C : context) (f0 : typeidx) (f1 : dataidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.NEW_DATA» f0 f1) o} :=
    sol_I_ARRAY_NEW_DATA_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_GET_0 : (f0 : Option (sx)) → (f1 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.GET» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | «sx?», x =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([«$unpack» (zt)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (zt))))) && decide ((decide (decide («sx?» ≠ none) = «cis_packtype» (zt))) = true))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32])) ([]) (@list.«%» (valtype) ([«$unpack» (zt)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«array.get» (C := C) («sx?» := «sx?») (x := x) (zt := zt) («mut?» := «mut?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_storagetype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v2 hp2 => (expC_sound hp2))) (by have hh := of_decide_eq_true h7; simp only [«cis_packtype».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_GET (C : context) (f0 : Option (sx)) (f1 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.GET» f0 f1) o} :=
    sol_I_ARRAY_GET_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_SET_0 : (f0 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.SET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» (some @«mut».MUT) zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, «$unpack» (zt)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && (optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» (some (@«mut».MUT)) (zt)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, «$unpack» (zt)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«array.set» (C := C) (x := x) (zt := zt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_storagetype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v2 hp2 => (expC_sound hp2)))⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_ARRAY_SET (C : context) (f0 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.SET» f0) o} :=
    sol_I_ARRAY_SET_0 f0 C stk t1h t2h

def sol_I_ARRAY_LEN_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«ARRAY.LEN» o} :=
    (fun C stk t1h t2h => if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype.ARRAY)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype.ARRAY)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.«array.len» (C := C) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none)

def sol_I_ARRAY_LEN (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«ARRAY.LEN» o} :=
    sol_I_ARRAY_LEN_0  C stk t1h t2h

def sol_I_ARRAY_FILL_0 : (f0 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.FILL» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» (some @«mut».MUT) zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, «$unpack» (zt), @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && (optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» (some (@«mut».MUT)) (zt)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, «$unpack» (zt), @valtype.I32])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«array.fill» (C := C) (x := x) (zt := zt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_storagetype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h6 (fun v2 hp2 => (expC_sound hp2)))⟩ else none
                | _ => none)
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_ARRAY_FILL (C : context) (f0 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.FILL» f0) o} :=
    sol_I_ARRAY_FILL_0 f0 C stk t1h t2h

def sol_I_ARRAY_COPY_0 : (f0 : typeidx) → (f1 : typeidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.COPY» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x_1, x_2 =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x_1 with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» (some @«mut».MUT) zt_1)) =>
                  (match ((((C).TYPES)[((match x_2 with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3)) with
                   | some VAL =>
                     (match expF (VAL) with
                      | some (@comptype.ARRAY (@fieldtype.«%%» «mut?» zt_2)) =>
                        if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x_1)), @valtype.I32, @valtype.REF (some (@null.NULL)) (@heaptype._IDX (x_2)), @valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x_1)) && ((wfB_idx (x_2)) && ((wfB_storagetype (zt_1)) && ((wfB_storagetype (zt_2)) && (decide ((decide (((x_1).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x_1).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x_1 with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» (some (@«mut».MUT)) (zt_1))))) && (decide ((decide (((x_2).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x_2).1)]?) >>= fun v3 => some (v3)).isSome = true) && ((optB (((((C).TYPES)[((match x_2 with | uN.«%» x0 => x0))]?) >>= fun v3 => some (v3))) (fun v4 => expC (v4) (@comptype.ARRAY (@fieldtype.«%%» («mut?») (zt_2))))) && subS (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (zt_2) (zt_1)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x_1)), @valtype.I32, @valtype.REF (some (@null.NULL)) (@heaptype._IDX (x_2)), @valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; have h12 := hr10; exact Instr_ok.«array.copy» (C := C) (x_1 := x_1) (x_2 := x_2) (zt_1 := zt_1) («mut?» := «mut?») (zt_2 := zt_2) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_storagetype_sound h4) (wfB_storagetype_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun v2 hp2 => (expC_sound hp2))) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h11 (fun v4 hp3 => (expC_sound hp3))) (subS_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h12)⟩ else none
                      | _ => none)
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_COPY (C : context) (f0 : typeidx) (f1 : typeidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.COPY» f0 f1) o} :=
    sol_I_ARRAY_COPY_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_INIT_ELEM_0 : (f0 : typeidx) → (f1 : elemidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.INIT_ELEM» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, y =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» (some @«mut».MUT) zt)) =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, @valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» (some (@«mut».MUT)) (zt))))) && (decide ((decide (((y).1) < List.length ((C).ELEMS))) = true) && (decide ((((((C).ELEMS)[((y).1)]?) >>= fun v3 => some (reftype.to_storagetype (v3))) >>= fun v4 => some (v4)).isSome = true) && (optB ((((((C).ELEMS)[((match y with | uN.«%» x0 => x0))]?) >>= fun v3 => some (reftype.to_storagetype (v3))) >>= fun v4 => some (v4))) (fun v5 => subS (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (v5) (zt)))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, @valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; have h10 := hr8; exact Instr_ok.«array.init_elem» (C := C) (x := x) (y := y) (zt := zt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_storagetype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v2 hp2 => (expC_sound hp2))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h10 (fun v5 hp3 => (subS_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) hp3)))⟩ else none
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_INIT_ELEM (C : context) (f0 : typeidx) (f1 : elemidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.INIT_ELEM» f0 f1) o} :=
    sol_I_ARRAY_INIT_ELEM_0 f0 f1 C stk t1h t2h

def sol_I_ARRAY_INIT_DATA_0 : (f0 : typeidx) → (f1 : dataidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.INIT_DATA» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, y =>
        fun C stk t1h t2h =>
            (match ((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1)) with
             | some VAL =>
               (match expF (VAL) with
                | some (@comptype.ARRAY (@fieldtype.«%%» (some @«mut».MUT) zt)) =>
                  let numtype' := (match inv_numtype_to_valtype («$unpack» (zt)) with | some w => w | none => @numtype.I32)
                  let vectype' := (match inv_vectype_to_valtype («$unpack» (zt)) with | some w => w | none => @vectype.V128)
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, @valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((wfB_storagetype (zt)) && (decide ((decide (((x).1) < List.length ((C).TYPES))) = true) && (decide (((((C).TYPES)[((x).1)]?) >>= fun v1 => some (v1)).isSome = true) && ((optB (((((C).TYPES)[((match x with | uN.«%» x0 => x0))]?) >>= fun v1 => some (v1))) (fun v2 => expC (v2) (@comptype.ARRAY (@fieldtype.«%%» (some (@«mut».MUT)) (zt))))) && (decide (((decide («$unpack» (zt) = numtype.to_valtype (numtype')) || decide («$unpack» (zt) = vectype.to_valtype (vectype')))) = true) && (decide ((decide (((y).1) < List.length ((C).DATAS))) = true) && decide (((((C).DATAS)[((y).1)]?) >>= fun v3 => some (decide (v3 = @datatype.OK))) = some true)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF (some (@null.NULL)) (@heaptype._IDX (x)), @valtype.I32, @valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; have h10 := hr8; exact Instr_ok.«array.init_data» (C := C) (x := x) (y := y) (zt := zt) (numtype' := numtype') (vectype' := vectype') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_storagetype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h7 (fun v2 hp2 => (expC_sound hp2))) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_ARRAY_INIT_DATA (C : context) (f0 : typeidx) (f1 : dataidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ARRAY.INIT_DATA» f0 f1) o} :=
    sol_I_ARRAY_INIT_DATA_0 f0 f1 C stk t1h t2h

def sol_I_EXTERN_CONVERT_ANY_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«EXTERN.CONVERT_ANY» o} :=
    (fun C stk t1h t2h => (match fitL (topR stk 1) [(refFit none (some (@heaptype.ANY)))] with
     | [(@valtype.REF «null_1?» @heaptype.ANY)] =>
       let «null_2?» := «null_1?»
       if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF («null_1?») (@heaptype.ANY)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF («null_2?») (@heaptype.EXTERN)]))).isSome = true) && decide ((decide («null_1?» = «null_2?»)) = true)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF («null_1?») (@heaptype.ANY)])) ([]) (@list.«%» (valtype) ([@valtype.REF («null_2?») (@heaptype.EXTERN)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.«extern.convert_any» (C := C) («null_1?» := «null_1?») («null_2?» := «null_2?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
     | _ => none))

def sol_I_EXTERN_CONVERT_ANY (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«EXTERN.CONVERT_ANY» o} :=
    sol_I_EXTERN_CONVERT_ANY_0  C stk t1h t2h

def sol_I_ANY_CONVERT_EXTERN_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«ANY.CONVERT_EXTERN» o} :=
    (fun C stk t1h t2h => (match fitL (topR stk 1) [(refFit none (some (@heaptype.EXTERN)))] with
     | [(@valtype.REF «null_1?» @heaptype.EXTERN)] =>
       let «null_2?» := «null_1?»
       if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF («null_1?») (@heaptype.EXTERN)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.REF («null_2?») (@heaptype.ANY)]))).isSome = true) && decide ((decide («null_1?» = «null_2?»)) = true)) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.REF («null_1?») (@heaptype.EXTERN)])) ([]) (@list.«%» (valtype) ([@valtype.REF («null_2?») (@heaptype.ANY)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.«any.convert_extern» (C := C) («null_1?» := «null_1?») («null_2?» := «null_2?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
     | _ => none))

def sol_I_ANY_CONVERT_EXTERN (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«ANY.CONVERT_EXTERN» o} :=
    sol_I_ANY_CONVERT_EXTERN_0  C stk t1h t2h

def sol_I_LOCAL_GET_0 : (f0 : localidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«LOCAL.GET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).LOCALS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@localtype.«%%» @init.SET t) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([t]))).isSome = true) && ((wfB_idx (x)) && ((wfB_valtype (t)) && (decide ((decide (((x).1) < List.length ((C).LOCALS))) = true) && decide (((((C).LOCALS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @localtype.«%%» (@init.SET) (t)))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([t])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«local.get» (C := C) (x := x) (t := t) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_valtype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_LOCAL_GET (C : context) (f0 : localidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«LOCAL.GET» f0) o} :=
    sol_I_LOCAL_GET_0 f0 C stk t1h t2h

def sol_I_LOCAL_SET_0 : (f0 : localidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«LOCAL.SET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).LOCALS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@localtype.«%%» init' t) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([t])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_valtype (t)) && (decide ((decide (((x).1) < List.length ((C).LOCALS))) = true) && decide (((((C).LOCALS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @localtype.«%%» (init') (t)))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([t])) ([x]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«local.set» (C := C) (x := x) (t := t) (init' := init') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_valtype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_LOCAL_SET (C : context) (f0 : localidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«LOCAL.SET» f0) o} :=
    sol_I_LOCAL_SET_0 f0 C stk t1h t2h

def sol_I_LOCAL_TEE_0 : (f0 : localidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«LOCAL.TEE» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).LOCALS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@localtype.«%%» init' t) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([t])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([t]))).isSome = true) && ((wfB_idx (x)) && ((wfB_valtype (t)) && (decide ((decide (((x).1) < List.length ((C).LOCALS))) = true) && decide (((((C).LOCALS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @localtype.«%%» (init') (t)))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([t])) ([x]) (@list.«%» (valtype) ([t])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«local.tee» (C := C) (x := x) (t := t) (init' := init') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_valtype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_LOCAL_TEE (C : context) (f0 : localidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«LOCAL.TEE» f0) o} :=
    sol_I_LOCAL_TEE_0 f0 C stk t1h t2h

def sol_I_GLOBAL_GET_0 : (f0 : globalidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«GLOBAL.GET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).GLOBALS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@globaltype.«%%» «mut?» t) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([t]))).isSome = true) && ((wfB_idx (x)) && ((wfB_valtype (t)) && (decide ((decide (((x).1) < List.length ((C).GLOBALS))) = true) && decide (((((C).GLOBALS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @globaltype.«%%» («mut?») (t)))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([t])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«global.get» (C := C) (x := x) (t := t) («mut?» := «mut?») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_valtype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_GLOBAL_GET (C : context) (f0 : globalidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«GLOBAL.GET» f0) o} :=
    sol_I_GLOBAL_GET_0 f0 C stk t1h t2h

def sol_I_GLOBAL_SET_0 : (f0 : globalidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«GLOBAL.SET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).GLOBALS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@globaltype.«%%» (some @«mut».MUT) t) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([t])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_valtype (t)) && (decide ((decide (((x).1) < List.length ((C).GLOBALS))) = true) && decide (((((C).GLOBALS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @globaltype.«%%» (some (@«mut».MUT)) (t)))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([t])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«global.set» (C := C) (x := x) (t := t) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_valtype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_GLOBAL_SET (C : context) (f0 : globalidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«GLOBAL.SET» f0) o} :=
    sol_I_GLOBAL_SET_0 f0 C stk t1h t2h

def sol_I_TABLE_GET_0 : (f0 : tableidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.GET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([reftype.to_valtype (rt)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_reftype (rt)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && decide (((((C).TABLES)[((x).1)]?) >>= fun v1 => some (decide (v1 = @tabletype.«%%%» («at») (lim) (rt)))) = some true)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([reftype.to_valtype (rt)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«table.get» (C := C) (x := x) («at» := «at») (rt := rt) (lim := lim) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_reftype_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_TABLE_GET (C : context) (f0 : tableidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.GET» f0) o} :=
    sol_I_TABLE_GET_0 f0 C stk t1h t2h

def sol_I_TABLE_SET_0 : (f0 : tableidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.SET» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), reftype.to_valtype (rt)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_reftype (rt)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && decide (((((C).TABLES)[((x).1)]?) >>= fun v1 => some (decide (v1 = @tabletype.«%%%» («at») (lim) (rt)))) = some true)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), reftype.to_valtype (rt)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«table.set» (C := C) (x := x) («at» := «at») (rt := rt) (lim := lim) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_reftype_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_TABLE_SET (C : context) (f0 : tableidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.SET» f0) o} :=
    sol_I_TABLE_SET_0 f0 C stk t1h t2h

def sol_I_TABLE_SIZE_0 : (f0 : tableidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.SIZE» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_limits (lim)) && ((wfB_reftype (rt)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && decide (((((C).TABLES)[((x).1)]?) >>= fun v1 => some (decide (v1 = @tabletype.«%%%» («at») (lim) (rt)))) = some true)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([addrtype.to_valtype («at»)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«table.size» (C := C) (x := x) («at» := «at») (lim := lim) (rt := rt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_limits_sound h3) (wfB_reftype_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_TABLE_SIZE (C : context) (f0 : tableidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.SIZE» f0) o} :=
    sol_I_TABLE_SIZE_0 f0 C stk t1h t2h

def sol_I_TABLE_GROW_0 : (f0 : tableidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.GROW» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([reftype.to_valtype (rt), addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_reftype (rt)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && decide (((((C).TABLES)[((x).1)]?) >>= fun v1 => some (decide (v1 = @tabletype.«%%%» («at») (lim) (rt)))) = some true)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([reftype.to_valtype (rt), addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([addrtype.to_valtype («at»)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«table.grow» (C := C) (x := x) (rt := rt) («at» := «at») (lim := lim) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_reftype_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_TABLE_GROW (C : context) (f0 : tableidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.GROW» f0) o} :=
    sol_I_TABLE_GROW_0 f0 C stk t1h t2h

def sol_I_TABLE_FILL_0 : (f0 : tableidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.FILL» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt) =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), reftype.to_valtype (rt), addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_reftype (rt)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && decide (((((C).TABLES)[((x).1)]?) >>= fun v1 => some (decide (v1 = @tabletype.«%%%» («at») (lim) (rt)))) = some true)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), reftype.to_valtype (rt), addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; have h6 := hr4; exact Instr_ok.«table.fill» (C := C) (x := x) («at» := «at») (rt := rt) (lim := lim) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_reftype_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_TABLE_FILL (C : context) (f0 : tableidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.FILL» f0) o} :=
    sol_I_TABLE_FILL_0 f0 C stk t1h t2h

def sol_I_TABLE_COPY_0 : (f0 : tableidx) → (f1 : tableidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.COPY» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x_1, x_2 =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x_1 with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» at_1 lim_1 rt_1) =>
               (match (((C).TABLES)[((match x_2 with | uN.«%» x0 => x0))]?) with
                | some (@tabletype.«%%%» at_2 lim_2 rt_2) =>
                  (match ((((((((«cminat» (at_1) (at_2)) >>= fun v1 => some (addrtype.to_valtype (v1))) >>= fun v2 => some ([addrtype.to_valtype (at_1), addrtype.to_valtype (at_2), v2])) >>= fun v3 => some (v3)) >>= fun v4 => (Jeongbon.Decode.okc_list___ok_ (valtype) (v4)) >>= fun _ => some (@list.«%» (valtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => (Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => some (@instrtype.«%->_%%» (v6) ([]) (@list.«%» (valtype) ([])))) >>= fun v7 => some (v7)) with
                   | some v8 =>
                     if hc : (decide (((((((((«cminat» (at_1) (at_2)) >>= fun v1 => some (addrtype.to_valtype (v1))) >>= fun v2 => some ([addrtype.to_valtype (at_1), addrtype.to_valtype (at_2), v2])) >>= fun v3 => some (v3)) >>= fun v4 => (Jeongbon.Decode.okc_list___ok_ (valtype) (v4)) >>= fun _ => some (@list.«%» (valtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => (Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => some (@instrtype.«%->_%%» (v6) ([]) (@list.«%» (valtype) ([])))) >>= fun v7 => some (v7)) = some v8) && ((wfB_idx (x_1)) && ((wfB_idx (x_2)) && ((wfB_limits (lim_1)) && ((wfB_reftype (rt_1)) && ((wfB_limits (lim_2)) && ((wfB_reftype (rt_2)) && (decide ((decide (((x_1).1) < List.length ((C).TABLES))) = true) && (decide (((((C).TABLES)[((x_1).1)]?) >>= fun v9 => some (decide (v9 = @tabletype.«%%%» (at_1) (lim_1) (rt_1)))) = some true) && (decide ((decide (((x_2).1) < List.length ((C).TABLES))) = true) && (decide (((((C).TABLES)[((x_2).1)]?) >>= fun v10 => some (decide (v10 = @tabletype.«%%%» (at_2) (lim_2) (rt_2)))) = some true) && subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt_2) (rt_1)))))))))))) = true then some ⟨v8, by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; obtain ⟨h11, hr10⟩ := andT hr9; have h12 := hr10; exact Instr_ok.«table.copy» (C := C) (x_1 := x_1) (x_2 := x_2) (at_1 := at_1) (at_2 := at_2) (lim_1 := lim_1) (rt_1 := rt_1) (lim_2 := lim_2) (rt_2 := rt_2) (v8 := v8) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; simp only [«cminat».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_limits_sound h4) (wfB_reftype_sound h5) (wfB_limits_sound h6) (wfB_reftype_sound h7) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h11; (try simp only [decide_to_cls] at hh ⊢); exact hh) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h12)⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_TABLE_COPY (C : context) (f0 : tableidx) (f1 : tableidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.COPY» f0 f1) o} :=
    sol_I_TABLE_COPY_0 f0 f1 C stk t1h t2h

def sol_I_TABLE_INIT_0 : (f0 : tableidx) → (f1 : elemidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.INIT» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, y =>
        fun C stk t1h t2h =>
            (match (((C).TABLES)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@tabletype.«%%%» «at» lim rt_1) =>
               (match (((C).ELEMS)[((match y with | uN.«%» x0 => x0))]?) with
                | some rt_2 =>
                  if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((wfB_limits (lim)) && ((wfB_reftype (rt_1)) && ((wfB_reftype (rt_2)) && (decide ((decide (((x).1) < List.length ((C).TABLES))) = true) && (decide (((((C).TABLES)[((x).1)]?) >>= fun v1 => some (decide (v1 = @tabletype.«%%%» («at») (lim) (rt_1)))) = some true) && (decide ((decide (((y).1) < List.length ((C).ELEMS))) = true) && (decide (((((C).ELEMS)[((y).1)]?) >>= fun v2 => some (decide (v2 = rt_2))) = some true) && subR (C) (fun t => (sol_Typeuse_ok fuelT (C) t).isSome) (fuelC (C)) (rt_2) (rt_1))))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.«table.init» (C := C) (x := x) (y := y) («at» := «at») (lim := lim) (rt_1 := rt_1) (rt_2 := rt_2) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_limits_sound h4) (wfB_reftype_sound h5) (wfB_reftype_sound h6) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (subR_sound hC (fun t ht => ((sol_Typeuse_ok fuelT (C) t).get ht).2 hC) h11)⟩ else none
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_TABLE_INIT (C : context) (f0 : tableidx) (f1 : elemidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«TABLE.INIT» f0 f1) o} :=
    sol_I_TABLE_INIT_0 f0 f1 C stk t1h t2h

def sol_I_ELEM_DROP_0 : (f0 : elemidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ELEM.DROP» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).ELEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some rt =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_reftype (rt)) && (decide ((decide (((x).1) < List.length ((C).ELEMS))) = true) && decide (((((C).ELEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = rt))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«elem.drop» (C := C) (x := x) (rt := rt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_reftype_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_ELEM_DROP (C : context) (f0 : elemidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ELEM.DROP» f0) o} :=
    sol_I_ELEM_DROP_0 f0 C stk t1h t2h

def sol_I_MEMORY_SIZE_0 : (f0 : memidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.SIZE» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([addrtype.to_valtype («at»)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«memory.size» (C := C) (x := x) («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_limits_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_MEMORY_SIZE (C : context) (f0 : memidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.SIZE» f0) o} :=
    sol_I_MEMORY_SIZE_0 f0 C stk t1h t2h

def sol_I_MEMORY_GROW_0 : (f0 : memidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.GROW» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([addrtype.to_valtype («at»)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«memory.grow» (C := C) (x := x) («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_limits_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_MEMORY_GROW (C : context) (f0 : memidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.GROW» f0) o} :=
    sol_I_MEMORY_GROW_0 f0 C stk t1h t2h

def sol_I_MEMORY_FILL_0 : (f0 : memidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.FILL» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.I32, addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.I32, addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.«memory.fill» (C := C) (x := x) («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_limits_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _ => fun _ _ _ _ => none)

def sol_I_MEMORY_FILL (C : context) (f0 : memidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.FILL» f0) o} :=
    sol_I_MEMORY_FILL_0 f0 C stk t1h t2h

def sol_I_MEMORY_COPY_0 : (f0 : memidx) → (f1 : memidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.COPY» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x_1, x_2 =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x_1 with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» at_1 lim_1 share_1) =>
               (match (((C).MEMS)[((match x_2 with | uN.«%» x0 => x0))]?) with
                | some (@memtype.«%%PAGE%» at_2 lim_2 share_2) =>
                  (match ((((((((«cminat» (at_1) (at_2)) >>= fun v1 => some (addrtype.to_valtype (v1))) >>= fun v2 => some ([addrtype.to_valtype (at_1), addrtype.to_valtype (at_2), v2])) >>= fun v3 => some (v3)) >>= fun v4 => (Jeongbon.Decode.okc_list___ok_ (valtype) (v4)) >>= fun _ => some (@list.«%» (valtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => (Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => some (@instrtype.«%->_%%» (v6) ([]) (@list.«%» (valtype) ([])))) >>= fun v7 => some (v7)) with
                   | some v8 =>
                     if hc : (decide (((((((((«cminat» (at_1) (at_2)) >>= fun v1 => some (addrtype.to_valtype (v1))) >>= fun v2 => some ([addrtype.to_valtype (at_1), addrtype.to_valtype (at_2), v2])) >>= fun v3 => some (v3)) >>= fun v4 => (Jeongbon.Decode.okc_list___ok_ (valtype) (v4)) >>= fun _ => some (@list.«%» (valtype) (v4))) >>= fun v5 => some (v5)) >>= fun v6 => (Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => some (@instrtype.«%->_%%» (v6) ([]) (@list.«%» (valtype) ([])))) >>= fun v7 => some (v7)) = some v8) && ((wfB_idx (x_1)) && ((wfB_idx (x_2)) && ((wfB_limits (lim_1)) && ((wfB_limits (lim_2)) && (decide ((decide (((x_1).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x_1).1)]?) >>= fun v9 => some (decide (v9 = @memtype.«%%PAGE%» (at_1) (lim_1) (share_1)))) = some true) && (decide ((decide (((x_2).1) < List.length ((C).MEMS))) = true) && decide (((((C).MEMS)[((x_2).1)]?) >>= fun v10 => some (decide (v10 = @memtype.«%%PAGE%» (at_2) (lim_2) (share_2)))) = some true))))))))) = true then some ⟨v8, by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; have h9 := hr7; exact Instr_ok.«memory.copy» (C := C) (x_1 := x_1) (x_2 := x_2) (at_1 := at_1) (at_2 := at_2) (lim_1 := lim_1) (share_1 := share_1) (lim_2 := lim_2) (share_2 := share_2) (v8 := v8) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; simp only [«cminat».eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_limits_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
                   | _ => none)
                | _ => none)
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_MEMORY_COPY (C : context) (f0 : memidx) (f1 : memidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.COPY» f0 f1) o} :=
    sol_I_MEMORY_COPY_0 f0 f1 C stk t1h t2h

def sol_I_MEMORY_INIT_0 : (f0 : memidx) → (f1 : dataidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.INIT» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, y =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.I32, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_idx (y)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (decide ((decide (((y).1) < List.length ((C).DATAS))) = true) && decide (((((C).DATAS)[((y).1)]?) >>= fun v2 => some (decide (v2 = @datatype.OK))) = some true)))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.I32, @valtype.I32])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«memory.init» (C := C) (x := x) (y := y) («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_idx_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_MEMORY_INIT (C : context) (f0 : memidx) (f1 : dataidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.INIT» f0 f1) o} :=
    sol_I_MEMORY_INIT_0 f0 f1 C stk t1h t2h

def sol_I_DATA_DROP_0 : (f0 : dataidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«DATA.DROP» f0) o} :=
    fun f0 => (match f0 with
      | x =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && (decide ((decide (((x).1) < List.length ((C).DATAS))) = true) && decide (((((C).DATAS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @datatype.OK))) = some true)))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.«data.drop» (C := C) (x := x) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (by have hh := of_decide_eq_true h3; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_DATA_DROP (C : context) (f0 : dataidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«DATA.DROP» f0) o} :=
    sol_I_DATA_DROP_0 f0 C stk t1h t2h

def sol_I_ATOMIC_LOAD_0 : (f0 : Inn) → (f1 : Option (sz)) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.LOAD» f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | Inn', «sz?», x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               let N' := «$atomsize» (Inn.to_numtype (Inn')) («sz?»)
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([Inn.to_valtype (Inn')]))).isSome = true) && ((optB («sz?») (fun v1 => (wfB_sz (v1)))) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v2 => some (decide (v2 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && ((optB ((«sz?»)) (fun sz' => decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$size» (Inn.to_numtype (Inn')))) = true))) && (decide ((decide (N' = «$atomsize» (Inn.to_numtype (Inn')) («sz?»))) = true) && (decide ((((ratDiv (((N' : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v3 => some (v3)) >>= fun v4 => some (decide (((((2 : Nat) ^ (((memarg').ALIGN).1)) : Nat) : Rat) = v4))) = some true) && (sol_Memarg_ok (memarg') («at») (N')).isSome)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([Inn.to_valtype (Inn')])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.«atomic.load» (C := C) (Inn' := Inn') («sz?» := «sz?») (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (N' := N') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (optAll2 h2 (fun v1 hp2 => (wfB_sz_sound hp2))) (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun sz' hp2 => (by have hh := of_decide_eq_true hp2; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h11)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_ATOMIC_LOAD (C : context) (f0 : Inn) (f1 : Option (sz)) (f2 : memidx) (f3 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.LOAD» f0 f1 f2 f3) o} :=
    sol_I_ATOMIC_LOAD_0 f0 f1 f2 f3 C stk t1h t2h

def sol_I_ATOMIC_STORE_0 : (f0 : Inn) → (f1 : Option (sz)) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.STORE» f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | Inn', «sz?», x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               let N' := «$atomsize» (Inn.to_numtype (Inn')) («sz?»)
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn')])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((optB («sz?») (fun v1 => (wfB_sz (v1)))) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v2 => some (decide (v2 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && ((optB ((«sz?»)) (fun sz' => decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$size» (Inn.to_numtype (Inn')))) = true))) && (decide ((decide (N' = «$atomsize» (Inn.to_numtype (Inn')) («sz?»))) = true) && (decide ((((ratDiv (((N' : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v3 => some (v3)) >>= fun v4 => some (decide (((((2 : Nat) ^ (((memarg').ALIGN).1)) : Nat) : Rat) = v4))) = some true) && (sol_Memarg_ok (memarg') («at») (N')).isSome)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn')])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.«atomic.store» (C := C) (Inn' := Inn') («sz?» := «sz?») (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (N' := N') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (optAll2 h2 (fun v1 hp2 => (wfB_sz_sound hp2))) (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun sz' hp2 => (by have hh := of_decide_eq_true hp2; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h11)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_ATOMIC_STORE (C : context) (f0 : Inn) (f1 : Option (sz)) (f2 : memidx) (f3 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.STORE» f0 f1 f2 f3) o} :=
    sol_I_ATOMIC_STORE_0 f0 f1 f2 f3 C stk t1h t2h

def sol_I_ATOMIC_RMW_0 : (f0 : Inn) → (f1 : Option (sz)) → (f2 : atomicop) → (f3 : memidx) → (f4 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.RMW» f0 f1 f2 f3 f4) o} :=
    fun f0 f1 f2 f3 f4 => (match f0, f1, f2, f3, f4 with
      | Inn', «sz?», atomicop', x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               let N' := «$atomsize» (Inn.to_numtype (Inn')) («sz?»)
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn')])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([Inn.to_valtype (Inn')]))).isSome = true) && ((optB («sz?») (fun v1 => (wfB_sz (v1)))) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v2 => some (decide (v2 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && ((optB ((«sz?»)) (fun sz' => decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$size» (Inn.to_numtype (Inn')))) = true))) && (decide ((decide (N' = «$atomsize» (Inn.to_numtype (Inn')) («sz?»))) = true) && (decide ((((ratDiv (((N' : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v3 => some (v3)) >>= fun v4 => some (decide (((((2 : Nat) ^ (((memarg').ALIGN).1)) : Nat) : Rat) = v4))) = some true) && (sol_Memarg_ok (memarg') («at») (N')).isSome)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn')])) ([]) (@list.«%» (valtype) ([Inn.to_valtype (Inn')])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.«atomic.rmw» (C := C) (Inn' := Inn') («sz?» := «sz?») (atomicop' := atomicop') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (N' := N') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (optAll2 h2 (fun v1 hp2 => (wfB_sz_sound hp2))) (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun sz' hp2 => (by have hh := of_decide_eq_true hp2; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h11)⟩ else none
             | _ => none)
      | _, _, _, _, _ => fun _ _ _ _ => none)

def sol_I_ATOMIC_RMW (C : context) (f0 : Inn) (f1 : Option (sz)) (f2 : atomicop) (f3 : memidx) (f4 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.RMW» f0 f1 f2 f3 f4) o} :=
    sol_I_ATOMIC_RMW_0 f0 f1 f2 f3 f4 C stk t1h t2h

def sol_I_ATOMIC_CMPXCHG_0 : (f0 : Inn) → (f1 : Option (sz)) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.CMPXCHG» f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | Inn', «sz?», x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               let N' := «$atomsize» (Inn.to_numtype (Inn')) («sz?»)
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn'), Inn.to_valtype (Inn')])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([Inn.to_valtype (Inn')]))).isSome = true) && ((optB («sz?») (fun v1 => (wfB_sz (v1)))) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v2 => some (decide (v2 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && ((optB ((«sz?»)) (fun sz' => decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$size» (Inn.to_numtype (Inn')))) = true))) && (decide ((decide (N' = «$atomsize» (Inn.to_numtype (Inn')) («sz?»))) = true) && (decide ((((ratDiv (((N' : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v3 => some (v3)) >>= fun v4 => some (decide (((((2 : Nat) ^ (((memarg').ALIGN).1)) : Nat) : Rat) = v4))) = some true) && (sol_Memarg_ok (memarg') («at») (N')).isSome)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn'), Inn.to_valtype (Inn')])) ([]) (@list.«%» (valtype) ([Inn.to_valtype (Inn')])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; obtain ⟨h10, hr9⟩ := andT hr8; have h11 := hr9; exact Instr_ok.«atomic.cmpxchg» (C := C) (Inn' := Inn') («sz?» := «sz?») (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (N' := N') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (optAll2 h2 (fun v1 hp2 => (wfB_sz_sound hp2))) (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (optAll2 h8 (fun sz' hp2 => (by have hh := of_decide_eq_true hp2; (try simp only [decide_to_cls] at hh ⊢); exact hh))) (by have hh := of_decide_eq_true h9; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h11)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_ATOMIC_CMPXCHG (C : context) (f0 : Inn) (f1 : Option (sz)) (f2 : memidx) (f3 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«ATOMIC.CMPXCHG» f0 f1 f2 f3) o} :=
    sol_I_ATOMIC_CMPXCHG_0 f0 f1 f2 f3 C stk t1h t2h

def sol_I_MEMORY_ATOMIC_NOTIFY_0 : (f0 : memidx) → (f1 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.ATOMIC.NOTIFY» f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (decide ((decide (((2 : Nat) ^ (((memarg').ALIGN).1)) = (4 : Nat))) = true) && (sol_Memarg_ok (memarg') («at») ((32 : Nat))).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«memory.atomic.notify» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _ => fun _ _ _ _ => none)

def sol_I_MEMORY_ATOMIC_NOTIFY (C : context) (f0 : memidx) (f1 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.ATOMIC.NOTIFY» f0 f1) o} :=
    sol_I_MEMORY_ATOMIC_NOTIFY_0 f0 f1 C stk t1h t2h

def sol_I_MEMORY_ATOMIC_WAIT_0 : (f0 : Inn) → (f1 : memidx) → (f2 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.ATOMIC.WAIT» f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | Inn', x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn'), @valtype.I64])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (decide ((((ratDiv (((«$size» (Inn.to_numtype (Inn')) : Nat) : Rat)) ((((8 : Nat) : Nat) : Rat))) >>= fun v2 => some (v2)) >>= fun v3 => some (decide (((((2 : Nat) ^ (((memarg').ALIGN).1)) : Nat) : Rat) = v3))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (Inn.to_numtype (Inn')))).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (Inn'), @valtype.I64])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«memory.atomic.wait» (C := C) (Inn' := Inn') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_MEMORY_ATOMIC_WAIT (C : context) (f0 : Inn) (f1 : memidx) (f2 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.«MEMORY.ATOMIC.WAIT» f0 f1 f2) o} :=
    sol_I_MEMORY_ATOMIC_WAIT_0 f0 f1 f2 C stk t1h t2h

def sol_I_ATOMIC_FENCE_0 : (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C @instr.«ATOMIC.FENCE» o} :=
    (fun C stk t1h t2h => if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([])), by intro hC; have h0 := hc; exact Instr_ok.«atomic.fence» (C := C) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none)

def sol_I_ATOMIC_FENCE (C : context)  (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C @instr.«ATOMIC.FENCE» o} :=
    sol_I_ATOMIC_FENCE_0  C stk t1h t2h

def sol_I_LOAD_0 : (f0 : numtype) → (f1 : Option (loadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.I32, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.I32))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«load-num_I32» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_LOAD_1 : (f0 : numtype) → (f1 : Option (loadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.I64, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.I64))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«load-num_I64» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_LOAD_2 : (f0 : numtype) → (f1 : Option (loadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.F32, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.F32))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«load-num_F32» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_LOAD_3 : (f0 : numtype) → (f1 : Option (loadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.F64, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.F64))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«load-num_F64» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_LOAD_4 : (f0 : numtype) → (f1 : Option (loadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | (@numtype.I32 ), (some (@loadop_.inst0.«%_%» @Inn.I32 (@sz.«%» K') sx')), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (K')) >>= fun _ => (Jeongbon.Decode.okc_loadop__inst0_____ok_ (@Inn.I32) (@sz.«%» (K')) (sx')))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([Inn.to_valtype (@Inn.I32)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») (K')).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([Inn.to_valtype (@Inn.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«load-pack_I32» (C := C) (K' := K') (sx' := sx') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_loadop__inst0_____ok__eq, ← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_LOAD_5 : (f0 : numtype) → (f1 : Option (loadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | (@numtype.I64 ), (some (@loadop_.inst0.«%_%» @Inn.I64 (@sz.«%» K') sx')), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (K')) >>= fun _ => (Jeongbon.Decode.okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» (K')) (sx')))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([Inn.to_valtype (@Inn.I64)]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») (K')).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([Inn.to_valtype (@Inn.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«load-pack_I64» (C := C) (K' := K') (sx' := sx') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_loadop__inst0_____ok__eq, ← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_LOAD (C : context) (f0 : numtype) (f1 : Option (loadop_ (f0))) (f2 : memidx) (f3 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.LOAD f0 f1 f2 f3) o} :=
    sol_I_LOAD_0 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_LOAD_1 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_LOAD_2 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_LOAD_3 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_LOAD_4 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_LOAD_5 f0 f1 f2 f3 C stk t1h t2h

def sol_I_STORE_0 : (f0 : numtype) → (f1 : Option (storeop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.I32, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.I32))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«store-num_I32» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_STORE_1 : (f0 : numtype) → (f1 : Option (storeop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.I64, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.I64))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«store-num_I64» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_STORE_2 : (f0 : numtype) → (f1 : Option (storeop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.F32, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.F32))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«store-num_F32» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_STORE_3 : (f0 : numtype) → (f1 : Option (storeop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @numtype.F64, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$size» (@numtype.F64))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«store-num_F64» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_STORE_4 : (f0 : numtype) → (f1 : Option (storeop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | (@numtype.I32 ), (some (@storeop_.inst0.«%» @Inn.I32 (@sz.«%» K'))), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (K')) >>= fun _ => (Jeongbon.Decode.okc_storeop__inst0___ok_ (@Inn.I32) (@sz.«%» (K'))))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (@Inn.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») (K')).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (@Inn.I32)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«store-pack_I32» (C := C) (K' := K') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_storeop__inst0___ok__eq, ← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_STORE_5 : (f0 : numtype) → (f1 : Option (storeop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | (@numtype.I64 ), (some (@storeop_.inst0.«%» @Inn.I64 (@sz.«%» K'))), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (K')) >>= fun _ => (Jeongbon.Decode.okc_storeop__inst0___ok_ (@Inn.I64) (@sz.«%» (K'))))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (@Inn.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») (K')).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), Inn.to_valtype (@Inn.I64)])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«store-pack_I64» (C := C) (K' := K') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_storeop__inst0___ok__eq, ← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_STORE (C : context) (f0 : numtype) (f1 : Option (storeop_ (f0))) (f2 : memidx) (f3 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.STORE f0 f1 f2 f3) o} :=
    sol_I_STORE_0 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_STORE_1 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_STORE_2 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_STORE_3 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_STORE_4 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_STORE_5 f0 f1 f2 f3 C stk t1h t2h

def sol_I_VLOAD_0 : (f0 : vectype) → (f1 : Option (vloadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @vectype.V128, none, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$vsize» (@vectype.V128))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.«vload-num» (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_VLOAD_1 : (f0 : vectype) → (f1 : Option (vloadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @vectype.V128, (some (@vloadop_.«SHAPE%X%_%» @vectype.V128 (@sz.«%» N') M' sx')), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (N')) >>= fun _ => (Jeongbon.Decode.okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» (N')) (M') (sx')))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_M (M')) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») ((N' * ((match M' with | dim.«%» x0 => x0))))).isSome)))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; have h9 := hr7; exact Instr_ok.«vload-pack» (C := C) (N' := N') (M' := M') (sx' := sx') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_sz___ok__eq, ← Jeongbon.Decode.okc_vloadop__SHAPE_X____ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_M_sound h3) (wfB_idx_sound h4) (wfB_memarg_sound h5) (wfB_limits_sound h6) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h9)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_VLOAD_2 : (f0 : vectype) → (f1 : Option (vloadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @vectype.V128, (some (@vloadop_.SPLAT @vectype.V128 (@sz.«%» N'))), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (N')))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») (N')).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«vload-splat» (C := C) (N' := N') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_VLOAD_3 : (f0 : vectype) → (f1 : Option (vloadop_ (f0))) → (f2 : memidx) → (f3 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD f0 f1 f2 f3) o} :=
    fun f0 f1 f2 f3 => (match f0, f1, f2, f3 with
      | @vectype.V128, (some (@vloadop_.ZERO @vectype.V128 (@sz.«%» N'))), x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide ((((Jeongbon.Decode.okc_sz___ok_ (N')) >>= fun _ => (Jeongbon.Decode.okc_vloadop__ZERO_ok_ (@vectype.V128) (@sz.«%» (N'))))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») (N')).isSome))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»)])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; have h8 := hr6; exact Instr_ok.«vload-zero» (C := C) (N' := N') (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_sz___ok__eq, ← Jeongbon.Decode.okc_vloadop__ZERO_ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_limits_sound h5) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h8)⟩ else none
             | _ => none)
      | _, _, _, _ => fun _ _ _ _ => none)

def sol_I_VLOAD (C : context) (f0 : vectype) (f1 : Option (vloadop_ (f0))) (f2 : memidx) (f3 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD f0 f1 f2 f3) o} :=
    sol_I_VLOAD_0 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_VLOAD_1 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_VLOAD_2 f0 f1 f2 f3 C stk t1h t2h
    <|> sol_I_VLOAD_3 f0 f1 f2 f3 C stk t1h t2h

def sol_I_VLOAD_LANE_0 : (f0 : vectype) → (f1 : sz) → (f2 : memidx) → (f3 : memarg) → (f4 : laneidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD_LANE f0 f1 f2 f3 f4) o} :=
    fun f0 f1 f2 f3 f4 => (match f0, f1, f2, f3, f4 with
      | @vectype.V128, (@sz.«%» N'), x, memarg', i =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_sz___ok_ (N'))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_laneidx (i)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && ((sol_Memarg_ok (memarg') («at») (N')).isSome && decide ((((ratDiv ((((128 : Nat) : Nat) : Rat)) (((N' : Nat) : Rat))) >>= fun v2 => some (v2)) >>= fun v3 => some (decide (((((i).1) : Nat) : Rat) < v3))) = some true)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; have h10 := hr8; exact Instr_ok.vload_lane (C := C) (N' := N') (x := x) (memarg' := memarg') (i := i) («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_laneidx_sound h5) (wfB_limits_sound h6) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h9) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _, _, _, _, _ => fun _ _ _ _ => none)

def sol_I_VLOAD_LANE (C : context) (f0 : vectype) (f1 : sz) (f2 : memidx) (f3 : memarg) (f4 : laneidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VLOAD_LANE f0 f1 f2 f3 f4) o} :=
    sol_I_VLOAD_LANE_0 f0 f1 f2 f3 f4 C stk t1h t2h

def sol_I_VSTORE_0 : (f0 : vectype) → (f1 : memidx) → (f2 : memarg) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSTORE f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @vectype.V128, x, memarg' =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && (sol_Memarg_ok (memarg') («at») («$vsize» (@vectype.V128))).isSome)))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.V128])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; have h7 := hr5; exact Instr_ok.vstore (C := C) (x := x) (memarg' := memarg') («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h2) (wfB_memarg_sound h3) (wfB_limits_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h6; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h7)⟩ else none
             | _ => none)
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VSTORE (C : context) (f0 : vectype) (f1 : memidx) (f2 : memarg) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSTORE f0 f1 f2) o} :=
    sol_I_VSTORE_0 f0 f1 f2 C stk t1h t2h

def sol_I_VSTORE_LANE_0 : (f0 : vectype) → (f1 : sz) → (f2 : memidx) → (f3 : memarg) → (f4 : laneidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSTORE_LANE f0 f1 f2 f3 f4) o} :=
    fun f0 f1 f2 f3 f4 => (match f0, f1, f2, f3, f4 with
      | @vectype.V128, (@sz.«%» N'), x, memarg', i =>
        fun C stk t1h t2h =>
            (match (((C).MEMS)[((match x with | uN.«%» x0 => x0))]?) with
             | some (@memtype.«%%PAGE%» «at» lim share') =>
               if hc : (decide (((Jeongbon.Decode.okc_sz___ok_ (N'))).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([addrtype.to_valtype («at»), @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([]))).isSome = true) && ((wfB_idx (x)) && ((wfB_memarg (memarg')) && ((wfB_laneidx (i)) && ((wfB_limits (lim)) && (decide ((decide (((x).1) < List.length ((C).MEMS))) = true) && (decide (((((C).MEMS)[((x).1)]?) >>= fun v1 => some (decide (v1 = @memtype.«%%PAGE%» («at») (lim) (share')))) = some true) && ((sol_Memarg_ok (memarg') («at») (N')).isSome && decide ((((ratDiv ((((128 : Nat) : Nat) : Rat)) (((N' : Nat) : Rat))) >>= fun v2 => some (v2)) >>= fun v3 => some (decide (((((i).1) : Nat) : Rat) < v3))) = some true)))))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([addrtype.to_valtype («at»), @valtype.V128])) ([]) (@list.«%» (valtype) ([])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; obtain ⟨h5, hr4⟩ := andT hr3; obtain ⟨h6, hr5⟩ := andT hr4; obtain ⟨h7, hr6⟩ := andT hr5; obtain ⟨h8, hr7⟩ := andT hr6; obtain ⟨h9, hr8⟩ := andT hr7; have h10 := hr8; exact Instr_ok.vstore_lane (C := C) (N' := N') (x := x) (memarg' := memarg') (i := i) («at» := «at») (lim := lim) (share' := share') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_sz___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_idx_sound h3) (wfB_memarg_sound h4) (wfB_laneidx_sound h5) (wfB_limits_sound h6) (by have hh := of_decide_eq_true h7; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h8; (try simp only [decide_to_cls] at hh ⊢); exact hh) (isSomeP h9) (by have hh := of_decide_eq_true h10; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
             | _ => none)
      | _, _, _, _, _ => fun _ _ _ _ => none)

def sol_I_VSTORE_LANE (C : context) (f0 : vectype) (f1 : sz) (f2 : memidx) (f3 : memarg) (f4 : laneidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSTORE_LANE f0 f1 f2 f3 f4) o} :=
    sol_I_VSTORE_LANE_0 f0 f1 f2 f3 f4 C stk t1h t2h

def sol_I_CONST_0 : (f0 : numtype) → (f1 : num_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CONST f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I32, c_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && (wfB_num_ (@numtype.I32) (c_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.const_I32 (C := C) (c_nt := c_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_num__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_CONST_1 : (f0 : numtype) → (f1 : num_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CONST f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I64, c_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && (wfB_num_ (@numtype.I64) (c_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.const_I64 (C := C) (c_nt := c_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_num__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_CONST_2 : (f0 : numtype) → (f1 : num_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CONST f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F32, c_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && (wfB_num_ (@numtype.F32) (c_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.const_F32 (C := C) (c_nt := c_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_num__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_CONST_3 : (f0 : numtype) → (f1 : num_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CONST f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F64, c_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && (wfB_num_ (@numtype.F64) (c_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.const_F64 (C := C) (c_nt := c_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_num__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_CONST (C : context) (f0 : numtype) (f1 : num_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.CONST f0 f1) o} :=
    sol_I_CONST_0 f0 f1 C stk t1h t2h
    <|> sol_I_CONST_1 f0 f1 C stk t1h t2h
    <|> sol_I_CONST_2 f0 f1 C stk t1h t2h
    <|> sol_I_CONST_3 f0 f1 C stk t1h t2h

def sol_I_UNOP_0 : (f0 : numtype) → (f1 : unop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.UNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I32, unop_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && (wfB_unop_ (@numtype.I32) (unop_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.unop_I32 (C := C) (unop_nt := unop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_unop__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_UNOP_1 : (f0 : numtype) → (f1 : unop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.UNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I64, unop_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && (wfB_unop_ (@numtype.I64) (unop_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.unop_I64 (C := C) (unop_nt := unop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_unop__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_UNOP_2 : (f0 : numtype) → (f1 : unop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.UNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F32, unop_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && (wfB_unop_ (@numtype.F32) (unop_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.unop_F32 (C := C) (unop_nt := unop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_unop__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_UNOP_3 : (f0 : numtype) → (f1 : unop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.UNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F64, unop_nt =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && (wfB_unop_ (@numtype.F64) (unop_nt))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.unop_F64 (C := C) (unop_nt := unop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_unop__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_UNOP (C : context) (f0 : numtype) (f1 : unop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.UNOP f0 f1) o} :=
    sol_I_UNOP_0 f0 f1 C stk t1h t2h
    <|> sol_I_UNOP_1 f0 f1 C stk t1h t2h
    <|> sol_I_UNOP_2 f0 f1 C stk t1h t2h
    <|> sol_I_UNOP_3 f0 f1 C stk t1h t2h

def sol_I_BINOP_0 : (f0 : numtype) → (f1 : binop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BINOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I32, binop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32), numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32), numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; have h0 := hc; exact Instr_ok.binop_I32 (C := C) (binop_nt := binop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_BINOP_1 : (f0 : numtype) → (f1 : binop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BINOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I64, binop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64), numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64), numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; have h0 := hc; exact Instr_ok.binop_I64 (C := C) (binop_nt := binop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_BINOP_2 : (f0 : numtype) → (f1 : binop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BINOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F32, binop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32), numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32), numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; have h0 := hc; exact Instr_ok.binop_F32 (C := C) (binop_nt := binop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_BINOP_3 : (f0 : numtype) → (f1 : binop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.BINOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F64, binop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64), numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64), numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; have h0 := hc; exact Instr_ok.binop_F64 (C := C) (binop_nt := binop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_BINOP (C : context) (f0 : numtype) (f1 : binop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.BINOP f0 f1) o} :=
    sol_I_BINOP_0 f0 f1 C stk t1h t2h
    <|> sol_I_BINOP_1 f0 f1 C stk t1h t2h
    <|> sol_I_BINOP_2 f0 f1 C stk t1h t2h
    <|> sol_I_BINOP_3 f0 f1 C stk t1h t2h

def sol_I_TESTOP_0 : (f0 : numtype) → (f1 : testop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.TESTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I32, testop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.testop_I32 (C := C) (testop_nt := testop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_TESTOP_1 : (f0 : numtype) → (f1 : testop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.TESTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I64, testop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.testop_I64 (C := C) (testop_nt := testop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_TESTOP_2 : (f0 : numtype) → (f1 : testop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.TESTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F32, testop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.testop_F32 (C := C) (testop_nt := testop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_TESTOP_3 : (f0 : numtype) → (f1 : testop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.TESTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F64, testop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.testop_F64 (C := C) (testop_nt := testop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_TESTOP (C : context) (f0 : numtype) (f1 : testop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.TESTOP f0 f1) o} :=
    sol_I_TESTOP_0 f0 f1 C stk t1h t2h
    <|> sol_I_TESTOP_1 f0 f1 C stk t1h t2h
    <|> sol_I_TESTOP_2 f0 f1 C stk t1h t2h
    <|> sol_I_TESTOP_3 f0 f1 C stk t1h t2h

def sol_I_RELOP_0 : (f0 : numtype) → (f1 : relop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RELOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I32, relop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32), numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32), numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.relop_I32 (C := C) (relop_nt := relop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_RELOP_1 : (f0 : numtype) → (f1 : relop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RELOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.I64, relop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64), numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64), numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.relop_I64 (C := C) (relop_nt := relop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_RELOP_2 : (f0 : numtype) → (f1 : relop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RELOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F32, relop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32), numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32), numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.relop_F32 (C := C) (relop_nt := relop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_RELOP_3 : (f0 : numtype) → (f1 : relop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.RELOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @numtype.F64, relop_nt =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64), numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64), numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.relop_F64 (C := C) (relop_nt := relop_nt) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_RELOP (C : context) (f0 : numtype) (f1 : relop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.RELOP f0 f1) o} :=
    sol_I_RELOP_0 f0 f1 C stk t1h t2h
    <|> sol_I_RELOP_1 f0 f1 C stk t1h t2h
    <|> sol_I_RELOP_2 f0 f1 C stk t1h t2h
    <|> sol_I_RELOP_3 f0 f1 C stk t1h t2h

def sol_I_CVTOP_0 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I32, @numtype.I32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && (wfB_cvtop__ (@numtype.I32) (@numtype.I32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I32_I32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_1 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I32, @numtype.I64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && (wfB_cvtop__ (@numtype.I64) (@numtype.I32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I32_I64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_2 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I32, @numtype.F32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && (wfB_cvtop__ (@numtype.F32) (@numtype.I32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I32_F32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_3 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I32, @numtype.F64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)]))).isSome = true) && (wfB_cvtop__ (@numtype.F64) (@numtype.I32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I32_F64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_4 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I64, @numtype.I32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && (wfB_cvtop__ (@numtype.I32) (@numtype.I64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I64_I32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_5 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I64, @numtype.I64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && (wfB_cvtop__ (@numtype.I64) (@numtype.I64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I64_I64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_6 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I64, @numtype.F32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && (wfB_cvtop__ (@numtype.F32) (@numtype.I64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I64_F32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_7 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.I64, @numtype.F64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)]))).isSome = true) && (wfB_cvtop__ (@numtype.F64) (@numtype.I64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_I64_F64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_8 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F32, @numtype.I32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && (wfB_cvtop__ (@numtype.I32) (@numtype.F32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F32_I32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_9 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F32, @numtype.I64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && (wfB_cvtop__ (@numtype.I64) (@numtype.F32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F32_I64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_10 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F32, @numtype.F32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && (wfB_cvtop__ (@numtype.F32) (@numtype.F32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F32_F32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_11 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F32, @numtype.F64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)]))).isSome = true) && (wfB_cvtop__ (@numtype.F64) (@numtype.F32) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F32_F64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_12 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F64, @numtype.I32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && (wfB_cvtop__ (@numtype.I32) (@numtype.F64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F64_I32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_13 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F64, @numtype.I64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.I64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && (wfB_cvtop__ (@numtype.I64) (@numtype.F64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.I64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F64_I64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_14 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F64, @numtype.F32, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F32)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && (wfB_cvtop__ (@numtype.F32) (@numtype.F64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F32)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F64_F32 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP_15 : (f0 : numtype) → (f1 : numtype) → (f2 : cvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | @numtype.F64, @numtype.F64, cvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype (@numtype.F64)]))).isSome = true) && (wfB_cvtop__ (@numtype.F64) (@numtype.F64) (cvtop))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])) ([]) (@list.«%» (valtype) ([numtype.to_valtype (@numtype.F64)])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.cvtop_F64_F64 (C := C) (cvtop := cvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_cvtop___sound h2)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_CVTOP (C : context) (f0 : numtype) (f1 : numtype) (f2 : cvtop__ (f1) (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.CVTOP f0 f1 f2) o} :=
    sol_I_CVTOP_0 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_1 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_2 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_3 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_4 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_5 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_6 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_7 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_8 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_9 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_10 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_11 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_12 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_13 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_14 f0 f1 f2 C stk t1h t2h
    <|> sol_I_CVTOP_15 f0 f1 f2 C stk t1h t2h

def sol_I_VCONST_0 : (f0 : vectype) → (f1 : vec_ (vectype.to_Vnn (f0))) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VCONST f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @vectype.V128, c =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && (wfB_vec_ (@Vnn.V128) (c))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vconst (C := C) (c := c) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_vec__sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VCONST (C : context) (f0 : vectype) (f1 : vec_ (vectype.to_Vnn (f0))) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VCONST f0 f1) o} :=
    sol_I_VCONST_0 f0 f1 C stk t1h t2h

def sol_I_VVUNOP_0 : (f0 : vectype) → (f1 : vvunop) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVUNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @vectype.V128, vvunop' =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; have h0 := hc; exact Instr_ok.vvunop (C := C) (vvunop' := vvunop') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VVUNOP (C : context) (f0 : vectype) (f1 : vvunop) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVUNOP f0 f1) o} :=
    sol_I_VVUNOP_0 f0 f1 C stk t1h t2h

def sol_I_VVBINOP_0 : (f0 : vectype) → (f1 : vvbinop) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVBINOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @vectype.V128, vvbinop' =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; have h0 := hc; exact Instr_ok.vvbinop (C := C) (vvbinop' := vvbinop') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VVBINOP (C : context) (f0 : vectype) (f1 : vvbinop) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVBINOP f0 f1) o} :=
    sol_I_VVBINOP_0 f0 f1 C stk t1h t2h

def sol_I_VVTERNOP_0 : (f0 : vectype) → (f1 : vvternop) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVTERNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @vectype.V128, vvternop' =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; have h0 := hc; exact Instr_ok.vvternop (C := C) (vvternop' := vvternop') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VVTERNOP (C : context) (f0 : vectype) (f1 : vvternop) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVTERNOP f0 f1) o} :=
    sol_I_VVTERNOP_0 f0 f1 C stk t1h t2h

def sol_I_VVTESTOP_0 : (f0 : vectype) → (f1 : vvtestop) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVTESTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | @vectype.V128, vvtestop' =>
        fun C stk t1h t2h =>
            if hc : decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; have h0 := hc; exact Instr_ok.vvtestop (C := C) (vvtestop' := vvtestop') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VVTESTOP (C : context) (f0 : vectype) (f1 : vvtestop) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VVTESTOP f0 f1) o} :=
    sol_I_VVTESTOP_0 f0 f1 C stk t1h t2h

def sol_I_VUNOP_0 : (f0 : shape) → (f1 : vunop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VUNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vunop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_shape (sh)) && (wfB_vunop_ (sh) (vunop)))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.vunop (C := C) (sh := sh) (vunop := vunop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2) (wfB_vunop__sound h3)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VUNOP (C : context) (f0 : shape) (f1 : vunop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VUNOP f0 f1) o} :=
    sol_I_VUNOP_0 f0 f1 C stk t1h t2h

def sol_I_VBINOP_0 : (f0 : shape) → (f1 : vbinop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VBINOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vbinop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_shape (sh)) && (wfB_vbinop_ (sh) (vbinop)))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.vbinop (C := C) (sh := sh) (vbinop := vbinop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2) (wfB_vbinop__sound h3)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VBINOP (C : context) (f0 : shape) (f1 : vbinop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VBINOP f0 f1) o} :=
    sol_I_VBINOP_0 f0 f1 C stk t1h t2h

def sol_I_VTERNOP_0 : (f0 : shape) → (f1 : vternop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VTERNOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vternop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && (wfB_shape (sh))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vternop (C := C) (sh := sh) (vternop := vternop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VTERNOP (C : context) (f0 : shape) (f1 : vternop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VTERNOP f0 f1) o} :=
    sol_I_VTERNOP_0 f0 f1 C stk t1h t2h

def sol_I_VTESTOP_0 : (f0 : shape) → (f1 : vtestop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VTESTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vtestop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) && (wfB_shape (sh))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vtestop (C := C) (sh := sh) (vtestop := vtestop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VTESTOP (C : context) (f0 : shape) (f1 : vtestop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VTESTOP f0 f1) o} :=
    sol_I_VTESTOP_0 f0 f1 C stk t1h t2h

def sol_I_VRELOP_0 : (f0 : shape) → (f1 : vrelop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VRELOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vrelop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_shape (sh)) && (wfB_vrelop_ (sh) (vrelop)))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; have h3 := hr1; exact Instr_ok.vrelop (C := C) (sh := sh) (vrelop := vrelop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2) (wfB_vrelop__sound h3)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VRELOP (C : context) (f0 : shape) (f1 : vrelop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VRELOP f0 f1) o} :=
    sol_I_VRELOP_0 f0 f1 C stk t1h t2h

def sol_I_VSHIFTOP_0 : (f0 : ishape) → (f1 : vshiftop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSHIFTOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vshiftop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.I32])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && (wfB_ishape (sh))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.I32])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vshiftop (C := C) (sh := sh) (vshiftop := vshiftop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_ishape_sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VSHIFTOP (C : context) (f0 : ishape) (f1 : vshiftop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSHIFTOP f0 f1) o} :=
    sol_I_VSHIFTOP_0 f0 f1 C stk t1h t2h

def sol_I_VBITMASK_0 : (f0 : ishape) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VBITMASK f0) o} :=
    fun f0 => (match f0 with
      | sh =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.I32]))).isSome = true) && (wfB_ishape (sh))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.I32])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vbitmask (C := C) (sh := sh) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_ishape_sound h2)⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_VBITMASK (C : context) (f0 : ishape) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VBITMASK f0) o} :=
    sol_I_VBITMASK_0 f0 C stk t1h t2h

def sol_I_VSWIZZLOP_0 : (f0 : bshape) → (f1 : vswizzlop_ (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSWIZZLOP f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, vswizzlop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && (wfB_bshape (sh))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vswizzlop (C := C) (sh := sh) (vswizzlop := vswizzlop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_bshape_sound h2)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VSWIZZLOP (C : context) (f0 : bshape) (f1 : vswizzlop_ (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSWIZZLOP f0 f1) o} :=
    sol_I_VSWIZZLOP_0 f0 f1 C stk t1h t2h

def sol_I_VSHUFFLE_0 : (f0 : bshape) → (f1 : List (laneidx)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSHUFFLE f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, «i*» =>
        fun C stk t1h t2h =>
            if hc : (decide ((Jeongbon.Decode.vshuffleOk (sh) («i*»)).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_bshape (sh)) && ((«i*»).all (fun v1 => (wfB_laneidx (v1))) && (zall1 ((«i*»)) (fun i => decide ((decide (((i).1) < ((2 : Nat) * ((match «$dim» (((match sh with | bshape.«%» x0 => x0))) with | dim.«%» x0 => x0))))) = true))))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.vshuffle (C := C) (sh := sh) («i*» := «i*») (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.vshuffle_ok_eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_bshape_sound h3) (allL2 h4 (fun v1 hv2 => (wfB_laneidx_sound hv2))) (fun v2 hi i e0 => by have hq2 := zall1_sound h5 v2 i e0; (try simp only [] at hq2); exact (by have hh := of_decide_eq_true hq2; (try simp only [decide_to_cls] at hh ⊢); exact hh))⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VSHUFFLE (C : context) (f0 : bshape) (f1 : List (laneidx)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSHUFFLE f0 f1) o} :=
    sol_I_VSHUFFLE_0 f0 f1 C stk t1h t2h

def sol_I_VSPLAT_0 : (f0 : shape) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSPLAT f0) o} :=
    fun f0 => (match f0 with
      | sh =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype («$unpackshape» (sh))])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && (wfB_shape (sh))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([numtype.to_valtype («$unpackshape» (sh))])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; have h2 := hr0; exact Instr_ok.vsplat (C := C) (sh := sh) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2)⟩ else none
      | _ => fun _ _ _ _ => none)

def sol_I_VSPLAT (C : context) (f0 : shape) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VSPLAT f0) o} :=
    sol_I_VSPLAT_0 f0 C stk t1h t2h

def sol_I_VEXTRACT_LANE_0 : (f0 : shape) → (f1 : Option (sx)) → (f2 : laneidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTRACT_LANE f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | sh, «sx?», i =>
        fun C stk t1h t2h =>
            if hc : (decide ((Jeongbon.Decode.vextractOk (sh) («sx?») (i)).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([numtype.to_valtype («$unpackshape» (sh))]))).isSome = true) && ((wfB_shape (sh)) && ((wfB_laneidx (i)) && decide ((decide (((i).1) < ((match «$dim» (sh) with | dim.«%» x0 => x0)))) = true))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([numtype.to_valtype («$unpackshape» (sh))])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; obtain ⟨h4, hr3⟩ := andT hr2; have h5 := hr3; exact Instr_ok.vextract_lane (C := C) (sh := sh) («sx?» := «sx?») (i := i) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.vextract_ok_eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h3) (wfB_laneidx_sound h4) (by have hh := of_decide_eq_true h5; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VEXTRACT_LANE (C : context) (f0 : shape) (f1 : Option (sx)) (f2 : laneidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTRACT_LANE f0 f1 f2) o} :=
    sol_I_VEXTRACT_LANE_0 f0 f1 f2 C stk t1h t2h

def sol_I_VREPLACE_LANE_0 : (f0 : shape) → (f1 : laneidx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VREPLACE_LANE f0 f1) o} :=
    fun f0 f1 => (match f0, f1 with
      | sh, i =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, numtype.to_valtype («$unpackshape» (sh))])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_shape (sh)) && ((wfB_laneidx (i)) && decide ((decide (((i).1) < ((match «$dim» (sh) with | dim.«%» x0 => x0)))) = true)))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, numtype.to_valtype («$unpackshape» (sh))])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.vreplace_lane (C := C) (sh := sh) (i := i) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2) (wfB_laneidx_sound h3) (by have hh := of_decide_eq_true h4; (try simp only [decide_to_cls] at hh ⊢); exact hh)⟩ else none
      | _, _ => fun _ _ _ _ => none)

def sol_I_VREPLACE_LANE (C : context) (f0 : shape) (f1 : laneidx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VREPLACE_LANE f0 f1) o} :=
    sol_I_VREPLACE_LANE_0 f0 f1 C stk t1h t2h

def sol_I_VEXTUNOP_0 : (f0 : ishape) → (f1 : ishape) → (f2 : vextunop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTUNOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | sh_1, sh_2, vextunop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_ishape (sh_1)) && ((wfB_ishape (sh_2)) && (wfB_vextunop__ (sh_2) (sh_1) (vextunop))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.vextunop (C := C) (sh_1 := sh_1) (sh_2 := sh_2) (vextunop := vextunop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_ishape_sound h2) (wfB_ishape_sound h3) (wfB_vextunop___sound h4)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VEXTUNOP (C : context) (f0 : ishape) (f1 : ishape) (f2 : vextunop__ (f1) (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTUNOP f0 f1 f2) o} :=
    sol_I_VEXTUNOP_0 f0 f1 f2 C stk t1h t2h

def sol_I_VEXTBINOP_0 : (f0 : ishape) → (f1 : ishape) → (f2 : vextbinop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTBINOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | sh_1, sh_2, vextbinop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_ishape (sh_1)) && ((wfB_ishape (sh_2)) && (wfB_vextbinop__ (sh_2) (sh_1) (vextbinop))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.vextbinop (C := C) (sh_1 := sh_1) (sh_2 := sh_2) (vextbinop := vextbinop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_ishape_sound h2) (wfB_ishape_sound h3) (wfB_vextbinop___sound h4)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VEXTBINOP (C : context) (f0 : ishape) (f1 : ishape) (f2 : vextbinop__ (f1) (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTBINOP f0 f1 f2) o} :=
    sol_I_VEXTBINOP_0 f0 f1 f2 C stk t1h t2h

def sol_I_VEXTTERNOP_0 : (f0 : ishape) → (f1 : ishape) → (f2 : vextternop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTTERNOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | sh_1, sh_2, vextternop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_ishape (sh_1)) && ((wfB_ishape (sh_2)) && (wfB_vextternop__ (sh_2) (sh_1) (vextternop))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.vextternop (C := C) (sh_1 := sh_1) (sh_2 := sh_2) (vextternop := vextternop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_ishape_sound h2) (wfB_ishape_sound h3) (wfB_vextternop___sound h4)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VEXTTERNOP (C : context) (f0 : ishape) (f1 : ishape) (f2 : vextternop__ (f1) (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VEXTTERNOP f0 f1 f2) o} :=
    sol_I_VEXTTERNOP_0 f0 f1 f2 C stk t1h t2h

def sol_I_VNARROW_0 : (f0 : ishape) → (f1 : ishape) → (f2 : sx) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VNARROW f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | sh_1, sh_2, sx' =>
        fun C stk t1h t2h =>
            if hc : (decide ((Jeongbon.Decode.okc_instr_VNARROW_ok_ (sh_1) (sh_2) (sx')).isSome = true) && (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128, @valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_ishape (sh_1)) && (wfB_ishape (sh_2))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128, @valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h1, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.vnarrow (C := C) (sh_1 := sh_1) (sh_2 := sh_2) (sx' := sx') (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_instr_VNARROW_ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) (by have hh := of_decide_eq_true h1; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_ishape_sound h3) (wfB_ishape_sound h4)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VNARROW (C : context) (f0 : ishape) (f1 : ishape) (f2 : sx) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VNARROW f0 f1 f2) o} :=
    sol_I_VNARROW_0 f0 f1 f2 C stk t1h t2h

def sol_I_VCVTOP_0 : (f0 : shape) → (f1 : shape) → (f2 : vcvtop__ (f1) (f0)) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C (@instr.VCVTOP f0 f1 f2) o} :=
    fun f0 f1 f2 => (match f0, f1, f2 with
      | sh_1, sh_2, vcvtop =>
        fun C stk t1h t2h =>
            if hc : (decide (((Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128])) >>= fun _ => (Jeongbon.Decode.okc_list___ok_ (valtype) ([@valtype.V128]))).isSome = true) && ((wfB_shape (sh_1)) && ((wfB_shape (sh_2)) && (wfB_vcvtop__ (sh_2) (sh_1) (vcvtop))))) = true then some ⟨@instrtype.«%->_%%» (@list.«%» (valtype) ([@valtype.V128])) ([]) (@list.«%» (valtype) ([@valtype.V128])), by intro hC; obtain ⟨h0, hr0⟩ := andT hc; obtain ⟨h2, hr1⟩ := andT hr0; obtain ⟨h3, hr2⟩ := andT hr1; have h4 := hr2; exact Instr_ok.vcvtop (C := C) (sh_1 := sh_1) (sh_2 := sh_2) (vcvtop := vcvtop) (by have hh := of_decide_eq_true h0; simp only [← Jeongbon.Decode.okc_list___ok__eq] at hh; (try simp only [decide_to_cls] at hh ⊢); exact hh) hC (wfB_shape_sound h2) (wfB_shape_sound h3) (wfB_vcvtop___sound h4)⟩ else none
      | _, _, _ => fun _ _ _ _ => none)

def sol_I_VCVTOP (C : context) (f0 : shape) (f1 : shape) (f2 : vcvtop__ (f1) (f0)) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C (@instr.VCVTOP f0 f1 f2) o} :=
    sol_I_VCVTOP_0 f0 f1 f2 C stk t1h t2h

def sol_Instr_disp : (a1 : instr) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C a1 o}
  | .NOP  => fun C stk t1h t2h => sol_I_NOP C  stk t1h t2h
  | .UNREACHABLE  => fun C stk t1h t2h => sol_I_UNREACHABLE C  stk t1h t2h
  | .DROP  => fun C stk t1h t2h => sol_I_DROP C  stk t1h t2h
  | .SELECT f0 => fun C stk t1h t2h => sol_I_SELECT C f0 stk t1h t2h
  | .BR f0 => fun C stk t1h t2h => sol_I_BR C f0 stk t1h t2h
  | .BR_IF f0 => fun C stk t1h t2h => sol_I_BR_IF C f0 stk t1h t2h
  | .BR_TABLE f0 f1 => fun C stk t1h t2h => sol_I_BR_TABLE C f0 f1 stk t1h t2h
  | .BR_ON_NULL f0 => fun C stk t1h t2h => sol_I_BR_ON_NULL C f0 stk t1h t2h
  | .BR_ON_NON_NULL f0 => fun C stk t1h t2h => sol_I_BR_ON_NON_NULL C f0 stk t1h t2h
  | .BR_ON_CAST f0 f1 f2 => fun C stk t1h t2h => sol_I_BR_ON_CAST C f0 f1 f2 stk t1h t2h
  | .BR_ON_CAST_FAIL f0 f1 f2 => fun C stk t1h t2h => sol_I_BR_ON_CAST_FAIL C f0 f1 f2 stk t1h t2h
  | .CALL f0 => fun C stk t1h t2h => sol_I_CALL C f0 stk t1h t2h
  | .CALL_REF f0 => fun C stk t1h t2h => sol_I_CALL_REF C f0 stk t1h t2h
  | .CALL_INDIRECT f0 f1 => fun C stk t1h t2h => sol_I_CALL_INDIRECT C f0 f1 stk t1h t2h
  | .RETURN  => fun C stk t1h t2h => sol_I_RETURN C  stk t1h t2h
  | .RETURN_CALL f0 => fun C stk t1h t2h => sol_I_RETURN_CALL C f0 stk t1h t2h
  | .RETURN_CALL_REF f0 => fun C stk t1h t2h => sol_I_RETURN_CALL_REF C f0 stk t1h t2h
  | .RETURN_CALL_INDIRECT f0 f1 => fun C stk t1h t2h => sol_I_RETURN_CALL_INDIRECT C f0 f1 stk t1h t2h
  | .THROW f0 => fun C stk t1h t2h => sol_I_THROW C f0 stk t1h t2h
  | .THROW_REF  => fun C stk t1h t2h => sol_I_THROW_REF C  stk t1h t2h
  | .«REF.NULL» f0 => fun C stk t1h t2h => sol_I_REF_NULL C f0 stk t1h t2h
  | .«REF.FUNC» f0 => fun C stk t1h t2h => sol_I_REF_FUNC C f0 stk t1h t2h
  | .«REF.I31»  => fun C stk t1h t2h => sol_I_REF_I31 C  stk t1h t2h
  | .«REF.IS_NULL»  => fun C stk t1h t2h => sol_I_REF_IS_NULL C  stk t1h t2h
  | .«REF.AS_NON_NULL»  => fun C stk t1h t2h => sol_I_REF_AS_NON_NULL C  stk t1h t2h
  | .«REF.EQ»  => fun C stk t1h t2h => sol_I_REF_EQ C  stk t1h t2h
  | .«REF.TEST» f0 => fun C stk t1h t2h => sol_I_REF_TEST C f0 stk t1h t2h
  | .«REF.CAST» f0 => fun C stk t1h t2h => sol_I_REF_CAST C f0 stk t1h t2h
  | .«I31.GET» f0 => fun C stk t1h t2h => sol_I_I31_GET C f0 stk t1h t2h
  | .«STRUCT.NEW» f0 => fun C stk t1h t2h => sol_I_STRUCT_NEW C f0 stk t1h t2h
  | .«STRUCT.NEW_DEFAULT» f0 => fun C stk t1h t2h => sol_I_STRUCT_NEW_DEFAULT C f0 stk t1h t2h
  | .«STRUCT.GET» f0 f1 f2 => fun C stk t1h t2h => sol_I_STRUCT_GET C f0 f1 f2 stk t1h t2h
  | .«STRUCT.SET» f0 f1 => fun C stk t1h t2h => sol_I_STRUCT_SET C f0 f1 stk t1h t2h
  | .«ARRAY.NEW» f0 => fun C stk t1h t2h => sol_I_ARRAY_NEW C f0 stk t1h t2h
  | .«ARRAY.NEW_DEFAULT» f0 => fun C stk t1h t2h => sol_I_ARRAY_NEW_DEFAULT C f0 stk t1h t2h
  | .«ARRAY.NEW_FIXED» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_NEW_FIXED C f0 f1 stk t1h t2h
  | .«ARRAY.NEW_ELEM» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_NEW_ELEM C f0 f1 stk t1h t2h
  | .«ARRAY.NEW_DATA» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_NEW_DATA C f0 f1 stk t1h t2h
  | .«ARRAY.GET» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_GET C f0 f1 stk t1h t2h
  | .«ARRAY.SET» f0 => fun C stk t1h t2h => sol_I_ARRAY_SET C f0 stk t1h t2h
  | .«ARRAY.LEN»  => fun C stk t1h t2h => sol_I_ARRAY_LEN C  stk t1h t2h
  | .«ARRAY.FILL» f0 => fun C stk t1h t2h => sol_I_ARRAY_FILL C f0 stk t1h t2h
  | .«ARRAY.COPY» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_COPY C f0 f1 stk t1h t2h
  | .«ARRAY.INIT_ELEM» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_INIT_ELEM C f0 f1 stk t1h t2h
  | .«ARRAY.INIT_DATA» f0 f1 => fun C stk t1h t2h => sol_I_ARRAY_INIT_DATA C f0 f1 stk t1h t2h
  | .«EXTERN.CONVERT_ANY»  => fun C stk t1h t2h => sol_I_EXTERN_CONVERT_ANY C  stk t1h t2h
  | .«ANY.CONVERT_EXTERN»  => fun C stk t1h t2h => sol_I_ANY_CONVERT_EXTERN C  stk t1h t2h
  | .«LOCAL.GET» f0 => fun C stk t1h t2h => sol_I_LOCAL_GET C f0 stk t1h t2h
  | .«LOCAL.SET» f0 => fun C stk t1h t2h => sol_I_LOCAL_SET C f0 stk t1h t2h
  | .«LOCAL.TEE» f0 => fun C stk t1h t2h => sol_I_LOCAL_TEE C f0 stk t1h t2h
  | .«GLOBAL.GET» f0 => fun C stk t1h t2h => sol_I_GLOBAL_GET C f0 stk t1h t2h
  | .«GLOBAL.SET» f0 => fun C stk t1h t2h => sol_I_GLOBAL_SET C f0 stk t1h t2h
  | .«TABLE.GET» f0 => fun C stk t1h t2h => sol_I_TABLE_GET C f0 stk t1h t2h
  | .«TABLE.SET» f0 => fun C stk t1h t2h => sol_I_TABLE_SET C f0 stk t1h t2h
  | .«TABLE.SIZE» f0 => fun C stk t1h t2h => sol_I_TABLE_SIZE C f0 stk t1h t2h
  | .«TABLE.GROW» f0 => fun C stk t1h t2h => sol_I_TABLE_GROW C f0 stk t1h t2h
  | .«TABLE.FILL» f0 => fun C stk t1h t2h => sol_I_TABLE_FILL C f0 stk t1h t2h
  | .«TABLE.COPY» f0 f1 => fun C stk t1h t2h => sol_I_TABLE_COPY C f0 f1 stk t1h t2h
  | .«TABLE.INIT» f0 f1 => fun C stk t1h t2h => sol_I_TABLE_INIT C f0 f1 stk t1h t2h
  | .«ELEM.DROP» f0 => fun C stk t1h t2h => sol_I_ELEM_DROP C f0 stk t1h t2h
  | .«MEMORY.SIZE» f0 => fun C stk t1h t2h => sol_I_MEMORY_SIZE C f0 stk t1h t2h
  | .«MEMORY.GROW» f0 => fun C stk t1h t2h => sol_I_MEMORY_GROW C f0 stk t1h t2h
  | .«MEMORY.FILL» f0 => fun C stk t1h t2h => sol_I_MEMORY_FILL C f0 stk t1h t2h
  | .«MEMORY.COPY» f0 f1 => fun C stk t1h t2h => sol_I_MEMORY_COPY C f0 f1 stk t1h t2h
  | .«MEMORY.INIT» f0 f1 => fun C stk t1h t2h => sol_I_MEMORY_INIT C f0 f1 stk t1h t2h
  | .«DATA.DROP» f0 => fun C stk t1h t2h => sol_I_DATA_DROP C f0 stk t1h t2h
  | .«ATOMIC.LOAD» f0 f1 f2 f3 => fun C stk t1h t2h => sol_I_ATOMIC_LOAD C f0 f1 f2 f3 stk t1h t2h
  | .«ATOMIC.STORE» f0 f1 f2 f3 => fun C stk t1h t2h => sol_I_ATOMIC_STORE C f0 f1 f2 f3 stk t1h t2h
  | .«ATOMIC.RMW» f0 f1 f2 f3 f4 => fun C stk t1h t2h => sol_I_ATOMIC_RMW C f0 f1 f2 f3 f4 stk t1h t2h
  | .«ATOMIC.CMPXCHG» f0 f1 f2 f3 => fun C stk t1h t2h => sol_I_ATOMIC_CMPXCHG C f0 f1 f2 f3 stk t1h t2h
  | .«MEMORY.ATOMIC.NOTIFY» f0 f1 => fun C stk t1h t2h => sol_I_MEMORY_ATOMIC_NOTIFY C f0 f1 stk t1h t2h
  | .«MEMORY.ATOMIC.WAIT» f0 f1 f2 => fun C stk t1h t2h => sol_I_MEMORY_ATOMIC_WAIT C f0 f1 f2 stk t1h t2h
  | .«ATOMIC.FENCE»  => fun C stk t1h t2h => sol_I_ATOMIC_FENCE C  stk t1h t2h
  | .LOAD f0 f1 f2 f3 => fun C stk t1h t2h => sol_I_LOAD C f0 f1 f2 f3 stk t1h t2h
  | .STORE f0 f1 f2 f3 => fun C stk t1h t2h => sol_I_STORE C f0 f1 f2 f3 stk t1h t2h
  | .VLOAD f0 f1 f2 f3 => fun C stk t1h t2h => sol_I_VLOAD C f0 f1 f2 f3 stk t1h t2h
  | .VLOAD_LANE f0 f1 f2 f3 f4 => fun C stk t1h t2h => sol_I_VLOAD_LANE C f0 f1 f2 f3 f4 stk t1h t2h
  | .VSTORE f0 f1 f2 => fun C stk t1h t2h => sol_I_VSTORE C f0 f1 f2 stk t1h t2h
  | .VSTORE_LANE f0 f1 f2 f3 f4 => fun C stk t1h t2h => sol_I_VSTORE_LANE C f0 f1 f2 f3 f4 stk t1h t2h
  | .CONST f0 f1 => fun C stk t1h t2h => sol_I_CONST C f0 f1 stk t1h t2h
  | .UNOP f0 f1 => fun C stk t1h t2h => sol_I_UNOP C f0 f1 stk t1h t2h
  | .BINOP f0 f1 => fun C stk t1h t2h => sol_I_BINOP C f0 f1 stk t1h t2h
  | .TESTOP f0 f1 => fun C stk t1h t2h => sol_I_TESTOP C f0 f1 stk t1h t2h
  | .RELOP f0 f1 => fun C stk t1h t2h => sol_I_RELOP C f0 f1 stk t1h t2h
  | .CVTOP f0 f1 f2 => fun C stk t1h t2h => sol_I_CVTOP C f0 f1 f2 stk t1h t2h
  | .VCONST f0 f1 => fun C stk t1h t2h => sol_I_VCONST C f0 f1 stk t1h t2h
  | .VVUNOP f0 f1 => fun C stk t1h t2h => sol_I_VVUNOP C f0 f1 stk t1h t2h
  | .VVBINOP f0 f1 => fun C stk t1h t2h => sol_I_VVBINOP C f0 f1 stk t1h t2h
  | .VVTERNOP f0 f1 => fun C stk t1h t2h => sol_I_VVTERNOP C f0 f1 stk t1h t2h
  | .VVTESTOP f0 f1 => fun C stk t1h t2h => sol_I_VVTESTOP C f0 f1 stk t1h t2h
  | .VUNOP f0 f1 => fun C stk t1h t2h => sol_I_VUNOP C f0 f1 stk t1h t2h
  | .VBINOP f0 f1 => fun C stk t1h t2h => sol_I_VBINOP C f0 f1 stk t1h t2h
  | .VTERNOP f0 f1 => fun C stk t1h t2h => sol_I_VTERNOP C f0 f1 stk t1h t2h
  | .VTESTOP f0 f1 => fun C stk t1h t2h => sol_I_VTESTOP C f0 f1 stk t1h t2h
  | .VRELOP f0 f1 => fun C stk t1h t2h => sol_I_VRELOP C f0 f1 stk t1h t2h
  | .VSHIFTOP f0 f1 => fun C stk t1h t2h => sol_I_VSHIFTOP C f0 f1 stk t1h t2h
  | .VBITMASK f0 => fun C stk t1h t2h => sol_I_VBITMASK C f0 stk t1h t2h
  | .VSWIZZLOP f0 f1 => fun C stk t1h t2h => sol_I_VSWIZZLOP C f0 f1 stk t1h t2h
  | .VSHUFFLE f0 f1 => fun C stk t1h t2h => sol_I_VSHUFFLE C f0 f1 stk t1h t2h
  | .VSPLAT f0 => fun C stk t1h t2h => sol_I_VSPLAT C f0 stk t1h t2h
  | .VEXTRACT_LANE f0 f1 f2 => fun C stk t1h t2h => sol_I_VEXTRACT_LANE C f0 f1 f2 stk t1h t2h
  | .VREPLACE_LANE f0 f1 => fun C stk t1h t2h => sol_I_VREPLACE_LANE C f0 f1 stk t1h t2h
  | .VEXTUNOP f0 f1 f2 => fun C stk t1h t2h => sol_I_VEXTUNOP C f0 f1 f2 stk t1h t2h
  | .VEXTBINOP f0 f1 f2 => fun C stk t1h t2h => sol_I_VEXTBINOP C f0 f1 f2 stk t1h t2h
  | .VEXTTERNOP f0 f1 f2 => fun C stk t1h t2h => sol_I_VEXTTERNOP C f0 f1 f2 stk t1h t2h
  | .VNARROW f0 f1 f2 => fun C stk t1h t2h => sol_I_VNARROW C f0 f1 f2 stk t1h t2h
  | .VCVTOP f0 f1 f2 => fun C stk t1h t2h => sol_I_VCVTOP C f0 f1 f2 stk t1h t2h
  | _ => fun _ _ _ _ => none

def sol_Instr_ok (C : context) (a1 : instr) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C a1 o} :=
  sol_Instr_disp a1 C stk t1h t2h

end

end Jeongbon.Valid
