import Jeongbon.Lib.AbiLoad
import Jeongbon.Lib.AbiStore2

/-!
# 평탄 값 (무신뢰, design.md 8.12.1의 1)

`HoldsFlat cx M e t vi v L`: 코어 값들 `vi`(가진 타입과 값)가 타입 `t`의 값 `v`이다. 메모리에 놓이는 부분은 블록 `L`에 있다.
`e`가 참이면 정한 표현 그대로다(작은 정수의 윗자리까지 정해진다). 내린 값은 언제나 그렇고, 들어올릴 때는 그럴 필요가 없다.
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-- `join`의 순서: `w`는 `h`로 합쳐질 수 있다 -/
def Below : CoreValType → CoreValType → Bool
  | .i32, .i32 | .i32, .i64 | .f32, .f32 | .f32, .i32 | .f32, .i64 | .f64, .f64 | .f64, .i64 | .i64, .i64 => true
  | _, _ => false

theorem Below.refl (a : CoreValType) : Below a a = true := by cases a <;> rfl
theorem Below.trans {a b c : CoreValType} : Below a b = true → Below b c = true → Below a c = true := by cases a <;> cases b <;> cases c <;> decide
theorem Below.joinL (a b : CoreValType) : Below a (join a b) = true := by cases a <;> cases b <;> decide
theorem Below.joinR (a b : CoreValType) : Below b (join a b) = true := by cases a <;> cases b <;> decide

/-- 앞쪽 자리마다 합쳐질 수 있다 -/
def PreB : List CoreValType → List CoreValType → Prop
  | [], _ => True
  | _ :: _, [] => False
  | h :: hs, f :: fs => Below h f = true ∧ PreB hs fs

theorem PreB.refl : ∀ a, PreB a a
  | [] => trivial
  | a :: as => ⟨Below.refl a, PreB.refl as⟩
theorem PreB.trans : ∀ {a b c}, PreB a b → PreB b c → PreB a c
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, _ :: _, h, h' => ⟨Below.trans h.1 h'.1, h.2.trans h'.2⟩
theorem PreB.joinL : ∀ a b, PreB a (joinFlat a b)
  | [], _ => trivial
  | a :: as, [] => PreB.refl _
  | a :: as, b :: bs => ⟨Below.joinL a b, PreB.joinL as bs⟩
theorem PreB.joinR : ∀ a b, PreB b (joinFlat a b)
  | [], b => by cases b <;> exact PreB.refl _
  | a :: as, [] => trivial
  | a :: as, b :: bs => ⟨Below.joinR a b, PreB.joinR as bs⟩

/-- 자리마다 `fs`의 타입으로 꺼낼 수 있다 -/
def AllB : List CoreValType → Iter → Prop
  | [], [] => True
  | f :: fs, a :: vi => Below f a.1 = true ∧ AllB fs vi
  | _, _ => False

theorem AllB.len : ∀ {fs vi}, AllB fs vi → vi.length = fs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.len]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- 갈래 안에서 타입을 바꾼 값들 -/
def retype (fs : List CoreValType) (vi : Iter) : Iter := (fs.zip vi).map fun (hv, (h0, x)) => (hv, coerce h0 hv x)

/-- 값 하나를 `w`로 꺼내면 `y`다 -/
def Cell (vi : Iter) (w : CoreValType) (y : Nat) : Prop := ∃ h x, vi = [(h, x)] ∧ Below w h = true ∧ coerce h w x = y

/-- `f`를 차례로 -/
def HFSeq (f : Iter → Val → Blks → Prop) : Iter → List Val → Blks → Prop
  | vi, [], L => vi = [] ∧ L = []
  | vi, v :: vs, L => ∃ v1 v2 L1 L2, vi = v1 ++ v2 ∧ L = L1 ++ L2 ∧ f v1 v L1 ∧ HFSeq f v2 vs L2

mutual
def HoldsFlat (cx : Opts) (M : List Nat) (e : Bool) : ValType → Iter → Val → Blks → Prop
  | .bool, vi, .bool b, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ b = decide (y ≠ 0) ∧ (e = true → y < 2)
  | .u8, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ i = (y % 2 ^ 8 : Nat) ∧ (e = true → y < 2 ^ 8)
  | .u16, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ i = (y % 2 ^ 16 : Nat) ∧ (e = true → y < 2 ^ 16)
  | .u32, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ i = (y % 2 ^ 32 : Nat) ∧ (e = true → y < 2 ^ 32)
  | .u64, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i64 y ∧ i = (y % 2 ^ 64 : Nat) ∧ (e = true → y < 2 ^ 64)
  | .s8, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ i = toSigned (y % 2 ^ 8) 8 ∧ (e = true → (y : Int) = i % 2 ^ 32)
  | .s16, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ i = toSigned (y % 2 ^ 16) 16 ∧ (e = true → (y : Int) = i % 2 ^ 32)
  | .s32, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ i = toSigned (y % 2 ^ 32) 32 ∧ (e = true → (y : Int) = i % 2 ^ 32)
  | .s64, vi, .int i, L => L = [] ∧ ∃ y, Cell vi .i64 y ∧ i = toSigned (y % 2 ^ 64) 64 ∧ (e = true → (y : Int) = i % 2 ^ 64)
  | .f32, vi, .float b, L => L = [] ∧ ∃ y, Cell vi .f32 y ∧ b = canonicalizeNan32 y
  | .f64, vi, .float b, L => L = [] ∧ ∃ y, Cell vi .f64 y ∧ b = canonicalizeNan64 y
  | .char, vi, .char c, L => L = [] ∧ Cell vi .i32 c.toNat
  | .string, vi, .string s _ _, L => ∃ v1 v2 q n b, vi = v1 ++ v2 ∧ L = [(q, b)] ∧ Cell v1 cx.ptrType q ∧ Cell v2 cx.ptrType n ∧ StrAt cx M q n s b
  | .list t l, vi, .list vs, L => match l with
    | some n => n = vs.length ∧ HFSeq (HoldsFlat cx M e t) vi vs L
    | none => ∃ v1 v2 q L', vi = v1 ++ v2 ∧ L = (q, vs.length * elemSize cx t) :: L' ∧ Cell v1 cx.ptrType q ∧ Cell v2 cx.ptrType vs.length ∧
        q = alignTo q (alignment cx t) ∧ q + vs.length * elemSize cx t ≤ M.length ∧ HoldsSeq (Holds cx M t) (elemSize cx t) q vs L'
  | .record fs, vi, .record vs, L => HFFields cx M e fs vi vs L
  | .tuple ts, vi, .record vs, L => HFTuple cx M e ts vi 0 vs L
  | .variant cs, vi, .variant l v, L => ∃ a rest k i1 i2, vi = a :: rest ∧ Cell [a] .i32 k ∧ AllB (flattenCases cx cs) rest ∧
      retype (flattenCases cx cs) rest = i1 ++ i2 ∧ HFCase cx M e cs k i1 l v L
  | .enum ls, vi, .variant l v, L => L = [] ∧ v = none ∧ ∃ k, Cell vi .i32 k ∧ ls[k]? = some l
  | .option t, vi, .variant l v, L => match v with
    | none => l = "none" ∧ L = [] ∧ ∃ a rest, vi = a :: rest ∧ Cell [a] .i32 0 ∧ AllB (joinFlat [] (flattenType cx t)) rest
    | some v => l = "some" ∧ ∃ a rest i1 i2, vi = a :: rest ∧ Cell [a] .i32 1 ∧ AllB (joinFlat [] (flattenType cx t)) rest ∧
        retype (joinFlat [] (flattenType cx t)) rest = i1 ++ i2 ∧ HoldsFlat cx M e t i1 v L
  | .result a b, vi, .variant l v, L => ∃ c rest i1 i2, vi = c :: rest ∧ AllB (joinFlat (flattenOpt cx a) (flattenOpt cx b)) rest ∧
      retype (joinFlat (flattenOpt cx a) (flattenOpt cx b)) rest = i1 ++ i2 ∧
      ((l = "ok" ∧ Cell [c] .i32 0 ∧ HFOpt cx M e a i1 v L) ∨ (l = "error" ∧ Cell [c] .i32 1 ∧ HFOpt cx M e b i1 v L))
  | .map k v, vi, .list vs, L =>
      let sz := elemSize cx (.tuple [k, v])
      ∃ v1 v2 q L', vi = v1 ++ v2 ∧ L = (q, vs.length * sz) :: L' ∧ Cell v1 cx.ptrType q ∧ Cell v2 cx.ptrType vs.length ∧
        q = alignTo q (alignment cx (.tuple [k, v])) ∧ q + vs.length * sz ≤ M.length ∧
        HoldsSeq (fun p e L => ∃ a b L1 L2, e = .record [("0", a), ("1", b)] ∧ L = L1 ++ L2 ∧ Holds cx M k p a L1 ∧
          Holds cx M v (alignTo (p + elemSize cx k) (alignment cx v)) b L2) sz q vs L'
  | .flags ls, vi, .flags fs, L => L = [] ∧ ∃ y, Cell vi .i32 y ∧ fs = unpackFlagsFromInt y ls ∧ (e = true → y < 2 ^ ls.length)
  | _, _, _, _ => False
def HFFields (cx : Opts) (M : List Nat) (e : Bool) : List (String × ValType) → Iter → List (String × Val) → Blks → Prop
  | [], vi, vs, L => vi = [] ∧ vs = [] ∧ L = []
  | (l, t) :: fs, vi, vs, L => match vs with
    | [] => False
    | (l', v) :: vs => l' = l ∧ ∃ v1 v2 L1 L2, vi = v1 ++ v2 ∧ L = L1 ++ L2 ∧ HoldsFlat cx M e t v1 v L1 ∧ HFFields cx M e fs v2 vs L2
def HFTuple (cx : Opts) (M : List Nat) (e : Bool) : List ValType → Iter → Nat → List (String × Val) → Blks → Prop
  | [], vi, _, vs, L => vi = [] ∧ vs = [] ∧ L = []
  | t :: ts, vi, i, vs, L => match vs with
    | [] => False
    | (l', v) :: vs => l' = toString i ∧ ∃ v1 v2 L1 L2, vi = v1 ++ v2 ∧ L = L1 ++ L2 ∧ HoldsFlat cx M e t v1 v L1 ∧ HFTuple cx M e ts v2 (i + 1) vs L2
def HFCase (cx : Opts) (M : List Nat) (e : Bool) : List (String × Option ValType) → Nat → Iter → String → Option Val → Blks → Prop
  | [], _, _, _, _, _ => False
  | (l', t) :: cs, k, vi, l, v, L => match k with
    | 0 => l = l' ∧ HFOpt cx M e t vi v L
    | k + 1 => HFCase cx M e cs k vi l v L
def HFOpt (cx : Opts) (M : List Nat) (e : Bool) : Option ValType → Iter → Option Val → Blks → Prop
  | none, vi, v, L => vi = [] ∧ v = none ∧ L = []
  | some t, vi, v, L => match v with
    | none => False
    | some v => HoldsFlat cx M e t vi v L
end

/-! ## 들어올리기 -/

section
variable {cx : Opts} {M : List Nat} {α β : Type} {X : Prop}

theorem lv_bind {p : LiftM α} {f : α → LiftM β} {vi vi' : Iter} {a : α} (h : evalR M (p vi) ⊑[X] some (some (a, vi'))) : evalR M ((p >>= f) vi) ⊑[X] evalR M (f a vi') :=
  ev_bind (f := fun (x : α × Iter) => f x.1 x.2) h
theorem lv_map {p : LiftM α} {f : α → β} {vi vi' : Iter} {a : α} (h : evalR M (p vi) ⊑[X] some (some (a, vi'))) : evalR M ((f <$> p) vi) ⊑[X] some (some (f a, vi')) :=
  ev_bind (f := fun (x : α × Iter) => Prog.ret (f x.1, x.2)) h
theorem lv_lift {p : Prog α} {vi : Iter} {a : α} (h : evalR M p ⊑[X] some (some a)) : evalR M (liftM p vi) ⊑[X] some (some (a, vi)) :=
  ev_bind (f := fun a => .ret (a, vi)) h
theorem lv_run {p : LiftM α} {vi vi' : Iter} {a : α} (h : evalR M (p vi) ⊑[X] some (some (a, vi'))) : evalR M (p.run' vi) ⊑[X] some (some a) :=
  ev_bind (f := fun (x : α × Iter) => Prog.ret x.1) h
theorem lv_next {vi r : Iter} {w : CoreValType} {y : Nat} (h : Cell vi w y) : evalR M (next w (vi ++ r)) ⊑[X] some (some (y, r)) := by
  obtain ⟨h, x, rfl, -, rfl⟩ := h; exact .rfl
theorem zip_left {α β : Type} : ∀ (a : List α) (b c : List β), a.length = b.length → a.zip (b ++ c) = a.zip b
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, c, h => by simp [zip_left as bs c (by simpa using h)]
theorem lv_take {fs : List CoreValType} {vi r : Iter} (h : AllB fs vi) : evalR M (takeCoerced fs (vi ++ r)) ⊑[X] some (some (retype fs vi, r)) := by
  have hl := h.len
  unfold takeCoerced
  rw [if_pos (by simp; omega)]
  simp only [evalR]
  rw [← hl, List.drop_left, zip_left _ _ _ hl.symm]
  exact .rfl

theorem lv_seq {f : Iter → Val → Blks → Prop} {g : LiftM Val} : ∀ {vs : List Val} {vi : Iter} {L : Blks} {r : Iter}, HFSeq f vi vs L →
    (∀ v1 v L1 r, (∀ b ∈ L1, b ∈ L) → f v1 v L1 → ∃ w, evalR M (g (v1 ++ r)) ⊑[X] some (some (w, r)) ∧ Same v w) →
    ∃ ws, evalR M ((List.range vs.length).mapM (fun _ => g) (vi ++ r)) ⊑[X] some (some (ws, r)) ∧ SameL vs ws := by
  have go : ∀ (is : List Nat) (vs : List Val) (vi : Iter) (L : Blks) (r : Iter), is.length = vs.length → HFSeq f vi vs L →
      (∀ v1 v L1 r, (∀ b ∈ L1, b ∈ L) → f v1 v L1 → ∃ w, evalR M (g (v1 ++ r)) ⊑[X] some (some (w, r)) ∧ Same v w) →
      ∃ ws, evalR M (is.mapM (fun _ => g) (vi ++ r)) ⊑[X] some (some (ws, r)) ∧ SameL vs ws := by
    intro is
    induction is with
    | nil =>
      intro vs vi L r hl h _
      cases vs with
      | nil => obtain ⟨rfl, -⟩ := h; exact ⟨[], by rw [List.mapM_nil]; exact .rfl, .nil⟩
      | cons => simp at hl
    | cons i is ih =>
      intro vs vi L r hl h hg
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        obtain ⟨v1, v2, L1, L2, rfl, rfl, h1, h2⟩ := h
        obtain ⟨w, e1, s1⟩ := hg v1 v L1 (v2 ++ r) (fun b hb => by simp [hb]) h1
        obtain ⟨ws, e2, s2⟩ := ih vs v2 L2 r (by simpa using hl) h2 fun v1 v L3 r hb => hg v1 v L3 r fun b hb' => by simp [hb b hb']
        refine ⟨w :: ws, ?_, .cons s1 s2⟩
        rw [List.mapM_cons, List.append_assoc]
        exact (lv_bind e1).trans ((lv_bind e2).trans .rfl)
  intro vs vi L r h hg
  exact go _ vs vi L r (by simp) h hg

mutual
/-- **평탄 값을 들어올리면 그 값이다** -/
theorem ev_flat (h0 : cx.mem = 0) {e : Bool} (t : ValType) {vi r : Iter} {v : Val} {L : Blks} (h : HoldsFlat cx M e t vi v L) (hS : X ∨ SmallB L) :
    ∃ w, evalR M (liftFlat cx t (vi ++ r)) ⊑[X] some (some (w, r)) ∧ Same v w := by
  cases t with
  | bool =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨-, y, h1, rfl, -⟩ := h
    rw [liftFlat]; exact ⟨_, (lv_bind (lv_next h1)).trans .rfl, by simp [Same]⟩
  | u8 | u16 | u32 | u64 | s8 | s16 | s32 | s64 =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨-, y, h1, rfl, -⟩ := h
    rw [liftFlat]; exact ⟨_, (lv_bind (lv_next h1)).trans .rfl, by first | (simp only [Same]; done) | (simp only [Same]; rfl)⟩
  | f32 | f64 =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨-, y, h1, rfl⟩ := h
    rw [liftFlat]; exact ⟨_, (lv_bind (lv_next h1)).trans .rfl, by simp only [Same]⟩
  | char =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    rw [liftFlat]; exact ⟨_, (lv_bind (lv_next h.2)).trans (lv_lift (ev_map ev_char)), by simp only [Same]⟩
  | string =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨v1, v2, q, n, b, rfl, rfl, h1, h2, h3⟩ := h
    obtain ⟨g, u, h4⟩ := ev_str h0 h3 (hS.imp_right fun hS => hS (q, b) (by simp))
    rw [liftFlat, List.append_assoc]
    exact ⟨_, (lv_bind (lv_next h1)).trans ((lv_bind (lv_next h2)).trans (lv_lift h4)), .str⟩
  | list t l =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    rename_i vs
    cases l with
    | some n =>
      obtain ⟨rfl, h1⟩ := h
      obtain ⟨ws, h2, h3⟩ := lv_seq (M := M) (r := r) (g := liftFlat cx t) h1 fun v1 v L1 r hL hf => ev_flat h0 t hf (hS.imp_right fun hS b hb => hS b (hL b hb))
      rw [liftFlat]; exact ⟨_, lv_map h2, .list h3⟩
    | none =>
      obtain ⟨v1, v2, q, L', rfl, rfl, h1, h2, h3, h4, h5⟩ := h
      obtain ⟨ws, h6, h7⟩ := ev_seq (M := M) (g := fun i => load cx (q + i * elemSize cx t) t) h5 fun i v L1 _ hL hf => ev_load h0 t hf (hS.imp_right fun hS b hb => hS b (by simp [hL b hb]))
      rw [liftFlat, h0, List.append_assoc]
      exact ⟨_, (lv_bind (lv_next h1)).trans ((lv_bind (lv_next h2)).trans (lv_lift ((ev_bind (ev_trapX (hS.imp_right fun hS => Nat.not_lt.mpr (hS _ (List.mem_cons_self ..))))).trans
        ((ev_bind (ev_trap (fun h => h h3))).trans ((ev_bind ev_len).trans ((ev_bind (ev_trap (Nat.not_lt.mpr h4))).trans (ev_map h6))))))), .list h7⟩
  | record fs =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨ws, h1, h2⟩ := ev_ffields h0 fs (r := r) h hS
    rw [liftFlat]; exact ⟨_, lv_map h1, .record h2⟩
  | tuple ts =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨ws, h1, h2⟩ := ev_ftuple h0 ts (r := r) h hS
    rw [liftFlat]; exact ⟨_, lv_map h1, .record h2⟩
  | variant cs =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨a, rest, k, i1, i2, rfl, h1, h2, h3, h4⟩ := h
    obtain ⟨w, h5, h6⟩ := ev_fcase h0 cs (r := i2) h4 hS
    rw [liftFlat]
    exact ⟨_, (lv_bind (vi := a :: rest ++ r) (lv_next (vi := [a]) (r := rest ++ r) h1)).trans ((lv_bind (lv_take h2)).trans (lv_lift (by rw [h3]; exact h5))), .variant h6⟩
  | enum ls =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨-, rfl, k, h1, h2⟩ := h
    rw [liftFlat]
    refine ⟨_, (lv_bind (lv_next h1)).trans ?_, .variant .none⟩
    simp only [caseAt_enum h2]; exact .rfl
  | option t =>
    cases v with
    | variant l v =>
      cases v <;> simp only [HoldsFlat] at h
      · obtain ⟨rfl, -, a, rest, rfl, h1, h2⟩ := h
        rw [liftFlat]
        exact ⟨_, (lv_bind (vi := a :: rest ++ r) (lv_next (vi := [a]) (r := rest ++ r) h1)).trans ((lv_bind (lv_take h2)).trans .rfl), .variant .none⟩
      · obtain ⟨rfl, a, rest, i1, i2, rfl, h1, h2, h3, h4⟩ := h
        obtain ⟨w, h5, h6⟩ := ev_flat h0 t (r := i2) h4 hS
        rw [liftFlat]
        exact ⟨_, (lv_bind (vi := a :: rest ++ r) (lv_next (vi := [a]) (r := rest ++ r) h1)).trans ((lv_bind (lv_take h2)).trans (lv_lift (ev_map (lv_run (by rw [h3]; exact h5))))), .variant (.some h6)⟩
    | _ => simp only [HoldsFlat] at h
  | result a b =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨c, rest, i1, i2, rfl, h2, h3, ⟨rfl, h1, h4⟩ | ⟨rfl, h1, h4⟩⟩ := h <;> rw [liftFlat]
    · obtain ⟨w, h5, h6⟩ := ev_fopt h0 a (r := i2) h4 hS
      exact ⟨_, (lv_bind (vi := c :: rest ++ r) (lv_next (vi := [c]) (r := rest ++ r) h1)).trans ((lv_bind (lv_take h2)).trans (lv_lift (ev_map (lv_run (by rw [h3]; exact h5))))), .variant h6⟩
    · obtain ⟨w, h5, h6⟩ := ev_fopt h0 b (r := i2) h4 hS
      exact ⟨_, (lv_bind (vi := c :: rest ++ r) (lv_next (vi := [c]) (r := rest ++ r) h1)).trans ((lv_bind (lv_take h2)).trans (lv_lift (ev_map (lv_run (by rw [h3]; exact h5))))), .variant h6⟩
  | map k v =>
    cases ‹Val› <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨v1, v2, q, L', rfl, rfl, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨ws, h6, h7⟩ := ev_seq (M := M) (g := fun i => do
        let p := q + i * elemSize cx (.tuple [k, v])
        let kv ← load cx p k
        let vv ← load cx (alignTo (p + elemSize cx k) (alignment cx v)) v
        pure (.record [("0", kv), ("1", vv)])) h5 fun i e L1 _ hL hf => by
      obtain ⟨a, b, L2, L3, rfl, rfl, g1, g2⟩ := hf
      obtain ⟨w1, g3, g4⟩ := ev_load h0 k g1 (hS.imp_right fun hS b hb => hS b (by simp [hL b (by simp [hb])]))
      obtain ⟨w2, g5, g6⟩ := ev_load h0 v g2 (hS.imp_right fun hS b hb => hS b (by simp [hL b (by simp [hb])]))
      exact ⟨_, (ev_bind g3).trans ((ev_bind g5).trans .rfl), .record (.cons g4 (.cons g6 .nil))⟩
    rw [liftFlat, h0, List.append_assoc]
    exact ⟨_, (lv_bind (lv_next h1)).trans ((lv_bind (lv_next h2)).trans (lv_lift ((ev_bind (ev_trapX (hS.imp_right fun hS => Nat.not_lt.mpr (hS _ (List.mem_cons_self ..))))).trans
      ((ev_bind (ev_trap (fun h => h h3))).trans ((ev_bind ev_len).trans ((ev_bind (ev_trap (Nat.not_lt.mpr h4))).trans (ev_map h6))))))), .list h7⟩
  | flags ls =>
    cases v <;> simp only [HoldsFlat] at h <;> try exact h.elim
    obtain ⟨-, y, h1, rfl, -⟩ := h
    rw [liftFlat]; exact ⟨_, (lv_bind (lv_next h1)).trans .rfl, by simp only [Same]⟩
  | errorContext | own | borrow | stream | future => simp only [HoldsFlat] at h
theorem ev_ffields (h0 : cx.mem = 0) {e : Bool} (fs : List (String × ValType)) {vi r : Iter} {vs : List (String × Val)} {L : Blks} (h : HFFields cx M e fs vi vs L) (hS : X ∨ SmallB L) :
    ∃ ws, evalR M (liftFlatFields cx fs (vi ++ r)) ⊑[X] some (some (ws, r)) ∧ SameF vs ws := by
  match fs, vs with
  | [], vs => simp only [HFFields] at h; obtain ⟨rfl, rfl, -⟩ := h; rw [liftFlatFields]; exact ⟨_, .rfl, .nil⟩
  | (l, t) :: fs, [] => simp only [HFFields] at h
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [HFFields] at h
    obtain ⟨rfl, v1, v2, L1, L2, rfl, rfl, h1, h2⟩ := h
    obtain ⟨w, h3, h4⟩ := ev_flat h0 t (r := v2 ++ r) h1 (hS.imp_right SmallB.left)
    obtain ⟨ws, h5, h6⟩ := ev_ffields h0 fs (r := r) h2 (hS.imp_right SmallB.right)
    rw [liftFlatFields, List.append_assoc]
    exact ⟨_, (lv_bind h3).trans ((lv_bind h5).trans .rfl), .cons h4 h6⟩
theorem ev_ftuple (h0 : cx.mem = 0) {e : Bool} (ts : List ValType) {i : Nat} {vi r : Iter} {vs : List (String × Val)} {L : Blks} (h : HFTuple cx M e ts vi i vs L) (hS : X ∨ SmallB L) :
    ∃ ws, evalR M (liftFlatTuple cx i ts (vi ++ r)) ⊑[X] some (some (ws, r)) ∧ SameF vs ws := by
  match ts, vs with
  | [], vs => simp only [HFTuple] at h; obtain ⟨rfl, rfl, -⟩ := h; rw [liftFlatTuple]; exact ⟨_, .rfl, .nil⟩
  | t :: ts, [] => simp only [HFTuple] at h
  | t :: ts, (l', v) :: vs =>
    simp only [HFTuple] at h
    obtain ⟨rfl, v1, v2, L1, L2, rfl, rfl, h1, h2⟩ := h
    obtain ⟨w, h3, h4⟩ := ev_flat h0 t (r := v2 ++ r) h1 (hS.imp_right SmallB.left)
    obtain ⟨ws, h5, h6⟩ := ev_ftuple h0 ts (r := r) h2 (hS.imp_right SmallB.right)
    rw [liftFlatTuple, List.append_assoc]
    exact ⟨_, (lv_bind h3).trans ((lv_bind h5).trans .rfl), .cons h4 h6⟩
theorem ev_fcase (h0 : cx.mem = 0) {e : Bool} (cs : List (String × Option ValType)) {k : Nat} {vi r : Iter} {l : String} {v : Option Val} {L : Blks}
    (h : HFCase cx M e cs k vi l v L) (hS : X ∨ SmallB L) : ∃ w, evalR M (liftCase cx (vi ++ r) cs k) ⊑[X] some (some (.variant l w)) ∧ SameO v w := by
  match cs, k with
  | [], _ => simp only [HFCase] at h
  | (l', t) :: cs, 0 =>
    simp only [HFCase] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨w, h1, h2⟩ := ev_fopt h0 t (r := r) h hS
    rw [liftCase]; exact ⟨w, ev_map (lv_run h1), h2⟩
  | (l', t) :: cs, k + 1 =>
    simp only [HFCase] at h
    rw [liftCase]; exact ev_fcase h0 cs h hS
theorem ev_fopt (h0 : cx.mem = 0) {e : Bool} (t : Option ValType) {vi r : Iter} {v : Option Val} {L : Blks} (h : HFOpt cx M e t vi v L) (hS : X ∨ SmallB L) :
    ∃ w, evalR M (liftFlatOpt cx t (vi ++ r)) ⊑[X] some (some (w, r)) ∧ SameO v w := by
  match t, v with
  | none, v => simp only [HFOpt] at h; obtain ⟨rfl, rfl, -⟩ := h; rw [liftFlatOpt]; exact ⟨_, .rfl, .none⟩
  | some t, none => simp only [HFOpt] at h
  | some t, some v =>
    simp only [HFOpt] at h
    obtain ⟨w, h1, h2⟩ := ev_flat h0 t (r := r) h hS
    rw [liftFlatOpt]; exact ⟨_, lv_map h1, .some h2⟩
end
end
end Jeongbon.Lib
