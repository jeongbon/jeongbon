import Jeongbon.Lib.AbiEval

/-!
# 메모리에 놓인 성분 값 (무신뢰, design.md 8.12.1의 1)

`Holds cx M t p v L`: 바이트열 `M`의 주소 `p`에 타입 `t`의 값 `v`가 놓여 있고, 그 값이 가리키는 블록(주소, 길이)이 `L`이다.
내리기의 결과와 들어올리기의 조건이 모두 이것이다. 문자열의 힌트는 놓인 모습에 없으므로 말하지 않는다(`Same`).
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

abbrev Blks := List (Nat × Nat)

/-- `p`의 `n`바이트 정수가 `x`이다 -/
def IntAt (M : List Nat) (p n x : Nat) : Prop := p + n ≤ M.length ∧ fromBytes ((M.drop p).take n) = x

/-- `q`에서 `n`(꼬리표 달린 코드 단위 수)만큼의 글이 `s`이고 차지하는 바이트가 `b`이다 -/
def StrAt (cx : Opts) (M : List Nat) (q n : Nat) (s : String) (b : Nat) : Prop :=
  q + b ≤ M.length ∧
  match cx.stringEncoding with
  | .utf8 => b = n ∧ (M.drop q).take b = utf8Encode s
  | .utf16 => b = 2 * n ∧ q % 2 = 0 ∧ (M.drop q).take b = utf16Encode s
  | .latin1utf16 => q % 2 = 0 ∧
      ((n &&& utf16Tag cx = 0 ∧ b = n ∧ (∀ c ∈ s.toList, c.toNat < 256) ∧ (M.drop q).take b = latin1Encode s) ∨
       (n &&& utf16Tag cx ≠ 0 ∧ b = 2 * (n ^^^ utf16Tag cx) ∧ (M.drop q).take b = utf16Encode s))

/-- 같은 간격으로 놓인 값들 -/
def HoldsSeq (f : Nat → Val → Blks → Prop) (sz : Nat) : Nat → List Val → Blks → Prop
  | _, [], L => L = []
  | p, v :: vs, L => ∃ L1 L2, L = L1 ++ L2 ∧ f p v L1 ∧ HoldsSeq f sz (p + sz) vs L2

mutual
def Holds (cx : Opts) (M : List Nat) : ValType → Nat → Val → Blks → Prop
  | .bool, p, .bool b, L => L = [] ∧ ∃ x, IntAt M p 1 x ∧ b = decide (x ≠ 0)
  | .u8, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 1 x ∧ i = (x : Int)
  | .u16, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 2 x ∧ i = (x : Int)
  | .u32, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 4 x ∧ i = (x : Int)
  | .u64, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 8 x ∧ i = (x : Int)
  | .s8, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 1 x ∧ i = toSigned x 8
  | .s16, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 2 x ∧ i = toSigned x 16
  | .s32, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 4 x ∧ i = toSigned x 32
  | .s64, p, .int i, L => L = [] ∧ ∃ x, IntAt M p 8 x ∧ i = toSigned x 64
  | .f32, p, .float f, L => L = [] ∧ ∃ x, IntAt M p 4 x ∧ f = decodeI32AsFloat x
  | .f64, p, .float f, L => L = [] ∧ ∃ x, IntAt M p 8 x ∧ f = decodeI64AsFloat x
  | .char, p, .char c, L => L = [] ∧ IntAt M p 4 c.toNat
  | .string, p, .string s _ _, L => ∃ q n b, L = [(q, b)] ∧ IntAt M p cx.ptrSize q ∧ IntAt M (p + cx.ptrSize) cx.ptrSize n ∧ StrAt cx M q n s b
  | .list t l, p, .list vs, L => match l with
    | some n => vs.length = n ∧ HoldsSeq (Holds cx M t) (elemSize cx t) p vs L
    | none => ∃ q L', L = (q, vs.length * elemSize cx t) :: L' ∧ IntAt M p cx.ptrSize q ∧ IntAt M (p + cx.ptrSize) cx.ptrSize vs.length ∧
        q = alignTo q (alignment cx t) ∧ q + vs.length * elemSize cx t ≤ M.length ∧ HoldsSeq (Holds cx M t) (elemSize cx t) q vs L'
  | .record fs, p, .record vs, L => HoldsFields cx M fs p vs L
  | .tuple ts, p, .record vs, L => HoldsTuple cx M ts p 0 vs L
  | .variant cs, p, .variant l v, L => ∃ k, IntAt M p (discriminantSize cs.length) k ∧
      HoldsCase cx M cs (alignTo (p + discriminantSize cs.length) (maxCaseAlignment cx cs)) k l v L
  | .enum ls, p, .variant l v, L => L = [] ∧ v = none ∧ ∃ k, IntAt M p (discriminantSize ls.length) k ∧ ls[k]? = some l
  | .option t, p, .variant l v, L => match v with
    | none => l = "none" ∧ L = [] ∧ IntAt M p 1 0
    | some v => l = "some" ∧ IntAt M p 1 1 ∧ Holds cx M t (alignTo (p + 1) (max 1 (alignment cx t))) v L
  | .result a b, p, .variant l v, L =>
      (l = "ok" ∧ IntAt M p 1 0 ∧ HoldsOpt cx M a (alignTo (p + 1) (max (alignmentOpt cx a) (alignmentOpt cx b))) v L) ∨
      (l = "error" ∧ IntAt M p 1 1 ∧ HoldsOpt cx M b (alignTo (p + 1) (max (alignmentOpt cx a) (alignmentOpt cx b))) v L)
  | .map k v, p, .list vs, L =>
      let sz := elemSize cx (.tuple [k, v])
      ∃ q L', L = (q, vs.length * sz) :: L' ∧ IntAt M p cx.ptrSize q ∧ IntAt M (p + cx.ptrSize) cx.ptrSize vs.length ∧
        q = alignTo q (alignment cx (.tuple [k, v])) ∧ q + vs.length * sz ≤ M.length ∧
        HoldsSeq (fun p e L => ∃ a b L1 L2, e = .record [("0", a), ("1", b)] ∧ L = L1 ++ L2 ∧ Holds cx M k p a L1 ∧
          Holds cx M v (alignTo (p + elemSize cx k) (alignment cx v)) b L2) sz q vs L'
  | .flags ls, p, .flags fs, L => L = [] ∧ ∃ x, IntAt M p (elemSizeFlags ls.length) x ∧ fs = unpackFlagsFromInt x ls
  | _, _, _, _ => False
def HoldsFields (cx : Opts) (M : List Nat) : List (String × ValType) → Nat → List (String × Val) → Blks → Prop
  | [], _, vs, L => vs = [] ∧ L = []
  | (l, t) :: fs, p, vs, L => match vs with
    | [] => False
    | (l', v) :: vs => l' = l ∧ ∃ L1 L2, L = L1 ++ L2 ∧ Holds cx M t (alignTo p (alignment cx t)) v L1 ∧
        HoldsFields cx M fs (alignTo p (alignment cx t) + elemSize cx t) vs L2
def HoldsTuple (cx : Opts) (M : List Nat) : List ValType → Nat → Nat → List (String × Val) → Blks → Prop
  | [], _, _, vs, L => vs = [] ∧ L = []
  | t :: ts, p, i, vs, L => match vs with
    | [] => False
    | (l', v) :: vs => l' = toString i ∧ ∃ L1 L2, L = L1 ++ L2 ∧ Holds cx M t (alignTo p (alignment cx t)) v L1 ∧
        HoldsTuple cx M ts (alignTo p (alignment cx t) + elemSize cx t) (i + 1) vs L2
def HoldsCase (cx : Opts) (M : List Nat) : List (String × Option ValType) → Nat → Nat → String → Option Val → Blks → Prop
  | [], _, _, _, _, _ => False
  | (l', t) :: cs, p, k, l, v, L => match k with
    | 0 => l = l' ∧ HoldsOpt cx M t p v L
    | k + 1 => HoldsCase cx M cs p k l v L
def HoldsOpt (cx : Opts) (M : List Nat) : Option ValType → Nat → Option Val → Blks → Prop
  | none, _, v, L => v = none ∧ L = []
  | some t, p, v, L => match v with
    | none => False
    | some v => Holds cx M t p v L
end

/-! ## 힌트만 다른 값 -/

mutual
/-- 문자열의 힌트와 코드 단위 수만 빼고 같다 -/
def Same : Val → Val → Prop
  | .string s _ _, w => ∃ h n, w = .string s h n
  | .list vs, w => ∃ ws, w = .list ws ∧ SameL vs ws
  | .record fs, w => ∃ gs, w = .record gs ∧ SameF fs gs
  | .variant l v, w => ∃ v', w = .variant l v' ∧ SameO v v'
  | v, w => w = v
def SameL : List Val → List Val → Prop
  | [], ws => ws = []
  | v :: vs, ws => ∃ w ws', ws = w :: ws' ∧ Same v w ∧ SameL vs ws'
def SameF : List (String × Val) → List (String × Val) → Prop
  | [], ws => ws = []
  | (l, v) :: vs, ws => ∃ w ws', ws = (l, w) :: ws' ∧ Same v w ∧ SameF vs ws'
def SameO : Option Val → Option Val → Prop
  | none, w => w = none
  | some v, w => ∃ w', w = some w' ∧ Same v w'
end

/-! ## 틀: 놓인 자리와 블록이 그대로면 값도 그대로 -/

/-- 구간이 같다 -/
def Win (M M' : List Nat) (p n : Nat) : Prop := ∀ a, p ≤ a → a < p + n → M'[a]? = M[a]?

theorem Win.sub {M M' : List Nat} {p n q k : Nat} (h : Win M M' p n) (h1 : p ≤ q) (h2 : q + k ≤ p + n) : Win M M' q k :=
  fun a ha hb => h a (by omega) (by omega)

theorem Win.eq {M M' : List Nat} {p n : Nat} (h : Win M M' p n) : (M'.drop p).take n = (M.drop p).take n := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < n
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
    exact h _ (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem IntAt.win {M M' : List Nat} {p n x : Nat} (h : IntAt M p n x) (hl : M.length ≤ M'.length) (hw : Win M M' p n) : IntAt M' p n x :=
  ⟨Nat.le_trans h.1 hl, by rw [hw.eq]; exact h.2⟩

theorem StrAt.win {cx : Opts} {M M' : List Nat} {q n b : Nat} {s : String} (h : StrAt cx M q n s b) (hl : M.length ≤ M'.length) (hw : Win M M' q b) :
    StrAt cx M' q n s b := by
  refine ⟨Nat.le_trans h.1 hl, ?_⟩
  rw [hw.eq]; exact h.2

theorem le_alignTo (p a : Nat) (h : 0 < a) : p ≤ alignTo p a := by
  unfold alignTo
  have := Nat.lt_div_mul_add (a := p + a - 1) h
  omega

theorem HoldsSeq.imp {f g : Nat → Val → Blks → Prop} {sz : Nat} : ∀ {vs : List Val} {p : Nat} {L : Blks}, HoldsSeq f sz p vs L →
    (∀ i v L1, i < vs.length → vs[i]? = some v → (∀ b ∈ L1, b ∈ L) → f (p + i * sz) v L1 → g (p + i * sz) v L1) → HoldsSeq g sz p vs L
  | [], _, _, h, _ => h
  | v :: vs, p, L, ⟨L1, L2, e, h1, h2⟩, hi => by
    refine ⟨L1, L2, e, ?_, h2.imp fun i v L3 h3 h4 h5 h6 => ?_⟩
    · have := hi 0 v L1 (by simp) rfl (fun b hb => by rw [e]; simp [hb]) (by simpa using h1); simpa using this
    · have := hi (i + 1) v L3 (by simp; omega) (by simpa using h4) (fun b hb => by rw [e]; simp [h5 b hb])
      rw [show p + (i + 1) * sz = p + sz + i * sz by rw [Nat.succ_mul]; omega] at this
      exact this h6

/-! ## 정렬과 크기 -/

/-- 정렬은 1, 2, 4, 8 가운데 하나다 -/
def Al (a : Nat) : Prop := a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8

theorem Al.max {a b : Nat} (h : Al a) (h' : Al b) : Al (max a b) := by unfold Al at *; omega
theorem Al.pos {a : Nat} (h : Al a) : 0 < a := by unfold Al at h; omega
theorem Al.dvd_max_l {a b : Nat} (h : Al a) (h' : Al b) : a ∣ Nat.max a b := by
  unfold Al at *; rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;> decide
theorem Al.dvd_max_r {a b : Nat} (h : Al a) (h' : Al b) : b ∣ Nat.max a b := by
  rw [show Nat.max a b = Nat.max b a from Nat.max_comm a b]; exact h'.dvd_max_l h

theorem alignTo_dvd (p a : Nat) : a ∣ alignTo p a := Nat.dvd_mul_left _ _

theorem alignTo_self {p a : Nat} (h : 0 < a) (hd : a ∣ p) : alignTo p a = p := by
  obtain ⟨k, rfl⟩ := hd
  unfold alignTo
  rw [show a * k + a - 1 = (a - 1) + a * k by omega, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mul_comm]

theorem alignTo_base {b s a : Nat} (h : 0 < a) (hd : a ∣ b) : alignTo (b + s) a = b + alignTo s a := by
  obtain ⟨k, rfl⟩ := hd
  unfold alignTo
  rw [show a * k + s + a - 1 = (s + a - 1) + a * k by omega, Nat.add_mul_div_left _ _ h, Nat.add_mul, Nat.mul_comm k a]; omega

/-- 핸들이 없는 타입, 그리고 갈래와 필드의 이름이 겹치지 않는다 -/
def nodupB : List String → Bool
  | [] => true
  | l :: ls => !ls.contains l && nodupB ls

mutual
def PlainT : ValType → Bool
  | .errorContext | .own _ | .borrow _ | .stream _ | .future _ => false
  | .list t l => (match l with | some n => decide (0 < n) | none => true) && PlainT t
  | .option t => PlainT t
  | .record fs => (nodupB (fs.map (·.1)) && decide (0 < fs.length)) && PlainFs fs
  | .tuple ts => decide (0 < ts.length) && PlainTs ts
  | .variant cs => nodupB (cs.map (·.1)) && PlainCs cs && decide (0 < cs.length ∧ cs.length < 2 ^ 32)
  | .enum ls => nodupB ls && decide (0 < ls.length ∧ ls.length < 2 ^ 32)
  | .flags ls => nodupB ls && decide (0 < ls.length ∧ ls.length ≤ 32)
  | .result a b => PlainO a && PlainO b
  | .map k v => PlainT k && PlainT v
  | _ => true
def PlainFs : List (String × ValType) → Bool
  | [] => true
  | (_, t) :: fs => PlainT t && PlainFs fs
def PlainTs : List ValType → Bool
  | [] => true
  | t :: ts => PlainT t && PlainTs ts
def PlainCs : List (String × Option ValType) → Bool
  | [] => true
  | (_, t) :: cs => PlainO t && PlainCs cs
def PlainO : Option ValType → Bool
  | none => true
  | some t => PlainT t
end

theorem Al.ptr {cx : Opts} : Al cx.ptrSize := by unfold Al Opts.ptrSize; split <;> simp
theorem Al.disc {n : Nat} : Al (discriminantSize n) := by unfold Al discriminantSize; (repeat' split) <;> simp
theorem Al.flags {n : Nat} : Al (alignmentFlags n) := by unfold Al alignmentFlags; (repeat' split) <;> simp

section
variable {cx : Opts}
mutual
theorem al (t : ValType) (h : PlainT t) : Al (alignment cx t) := by
  cases t with
  | list t l => cases l <;> rw [alignment]
                · exact .ptr
                · exact al t (by simp only [PlainT, Bool.and_eq_true] at h; exact h.2)
  | record fs => rw [alignment]; simp only [PlainT, Bool.and_eq_true] at h; exact alFs fs h.2
  | tuple ts => rw [alignment]; simp only [PlainT, Bool.and_eq_true] at h; exact alTs ts h.2
  | variant cs => rw [alignment]; simp only [PlainT, Bool.and_eq_true] at h; exact Al.disc.max (alCs cs h.1.2)
  | option t => rw [alignment]; simp only [PlainT] at h; exact Al.max (.inl rfl) (al t h)
  | result a b => rw [alignment]; simp only [PlainT, Bool.and_eq_true] at h; exact Al.max (.inl rfl) ((alO a h.1).max (alO b h.2))
  | string | map => rw [alignment]; exact .ptr
  | enum => rw [alignment]; exact .disc
  | flags => rw [alignment]; exact .flags
  | errorContext | own | borrow | stream | future => simp [PlainT] at h
  | _ => simp [alignment, Al]
theorem alFs (fs : List (String × ValType)) (h : PlainFs fs) : Al (alignmentRecord cx fs) := by
  match fs with
  | [] => simp [alignmentRecord, Al]
  | (_, t) :: fs => rw [alignmentRecord]; simp only [PlainFs, Bool.and_eq_true] at h; exact (al t h.1).max (alFs fs h.2)
theorem alTs (ts : List ValType) (h : PlainTs ts) : Al (alignmentTuple cx ts) := by
  match ts with
  | [] => simp [alignmentTuple, Al]
  | t :: ts => rw [alignmentTuple]; simp only [PlainTs, Bool.and_eq_true] at h; exact (al t h.1).max (alTs ts h.2)
theorem alCs (cs : List (String × Option ValType)) (h : PlainCs cs) : Al (maxCaseAlignment cx cs) := by
  match cs with
  | [] => simp [maxCaseAlignment, Al]
  | (_, t) :: cs => rw [maxCaseAlignment]; simp only [PlainCs, Bool.and_eq_true] at h; exact (alO t h.1).max (alCs cs h.2)
theorem alO (t : Option ValType) (h : PlainO t) : Al (alignmentOpt cx t) := by
  match t with
  | none => simp [alignmentOpt, Al]
  | some t => rw [alignmentOpt]; exact al t (by simpa [PlainO] using h)
end

theorem fields_ge (fs : List (String × ValType)) : ∀ (s : Nat), PlainFs fs → s ≤ elemSizeFields cx fs s := by
  induction fs with
  | nil => intro s _; rw [elemSizeFields]; exact Nat.le_refl _
  | cons f fs ih =>
    intro s h; obtain ⟨l, t⟩ := f
    simp only [PlainFs, Bool.and_eq_true] at h
    rw [elemSizeFields]
    have := le_alignTo s _ (al (cx := cx) t h.1).pos
    have := ih (alignTo s (alignment cx t) + elemSize cx t) h.2; omega

theorem tuple_ge (ts : List ValType) : ∀ (s : Nat), PlainTs ts → s ≤ elemSizeTuple cx ts s := by
  induction ts with
  | nil => intro s _; rw [elemSizeTuple]; exact Nat.le_refl _
  | cons t ts ih =>
    intro s h
    simp only [PlainTs, Bool.and_eq_true] at h
    rw [elemSizeTuple]
    have := le_alignTo s _ (al (cx := cx) t h.1).pos
    have := ih (alignTo s (alignment cx t) + elemSize cx t) h.2; omega

theorem case_le {cs : List (String × Option ValType)} {l : String} {t : Option ValType} (h : (l, t) ∈ cs) (hp : PlainCs cs) :
    elemSizeOpt cx t ≤ maxCaseSize cx cs ∧ alignmentOpt cx t ∣ maxCaseAlignment cx cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨l', t'⟩ := c
    simp only [PlainCs, Bool.and_eq_true] at hp
    rw [maxCaseSize, maxCaseAlignment]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨Nat.le_max_left .., (alO t hp.1).dvd_max_l (alCs cs hp.2)⟩
    · have := ih h hp.2
      exact ⟨Nat.le_trans this.1 (Nat.le_max_right ..), Nat.dvd_trans this.2 ((alO t' hp.1).dvd_max_r (alCs cs hp.2))⟩
end

end Jeongbon.Lib
