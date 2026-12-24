import Jeongbon.Lib.AbiFlat

/-! # 평탄 값 내리기: 모든 타입 (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-! ## 코어 타입을 바꿔도 같은 값 -/

theorem canon32_idem (x : Nat) : canonicalizeNan32 (canonicalizeNan32 x) = canonicalizeNan32 x := by
  by_cases h : Abi.isNan 32 8 x = true
  · have : canonicalizeNan32 x = CANONICAL_FLOAT32_NAN := by unfold canonicalizeNan32; rw [if_pos h]
    rw [this]; decide
  · have : canonicalizeNan32 x = x := by unfold canonicalizeNan32; rw [if_neg h]
    rw [this, this]
theorem canon64_idem (x : Nat) : canonicalizeNan64 (canonicalizeNan64 x) = canonicalizeNan64 x := by
  by_cases h : Abi.isNan 64 11 x = true
  · have : canonicalizeNan64 x = CANONICAL_FLOAT64_NAN := by unfold canonicalizeNan64; rw [if_pos h]
    rw [this]; decide
  · have : canonicalizeNan64 x = x := by unfold canonicalizeNan64; rw [if_neg h]
    rw [this, this]

/-- NaN의 비트만 빼고 같다 -/
def Eqv : CoreValType → Nat → Nat → Prop
  | .f32, x, y => canonicalizeNan32 x = canonicalizeNan32 y
  | .f64, x, y => canonicalizeNan64 x = canonicalizeNan64 y
  | _, x, y => x = y

theorem Eqv.refl (w : CoreValType) (x : Nat) : Eqv w x x := by cases w <;> rfl
theorem Eqv.trans {w : CoreValType} {x y z : Nat} : Eqv w x y → Eqv w y z → Eqv w x z := by cases w <;> exact fun a b => Eq.trans a b

/-- `a`에서 꺼낼 수 있는 것은 `b`에서도 꺼낼 수 있고 같다 -/
def Rel (a b : CoreValType × Nat) : Prop := ∀ w, Below w a.1 = true → Below w b.1 = true ∧ Eqv w (coerce a.1 w a.2) (coerce b.1 w b.2)

def RelL : Iter → Iter → Prop
  | [], [] => True
  | a :: as, b :: bs => Rel a b ∧ RelL as bs
  | _, _ => False

theorem RelL.append : ∀ {a b c}, RelL (a ++ b) c → ∃ c1 c2, c = c1 ++ c2 ∧ RelL a c1 ∧ RelL b c2
  | [], _, c, h => ⟨[], c, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, c :: cs, h => by
    obtain ⟨c1, c2, rfl, h1, h2⟩ := RelL.append h.2
    exact ⟨c :: c1, c2, rfl, ⟨h.1, h1⟩, h2⟩

theorem coerce_self (w : CoreValType) (x : Nat) : coerce w w x = x := by cases w <;> rfl

theorem Below.f32 {w : CoreValType} : Below w .f32 = true → w = .f32 := by cases w <;> simp [Below]
theorem Below.f64 {w : CoreValType} : Below w .f64 = true → w = .f64 := by cases w <;> simp [Below]

theorem Rel.retype {a b : CoreValType × Nat} {f : CoreValType} (h : Rel a b) (hf : Below f a.1 = true) : Rel (f, coerce a.1 f a.2) (f, coerce b.1 f b.2) := by
  intro w hw
  refine ⟨hw, ?_⟩
  have := (h f hf).2
  cases f with
  | i32 | i64 => simp only [Eqv] at this; rw [this]; exact .refl _ _
  | f32 => obtain rfl := Below.f32 hw; simp only [coerce_self]; exact this
  | f64 => obtain rfl := Below.f64 hw; simp only [coerce_self]; exact this

theorem RelL.retype : ∀ {fs : List CoreValType} {a b : Iter}, AllB fs a → RelL a b → AllB fs b ∧ RelL (Lib.retype fs a) (Lib.retype fs b)
  | [], [], [], _, _ => ⟨trivial, trivial⟩
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | f :: fs, a :: as, b :: bs, h, h' => by
    have := RelL.retype h.2 h'.2
    exact ⟨⟨(h'.1 f h.1).1, this.1⟩, h'.1.retype h.1, this.2⟩

theorem Cell.rel {vi vi' : Iter} {w : CoreValType} {y : Nat} (h : Cell vi w y) (r : RelL vi vi') : ∃ y', Cell vi' w y' ∧ Eqv w y y' := by
  obtain ⟨h, x, rfl, h1, rfl⟩ := h
  match vi', r with
  | [b], r => exact ⟨_, ⟨b.1, b.2, rfl, (r.1 w h1).1, rfl⟩, (r.1 w h1).2⟩
  | [], r => exact r.elim
  | _ :: _ :: _, r => exact r.2.elim
theorem Cell.i32 {vi vi' : Iter} {y : Nat} (h : Cell vi .i32 y) (r : RelL vi vi') : Cell vi' .i32 y := by
  obtain ⟨y', h1, h2⟩ := h.rel r; simp only [Eqv] at h2; rw [h2]; exact h1
theorem Cell.i64 {vi vi' : Iter} {y : Nat} (h : Cell vi .i64 y) (r : RelL vi vi') : Cell vi' .i64 y := by
  obtain ⟨y', h1, h2⟩ := h.rel r; simp only [Eqv] at h2; rw [h2]; exact h1
theorem Cell.ptr {cx : Opts} {vi vi' : Iter} {y : Nat} (h : Cell vi cx.ptrType y) (r : RelL vi vi') : Cell vi' cx.ptrType y := by
  unfold Opts.ptrType at h ⊢
  cases hm : cx.mem64 <;> simp only [hm, if_true, if_false, Bool.false_eq_true] at h ⊢
  · exact h.i32 r
  · exact h.i64 r

theorem RelL.cons {a : CoreValType × Nat} {as c : Iter} (h : RelL (a :: as) c) : ∃ b bs, c = b :: bs ∧ RelL [a] [b] ∧ RelL as bs := by
  cases c with
  | nil => exact h.elim
  | cons b bs => exact ⟨b, bs, rfl, ⟨h.1, trivial⟩, h.2⟩

section
variable {cx : Opts} {M M' : List Nat}

theorem HFSeq.rel {f g : Iter → Val → Blks → Prop} : ∀ {vs : List Val} {vi vi' : Iter} {L : Blks}, HFSeq f vi vs L → RelL vi vi' →
    (∀ v v1 v2 L, f v1 v L → RelL v1 v2 → g v2 v L) → HFSeq g vi' vs L
  | [], _, [], _, h, _, _ => ⟨rfl, h.2⟩
  | [], _, _ :: _, _, h, r, _ => by rw [h.1] at r; exact r.elim
  | v :: vs, _, _, _, ⟨v1, v2, L1, L2, e1, e2, h1, h2⟩, r, h => by
    subst e1
    obtain ⟨c1, c2, e3, r1, r2⟩ := r.append
    exact ⟨c1, c2, L1, L2, e3, e2, h _ _ _ _ h1 r1, h2.rel r2 h⟩

mutual
theorem flat_rel {e : Bool} (t : ValType) {vi vi' : Iter} {v : Val} {L : Blks} (h : HoldsFlat cx M e t vi v L) (r : RelL vi vi') : HoldsFlat cx M e t vi' v L := by
  cases t with
  | bool | u8 | u16 | u32 | s8 | s16 | s32 | flags | enum =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    first
      | (obtain ⟨h1, y, h2, h3⟩ := h; exact ⟨h1, y, h2.i32 r, h3⟩)
      | (obtain ⟨h1, h0, y, h2, h3⟩ := h; exact ⟨h1, h0, y, h2.i32 r, h3⟩)
  | u64 | s64 =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨h1, y, h2, h3⟩ := h; exact ⟨h1, y, h2.i64 r, h3⟩
  | f32 | f64 =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨h1, y, h2, h3⟩ := h; obtain ⟨y', h4, h5⟩ := h2.rel r; exact ⟨h1, y', h4, h3.trans h5⟩
  | char =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    exact ⟨h.1, h.2.i32 r⟩
  | string =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨v1, v2, q, n, b, rfl, h1, h2, h3, h4⟩ := h
    obtain ⟨c1, c2, rfl, r1, r2⟩ := r.append
    exact ⟨c1, c2, q, n, b, rfl, h1, h2.ptr r1, h3.ptr r2, h4⟩
  | list t l =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    cases l with
    | some n => exact ⟨h.1, h.2.rel r fun v v1 v2 L h r => flat_rel t h r⟩
    | none =>
      obtain ⟨v1, v2, q, L', rfl, h1, h2, h3, h4⟩ := h
      obtain ⟨c1, c2, rfl, r1, r2⟩ := r.append
      exact ⟨c1, c2, q, L', rfl, h1, h2.ptr r1, h3.ptr r2, h4⟩
  | map k v =>
    cases ‹Val› <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨v1, v2, q, L', rfl, h1, h2, h3, h4⟩ := h
    obtain ⟨c1, c2, rfl, r1, r2⟩ := r.append
    exact ⟨c1, c2, q, L', rfl, h1, h2.ptr r1, h3.ptr r2, h4⟩
  | record fs =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    exact ffields_rel fs h r
  | tuple ts =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    exact ftuple_rel ts h r
  | variant cs =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨a, rest, k, i1, i2, rfl, h1, h2, h3, h4⟩ := h
    obtain ⟨b, bs, rfl, r1, r2⟩ := r.cons
    obtain ⟨g1, g2⟩ := r2.retype h2
    rw [h3] at g2
    obtain ⟨c1, c2, e, r3, -⟩ := g2.append
    exact ⟨b, bs, k, c1, c2, rfl, h1.i32 r1, g1, e, fcase_rel cs h4 r3⟩
  | option t =>
    cases v with
    | variant l v =>
      cases v <;> simp only [HoldsFlat] at h ⊢
      · obtain ⟨h0, h', a, rest, rfl, h1, h2⟩ := h
        obtain ⟨b, bs, rfl, r1, r2⟩ := r.cons
        exact ⟨h0, h', b, bs, rfl, h1.i32 r1, (r2.retype h2).1⟩
      · obtain ⟨h0, a, rest, i1, i2, rfl, h1, h2, h3, h4⟩ := h
        obtain ⟨b, bs, rfl, r1, r2⟩ := r.cons
        obtain ⟨g1, g2⟩ := r2.retype h2
        rw [h3] at g2
        obtain ⟨c1, c2, e, r3, -⟩ := g2.append
        exact ⟨h0, b, bs, c1, c2, rfl, h1.i32 r1, g1, e, flat_rel t h4 r3⟩
    | _ => simp only [HoldsFlat] at h
  | result a b =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨c, rest, i1, i2, rfl, h2, h3, h4⟩ := h
    obtain ⟨d, bs, rfl, r1, r2⟩ := r.cons
    obtain ⟨g1, g2⟩ := r2.retype h2
    rw [h3] at g2
    obtain ⟨c1, c2, e, r3, -⟩ := g2.append
    exact ⟨d, bs, c1, c2, rfl, g1, e, h4.imp (fun h => ⟨h.1, h.2.1.i32 r1, fopt_rel a h.2.2 r3⟩) (fun h => ⟨h.1, h.2.1.i32 r1, fopt_rel b h.2.2 r3⟩)⟩
  | errorContext | own | borrow | stream | future => simp only [HoldsFlat] at h
theorem ffields_rel {e : Bool} (fs : List (String × ValType)) {vi vi' : Iter} {vs : List (String × Val)} {L : Blks} (h : HFFields cx M e fs vi vs L) (r : RelL vi vi') :
    HFFields cx M e fs vi' vs L := by
  match fs, vs with
  | [], vs =>
    simp only [HFFields] at h ⊢; obtain ⟨rfl, h⟩ := h
    cases vi' with
    | nil => exact ⟨rfl, h⟩
    | cons => exact r.elim
  | (l, t) :: fs, [] => simp only [HFFields] at h
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [HFFields] at h ⊢
    obtain ⟨h0, v1, v2, L1, L2, rfl, h3, h1, h2⟩ := h
    obtain ⟨c1, c2, rfl, r1, r2⟩ := r.append
    exact ⟨h0, c1, c2, L1, L2, rfl, h3, flat_rel t h1 r1, ffields_rel fs h2 r2⟩
theorem ftuple_rel {e : Bool} (ts : List ValType) {i : Nat} {vi vi' : Iter} {vs : List (String × Val)} {L : Blks} (h : HFTuple cx M e ts vi i vs L) (r : RelL vi vi') :
    HFTuple cx M e ts vi' i vs L := by
  match ts, vs with
  | [], vs =>
    simp only [HFTuple] at h ⊢; obtain ⟨rfl, h⟩ := h
    cases vi' with
    | nil => exact ⟨rfl, h⟩
    | cons => exact r.elim
  | t :: ts, [] => simp only [HFTuple] at h
  | t :: ts, (l', v) :: vs =>
    simp only [HFTuple] at h ⊢
    obtain ⟨h0, v1, v2, L1, L2, rfl, h3, h1, h2⟩ := h
    obtain ⟨c1, c2, rfl, r1, r2⟩ := r.append
    exact ⟨h0, c1, c2, L1, L2, rfl, h3, flat_rel t h1 r1, ftuple_rel ts h2 r2⟩
theorem fcase_rel {e : Bool} (cs : List (String × Option ValType)) {k : Nat} {vi vi' : Iter} {l : String} {v : Option Val} {L : Blks}
    (h : HFCase cx M e cs k vi l v L) (r : RelL vi vi') : HFCase cx M e cs k vi' l v L := by
  match cs, k with
  | [], _ => simp only [HFCase] at h
  | (l', t) :: cs, 0 => simp only [HFCase] at h ⊢; exact ⟨h.1, fopt_rel t h.2 r⟩
  | (l', t) :: cs, k + 1 => simp only [HFCase] at h ⊢; exact fcase_rel cs h r
theorem fopt_rel {e : Bool} (t : Option ValType) {vi vi' : Iter} {v : Option Val} {L : Blks} (h : HFOpt cx M e t vi v L) (r : RelL vi vi') : HFOpt cx M e t vi' v L := by
  match t, v with
  | none, v =>
    simp only [HFOpt] at h ⊢; obtain ⟨rfl, h⟩ := h
    cases vi' with
    | nil => exact ⟨rfl, h⟩
    | cons => exact r.elim
  | some t, none => simp only [HFOpt] at h
  | some t, some v => simp only [HFOpt] at h ⊢; exact flat_rel t h r
end

/-! ## 틀 -/

theorem HFSeq.imp {f g : Iter → Val → Blks → Prop} : ∀ {vs : List Val} {vi : Iter} {L : Blks}, HFSeq f vi vs L →
    (∀ v v1 L1, (∀ b ∈ L1, b ∈ L) → f v1 v L1 → g v1 v L1) → HFSeq g vi vs L
  | [], _, _, h, _ => h
  | v :: vs, _, _, ⟨v1, v2, L1, L2, e1, e2, h1, h2⟩, h =>
    ⟨v1, v2, L1, L2, e1, e2, h _ _ _ (fun b hb => by rw [e2]; simp [hb]) h1, h2.imp fun v v1 L3 hb hf => h v v1 L3 (fun b hb' => by rw [e2]; simp [hb b hb']) hf⟩

variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
mutual
theorem flat_win {e : Bool} (t : ValType) (hp : PlainT t) {vi : Iter} {v : Val} {L : Blks} (h : HoldsFlat cx M e t vi v L) (hl : M.length ≤ M'.length) (hb : WinB M M' L) :
    HoldsFlat cx M' e t vi v L := by
  cases t with
  | bool | u8 | u16 | u32 | s8 | s16 | s32 | flags | enum | u64 | s64 | f32 | f64 | char =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    all_goals exact h
  | string =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    obtain ⟨v1, v2, q, n, b, h0, rfl, h2, h3, h4⟩ := h
    exact ⟨v1, v2, q, n, b, h0, rfl, h2, h3, h4.win hl (hb _ (List.mem_cons_self ..))⟩
  | list t l =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    rename_i vs
    cases l with
    | some n => exact ⟨h.1, h.2.imp fun v v1 L1 hL h => flat_win t hp.2 h hl fun b hb1 => hb b (hL b hb1)⟩
    | none =>
      obtain ⟨v1, v2, q, L', h0, rfl, h2, h3, h4, h5, h6⟩ := h
      have hq : Win M M' q (vs.length * elemSize cx t) := hb _ (List.mem_cons_self ..)
      exact ⟨v1, v2, q, L', h0, rfl, h2, h3, h4, by omega, h6.imp fun i v L1 hi _ hb' h' => holds_win t hp.2 (dvd_at hp.2 (dvd_of_eq h4)) h' hl
        (hq.sub (by omega) (by have := le_at (sz := elemSize cx t) hi; omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b hb1))⟩
  | map k v =>
    cases ‹Val› <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    rename_i vs
    have hp' := hp
    simp only [PlainT, Bool.and_eq_true] at hp
    obtain ⟨v1, v2, q, L', h0, rfl, h2, h3, h4, h5, h6⟩ := h
    have hq : Win M M' q (vs.length * elemSize cx (.tuple [k, v])) := hb _ (List.mem_cons_self ..)
    have hpt : PlainT (.tuple [k, v]) := by simp [PlainT, PlainTs, hp]
    exact ⟨v1, v2, q, L', h0, rfl, h2, h3, h4, by omega, h6.imp fun i e L1 hi _ hb' h' => entry_stable hp' (dvd_at hpt (dvd_of_eq h4)) M M' L1 h' hl
      (hq.sub (by omega) (by have := le_at (sz := elemSize cx (.tuple [k, v])) hi; omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b hb1))⟩
  | record fs =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    exact ffields_win fs hp.2 h hl hb
  | tuple ts =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    exact ftuple_win ts hp.2 h hl hb
  | variant cs =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    obtain ⟨a, rest, k, i1, i2, h0, h1, h2, h3, h4⟩ := h
    exact ⟨a, rest, k, i1, i2, h0, h1, h2, h3, fcase_win cs hp.1.2 h4 hl hb⟩
  | option t =>
    simp only [PlainT] at hp
    cases v with
    | variant l v =>
      cases v <;> simp only [HoldsFlat] at h ⊢
      · exact h
      · obtain ⟨h0, a, rest, i1, i2, h5, h1, h2, h3, h4⟩ := h
        exact ⟨h0, a, rest, i1, i2, h5, h1, h2, h3, flat_win t hp h4 hl hb⟩
    | _ => simp only [HoldsFlat] at h
  | result a b =>
    cases v <;> simp only [HoldsFlat] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    obtain ⟨c, rest, i1, i2, h0, h2, h3, h4⟩ := h
    exact ⟨c, rest, i1, i2, h0, h2, h3, h4.imp (fun h => ⟨h.1, h.2.1, fopt_win a hp.1 h.2.2 hl hb⟩) (fun h => ⟨h.1, h.2.1, fopt_win b hp.2 h.2.2 hl hb⟩)⟩
  | errorContext | own | borrow | stream | future => simp only [HoldsFlat] at h
theorem ffields_win {e : Bool} (fs : List (String × ValType)) (hp : PlainFs fs) {vi : Iter} {vs : List (String × Val)} {L : Blks} (h : HFFields cx M e fs vi vs L)
    (hl : M.length ≤ M'.length) (hb : WinB M M' L) : HFFields cx M' e fs vi vs L := by
  match fs, vs with
  | [], vs => simpa only [HFFields] using h
  | (l, t) :: fs, [] => simp only [HFFields] at h
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [HFFields] at h ⊢
    simp only [PlainFs, Bool.and_eq_true] at hp
    obtain ⟨h0, v1, v2, L1, L2, h3, rfl, h1, h2⟩ := h
    exact ⟨h0, v1, v2, L1, L2, h3, rfl, flat_win t hp.1 h1 hl hb.left, ffields_win fs hp.2 h2 hl hb.right⟩
theorem ftuple_win {e : Bool} (ts : List ValType) (hp : PlainTs ts) {i : Nat} {vi : Iter} {vs : List (String × Val)} {L : Blks} (h : HFTuple cx M e ts vi i vs L)
    (hl : M.length ≤ M'.length) (hb : WinB M M' L) : HFTuple cx M' e ts vi i vs L := by
  match ts, vs with
  | [], vs => simpa only [HFTuple] using h
  | t :: ts, [] => simp only [HFTuple] at h
  | t :: ts, (l', v) :: vs =>
    simp only [HFTuple] at h ⊢
    simp only [PlainTs, Bool.and_eq_true] at hp
    obtain ⟨h0, v1, v2, L1, L2, h3, rfl, h1, h2⟩ := h
    exact ⟨h0, v1, v2, L1, L2, h3, rfl, flat_win t hp.1 h1 hl hb.left, ftuple_win ts hp.2 h2 hl hb.right⟩
theorem fcase_win {e : Bool} (cs : List (String × Option ValType)) (hp : PlainCs cs) {k : Nat} {vi : Iter} {l : String} {v : Option Val} {L : Blks}
    (h : HFCase cx M e cs k vi l v L) (hl : M.length ≤ M'.length) (hb : WinB M M' L) : HFCase cx M' e cs k vi l v L := by
  match cs, k with
  | [], _ => simp only [HFCase] at h
  | (l', t) :: cs, 0 => simp only [HFCase] at h ⊢; simp only [PlainCs, Bool.and_eq_true] at hp; exact ⟨h.1, fopt_win t hp.1 h.2 hl hb⟩
  | (l', t) :: cs, k + 1 => simp only [HFCase] at h ⊢; simp only [PlainCs, Bool.and_eq_true] at hp; exact fcase_win cs hp.2 h hl hb
theorem fopt_win {e : Bool} (t : Option ValType) (hp : PlainO t) {vi : Iter} {v : Option Val} {L : Blks} (h : HFOpt cx M e t vi v L)
    (hl : M.length ≤ M'.length) (hb : WinB M M' L) : HFOpt cx M' e t vi v L := by
  match t, v with
  | none, v => simpa only [HFOpt] using h
  | some t, none => simp only [HFOpt] at h
  | some t, some v => simp only [HFOpt] at h ⊢; exact flat_win t (by simpa [PlainO] using hp) h hl hb
end
end
end Jeongbon.Lib
