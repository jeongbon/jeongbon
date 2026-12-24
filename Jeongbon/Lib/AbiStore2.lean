import Jeongbon.Lib.AbiStore

/-! # 모든 타입의 `store` (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop} {cx : Opts}

theorem holds_stable {t : ValType} (hp : PlainT t) {p : Nat} (ha : alignment cx t ∣ p) {v : Val} : Stable p (elemSize cx t) (fun M => Holds cx M t p v) :=
  fun _ _ _ h hl hw hb => holds_win t hp ha h hl hw hb

/-- 사상의 항목 하나 -/
def Entry (cx : Opts) (k v : ValType) (M : List Nat) (p : Nat) (e : Val) (L : Blks) : Prop :=
  ∃ a b L1 L2, e = .record [("0", a), ("1", b)] ∧ L = L1 ++ L2 ∧ Holds cx M k p a L1 ∧ Holds cx M v (alignTo (p + elemSize cx k) (alignment cx v)) b L2

/-- 항목의 자리: 키, 정렬한 값의 순서 -/
theorem entry_at {k v : ValType} (hp : PlainT (.map k v)) {p : Nat} (hd : alignment cx (.tuple [k, v]) ∣ p) :
    alignment cx k ∣ p ∧ p + elemSize cx k ≤ alignTo (p + elemSize cx k) (alignment cx v) ∧
      alignTo (p + elemSize cx k) (alignment cx v) + elemSize cx v ≤ p + elemSize cx (.tuple [k, v]) := by
  have hpt : PlainT (.tuple [k, v]) := by simp only [PlainT, Bool.and_eq_true] at hp; simp [PlainT, PlainTs, hp]
  simp only [PlainT, Bool.and_eq_true] at hp
  have a1 := al (cx := cx) k hp.1
  have a2 := al (cx := cx) v hp.2
  have ea : alignment cx (.tuple [k, v]) = max (alignment cx k) (max (alignment cx v) 1) := by simp [alignment, alignmentTuple]
  have es : elemSize cx (.tuple [k, v]) = alignTo (alignTo (elemSize cx k) (alignment cx v) + elemSize cx v) (alignment cx (.tuple [k, v])) := by
    rw [elemSize, alignment, elemSizeTuple, elemSizeTuple, elemSizeTuple]
    rw [show alignTo 0 (alignment cx k) = 0 from alignTo_self a1.pos (Nat.dvd_zero _), Nat.zero_add]
  have ge := le_alignTo (alignTo (elemSize cx k) (alignment cx v) + elemSize cx v) _ (al (cx := cx) _ hpt).pos
  rw [← es] at ge
  have ge1 := le_alignTo (elemSize cx k) _ a2.pos
  have dk : alignment cx k ∣ alignment cx (.tuple [k, v]) := by rw [ea]; exact a1.dvd_max_l (a2.max (.inl rfl))
  have dv : alignment cx v ∣ alignment cx (.tuple [k, v]) := by
    rw [ea]; exact Nat.dvd_trans (a2.dvd_max_l (.inl rfl)) (a1.dvd_max_r (a2.max (.inl rfl)))
  have eb := alignTo_base (s := elemSize cx k) a2.pos (Nat.dvd_trans dv hd)
  exact ⟨Nat.dvd_trans dk hd, by omega, by omega⟩

theorem entry_stable {k v : ValType} (hp : PlainT (.map k v)) {p : Nat} (hd : alignment cx (.tuple [k, v]) ∣ p) {e : Val} :
    Stable p (elemSize cx (.tuple [k, v])) (fun M => Entry cx k v M p e) := by
  obtain ⟨h1, h2, h3⟩ := entry_at hp hd
  simp only [PlainT, Bool.and_eq_true] at hp
  rintro M M' L ⟨a, b, L2, L3, rfl, rfl, h7, h8⟩ hl hq hb
  exact ⟨a, b, L2, L3, rfl, rfl, holds_win k hp.1 h1 h7 hl (hq.sub (by omega) (by omega)) hb.left, holds_win v hp.2 (alignTo_dvd ..) h8 hl (hq.sub (by omega) (by omega)) hb.right⟩

theorem vwp_nan32 {f : Nat} {s : store} (h : f < 2 ^ 32) (hc : canonicalizeNan32 f = f) : VWP K cn T (encodeFloatAsI32 cx f) (fun b s' => s' = s ∧ b < 2 ^ 32 ∧ decodeI32AsFloat b = f) s := by
  unfold encodeFloatAsI32 maybeScrambleNan
  split
  · rename_i hn
    have hf : f = CANONICAL_FLOAT32_NAN := by unfold canonicalizeNan32 at hc; rw [if_pos hn] at hc; exact hc.symm
    split
    · exact ⟨rfl, by decide, by rw [hf]; decide⟩
    · intro b hb
      exact ⟨rfl, hb.1, by unfold decodeI32AsFloat canonicalizeNan32; rw [if_pos (nan_random hb (by decide)), hf]⟩
  · exact ⟨rfl, h, hc⟩

theorem vwp_nan64 {f : Nat} {s : store} (h : f < 2 ^ 64) (hc : canonicalizeNan64 f = f) : VWP K cn T (encodeFloatAsI64 cx f) (fun b s' => s' = s ∧ b < 2 ^ 64 ∧ decodeI64AsFloat b = f) s := by
  unfold encodeFloatAsI64 maybeScrambleNan
  split
  · rename_i hn
    have hf : f = CANONICAL_FLOAT64_NAN := by unfold canonicalizeNan64 at hc; rw [if_pos hn] at hc; exact hc.symm
    split
    · exact ⟨rfl, by decide, by rw [hf]; decide⟩
    · intro b hb
      exact ⟨rfl, hb.1, by unfold decodeI64AsFloat canonicalizeNan64; rw [if_pos (nan_random hb (by decide)), hf]⟩
  · exact ⟨rfl, h, hc⟩

theorem ptr256 {x : Nat} (h : x < 2 ^ (8 * cx.ptrSize)) : x < 256 ^ cx.ptrSize := by rwa [Nat.pow_mul] at h

/-- 크기는 0이 아니다 -/
theorem size_pos (t : ValType) (h : PlainT t) : 0 < elemSize cx t := by
  have up : ∀ {n a}, Al a → 0 < n → 0 < alignTo n a := fun ha hn => Nat.lt_of_lt_of_le hn (le_alignTo _ _ ha.pos)
  cases t with
  | list t l =>
    simp only [PlainT, Bool.and_eq_true] at h
    cases l <;> rw [elemSize]
    · have := (Al.ptr (cx := cx)).pos; omega
    · exact Nat.mul_pos (by simpa using h.1) (size_pos t h.2)
  | string | map => rw [elemSize]; have := (Al.ptr (cx := cx)).pos; omega
  | record fs =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at h
    match fs with
    | [] => simp at h
    | (l, t) :: fs =>
      rw [elemSize]
      refine up (alFs _ h.2) ?_
      simp only [PlainFs, Bool.and_eq_true] at h
      rw [elemSizeFields]
      have := size_pos t h.2.1
      have := fields_ge (cx := cx) fs (alignTo 0 (alignment cx t) + elemSize cx t) h.2.2; omega
  | tuple ts =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at h
    match ts with
    | [] => simp at h
    | t :: ts =>
      rw [elemSize]
      refine up (alTs _ h.2) ?_
      simp only [PlainTs, Bool.and_eq_true] at h
      rw [elemSizeTuple]
      have := size_pos t h.2.1
      have := tuple_ge (cx := cx) ts (alignTo 0 (alignment cx t) + elemSize cx t) h.2.2; omega
  | variant cs =>
    simp only [PlainT, Bool.and_eq_true] at h
    rw [elemSize]
    exact up (Al.disc.max (alCs cs h.1.2)) (by have := up (alCs (cx := cx) cs h.1.2) (Al.disc (n := cs.length)).pos; omega)
  | enum => rw [elemSize]; exact Al.disc.pos
  | flags => rw [elemSize]; exact Al.flags.pos
  | option t =>
    simp only [PlainT] at h
    rw [elemSize]; exact up (Al.max (.inl rfl) (al t h)) (by have := size_pos t h; omega)
  | result a b =>
    simp only [PlainT, Bool.and_eq_true] at h
    have ha := (alO (cx := cx) a h.1).max (alO (cx := cx) b h.2)
    rw [elemSize]; exact up (Al.max (.inl rfl) ha) (by have := up ha (show 0 < 1 by decide); omega)
  | errorContext | own | borrow | stream | future => simp [PlainT] at h
  | _ => simp [elemSize]

theorem caseIndex_enum {ls : List String} {l : String} (h : l ∈ ls) : ∃ k, caseIndex l (ls.map fun l => (l, ())) = some k ∧ k < ls.length ∧ ls[k]? = some l := by
  induction ls with
  | nil => cases h
  | cons a ls ih =>
    by_cases ha : a = l
    · exact ⟨0, by simp [caseIndex, ha], by simp, by simp [ha]⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih (by rcases List.mem_cons.mp h with h | h; exact absurd h.symm ha; exact h)
      exact ⟨k + 1, by simp [caseIndex, ha, h1], by simp; omega, by simpa using h3⟩

theorem disc_fit {n k : Nat} (h : k < n) (hn : n < 2 ^ 32) : k < 256 ^ discriminantSize n := by
  unfold discriminantSize; (repeat' split) <;> simp <;> omega

theorem flags_fit {n x : Nat} (h : x < 2 ^ n) (hn : n ≤ 32) : x < 256 ^ elemSizeFlags n := by
  have h1 : (256 : Nat) ^ elemSizeFlags n = 2 ^ (8 * elemSizeFlags n) := by rw [Nat.pow_mul]
  rw [h1]
  refine Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) ?_)
  unfold elemSizeFlags; (repeat' split) <;> omega

/-- 사상의 항목 하나 적기 -/
def storeEntry (cx : Opts) (k v : ValType) (p : Nat) (e : Val) : Prog Unit := match e with
  | .record [("0", kv), ("1", vv)] => (Abi.store cx p k kv).bind fun _ => Abi.store cx (alignTo (p + elemSize cx k) (alignment cx v)) v vv
  | _ => .trap

variable {P : StringHint → Prop} (A : Arena K cn T m W) (hc : CxOk cx cn) (hP : ∀ h, P h → (cx.stringEncoding = .utf8 ∧ h = .UTF8) ∨ Mover K cn T m W)
include A hc hP

/-- 포인터와 길이 두 칸 -/
theorem two_ok {s : store} {L : Blks} {p q n : Nat} (w : W s L) (hin : In L p (2 * cx.ptrSize)) (hq : q < 2 ^ (8 * cx.ptrSize)) (hn : n < 2 ^ (8 * cx.ptrSize)) :
    VWP K cn T ((storeInt 0 q p cx.ptrSize).bind fun _ => storeInt 0 n (p + cx.ptrSize) cx.ptrSize)
      (fun _ s' => Post m W s L p (2 * cx.ptrSize) (fun M L' => L' = [] ∧ IntAt M p cx.ptrSize q ∧ IntAt M (p + cx.ptrSize) cx.ptrSize n) s') s := by
  refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (A.nat w (hin.sub (Nat.le_refl _) (by omega)) (ptr256 hq)) IntAt.stable
    (fun _ s1 L1 w1 => A.nat w1 (hin.sub (by omega) (by omega)).app (ptr256 hn)) hin (by omega) (by omega) (by omega))
  rintro M L' ⟨L1, L2, rfl, ⟨rfl, h1⟩, rfl, h2⟩
  exact ⟨rfl, h1, h2⟩

/-- 새 블록 뒤에 포인터와 길이를 적는다 -/
theorem ptr_ok {s s1 : store} {L : Blks} {p q n : Nat} {H : List Nat → Blks → Prop} (hin : In L p (2 * cx.ptrSize)) (h : Post m W s L p 0 H s1) (hst : Stable p 0 H)
    (hq : q < 2 ^ (8 * cx.ptrSize)) (hn : n < 2 ^ (8 * cx.ptrSize)) :
    VWP K cn T ((storeInt 0 q p cx.ptrSize).bind fun _ => storeInt 0 n (p + cx.ptrSize) cx.ptrSize)
      (fun _ s' => Post m W s L p (2 * cx.ptrSize) (fun M L' => H M L' ∧ IntAt M p cx.ptrSize q ∧ IntAt M (p + cx.ptrSize) cx.ptrSize n) s') s1 := by
  obtain ⟨L1, w1, e1, u1, g1⟩ := h
  refine vwp_mono (fun _ s2 h2 => (Post.seq A w1 e1 u1 g1 hst h2 hin (by omega) (by omega) (by omega)).mono (Nat.le_refl _) (Nat.le_refl _) ?_) (two_ok A hc hP w1 hin.app hq hn)
  rintro M L' ⟨L1, L2, rfl, h1, rfl, h2⟩
  rw [List.append_nil]; exact ⟨h1, h2⟩

theorem count_lt {n sz : Nat} (h0 : 0 < sz) (h : n * sz < 2 ^ (8 * cx.ptrSize)) : n < 2 ^ (8 * cx.ptrSize) :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h0) h

mutual
/-- **값 내리기**: 모든 타입에서, `store`가 끝나면 그 값이 놓여 있다. -/
theorem store_ok (t : ValType) (hp : PlainT t) {v : Val} (hv : Fits P t v) {p : Nat} (ha : alignment cx t ∣ p) {s : store} {L : Blks} (w : W s L) (hin : In L p (elemSize cx t)) :
    VWP K cn T (store cx p t v) (fun _ s' => Post m W s L p (elemSize cx t) (fun M => Holds cx M t p v) s') s := by
  have leaf : ∀ {n x : Nat} {i : Int} {H : List Nat → Blks → Prop}, elemSize cx t = n → i % (256 ^ n : Nat) = (x : Int) → (∀ M, IntAt M p n x → H M []) →
      VWP K cn T (storeInt 0 i p n) (fun _ s' => Post m W s L p (elemSize cx t) H s') s := by
    intro n x i H e hx h
    rw [e] at hin ⊢
    exact vwp_mono (fun _ _ g => g.mono (Nat.le_refl _) (Nat.le_refl _) (by rintro M _ ⟨rfl, g⟩; exact h M g)) (A.int w hin hx)
  cases t with
  | bool =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i b
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (x := if b then 1 else 0) (by simp [elemSize]) (by cases b <;> simp) fun M h => ⟨rfl, _, h, by cases b <;> simp⟩
  | u8 | u16 | u32 | u64 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (x := i.toNat) (by simp [elemSize]) (by simp; omega) fun M h => ⟨rfl, _, h, by omega⟩
  | s8 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (by simp [elemSize]) (x := (i % 256).toNat) (by simp; omega) fun M h => ⟨rfl, _, h, sg8 hv⟩
  | s16 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (by simp [elemSize]) (x := (i % 65536).toNat) (by simp; omega) fun M h => ⟨rfl, _, h, sg16 hv⟩
  | s32 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (by simp [elemSize]) (x := (i % 4294967296).toNat) (by simp; omega) fun M h => ⟨rfl, _, h, sg32 hv⟩
  | s64 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (by simp [elemSize]) (x := (i % 18446744073709551616).toNat) (by simp; omega) fun M h => ⟨rfl, _, h, sg64 hv⟩
  | f32 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [Abi.store, hc.mem, Holds]
    refine vwp_bind (vwp_mono ?_ (vwp_nan32 hv.1 hv.2))
    rintro b _ ⟨rfl, h1, h2⟩
    exact leaf (x := b) (by simp [elemSize]) (by simp; omega) fun M h => ⟨rfl, _, h, h2.symm⟩
  | f64 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [Abi.store, hc.mem, Holds]
    refine vwp_bind (vwp_mono ?_ (vwp_nan64 hv.1 hv.2))
    rintro b _ ⟨rfl, h1, h2⟩
    exact leaf (x := b) (by simp [elemSize]) (by simp; omega) fun M h => ⟨rfl, _, h, h2.symm⟩
  | char =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i c
    have := char_lt c
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (x := c.toNat) (by simp [elemSize]) (by simp; omega) fun M h => ⟨rfl, h⟩
  | string =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i str h n
    rw [elemSize] at hin ⊢
    simp only [Abi.store, hc.mem]
    refine vwp_bind (vwp_mono ?_ (string_ok A hc w hv.1 (hP h hv.2)))
    rintro ⟨q, k⟩ s1 ⟨b, w1, h1, h2, h3, h4, h5⟩
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (ptr_ok A hc hP (s := s) (L := L) (H := fun M L' => ∃ b, L' = [(q, b)] ∧ StrAt cx M q k str b) hin
      ⟨[(q, b)], w1, h3, fun x hx a h6 h7 _ => h4 x hx a h6 h7, b, rfl, h5⟩ (by rintro M M' L ⟨b, rfl, h⟩ hl _ hb; exact ⟨b, rfl, h.win hl (hb (q, b) (by simp))⟩) h1 h2)
    rintro M L' ⟨⟨b, rfl, h6⟩, h7, h8⟩
    simp only [Holds]; exact ⟨q, k, b, rfl, h7, h8, h6⟩
  | list t l =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i vs
    have go : ∀ (p : Nat) (s : Wasm.store) (L : Blks), W s L → alignment cx t ∣ p → In L p (vs.length * elemSize cx t) →
        VWP K cn T (forIdx vs fun i v => store cx (p + i * elemSize cx t) t v)
          (fun _ s' => Post m W s L p (vs.length * elemSize cx t) (fun M => HoldsSeq (Holds cx M t) (elemSize cx t) p vs) s') s := fun p s L w hd hi =>
      A.each (g := fun p v => store cx p t v) (R := fun M p v L => Holds cx M t p v L) (dvd_size t hp.2) (fun p v hd => holds_stable hp.2 hd) vs p s L _ (fun _ _ => rfl) w hd hi
        fun v hvm s L p w hd hi => store_ok t hp.2 (hv.2 v hvm) hd w hi
    cases l with
    | some n =>
      obtain rfl : n = vs.length := by have := hv.1; simpa using this
      rw [elemSize] at hin ⊢; rw [alignment] at ha
      simp only [Abi.store]
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (go p s L w ha hin)
      intro M L' h; simp only [Holds]; exact ⟨trivial, h⟩
    | none =>
      rw [elemSize] at hin ⊢
      simp only [Abi.store, hc.mem]
      refine A.fill hc (p := p) (H := fun q M => HoldsSeq (Holds cx M t) (elemSize cx t) q vs) w (al t hp.2) (fun q s1 w1 hq => go q s1 _ w1 hq ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩) ?_
      intro q s2 hq hN hd hpost
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (ptr_ok A hc hP hin hpost ?_ hq (count_lt A hc hP (size_pos t hp.2) hN))
      · rintro M M' L ⟨L2, rfl, h1, h2⟩ hl _ hb
        have hq : Win M M' q (vs.length * elemSize cx t) := hb _ (List.mem_cons_self ..)
        exact ⟨L2, rfl, by omega, h2.imp fun i v L1 hi _ hb' h' => holds_win t hp.2 (dvd_at hp.2 hd) h' hl
          (hq.sub (by omega) (by have := le_at (sz := elemSize cx t) hi; omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b hb1))⟩
      · rintro M L' ⟨⟨L2, rfl, h1, h2⟩, h3, h4⟩
        simp only [Holds]
        exact ⟨q, L2, rfl, h3, h4, (alignTo_self (al t hp.2).pos hd).symm, h1, h2⟩
  | record fs =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i vs
    rw [alignment] at ha; rw [elemSize] at hin ⊢
    have hle := le_alignTo (elemSizeFields cx fs 0) _ (alFs (cx := cx) fs hp.2).pos
    simp only [Abi.store]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (by omega) ?_) (fields_ok fs hp.2 hv (lk := vs) (lookup_mem (by rw [fitsF_labels hv]; exact hp.1.1)) (b := p) (o := 0) ha w (hin.sub (Nat.le_refl _) (by omega)))
    intro M L' h; simp only [Holds]; exact h
  | tuple ts =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i vs
    rw [alignment] at ha; rw [elemSize] at hin ⊢
    have hle := le_alignTo (elemSizeTuple cx ts 0) _ (alTs (cx := cx) ts hp.2).pos
    simp only [Abi.store]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (by omega) ?_) (tuple_ok ts hp.2 hv (lk := vs) (lookup_mem (fitsT_nodup hv)) (b := p) (o := 0) ha w (hin.sub (Nat.le_refl _) (by omega)))
    intro M L' h; simp only [Holds]; exact h
  | variant cs =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i l v
    rw [alignment] at ha; rw [elemSize] at hin ⊢
    have hs := payload (n := maxCaseSize cx cs) (z := maxCaseSize cx cs) (Al.disc (n := cs.length)).pos (alCs (cx := cx) cs hp.1.2) .disc ha (Nat.le_refl _)
    obtain ⟨k, h1, h2, h3⟩ := case_ok cs hp.1.2 hv
    simp only [Abi.store, h1, hc.mem]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (A.nat (n := discriminantSize cs.length) w (hin.sub (Nat.le_refl _) (by omega)) (disc_fit h2 hp.2.2)) IntAt.stable
      (fun _ s1 L1 w1 => h3 (alignTo_dvd ..) w1 (hin.sub (by omega) hs.2).app) hin (by omega) (by omega) (by omega))
    rintro M L' ⟨L1, L2, rfl, ⟨rfl, h4⟩, h5⟩
    simp only [Holds]; exact ⟨k, h4, h5⟩
  | enum ls =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    obtain ⟨hv, rfl⟩ := hv
    obtain ⟨k, h1, h2, h3⟩ := caseIndex_enum hv
    simp only [Abi.store, h1, hc.mem, Holds]
    have := disc_fit h2 hp.2.2
    exact leaf (x := k) (by simp [elemSize]) (Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)) fun M h => ⟨rfl, trivial, k, h, h3⟩
  | option t =>
    simp only [PlainT] at hp
    cases v with
    | variant l v =>
      rw [alignment] at ha; rw [elemSize] at hin ⊢
      have hs := payload (n := elemSize cx t) (z := elemSize cx t) (show 0 < 1 by decide) (al (cx := cx) t hp) (.inl rfl) ha (Nat.le_refl _)
      have e : max 1 (alignment cx t) = alignment cx t := by have := (al (cx := cx) t hp).pos; omega
      cases v with
      | none =>
        simp only [Fits] at hv; subst hv
        simp only [Abi.store, hc.mem, Holds]
        refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (by omega) ?_) (A.nat (x := 0) (n := 1) w (hin.sub (Nat.le_refl _) (by omega)) (by decide))
        rintro M L' ⟨rfl, h⟩; exact ⟨trivial, rfl, h⟩
      | some v =>
        simp only [Fits] at hv; obtain ⟨rfl, hv⟩ := hv
        simp only [Abi.store, hc.mem, Holds]
        rw [e] at hin ⊢
        rw [e] at hs
        refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (A.nat (x := 1) (n := 1) w (hin.sub (Nat.le_refl _) (by omega)) (by decide)) IntAt.stable
          (fun _ s1 L1 w1 => store_ok t hp hv (alignTo_dvd ..) w1 (hin.sub (by omega) hs.2).app) hin (by omega) (by omega) (by omega))
        rintro M L' ⟨L1, L2, rfl, ⟨rfl, h4⟩, h5⟩; exact ⟨trivial, h4, h5⟩
    | _ => simp only [Fits] at hv
  | result a b =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i l v
    rw [alignment] at ha; rw [elemSize] at hin ⊢
    have a1 := alO (cx := cx) a hp.1
    have a2 := alO (cx := cx) b hp.2
    have hs := payload (n := max (elemSizeOpt cx a) (elemSizeOpt cx b)) (z := max (elemSizeOpt cx a) (elemSizeOpt cx b)) (show 0 < 1 by decide) (a1.max a2) (.inl rfl) ha (Nat.le_refl _)
    rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> simp only [Abi.store, hc.mem, Holds]
    · refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (A.nat (x := 0) (n := 1) w (hin.sub (Nat.le_refl _) (by omega)) (by decide)) IntAt.stable
        (fun _ s1 L1 w1 => opt_ok (p := alignTo (p + 1) (max (alignmentOpt cx a) (alignmentOpt cx b))) a hp.1 hv (Nat.dvd_trans (a1.dvd_max_l a2) (alignTo_dvd ..)) w1 (hin.sub (by omega) (by omega)).app) hin (by omega) (by omega) (by omega))
      rintro M L' ⟨L1, L2, rfl, ⟨rfl, h4⟩, h5⟩; exact .inl ⟨trivial, h4, h5⟩
    · refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (A.nat (x := 1) (n := 1) w (hin.sub (Nat.le_refl _) (by omega)) (by decide)) IntAt.stable
        (fun _ s1 L1 w1 => opt_ok (p := alignTo (p + 1) (max (alignmentOpt cx a) (alignmentOpt cx b))) b hp.2 hv (Nat.dvd_trans (a1.dvd_max_r a2) (alignTo_dvd ..)) w1 (hin.sub (by omega) (by omega)).app) hin (by omega) (by omega) (by omega))
      rintro M L' ⟨L1, L2, rfl, ⟨rfl, h4⟩, h5⟩; exact .inr ⟨trivial, h4, h5⟩
  | map k v =>
    cases ‹Val› <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i vs
    have hp' := hp
    have hpt : PlainT (.tuple [k, v]) := by simp only [PlainT, Bool.and_eq_true] at hp; simp [PlainT, PlainTs, hp]
    simp only [PlainT, Bool.and_eq_true] at hp
    rw [elemSize] at hin ⊢
    have a3 := al (cx := cx) _ hpt
    simp only [Abi.store, hc.mem]
    refine A.fill hc (p := p) (N := vs.length * elemSize cx (.tuple [k, v])) (H := fun q M => HoldsSeq (Entry cx k v M) (elemSize cx (.tuple [k, v])) q vs) w a3 (fun q s1 w1 hq => ?_) ?_
    · refine A.each (g := storeEntry cx k v) (dvd_size _ hpt) (fun p e hd => entry_stable hp' hd) vs q s1 _ _ (fun _ _ => rfl) w1 hq ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩ fun e he s L p w hd hi => ?_
      obtain ⟨a, b, rfl, f1, f2⟩ := hv e he
      obtain ⟨d1, d2, d3⟩ := entry_at hp' hd
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (store_ok k hp.1 f1 d1 w (hi.sub (by omega) (by omega))) (holds_stable hp.1 d1)
        (fun _ s1 L1 w1 => store_ok v hp.2 f2 (alignTo_dvd ..) w1 (hi.sub (by omega) (by omega)).app) hi (by omega) (by omega) (by omega))
      rintro M L' ⟨L1, L2, rfl, h1, h2⟩
      exact ⟨a, b, L1, L2, rfl, rfl, h1, h2⟩
    · intro q s2 hq hN hd hpost
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (ptr_ok A hc hP hin hpost ?_ hq (count_lt A hc hP (size_pos _ hpt) hN))
      · rintro M M' L ⟨L2, rfl, h1, h2⟩ hl _ hb
        have hq : Win M M' q (vs.length * elemSize cx (.tuple [k, v])) := hb _ (List.mem_cons_self ..)
        exact ⟨L2, rfl, by omega, h2.imp fun i e L1 hi _ hb' h' => entry_stable hp' (dvd_at hpt hd) M M' L1 h' hl
          (hq.sub (by omega) (by have := le_at (sz := elemSize cx (.tuple [k, v])) hi; omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b hb1))⟩
      · rintro M L' ⟨⟨L2, rfl, h1, h2⟩, h3, h4⟩
        simp only [Holds]
        exact ⟨q, L2, rfl, h3, h4, (alignTo_self a3.pos hd).symm, h1, h2⟩
  | flags ls =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    obtain ⟨h1, h2⟩ := flags_get hv hp.1
    have := flags_fit h1 hp.2.2
    simp only [Abi.store, hc.mem, Holds]
    exact leaf (by simp [elemSize]) (Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)) fun M h => ⟨rfl, _, h, h2⟩
  | errorContext | own | borrow | stream | future => simp [PlainT] at hp
theorem fields_ok (fs : List (String × ValType)) (hp : PlainFs fs) {vs lk : List (String × Val)} (hv : FitsF P fs vs) (hk : ∀ e ∈ vs, lk.lookup e.1 = some e.2) {b o : Nat}
    (ha : alignmentRecord cx fs ∣ b) {s : store} {L : Blks} (w : W s L) (hin : In L (b + o) (elemSizeFields cx fs o - o)) :
    VWP K cn T (storeFields cx (b + o) fs lk) (fun _ s' => Post m W s L (b + o) (elemSizeFields cx fs o - o) (fun M => HoldsFields cx M fs (b + o) vs) s') s := by
  match fs, vs with
  | [], vs =>
    simp only [FitsF] at hv; subst hv
    simp only [storeFields, HoldsFields]
    exact vwp_ret ⟨[], w, Nat.le_refl _, fun _ _ _ _ _ _ => rfl, by simp⟩
  | (l, t) :: fs, [] => simp only [FitsF] at hv
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [FitsF] at hv
    obtain ⟨rfl, hv1, hv2⟩ := hv
    simp only [PlainFs, Bool.and_eq_true] at hp
    rw [alignmentRecord] at ha; rw [elemSizeFields] at hin ⊢
    have a1 := al (cx := cx) t hp.1
    have a2 := alFs (cx := cx) fs hp.2
    have e := alignTo_base (s := o) a1.pos (Nat.dvd_trans (a1.dvd_max_l a2) ha)
    have g1 := le_alignTo o _ a1.pos
    have g2 := fields_ge (cx := cx) fs (alignTo o (alignment cx t) + elemSize cx t) hp.2
    simp only [storeFields, hk (l', v) (by simp)]
    have d1 : alignment cx t ∣ alignTo (b + o) (alignment cx t) := alignTo_dvd ..
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (store_ok t hp.1 hv1 d1 w (hin.sub (by omega) (by omega))) (holds_stable hp.1 d1)
      (fun _ s1 L1 w1 => by
        rw [e, Nat.add_assoc]
        exact fields_ok fs hp.2 hv2 (fun x hx => hk x (by simp [hx])) (Nat.dvd_trans (a1.dvd_max_r a2) ha) w1 (hin.sub (by omega) (by omega)).app) hin (by omega) (by omega) (by omega))
    rintro M L' ⟨L1, L2, rfl, h1, h2⟩
    simp only [HoldsFields]
    exact ⟨trivial, L1, L2, rfl, h1, by rw [e, Nat.add_assoc]; exact h2⟩
theorem tuple_ok (ts : List ValType) (hp : PlainTs ts) {i : Nat} {vs lk : List (String × Val)} (hv : FitsT P ts i vs) (hk : ∀ e ∈ vs, lk.lookup e.1 = some e.2) {b o : Nat}
    (ha : alignmentTuple cx ts ∣ b) {s : store} {L : Blks} (w : W s L) (hin : In L (b + o) (elemSizeTuple cx ts o - o)) :
    VWP K cn T (storeTuple cx (b + o) i ts lk) (fun _ s' => Post m W s L (b + o) (elemSizeTuple cx ts o - o) (fun M => HoldsTuple cx M ts (b + o) i vs) s') s := by
  match ts, vs with
  | [], vs =>
    simp only [FitsT] at hv; subst hv
    simp only [storeTuple, HoldsTuple]
    exact vwp_ret ⟨[], w, Nat.le_refl _, fun _ _ _ _ _ _ => rfl, by simp⟩
  | t :: ts, [] => simp only [FitsT] at hv
  | t :: ts, (l', v) :: vs =>
    simp only [FitsT] at hv
    obtain ⟨rfl, hv1, hv2⟩ := hv
    simp only [PlainTs, Bool.and_eq_true] at hp
    rw [alignmentTuple] at ha; rw [elemSizeTuple] at hin ⊢
    have a1 := al (cx := cx) t hp.1
    have a2 := alTs (cx := cx) ts hp.2
    have e := alignTo_base (s := o) a1.pos (Nat.dvd_trans (a1.dvd_max_l a2) ha)
    have g1 := le_alignTo o _ a1.pos
    have g2 := tuple_ge (cx := cx) ts (alignTo o (alignment cx t) + elemSize cx t) hp.2
    simp only [storeTuple, hk (toString i, v) (by simp)]
    have d1 : alignment cx t ∣ alignTo (b + o) (alignment cx t) := alignTo_dvd ..
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (store_ok t hp.1 hv1 d1 w (hin.sub (by omega) (by omega))) (holds_stable hp.1 d1)
      (fun _ s1 L1 w1 => by
        rw [e, Nat.add_assoc]
        exact tuple_ok ts hp.2 hv2 (fun x hx => hk x (by simp [hx])) (Nat.dvd_trans (a1.dvd_max_r a2) ha) w1 (hin.sub (by omega) (by omega)).app) hin (by omega) (by omega) (by omega))
    rintro M L' ⟨L1, L2, rfl, h1, h2⟩
    simp only [HoldsTuple]
    exact ⟨trivial, L1, L2, rfl, h1, by rw [e, Nat.add_assoc]; exact h2⟩
theorem case_ok (cs : List (String × Option ValType)) (hp : PlainCs cs) {l : String} {v : Option Val} (hv : FitsC P cs l v) :
    ∃ k, caseIndex l cs = some k ∧ k < cs.length ∧ ∀ {p : Nat} {s : store} {L : Blks}, maxCaseAlignment cx cs ∣ p → W s L → In L p (maxCaseSize cx cs) →
      VWP K cn T (storeCase cx p cs k v) (fun _ s' => Post m W s L p (maxCaseSize cx cs) (fun M => HoldsCase cx M cs p k l v) s') s := by
  match cs with
  | [] => simp only [FitsC] at hv
  | (l', t) :: cs =>
    simp only [PlainCs, Bool.and_eq_true] at hp
    have a1 := alO (cx := cx) t hp.1
    have a2 := alCs (cx := cx) cs hp.2
    simp only [FitsC] at hv
    by_cases hl : l' = l
    · subst hl
      have h0 : FitsO P t v := hv.elim (·.2) fun h => absurd rfl h.1
      refine ⟨0, by simp [caseIndex], by simp, fun {p s L} ha w hin => ?_⟩
      rw [maxCaseAlignment] at ha; rw [maxCaseSize] at hin ⊢
      simp only [storeCase]
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_left ..) _) ?_)
        (opt_ok t hp.1 h0 (Nat.dvd_trans (a1.dvd_max_l a2) ha) w (hin.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_left ..) _)))
      intro M L' h; simp only [HoldsCase]; exact ⟨trivial, h⟩
    · obtain ⟨k, h1, h2, h3⟩ := case_ok cs hp.2 (hv.resolve_left fun h => hl h.1.symm).2
      refine ⟨k + 1, by simp [caseIndex, hl, h1], by simp; omega, fun {p s L} ha w hin => ?_⟩
      rw [maxCaseAlignment] at ha; rw [maxCaseSize] at hin ⊢
      simp only [storeCase]
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right ..) _) ?_)
        (h3 (Nat.dvd_trans (a1.dvd_max_r a2) ha) w (hin.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right ..) _)))
      intro M L' h; simp only [HoldsCase]; exact h
theorem opt_ok (t : Option ValType) (hp : PlainO t) {v : Option Val} (hv : FitsO P t v) {p : Nat} (ha : alignmentOpt cx t ∣ p) {s : store} {L : Blks} (w : W s L) (hin : In L p (elemSizeOpt cx t)) :
    VWP K cn T (storeOpt cx p t v) (fun _ s' => Post m W s L p (elemSizeOpt cx t) (fun M => HoldsOpt cx M t p v) s') s := by
  match t, v with
  | none, v =>
    simp only [FitsO] at hv; subst hv
    simp only [storeOpt, HoldsOpt]
    exact vwp_ret ⟨[], w, Nat.le_refl _, fun _ _ _ _ _ _ => rfl, by simp⟩
  | some t, none => simp only [FitsO] at hv
  | some t, some v =>
    simp only [FitsO] at hv
    simp only [PlainO] at hp
    rw [alignmentOpt] at ha; rw [elemSizeOpt] at hin ⊢
    simp only [storeOpt, HoldsOpt]
    exact store_ok t hp hv ha w hin
end
end
end Jeongbon.Lib
