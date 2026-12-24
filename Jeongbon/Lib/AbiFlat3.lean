import Jeongbon.Lib.AbiFlat2

/-! # 평탄 값 내리기: 모든 타입의 `lowerFlat` (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

def wid : CoreValType → Nat
  | .i32 | .f32 => 2 ^ 32
  | .i64 | .f64 => 2 ^ 64

/-- 개수가 맞고 값마다 폭에 든다 -/
def BdL : List CoreValType → List Nat → Prop
  | [], [] => True
  | f :: fs, x :: xs => x < wid f ∧ BdL fs xs
  | _, _ => False

theorem BdL.len : ∀ {fs xs}, BdL fs xs → xs.length = fs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.len]
  | [], _ :: _, h | _ :: _, [], h => h.elim
theorem BdL.append : ∀ {a b x y}, BdL a x → BdL b y → BdL (a ++ b) (x ++ y)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

/-- 갈래의 값 `x : h`를 합친 타입 `f`의 `y`로 채웠다 -/
def Fill : List CoreValType → List Nat → List CoreValType → List Nat → Prop
  | [], [], _, [] => True
  | h :: hs, x :: xs, f :: fs, y :: ys => y < wid f ∧ Rel (h, x) (f, y) ∧ Fill hs xs fs ys
  | _, _, _, _ => False

theorem retype_self : ∀ (fs : List CoreValType) (xs : List Nat), retype fs (fs.zip xs) = fs.zip xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, x :: xs => by
    have := retype_self fs xs
    unfold retype at this ⊢
    simp only [List.zip_cons_cons, List.map_cons, coerce_self, this]

theorem zeros : ∀ fs : List CoreValType, BdL fs (List.replicate fs.length 0) ∧ AllB fs (fs.zip (List.replicate fs.length 0))
  | [] => ⟨trivial, trivial⟩
  | f :: fs => ⟨⟨by cases f <;> decide, (zeros fs).1⟩, Below.refl f, (zeros fs).2⟩

theorem Fill.pad : ∀ {hs xs fs ys}, Fill hs xs fs ys → ys.length ≤ fs.length ∧ BdL fs (ys ++ List.replicate (fs.length - ys.length) 0) ∧
    AllB fs (fs.zip (ys ++ List.replicate (fs.length - ys.length) 0)) ∧ ∃ i1 i2, fs.zip (ys ++ List.replicate (fs.length - ys.length) 0) = i1 ++ i2 ∧ RelL (hs.zip xs) i1
  | [], [], fs, [], _ => ⟨Nat.zero_le _, (zeros fs).1, (zeros fs).2, [], _, rfl, trivial⟩
  | h :: hs, x :: xs, f :: fs, y :: ys, g => by
    obtain ⟨h1, h2, h3, i1, i2, h4, h5⟩ := g.2.2.pad
    have e : (f :: fs).length - (y :: ys).length = fs.length - ys.length := by simp
    rw [e]
    refine ⟨by simpa using h1, ⟨g.1, h2⟩, ⟨Below.refl f, h3⟩, (f, y) :: i1, i2, ?_, g.2.1, h5⟩
    rw [List.cons_append, List.zip_cons_cons, h4]; rfl
  | [], _ :: _, _, _, h | [], [], _, _ :: _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h | _ :: _, _ :: _, _ :: _, [], h => by simp only [Fill] at h

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop} {cx : Opts}

theorem vwp_enc32 {f : Nat} {s : store} (h : f < 2 ^ 32) : VWP K cn T (encodeFloatAsI32 cx f) (fun b s' => s' = s ∧ b < 2 ^ 32 ∧ canonicalizeNan32 b = canonicalizeNan32 f) s := by
  unfold encodeFloatAsI32 maybeScrambleNan
  split
  · rename_i hn
    have hf : canonicalizeNan32 f = CANONICAL_FLOAT32_NAN := by unfold canonicalizeNan32; rw [if_pos hn]
    split
    · exact ⟨rfl, by decide, by rw [hf]; decide⟩
    · intro b hb
      exact ⟨rfl, hb.1, by rw [hf]; unfold canonicalizeNan32; rw [if_pos (nan_random hb (by decide))]⟩
  · exact ⟨rfl, h, rfl⟩
theorem vwp_enc64 {f : Nat} {s : store} (h : f < 2 ^ 64) : VWP K cn T (encodeFloatAsI64 cx f) (fun b s' => s' = s ∧ b < 2 ^ 64 ∧ canonicalizeNan64 b = canonicalizeNan64 f) s := by
  unfold encodeFloatAsI64 maybeScrambleNan
  split
  · rename_i hn
    have hf : canonicalizeNan64 f = CANONICAL_FLOAT64_NAN := by unfold canonicalizeNan64; rw [if_pos hn]
    split
    · exact ⟨rfl, by decide, by rw [hf]; decide⟩
    · intro b hb
      exact ⟨rfl, hb.1, by rw [hf]; unfold canonicalizeNan64; rw [if_pos (nan_random hb (by decide))]⟩
  · exact ⟨rfl, h, rfl⟩

theorem coerce_ok {h f : CoreValType} {x : Nat} {s : store} (hb : Below h f = true) (hx : x < wid h) :
    VWP K cn T (lowerCoerce cx h f x) (fun y s' => s' = s ∧ y < wid f ∧ Rel (h, x) (f, y)) s := by
  have wr : ∀ {b : Nat}, b < 2 ^ 32 → wrapI64ToI32 b = b := fun h => Nat.mod_eq_of_lt h
  cases h <;> cases f <;> simp only [Below, Bool.false_eq_true] at hb <;> unfold lowerCoerce <;> simp only [wid] at hx ⊢
  case i32.i64 =>
    refine ⟨rfl, by omega, fun w hw => ⟨Below.trans hw rfl, ?_⟩⟩
    cases w <;> simp only [Below, Bool.false_eq_true] at hw <;> simp only [Eqv, coerce, wr hx]
  case f32.i32 =>
    refine vwp_mono ?_ (vwp_enc32 hx)
    rintro y _ ⟨rfl, h1, h2⟩
    refine ⟨rfl, h1, fun w hw => ?_⟩
    obtain rfl := Below.f32 hw
    exact ⟨rfl, by simp only [Eqv, coerce, decodeI32AsFloat, canon32_idem]; exact h2.symm⟩
  case f32.i64 =>
    refine vwp_mono ?_ (vwp_enc32 hx)
    rintro y _ ⟨rfl, h1, h2⟩
    refine ⟨rfl, by omega, fun w hw => ?_⟩
    obtain rfl := Below.f32 hw
    exact ⟨rfl, by simp only [Eqv, coerce, decodeI32AsFloat, canon32_idem, wr h1]; exact h2.symm⟩
  case f64.i64 =>
    refine vwp_mono ?_ (vwp_enc64 hx)
    rintro y _ ⟨rfl, h1, h2⟩
    refine ⟨rfl, h1, fun w hw => ?_⟩
    obtain rfl := Below.f64 hw
    exact ⟨rfl, by simp only [Eqv, coerce, decodeI64AsFloat, canon64_idem]; exact h2.symm⟩
  all_goals exact ⟨rfl, hx, fun w hw => ⟨hw, .refl _ _⟩⟩

theorem coerceAll_ok {s : store} : ∀ {hs : List CoreValType} {xs : List Nat} {fs : List CoreValType}, BdL hs xs → PreB hs fs →
    VWP K cn T (lowerCoerceAll cx (xs.zip hs) fs) (fun ys s' => s' = s ∧ Fill hs xs fs ys) s
  | [], [], fs, _, _ => ⟨rfl, trivial⟩
  | h :: hs, x :: xs, f :: fs, hb, hp => by
    rw [List.zip_cons_cons, lowerCoerceAll]
    refine vwp_bind (vwp_mono ?_ (coerce_ok hp.1 hb.1))
    rintro y _ ⟨rfl, h1, h2⟩
    refine vwp_bind (vwp_mono ?_ (coerceAll_ok hb.2 hp.2))
    rintro ys _ ⟨rfl, h3⟩
    exact ⟨rfl, h1, h2, h3⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem pad_ok {s : store} {k : Nat} {hs fs : List CoreValType} {xs : List Nat} (hb : BdL hs xs) (hp : PreB hs fs) (hk : k < 2 ^ 32) :
    VWP K cn T (padVariant cx k xs hs fs) (fun r s' => s' = s ∧ ∃ rest, r = k :: rest ∧ BdL (.i32 :: fs) r ∧ AllB fs (fs.zip rest) ∧
      ∃ i1 i2, retype fs (fs.zip rest) = i1 ++ i2 ∧ RelL (hs.zip xs) i1) s := by
  unfold padVariant
  refine vwp_bind (vwp_mono ?_ (coerceAll_ok hb hp))
  rintro ys _ ⟨rfl, h⟩
  obtain ⟨-, h1, h2, h3⟩ := h.pad
  exact ⟨rfl, _, rfl, ⟨hk, h1⟩, h2, by rw [retype_self]; exact h3⟩

/-- 내린 결과 -/
def LowP (ft : List CoreValType) (H : List Nat → Iter → Blks → Prop) (xs : List Nat) (M : List Nat) (L : Blks) : Prop := BdL ft xs ∧ H M (ft.zip xs) L

def Stab (H : List Nat → Blks → Prop) : Prop := ∀ M M' L, H M L → M.length ≤ M'.length → WinB M M' L → H M' L

theorem Post.ret {s : store} {L : Blks} {H : List Nat → Blks → Prop} (w : W s L) (h : H (membytes s m) []) : Post m W s L 0 0 H s :=
  ⟨[], w, Nat.le_refl _, fun _ _ _ _ _ _ => rfl, h⟩

/-- 새 블록만 쓰는 두 걸음 -/
theorem Arena.seq0 (A : Arena K cn T m W) {α β : Type} {s : store} {L : Blks} {H1 : α → List Nat → Blks → Prop} {H2 : α → β → List Nat → Blks → Prop} {x : Prog α} {y : α → Prog β}
    (h1 : VWP K cn T x (fun a s' => Post m W s L 0 0 (H1 a) s') s) (hst : ∀ a, Stab (H1 a))
    (h2 : ∀ a s1 L1, W s1 (L1 ++ L) → VWP K cn T (y a) (fun b s' => Post m W s1 (L1 ++ L) 0 0 (H2 a b) s') s1) :
    VWP K cn T (x.bind y) (fun b s' => Post m W s L 0 0 (fun M L' => ∃ a L1 L2, L' = L1 ++ L2 ∧ H1 a M L1 ∧ H2 a b M L2) s') s := by
  refine vwp_bind (vwp_mono ?_ h1)
  rintro a s1 ⟨L1, w1, e1, u1, g1⟩
  refine vwp_mono ?_ (h2 a s1 L1 w1)
  rintro b s2 ⟨L2, w2, e2, u2, g2⟩
  refine ⟨L1 ++ L2, A.perm w2 (by rw [← List.append_assoc]; exact List.perm_append_comm.append_right _), Nat.le_trans e1 e2, ?_, a, L1, L2, rfl, ?_, g2⟩
  · intro b hb a h3 h4 ho
    rw [u2 b (by simp [hb]) a h3 h4 ho, u1 b hb a h3 h4 ho]
  · exact hst a _ _ _ g1 (by simpa using e2) fun b hb a h3 h4 => u2 b (by simp [hb]) a h3 h4 (by unfold Out; omega)

theorem ptr_wid (cx : Opts) : wid cx.ptrType = 2 ^ (8 * cx.ptrSize) := by unfold Opts.ptrType Opts.ptrSize; split <;> rfl

theorem LowP.stab {ft : List CoreValType} {H : List Nat → Iter → Blks → Prop} {xs : List Nat} (h : ∀ vi, Stab (fun M => H M vi)) : Stab (LowP ft H xs) :=
  fun _ _ _ h1 h2 h3 => ⟨h1.1, h _ _ _ _ h1.2 h2 h3⟩

theorem flat_stab {e : Bool} {t : ValType} (hp : PlainT t) {vi : Iter} {v : Val} : Stab (fun M => HoldsFlat cx M e t vi v) := fun _ _ _ h1 h2 h3 => flat_win t hp h1 h2 h3
theorem fopt_stab {e : Bool} {t : Option ValType} (hp : PlainO t) {vi : Iter} {v : Option Val} : Stab (fun M => HFOpt cx M e t vi v) := fun _ _ _ h1 h2 h3 => fopt_win t hp h1 h2 h3

theorem cell1 {w : CoreValType} {x : Nat} : Cell [(w, x)] w x := ⟨w, x, rfl, Below.refl w, coerce_self w x⟩

theorem len32 {fs : List (String × Option ValType)} {l : String} : ∀ {k : Nat}, caseIndex l fs = some k → k < fs.length := by
  induction fs with
  | nil => intro k h; simp [caseIndex] at h
  | cons c fs ih =>
    intro k h; simp only [caseIndex] at h
    split at h
    · simp at h; subst h; simp
    · obtain ⟨j, h1, rfl⟩ := Option.map_eq_some_iff.mp h; have := ih h1; simp; omega

variable {P : StringHint → Prop} (A : Arena K cn T m W) (hc : CxOk cx cn) (hP : ∀ h, P h → (cx.stringEncoding = .utf8 ∧ h = .UTF8) ∨ Mover K cn T m W)
include A hc hP

/-- 새 블록에 목록을 적고 포인터와 길이를 낸다 -/
theorem list_ok {t : ValType} (hp : PlainT t) {vs : List Val} (hv : ∀ v ∈ vs, Fits P t v) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T ((allocate cx (alignment cx t) (vs.length * elemSize cx t)).bind fun q => (forIdx vs fun i v => Abi.store cx (q + i * elemSize cx t) t v).bind fun _ => Prog.ret [q, vs.length])
      (fun xs s' => Post m W s L 0 0 (fun M L' => ∃ q L2, xs = [q, vs.length] ∧ q < 2 ^ (8 * cx.ptrSize) ∧ vs.length < 2 ^ (8 * cx.ptrSize) ∧
        L' = (q, vs.length * elemSize cx t) :: L2 ∧ q = alignTo q (alignment cx t) ∧ q + vs.length * elemSize cx t ≤ M.length ∧ HoldsSeq (Holds cx M t) (elemSize cx t) q vs L2) s') s := by
  refine A.fill hc (p := 0) (H := fun q M => HoldsSeq (Holds cx M t) (elemSize cx t) q vs) w (al t hp) (fun q s1 w1 hq =>
    A.each (g := fun p v => Abi.store cx p t v) (R := fun M p v L => Holds cx M t p v L) (dvd_size t hp) (fun p v hd => holds_stable hp hd) vs q s1 _ _ (fun _ _ => rfl) w1 hq
      ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩ fun v hvm s L p w hd hi => store_ok A hc hP t hp (hv v hvm) hd w hi) fun q s2 hq hN hd hpost => ?_
  refine vwp_ret (hpost.mono (Nat.le_refl _) (Nat.le_refl _) ?_)
  rintro M L' ⟨L2, h1, h2, h3⟩
  exact ⟨q, L2, rfl, hq, count_lt A hc hP (size_pos t hp) hN, h1, (alignTo_self (al t hp).pos hd).symm, h2, h3⟩

theorem map_ok {k v : ValType} (hp : PlainT (.map k v)) {vs : List Val} (hv : ∀ e ∈ vs, ∃ a b, e = .record [("0", a), ("1", b)] ∧ Fits P k a ∧ Fits P v b) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T ((allocate cx (alignment cx (.tuple [k, v])) (vs.length * elemSize cx (.tuple [k, v]))).bind fun q =>
        (forIdx vs fun i e => storeEntry cx k v (q + i * elemSize cx (.tuple [k, v])) e).bind fun _ => Prog.ret [q, vs.length])
      (fun xs s' => Post m W s L 0 0 (fun M L' => ∃ q L2, xs = [q, vs.length] ∧ q < 2 ^ (8 * cx.ptrSize) ∧ vs.length < 2 ^ (8 * cx.ptrSize) ∧
        L' = (q, vs.length * elemSize cx (.tuple [k, v])) :: L2 ∧ q = alignTo q (alignment cx (.tuple [k, v])) ∧ q + vs.length * elemSize cx (.tuple [k, v]) ≤ M.length ∧
          HoldsSeq (Entry cx k v M) (elemSize cx (.tuple [k, v])) q vs L2) s') s := by
  have hpt : PlainT (.tuple [k, v]) := by simp only [PlainT, Bool.and_eq_true] at hp; simp [PlainT, PlainTs, hp]
  have hp' := hp
  simp only [PlainT, Bool.and_eq_true] at hp
  refine A.fill hc (p := 0) (H := fun q M => HoldsSeq (Entry cx k v M) (elemSize cx (.tuple [k, v])) q vs) w (al _ hpt) (fun q s1 w1 hq =>
    A.each (g := storeEntry cx k v) (dvd_size _ hpt) (fun p v hd => entry_stable hp' hd) vs q s1 _ _ (fun _ _ => rfl) w1 hq
      ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩ fun e he s L p w hd hi => ?_) fun q s2 hq hN hd hpost => ?_
  · obtain ⟨a, b, rfl, f1, f2⟩ := hv e he
    obtain ⟨d1, d2, d3⟩ := entry_at hp' hd
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq (store_ok A hc hP k hp.1 f1 d1 w (hi.sub (by omega) (by omega))) (holds_stable hp.1 d1)
      (fun _ s1 L1 w1 => store_ok A hc hP v hp.2 f2 (alignTo_dvd ..) w1 (hi.sub (by omega) (by omega)).app) hi (by omega) (by omega) (by omega))
    rintro M L' ⟨L1, L2, rfl, h1, h2⟩
    exact ⟨a, b, L1, L2, rfl, rfl, h1, h2⟩
  · refine vwp_ret (hpost.mono (Nat.le_refl _) (Nat.le_refl _) ?_)
    rintro M L' ⟨L2, h1, h2, h3⟩
    exact ⟨q, L2, rfl, hq, count_lt A hc hP (size_pos _ hpt) hN, h1, (alignTo_self (al _ hpt).pos hd).symm, h2, h3⟩

/-- 갈래: 고른 값을 내린 뒤 합친 타입에 맞춰 채운다 -/
theorem pad_step {α : Type} {x : Prog α} {k : Nat} {g : α → List Nat} {hs : α → List CoreValType} {fs : List CoreValType} {s : store} {L : Blks} {H : List Nat → Iter → Blks → Prop}
    (hk : k < 2 ^ 32) (h : VWP K cn T x (fun a s' => Post m W s L 0 0 (fun M L' => BdL (hs a) (g a) ∧ PreB (hs a) fs ∧ H M ((hs a).zip (g a)) L') s') s) :
    VWP K cn T (x.bind fun a => padVariant cx k (g a) (hs a) fs) (fun xs s' => Post m W s L 0 0 (LowP (.i32 :: fs) (fun M vi L' => ∃ rest i i1 i2, vi = (.i32, k) :: rest ∧
      AllB fs rest ∧ retype fs rest = i1 ++ i2 ∧ RelL i i1 ∧ H M i L') xs) s') s := by
  refine vwp_bind (vwp_mono ?_ h)
  rintro a s1 ⟨L1, w1, e1, u1, h1, h2, h3⟩
  refine vwp_mono ?_ (pad_ok h1 h2 hk)
  rintro xs _ ⟨rfl, rest, rfl, h4, h5, i1, i2, h6, h7⟩
  exact ⟨L1, w1, e1, u1, h4, _, _, i1, i2, rfl, h5, h6, h7, h3⟩

/-- 두 값을 이어 내린다 -/
theorem cat_step {x y : Prog (List Nat)} {f1 f2 : List CoreValType} {H1 H2 : List Nat → Iter → Blks → Prop} {s : store} {L : Blks}
    (h1 : VWP K cn T x (fun xs s' => Post m W s L 0 0 (LowP f1 H1 xs) s') s) (hst : ∀ vi, Stab (fun M => H1 M vi))
    (h2 : ∀ s1 L1, W s1 (L1 ++ L) → VWP K cn T y (fun xs s' => Post m W s1 (L1 ++ L) 0 0 (LowP f2 H2 xs) s') s1) :
    VWP K cn T (x.bind fun a => y.bind fun b => Prog.ret (a ++ b)) (fun xs s' => Post m W s L 0 0 (LowP (f1 ++ f2) (fun M vi L' =>
      ∃ v1 v2 L1 L2, vi = v1 ++ v2 ∧ L' = L1 ++ L2 ∧ H1 M v1 L1 ∧ H2 M v2 L2) xs) s') s := by
  refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq0 (H2 := fun a r M L' => ∃ b, r = a ++ b ∧ LowP f2 H2 b M L') h1 (fun _ => .stab hst) (fun a s1 L1 w1 =>
    vwp_bind (vwp_mono (fun b s2 h => vwp_ret (h.mono (Nat.le_refl _) (Nat.le_refl _) fun M L' h => ⟨b, rfl, h⟩)) (h2 s1 L1 w1))))
  rintro M L' ⟨a, L1, L2, rfl, h1, b, rfl, h2⟩
  refine ⟨h1.1.append h2.1, ?_⟩
  rw [List.zip_append h1.1.len.symm]
  exact ⟨_, _, L1, L2, rfl, rfl, h1.2, h2.2⟩

mutual
/-- **값을 평탄하게 내리기**: 모든 타입에서 -/
theorem lower_ok (t : ValType) (hp : PlainT t) {v : Val} (hv : Fits P t v) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T (lowerFlat cx t v) (fun xs s' => Post m W s L 0 0 (LowP (flattenType cx t) (fun M vi => HoldsFlat cx M true t vi v) xs) s') s := by
  have one : ∀ {f : CoreValType} {x : Nat} {H : List Nat → Iter → Blks → Prop}, flattenType cx t = [f] → x < wid f → H (membytes s m) [(f, x)] [] →
      VWP K cn T (Prog.ret [x]) (fun xs s' => Post m W s L 0 0 (LowP (flattenType cx t) H xs) s') s := by
    intro f x H e hx h; rw [e]; exact vwp_ret (.ret w ⟨⟨hx, trivial⟩, h⟩)
  cases t with
  | bool =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i b
    simp only [lowerFlat, HoldsFlat]
    exact one (f := .i32) (x := if b then 1 else 0) (by simp only [flattenType]) (by cases b <;> decide) ⟨rfl, _, cell1, by cases b <;> rfl, fun _ => by cases b <;> decide⟩
  | u8 | u16 | u32 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat]
    exact one (f := .i32) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, _, cell1, by omega, fun _ => by omega⟩
  | u64 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat]
    exact one (f := .i64) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, _, cell1, by omega, fun _ => by omega⟩
  | s8 | s16 | s32 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [lowerFlat, HoldsFlat, lowerFlatSigned]
    have e : ((if i < 0 then i + 2 ^ 32 else i).toNat : Int) = i % 2 ^ 32 := by split <;> omega
    exact one (f := .i32) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, _, cell1, by unfold toSigned; split <;> omega, fun _ => e⟩
  | s64 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i i
    simp only [lowerFlat, HoldsFlat, lowerFlatSigned]
    have e : ((if i < 0 then i + 2 ^ 64 else i).toNat : Int) = i % 2 ^ 64 := by split <;> omega
    exact one (f := .i64) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, _, cell1, by unfold toSigned; split <;> omega, fun _ => e⟩
  | f32 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat]
    refine vwp_bind (vwp_mono ?_ (vwp_enc32 (cx := cx) hv.1))
    rintro b _ ⟨rfl, h1, h2⟩
    exact one (f := .f32) (by simp only [flattenType]) h1 ⟨rfl, _, cell1, by rw [h2, hv.2]⟩
  | f64 =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat]
    refine vwp_bind (vwp_mono ?_ (vwp_enc64 (cx := cx) hv.1))
    rintro b _ ⟨rfl, h1, h2⟩
    exact one (f := .f64) (by simp only [flattenType]) h1 ⟨rfl, _, cell1, by rw [h2, hv.2]⟩
  | char =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i c
    have := char_lt c
    simp only [lowerFlat, HoldsFlat]
    exact one (f := .i32) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, cell1⟩
  | string =>
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat, flattenType]
    refine vwp_bind (vwp_mono ?_ (string_ok A hc w hv.1 (hP _ hv.2)))
    rintro ⟨q, k⟩ s1 ⟨b, w1, h1, h2, h3, h4, h5⟩
    exact vwp_ret ⟨[(q, b)], w1, h3, fun x hx a h6 h7 _ => h4 x hx a h6 h7, ⟨by rw [ptr_wid]; exact h1, by rw [ptr_wid]; exact h2, trivial⟩,
      [_], [_], q, k, b, rfl, rfl, cell1, cell1, h5⟩
  | list t l =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rename_i vs
    cases l with
    | some n =>
      obtain rfl : n = vs.length := by have := hv.1; simpa using this
      simp only [lowerFlat, HoldsFlat, flattenType, true_and]
      have go : ∀ (vs : List Val) (s : store) (L : Blks), (∀ v ∈ vs, Fits P t v) → W s L →
          VWP K cn T (vs.flatMapM fun v => lowerFlat cx t v)
            (fun xs s' => Post m W s L 0 0 (LowP (List.replicate vs.length (flattenType cx t)).flatten (fun M vi => HFSeq (HoldsFlat cx M true t) vi vs) xs) s') s := by
        intro vs
        induction vs with
        | nil => intro s L _ w; exact lower_nil (.ret w ⟨trivial, rfl, rfl⟩)
        | cons v vs ih =>
          intro s L hv w
          rw [List.flatMapM_cons]
          rw [List.length_cons, List.replicate_succ, List.flatten_cons]
          exact cat_step A hc hP (lower_ok t hp.2 (hv v (by simp)) w) (fun _ => flat_stab hp.2) fun s1 L1 w1 => ih s1 _ (fun x hx => hv x (by simp [hx])) w1
      exact go vs s L hv.2 w
    | none =>
      simp only [lowerFlat, HoldsFlat, flattenType]
      refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (list_ok A hc hP hp.2 hv.2 w)
      rintro M L' ⟨q, L2, rfl, h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨by rw [ptr_wid]; exact h1, by rw [ptr_wid]; exact h2, trivial⟩, [_], [_], q, L2, rfl, h3, cell1, cell1, h4, h5, h6⟩
  | map k v =>
    cases ‹Val› <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat, flattenType]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (map_ok A hc hP hp hv w)
    rintro M L' ⟨q, L2, rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨by rw [ptr_wid]; exact h1, by rw [ptr_wid]; exact h2, trivial⟩, [_], [_], q, L2, rfl, h3, cell1, cell1, h4, h5, h6⟩
  | record fs =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat, flattenType]
    exact lfields_ok fs hp.2 hv (lookup_mem (by rw [fitsF_labels hv]; exact hp.1.1)) w
  | tuple ts =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    simp only [lowerFlat, HoldsFlat, flattenType]
    exact ltuple_ok ts hp.2 hv (lookup_mem (fitsT_nodup hv)) w
  | variant cs =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    obtain ⟨k, h1, h2, h3⟩ := lcase_ok cs hp.1.2 hv
    simp only [lowerFlat, h1, HoldsFlat, flattenType]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (pad_step A hc hP (α := List Nat × List CoreValType) (k := k) (g := fun a => a.1) (hs := fun a => a.2) (H := fun M vi => HFCase cx M true cs k vi _ _) (by omega) (h3 w))
    rintro M L' ⟨h4, rest, i, i1, i2, h5, h6, h7, h8, h9⟩
    exact ⟨h4, _, rest, k, i1, i2, h5, cell1, h6, h7, fcase_rel cs h9 h8⟩
  | enum ls =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    obtain ⟨hv, rfl⟩ := hv
    obtain ⟨k, h1, h2, h3⟩ := caseIndex_enum hv
    simp only [lowerFlat, h1, HoldsFlat]
    exact one (f := .i32) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, trivial, k, cell1, h3⟩
  | option t =>
    simp only [PlainT] at hp
    cases v with
    | variant l v =>
      cases v with
      | none =>
        simp only [Fits] at hv; subst hv
        simp only [lowerFlat, HoldsFlat, flattenType]
        refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (pad_step A hc hP (x := .ret ()) (g := fun _ => []) (hs := fun _ => []) (H := fun _ _ L => L = []) (by decide) (vwp_ret (.ret w ⟨trivial, trivial, rfl⟩)))
        rintro M L' ⟨h4, rest, i, i1, i2, h5, h6, h7, h8, rfl⟩
        exact ⟨h4, trivial, rfl, _, rest, h5, cell1, h6⟩
      | some v =>
        simp only [Fits] at hv; obtain ⟨rfl, hv⟩ := hv
        simp only [lowerFlat, HoldsFlat, flattenType]
        refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (pad_step A hc hP (g := fun a => a) (hs := fun _ => flattenType cx t) (H := fun M vi => HoldsFlat cx M true t vi v) (by decide)
          (vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) fun M L' h => ⟨h.1, PreB.joinR _ _, h.2⟩) (lower_ok t hp hv w)))
        rintro M L' ⟨h4, rest, i, i1, i2, h5, h6, h7, h8, h9⟩
        exact ⟨h4, trivial, _, rest, i1, i2, h5, cell1, h6, h7, flat_rel t h9 h8⟩
    | _ => simp only [Fits] at hv
  | result a b =>
    simp only [PlainT, Bool.and_eq_true] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> simp only [lowerFlat, HoldsFlat, flattenType]
    · refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (pad_step A hc hP (g := fun a => a) (hs := fun _ => flattenOpt cx a) (H := fun M vi => HFOpt cx M true a vi _) (by decide)
        (vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) fun M L' h => ⟨h.1, PreB.joinL _ _, h.2⟩) (lopt_ok a hp.1 hv w)))
      rintro M L' ⟨h4, rest, i, i1, i2, h5, h6, h7, h8, h9⟩
      exact ⟨h4, _, rest, i1, i2, h5, h6, h7, .inl ⟨trivial, cell1, fopt_rel a h9 h8⟩⟩
    · refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (pad_step A hc hP (g := fun a => a) (hs := fun _ => flattenOpt cx b) (H := fun M vi => HFOpt cx M true b vi _) (by decide)
        (vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) fun M L' h => ⟨h.1, PreB.joinR _ _, h.2⟩) (lopt_ok b hp.2 hv w)))
      rintro M L' ⟨h4, rest, i, i1, i2, h5, h6, h7, h8, h9⟩
      exact ⟨h4, _, rest, i1, i2, h5, h6, h7, .inr ⟨trivial, cell1, fopt_rel b h9 h8⟩⟩
  | flags ls =>
    simp only [PlainT, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases v <;> simp only [Fits] at hv <;> try exact hv.elim
    obtain ⟨h1, h2⟩ := flags_get hv hp.1
    simp only [lowerFlat, HoldsFlat]
    have : 2 ^ ls.length ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp.2.2
    exact one (f := .i32) (by simp only [flattenType]) (by simp only [wid]; omega) ⟨rfl, _, cell1, h2, fun _ => h1⟩
  | errorContext | own | borrow | stream | future => simp [PlainT] at hp
theorem lfields_ok (fs : List (String × ValType)) (hp : PlainFs fs) {vs lk : List (String × Val)} (hv : FitsF P fs vs) (hk : ∀ e ∈ vs, lk.lookup e.1 = some e.2) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T (lowerFlatFields cx fs lk) (fun xs s' => Post m W s L 0 0 (LowP (flattenFields cx fs) (fun M vi => HFFields cx M true fs vi vs) xs) s') s := by
  match fs, vs with
  | [], vs =>
    simp only [FitsF] at hv; subst hv
    simp only [lowerFlatFields, flattenFields, HFFields]
    exact vwp_ret (.ret w ⟨trivial, rfl, trivial, rfl⟩)
  | (l, t) :: fs, [] => simp only [FitsF] at hv
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [FitsF] at hv
    obtain ⟨rfl, hv1, hv2⟩ := hv
    simp only [PlainFs, Bool.and_eq_true] at hp
    simp only [lowerFlatFields, hk (l', v) (by simp), flattenFields]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (cat_step A hc hP (lower_ok t hp.1 hv1 w) (fun _ => flat_stab hp.1) fun s1 L1 w1 => lfields_ok fs hp.2 hv2 (fun x hx => hk x (by simp [hx])) w1)
    rintro M L' ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [HFFields]
    exact ⟨trivial, h2⟩
theorem ltuple_ok (ts : List ValType) (hp : PlainTs ts) {i : Nat} {vs lk : List (String × Val)} (hv : FitsT P ts i vs) (hk : ∀ e ∈ vs, lk.lookup e.1 = some e.2) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T (lowerFlatTuple cx i ts lk) (fun xs s' => Post m W s L 0 0 (LowP (flattenTuple cx ts) (fun M vi => HFTuple cx M true ts vi i vs) xs) s') s := by
  match ts, vs with
  | [], vs =>
    simp only [FitsT] at hv; subst hv
    simp only [lowerFlatTuple, flattenTuple, HFTuple]
    exact vwp_ret (.ret w ⟨trivial, rfl, trivial, rfl⟩)
  | t :: ts, [] => simp only [FitsT] at hv
  | t :: ts, (l', v) :: vs =>
    simp only [FitsT] at hv
    obtain ⟨rfl, hv1, hv2⟩ := hv
    simp only [PlainTs, Bool.and_eq_true] at hp
    simp only [lowerFlatTuple, hk (toString i, v) (by simp), flattenTuple]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (cat_step A hc hP (lower_ok t hp.1 hv1 w) (fun _ => flat_stab hp.1) fun s1 L1 w1 => ltuple_ok ts hp.2 hv2 (fun x hx => hk x (by simp [hx])) w1)
    rintro M L' ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [HFTuple]
    exact ⟨trivial, h2⟩
theorem lcase_ok (cs : List (String × Option ValType)) (hp : PlainCs cs) {l : String} {v : Option Val} (hv : FitsC P cs l v) :
    ∃ k, caseIndex l cs = some k ∧ k < cs.length ∧ ∀ {s : store} {L : Blks}, W s L → VWP K cn T (lowerCase cx cs k v)
      (fun r s' => Post m W s L 0 0 (fun M L' => BdL r.2 r.1 ∧ PreB r.2 (flattenCases cx cs) ∧ HFCase cx M true cs k (r.2.zip r.1) l v L') s') s := by
  match cs with
  | [] => simp only [FitsC] at hv
  | (l', t) :: cs =>
    simp only [PlainCs, Bool.and_eq_true] at hp
    simp only [FitsC] at hv
    by_cases hl : l' = l
    · subst hl
      have h0 : FitsO P t v := hv.elim (·.2) fun h => absurd rfl h.1
      refine ⟨0, by simp [caseIndex], by simp, fun {s L} w => ?_⟩
      simp only [lowerCase, flattenCases, HFCase, true_and]
      refine vwp_bind (vwp_mono (fun a s1 h => vwp_ret (h.mono (Nat.le_refl _) (Nat.le_refl _) ?_)) (lopt_ok t hp.1 h0 w))
      intro M L' h; exact ⟨h.1, PreB.joinL _ _, h.2⟩
    · obtain ⟨k, h1, h2, h3⟩ := lcase_ok cs hp.2 (hv.resolve_left fun h => hl h.1.symm).2
      refine ⟨k + 1, by simp [caseIndex, hl, h1], by simp; omega, fun {s L} w => ?_⟩
      simp only [lowerCase, flattenCases, HFCase]
      exact vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) fun M L' h => ⟨h.1, h.2.1.trans (PreB.joinR _ _), h.2.2⟩) (h3 w)
theorem lopt_ok (t : Option ValType) (hp : PlainO t) {v : Option Val} (hv : FitsO P t v) {s : store} {L : Blks} (w : W s L) :
    VWP K cn T (lowerFlatOpt cx t v) (fun xs s' => Post m W s L 0 0 (LowP (flattenOpt cx t) (fun M vi => HFOpt cx M true t vi v) xs) s') s := by
  match t, v with
  | none, v =>
    simp only [FitsO] at hv; subst hv
    simp only [lowerFlatOpt, flattenOpt, HFOpt]
    exact vwp_ret (.ret w ⟨trivial, rfl, trivial, rfl⟩)
  | some t, none => simp only [FitsO] at hv
  | some t, some v =>
    simp only [FitsO] at hv
    simp only [lowerFlatOpt, flattenOpt, HFOpt]
    exact lower_ok t (by simpa [PlainO] using hp) hv w
end
end
end Jeongbon.Lib
