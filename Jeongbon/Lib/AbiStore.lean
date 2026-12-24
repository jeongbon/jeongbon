import Jeongbon.Lib.AbiStr2

/-!
# 값 내리기: 모든 타입의 `store` (무신뢰, design.md 8.12.1의 1)

`store_ok`: 타입에 맞는 값을 블록 안의 정렬된 자리에 `store`하면 그 자리에 그 값이 놓인다(`Holds`).
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-! ## 타입에 맞는 값 (구조적 재귀) -/

mutual
/-- 핸들이 없는 타입의 값. `P`: 허락하는 문자열 힌트 -/
def Fits (P : StringHint → Prop) : ValType → Val → Prop
  | .bool, .bool _ => True
  | .u8, .int i => 0 ≤ i ∧ i < 2 ^ 8
  | .u16, .int i => 0 ≤ i ∧ i < 2 ^ 16
  | .u32, .int i => 0 ≤ i ∧ i < 2 ^ 32
  | .u64, .int i => 0 ≤ i ∧ i < 2 ^ 64
  | .s8, .int i => -2 ^ 7 ≤ i ∧ i < 2 ^ 7
  | .s16, .int i => -2 ^ 15 ≤ i ∧ i < 2 ^ 15
  | .s32, .int i => -2 ^ 31 ≤ i ∧ i < 2 ^ 31
  | .s64, .int i => -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  | .f32, .float b => b < 2 ^ 32 ∧ canonicalizeNan32 b = b
  | .f64, .float b => b < 2 ^ 64 ∧ canonicalizeNan64 b = b
  | .char, .char _ => True
  | .string, .string s h n => StrOk s h n ∧ P h
  | .list t l, .list vs => (l = none ∨ l = some vs.length) ∧ ∀ v ∈ vs, Fits P t v
  | .record fs, .record vs => FitsF P fs vs
  | .tuple ts, .record vs => FitsT P ts 0 vs
  | .variant cs, .variant l v => FitsC P cs l v
  | .enum ls, .variant l v => l ∈ ls ∧ v = none
  | .option t, .variant l v => match v with
    | none => l = "none"
    | some v => l = "some" ∧ Fits P t v
  | .result a b, .variant l v => (l = "ok" ∧ FitsO P a v) ∨ (l = "error" ∧ FitsO P b v)
  | .map k v, .list vs => ∀ e ∈ vs, ∃ a b, e = .record [("0", a), ("1", b)] ∧ Fits P k a ∧ Fits P v b
  | .flags ls, .flags fs => fs.map (·.1) = ls
  | _, _ => False
def FitsF (P : StringHint → Prop) : List (String × ValType) → List (String × Val) → Prop
  | [], vs => vs = []
  | (l, t) :: fs, vs => match vs with
    | [] => False
    | (l', v) :: vs => l' = l ∧ Fits P t v ∧ FitsF P fs vs
def FitsT (P : StringHint → Prop) : List ValType → Nat → List (String × Val) → Prop
  | [], _, vs => vs = []
  | t :: ts, i, vs => match vs with
    | [] => False
    | (l', v) :: vs => l' = toString i ∧ Fits P t v ∧ FitsT P ts (i + 1) vs
def FitsC (P : StringHint → Prop) : List (String × Option ValType) → String → Option Val → Prop
  | [], _, _ => False
  | (l', t) :: cs, l, v => (l = l' ∧ FitsO P t v) ∨ (l ≠ l' ∧ FitsC P cs l v)
def FitsO (P : StringHint → Prop) : Option ValType → Option Val → Prop
  | none, v => v = none
  | some t, v => match v with
    | none => False
    | some v => Fits P t v
end

/-! ## 수의 왕복 -/

theorem sg8 {i : Int} (h : -2 ^ 7 ≤ i ∧ i < 2 ^ 7) : i = toSigned (i % 256).toNat 8 := by unfold toSigned; split <;> omega
theorem sg16 {i : Int} (h : -2 ^ 15 ≤ i ∧ i < 2 ^ 15) : i = toSigned (i % 65536).toNat 16 := by unfold toSigned; split <;> omega
theorem sg32 {i : Int} (h : -2 ^ 31 ≤ i ∧ i < 2 ^ 31) : i = toSigned (i % 4294967296).toNat 32 := by unfold toSigned; split <;> omega
theorem sg64 {i : Int} (h : -2 ^ 63 ≤ i ∧ i < 2 ^ 63) : i = toSigned (i % 18446744073709551616).toNat 64 := by unfold toSigned; split <;> omega

theorem nan_random {t e b : Nat} (h : RandomNanBits t e b) (hf : 0 < t - e - 1) : Abi.isNan t e b = true := by
  obtain ⟨-, h1, h2⟩ := h
  unfold Abi.isNan
  simp only [h1, beq_self_eq_true, Bool.true_and, bne_iff_ne]
  intro h0
  apply h2
  have hd : 2 ^ (t - e - 1 - 1) ∣ 2 ^ (t - e - 1) := Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mod_of_dvd _ hd, h0, Nat.zero_mod]

theorem flags_get {ls : List String} : ∀ {fs : List (String × Bool)}, fs.map (·.1) = ls → nodupB ls →
    packFlagsIntoInt fs ls < 2 ^ ls.length ∧ fs = unpackFlagsFromInt (packFlagsIntoInt fs ls) ls := by
  have ext : ∀ (ls : List String) (a b : List (String × Bool)), (∀ l ∈ ls, a.lookup l = b.lookup l) → packFlagsIntoInt a ls = packFlagsIntoInt b ls := by
    intro ls a b
    induction ls with
    | nil => intro _; rfl
    | cons l ls ih => intro h; simp only [packFlagsIntoInt]; rw [h l (by simp), ih fun x hx => h x (by simp [hx])]
  induction ls with
  | nil => intro fs h _; simp at h; subst h; simp [packFlagsIntoInt, unpackFlagsFromInt]
  | cons l ls ih =>
    intro fs h hn
    cases fs with
    | nil => simp at h
    | cons f fs =>
      obtain ⟨l', b⟩ := f
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
      obtain ⟨h1, h2⟩ := ih h hn.2
      have e : packFlagsIntoInt ((l', b) :: fs) ls = packFlagsIntoInt fs ls := ext _ _ _ fun x hx => by
        have : x ≠ l' := fun e => hn.1 (e ▸ hx)
        simp only [List.lookup]; rw [show (x == l') = false by simpa using this]
      simp only [packFlagsIntoInt, unpackFlagsFromInt, e, List.lookup, beq_self_eq_true, Option.getD_some, List.length_cons, Nat.pow_succ]
      constructor
      · split <;> omega
      · congr 1
        · cases b <;> simp <;> omega
        · rw [show ((if b = true then 1 else 0) + 2 * packFlagsIntoInt fs ls) / 2 = packFlagsIntoInt fs ls by split <;> omega]; exact h2

theorem lookup_mem {vs : List (String × Val)} (hn : nodupB (vs.map (·.1))) : ∀ e ∈ vs, vs.lookup e.1 = some e.2 := by
  induction vs with
  | nil => intro e he; cases he
  | cons f vs ih =>
    obtain ⟨l, v⟩ := f
    simp only [List.map_cons, nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp [List.lookup]
    · have : e.1 ≠ l := fun h => hn.1 (h ▸ List.mem_map_of_mem he)
      simp only [List.lookup]
      rw [show (e.1 == l) = false by simpa using this]; exact ih hn.2 e he

theorem fitsF_labels {P : StringHint → Prop} : ∀ {fs : List (String × ValType)} {vs : List (String × Val)}, FitsF P fs vs → vs.map (·.1) = fs.map (·.1)
  | [], vs, h => by simp only [FitsF] at h; subst h; rfl
  | (l, t) :: fs, [], h => by simp only [FitsF] at h
  | (l, t) :: fs, (l', v) :: vs, h => by simp only [FitsF] at h; simp [h.1, fitsF_labels h.2.2]

theorem fitsT_labels {P : StringHint → Prop} : ∀ {ts : List ValType} {i : Nat} {vs : List (String × Val)}, FitsT P ts i vs →
    ∀ e ∈ vs, ∃ j, i ≤ j ∧ e.1 = toString j
  | [], i, vs, h => by simp only [FitsT] at h; subst h; intro e he; cases he
  | t :: ts, i, [], h => by simp only [FitsT] at h
  | t :: ts, i, (l', v) :: vs, h => by
    simp only [FitsT] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨i, Nat.le_refl _, h.1⟩
    · obtain ⟨j, h1, h2⟩ := fitsT_labels h.2.2 e he; exact ⟨j, by omega, h2⟩

theorem toString_inj {i j : Nat} (h : toString i = toString j) : i = j := by
  have := congrArg String.toNat? h
  simpa using this

theorem fitsT_nodup {P : StringHint → Prop} : ∀ {ts : List ValType} {i : Nat} {vs : List (String × Val)}, FitsT P ts i vs → nodupB (vs.map (·.1)) = true
  | [], i, vs, h => by simp only [FitsT] at h; subst h; rfl
  | t :: ts, i, [], h => by simp only [FitsT] at h
  | t :: ts, i, (l', v) :: vs, h => by
    simp only [FitsT] at h
    simp only [List.map_cons, nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    refine ⟨fun hm => ?_, fitsT_nodup h.2.2⟩
    obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
    obtain ⟨j, h1, h2⟩ := fitsT_labels h.2.2 e he
    rw [e1, h.1] at h2
    have := toString_inj h2; omega

/-! ## 잇기 -/

theorem forIdx_nil {α : Type} {f : Nat → α → Prog Unit} : forIdx [] f = .ret () := rfl
theorem forM_shift {α : Type} {f : Nat → α → Prog Unit} : ∀ (l : List Nat) (vs : List α),
    ((l.map Nat.succ).zip vs).forM (fun (i, x) => f i x) = (l.zip vs).forM (fun (i, x) => f (i + 1) x)
  | [], _ => by simp only [List.map_nil, List.zip_nil_left]; rfl
  | _ :: _, [] => rfl
  | i :: l, v :: vs => by
    show (f (i + 1) v).bind (fun _ => ((l.map Nat.succ).zip vs).forM fun (i, x) => f i x) = (f (i + 1) v).bind (fun _ => (l.zip vs).forM fun (i, x) => f (i + 1) x)
    rw [forM_shift l vs]
theorem forIdx_cons {α : Type} {v : α} {vs : List α} {f : Nat → α → Prog Unit} : forIdx (v :: vs) f = (f 0 v).bind fun _ => forIdx vs fun i => f (i + 1) := by
  unfold forIdx
  rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons]
  show (f 0 v).bind (fun _ => (((List.range vs.length).map Nat.succ).zip vs).forM fun (i, x) => f i x) = _
  rw [forM_shift]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop} {cx : Opts}

/-- 앞의 결과 `a`를 쓰는 잇기 -/
theorem Arena.seqA (A : Arena K cn T m W) {α β : Type} {s : store} {L : Blks} {p n p1 n1 p2 n2 : Nat} {H1 : α → List Nat → Blks → Prop} {H2 : α → List Nat → Blks → Prop}
    {x : Prog α} {y : α → Prog β} (h1 : VWP K cn T x (fun a s' => Post m W s L p1 n1 (H1 a) s') s) (hst : ∀ a, Stable p1 n1 (H1 a))
    (h2 : ∀ a s1 L1, W s1 (L1 ++ L) → H1 a (membytes s1 m) L1 → VWP K cn T (y a) (fun _ s' => Post m W s1 (L1 ++ L) p2 n2 (H2 a) s') s1) (hin : In L p n)
    (a1 : p ≤ p1 ∧ p1 + n1 ≤ p + n) (a2 : p ≤ p2 ∧ p2 + n2 ≤ p + n) (hd : p1 + n1 ≤ p2 ∨ p2 + n2 ≤ p1) :
    VWP K cn T (x.bind y) (fun _ s' => Post m W s L p n (fun M L' => ∃ a L1 L2, L' = L1 ++ L2 ∧ H1 a M L1 ∧ H2 a M L2) s') s := by
  refine vwp_bind (vwp_mono ?_ h1)
  rintro a s1 ⟨L1, w1, e1, u1, g1⟩
  exact vwp_mono (fun _ s2 h => (Post.seq A w1 e1 u1 g1 (hst a) h hin a1 a2 hd).mono (Nat.le_refl _) (Nat.le_refl _) fun M L h => ⟨a, h⟩) (h2 a s1 L1 w1 g1)

/-- 새 블록을 얻고 채운다 -/
theorem Arena.fill (A : Arena K cn T m W) (hc : CxOk cx cn) {s : store} {L : Blks} {p al N : Nat} {f : Nat → Prog Unit} {H : Nat → List Nat → Blks → Prop} {β : Type}
    {k : Nat → Prog β} {Q : β → store → Prop} (w : W s L) (ha : Al al)
    (h : ∀ q s1, W s1 ((q, N) :: L) → al ∣ q → VWP K cn T (f q) (fun _ s' => Post m W s1 ((q, N) :: L) q N (H q) s') s1)
    (hk : ∀ q s2, q < 2 ^ (8 * cx.ptrSize) → N < 2 ^ (8 * cx.ptrSize) → al ∣ q →
      Post m W s L p 0 (fun M L' => ∃ L2, L' = (q, N) :: L2 ∧ q + N ≤ M.length ∧ H q M L2) s2 → VWP K cn T (k q) Q s2) :
    VWP K cn T ((allocate cx al N).bind fun q => (f q).bind fun _ => k q) Q s := by
  refine vwp_bind (Buf.alloc A hc w ha fun q s1 b => vwp_bind (vwp_mono ?_ (h q s1 b.w b.al)))
  rintro - s2 ⟨L2, w2, e2, u2, g2⟩
  have hb := A.inb w2 (b := (q, N)) (by simp)
  refine hk q s2 b.r (half_lt cx b.n) b.al ⟨(q, N) :: L2, A.perm w2 (by simpa using List.perm_middle), Nat.le_trans b.len e2, ?_, L2, rfl, by simpa using hb, g2⟩
  intro x hx a h1 h2 _
  rw [u2 x (by simp [hx]) a h1 h2 ?_, b.win x hx a h1 h2]
  have := (List.pairwise_cons.mp (A.sep b.w)).1 x hx
  unfold Apart at this; unfold Out; dsimp only at this; omega

/-- 같은 간격으로 차례로 적는다 -/
theorem Arena.each (A : Arena K cn T m W) {g : Nat → Val → Prog Unit} {R : List Nat → Nat → Val → Blks → Prop} {sz al : Nat} (hal : al ∣ sz) (hst : ∀ p v, al ∣ p → Stable p sz (fun M => R M p v)) :
    ∀ (vs : List Val) (p : Nat) (s : store) (L : Blks) (f : Nat → Val → Prog Unit), (∀ i v, f i v = g (p + i * sz) v) → W s L → al ∣ p → In L p (vs.length * sz) →
      (∀ v ∈ vs, ∀ s L p, W s L → al ∣ p → In L p sz → VWP K cn T (g p v) (fun _ s' => Post m W s L p sz (fun M => R M p v) s') s) →
      VWP K cn T (forIdx vs f) (fun _ s' => Post m W s L p (vs.length * sz) (fun M => HoldsSeq (R M) sz p vs) s') s := by
  intro vs
  induction vs with
  | nil =>
    intro p s L f _ w _ _ _
    rw [forIdx_nil]
    exact vwp_ret ⟨[], w, Nat.le_refl _, fun _ _ _ _ _ _ => rfl, rfl⟩
  | cons v vs ih =>
    intro p s L f hf w hp hin h
    rw [forIdx_cons]
    rw [List.length_cons, Nat.succ_mul] at hin ⊢
    have h0 := h v (by simp) s L p w hp (hin.sub (Nat.le_refl _) (by omega))
    rw [hf 0 v, Nat.zero_mul, Nat.add_zero]
    refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) ?_) (A.seq h0 (hst p v hp) (fun _ s1 L1 w1 =>
      ih (p + sz) s1 (L1 ++ L) (fun i => f (i + 1)) (fun i x => by rw [hf]; congr 1; rw [Nat.succ_mul]; omega) w1 (Nat.dvd_add hp hal) (hin.sub (by omega) (by omega)).app
        fun x hx => h x (by simp [hx])) hin (by omega) (by omega) (by omega))
    rintro M L' ⟨L1, L2, e, g1, g2⟩
    exact ⟨L1, L2, e, g1, g2⟩
end
end Jeongbon.Lib
