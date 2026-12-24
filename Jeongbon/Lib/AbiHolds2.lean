import Jeongbon.Lib.AbiHolds

/-! # 놓인 값의 틀 정리와 읽기 (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

section
variable {cx : Opts} {M M' : List Nat}

/-- 블록이 모두 그대로다 -/
def WinB (M M' : List Nat) (L : Blks) : Prop := ∀ b ∈ L, Win M M' b.1 b.2

theorem WinB.left {A B : Blks} (h : WinB M M' (A ++ B)) : WinB M M' A := fun b hb => h b (by simp [hb])
theorem WinB.right {A B : Blks} (h : WinB M M' (A ++ B)) : WinB M M' B := fun b hb => h b (by simp [hb])

/-- 크기는 정렬의 배수다 -/
theorem dvd_size (t : ValType) (h : PlainT t) : alignment cx t ∣ elemSize cx t := by
  cases t with
  | list t l => cases l <;> rw [alignment, elemSize]
                · exact Nat.dvd_mul_left ..
                · exact Nat.dvd_trans (dvd_size t (by simp only [PlainT, Bool.and_eq_true] at h; exact h.2)) (Nat.dvd_mul_left ..)
  | record fs | tuple ts | variant cs | option t | result a b => rw [alignment, elemSize]; exact alignTo_dvd ..
  | string | map => rw [alignment, elemSize]; exact Nat.dvd_mul_left ..
  | enum | flags => rw [alignment, elemSize]; exact Nat.dvd_refl _
  | errorContext | own | borrow | stream | future => simp [PlainT] at h
  | _ => simp [alignment, elemSize]

theorem dvd_at {t : ValType} (h : PlainT t) {p i : Nat} (hp : alignment cx t ∣ p) : alignment cx t ∣ p + i * elemSize cx t :=
  Nat.dvd_add hp (Nat.dvd_trans (dvd_size t h) (Nat.dvd_mul_left ..))

theorem le_at {i n sz : Nat} (h : i < n) : i * sz + sz ≤ n * sz := by
  have := Nat.mul_le_mul_right sz (show i + 1 ≤ n by omega); rwa [Nat.succ_mul] at this

theorem dvd_of_eq {q a : Nat} (h : q = alignTo q a) : a ∣ q := by rw [h]; exact alignTo_dvd ..

/-- 갈래의 값이 놓이는 자리 -/
theorem payload {p d a n z : Nat} (hd : 0 < d) (ha : Al a) (h1 : Al d) (hp : max d a ∣ p) (hz : n ≤ z) :
    p + d ≤ alignTo (p + d) a ∧ alignTo (p + d) a + n ≤ p + alignTo (alignTo d a + z) (max d a) := by
  have e := alignTo_base (s := d) ha.pos (Nat.dvd_trans (h1.dvd_max_r ha) hp)
  have := le_alignTo d a ha.pos
  have := le_alignTo (alignTo d a + z) (max d a) (h1.max ha).pos
  omega

mutual
theorem holds_win (t : ValType) (hp : PlainT t) {p : Nat} (ha : alignment cx t ∣ p) {v : Val} {L : Blks} (h : Holds cx M t p v L) (hl : M.length ≤ M'.length)
    (hw : Win M M' p (elemSize cx t)) (hb : WinB M M' L) : Holds cx M' t p v L := by
  cases t with
  | bool | u8 | u16 | u32 | u64 | s8 | s16 | s32 | s64 | f32 | f64 =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    obtain ⟨h1, x, h2, h3⟩ := h
    exact ⟨h1, x, h2.win hl (by simpa [elemSize] using hw), h3⟩
  | char =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    exact ⟨h.1, h.2.win hl (by simpa [elemSize] using hw)⟩
  | string =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    obtain ⟨q, n, b, rfl, h2, h3, h4⟩ := h
    rw [elemSize] at hw
    exact ⟨q, n, b, rfl, h2.win hl (hw.sub (Nat.le_refl _) (by omega)), h3.win hl (hw.sub (by omega) (by omega)), h4.win hl (hb (q, b) (by simp))⟩
  | list t l =>
    have hpt : PlainT t := by simp only [PlainT, Bool.and_eq_true] at hp; exact hp.2
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    rename_i vs
    cases l with
    | some n =>
      simp only at h ⊢
      rw [alignment] at ha; rw [elemSize] at hw
      exact ⟨h.1, h.2.imp fun i v L1 hi _ hb' h' => holds_win t hpt (dvd_at hpt ha) h' hl
        (hw.sub (by omega) (by have := le_at (sz := elemSize cx t) (h.1 ▸ hi); omega)) fun b hb1 => hb b (hb' b hb1)⟩
    | none =>
      simp only at h ⊢
      rw [elemSize] at hw
      obtain ⟨q, L', rfl, h2, h3, h4, h5, h6⟩ := h
      have hq : Win M M' q (vs.length * elemSize cx t) := hb _ (List.mem_cons_self ..)
      refine ⟨q, L', rfl, h2.win hl (hw.sub (Nat.le_refl _) (by omega)), h3.win hl (hw.sub (by omega) (by omega)), h4, by omega,
        h6.imp fun i v L1 hi _ hb' h' => holds_win t hpt (dvd_at hpt (dvd_of_eq h4)) h' hl
          (hq.sub (by omega) (by have := le_at (sz := elemSize cx t) hi; omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b hb1))⟩
  | record fs =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    rw [alignment] at ha; rw [elemSize] at hw
    have := le_alignTo (elemSizeFields cx fs 0) _ (alFs (cx := cx) fs hp.2).pos
    exact fields_win fs hp.2 (b := p) (s := 0) ha h hl (hw.sub (by omega) (by omega)) hb
  | tuple ts =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    replace hp := hp.2
    rw [alignment] at ha; rw [elemSize] at hw
    have := le_alignTo (elemSizeTuple cx ts 0) _ (alTs (cx := cx) ts hp).pos
    exact tuple_win ts hp (b := p) (s := 0) ha h hl (hw.sub (by omega) (by omega)) hb
  | variant cs =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    rw [alignment] at ha; rw [elemSize] at hw
    obtain ⟨k, h1, h2⟩ := h
    have hs := payload (n := maxCaseSize cx cs) (z := maxCaseSize cx cs) (Al.disc (n := cs.length)).pos (alCs (cx := cx) cs hp.1.2) .disc ha (Nat.le_refl _)
    refine ⟨k, h1.win hl (hw.sub (Nat.le_refl _) ?_), case_win cs hp.1.2 (alignTo_dvd ..) h2 hl (hw.sub ?_ hs.2) hb⟩
    · have := hs.1; have := hs.2; omega
    · have := hs.1; omega
  | enum ls =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    rw [elemSize] at hw
    obtain ⟨h1, h2, k, h3, h4⟩ := h
    exact ⟨h1, h2, k, h3.win hl hw, h4⟩
  | option t =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    rename_i l v
    simp only [PlainT] at hp
    rw [alignment] at ha; rw [elemSize] at hw
    have hs := payload (n := elemSize cx t) (z := elemSize cx t) (show 0 < 1 by decide) (al (cx := cx) t hp) (.inl rfl) ha (Nat.le_refl _)
    have e : max 1 (alignment cx t) = alignment cx t := by have := (al (cx := cx) t hp).pos; omega
    cases v with
    | none => exact ⟨h.1, h.2.1, h.2.2.win hl (hw.sub (Nat.le_refl _) (by have := hs.1; have := hs.2; omega))⟩
    | some v =>
      simp only at h ⊢
      rw [e] at h ⊢
      exact ⟨h.1, h.2.1.win hl (hw.sub (Nat.le_refl _) (by have := hs.1; have := hs.2; omega)),
        holds_win t hp (alignTo_dvd ..) h.2.2 hl (hw.sub (by have := hs.1; omega) hs.2) hb⟩
  | result a b =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    simp only [PlainT, Bool.and_eq_true] at hp
    rw [alignment] at ha; rw [elemSize] at hw
    have a1 := alO (cx := cx) a hp.1
    have a2 := alO (cx := cx) b hp.2
    have hs := payload (n := max (elemSizeOpt cx a) (elemSizeOpt cx b)) (z := max (elemSizeOpt cx a) (elemSizeOpt cx b)) (show 0 < 1 by decide) (a1.max a2) (.inl rfl) ha (Nat.le_refl _)
    have w1 : Win M M' p 1 := hw.sub (Nat.le_refl _) (by have := hs.1; have := hs.2; omega)
    have w2 := hw.sub (by have := hs.1; omega) hs.2
    exact h.imp
      (fun h => ⟨h.1, h.2.1.win hl w1, opt_win a hp.1 (Nat.dvd_trans (a1.dvd_max_l a2) (alignTo_dvd ..)) h.2.2 hl (w2.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_left ..) _)) hb⟩)
      (fun h => ⟨h.1, h.2.1.win hl w1, opt_win b hp.2 (Nat.dvd_trans (a1.dvd_max_r a2) (alignTo_dvd ..)) h.2.2 hl (w2.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right ..) _)) hb⟩)
  | map k v =>
    rename_i w
    cases w <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    rename_i vs
    simp only [PlainT, Bool.and_eq_true] at hp
    rw [elemSize] at hw
    have hpt : PlainT (.tuple [k, v]) := by simp [PlainT, PlainTs, hp]
    have a1 := al (cx := cx) k hp.1
    have a2 := al (cx := cx) v hp.2
    have ea : alignment cx (.tuple [k, v]) = max (alignment cx k) (max (alignment cx v) 1) := by simp [alignment, alignmentTuple]
    have es : elemSize cx (.tuple [k, v]) = alignTo (alignTo (elemSize cx k) (alignment cx v) + elemSize cx v) (alignment cx (.tuple [k, v])) := by
      rw [elemSize, alignment, elemSizeTuple, elemSizeTuple, elemSizeTuple]
      rw [show alignTo 0 (alignment cx k) = 0 from alignTo_self a1.pos (Nat.dvd_zero _), Nat.zero_add]
    have ge := le_alignTo (alignTo (elemSize cx k) (alignment cx v) + elemSize cx v) _ (al (cx := cx) _ hpt).pos
    rw [← es] at ge
    have ge1 := le_alignTo (elemSize cx k) _ a2.pos
    obtain ⟨q, L', rfl, h2, h3, h4, h5, h6⟩ := h
    have hq : Win M M' q (vs.length * elemSize cx (.tuple [k, v])) := hb _ (List.mem_cons_self ..)
    refine ⟨q, L', rfl, h2.win hl (hw.sub (Nat.le_refl _) (by omega)), h3.win hl (hw.sub (by omega) (by omega)), h4, by omega,
      h6.imp fun i e L1 hi _ hb' h' => ?_⟩
    obtain ⟨a, b, L2, L3, rfl, rfl, h7, h8⟩ := h'
    have hd := dvd_at (cx := cx) hpt (i := i) (dvd_of_eq h4)
    have hi := le_at (sz := elemSize cx (.tuple [k, v])) hi
    have dk : alignment cx k ∣ alignment cx (.tuple [k, v]) := by rw [ea]; exact a1.dvd_max_l (a2.max (.inl rfl))
    have dv : alignment cx v ∣ alignment cx (.tuple [k, v]) := by
      rw [ea]; exact Nat.dvd_trans (a2.dvd_max_l (.inl rfl)) (a1.dvd_max_r (a2.max (.inl rfl)))
    have eb := alignTo_base (s := elemSize cx k) a2.pos (Nat.dvd_trans dv hd)
    refine ⟨a, b, L2, L3, rfl, rfl, holds_win k hp.1 (Nat.dvd_trans dk hd) h7 hl (hq.sub (by omega) (by omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b (by simp [hb1]))),
      holds_win v hp.2 (alignTo_dvd ..) h8 hl (hq.sub (by omega) (by omega)) fun b hb1 => hb b (List.mem_cons_of_mem _ (hb' b (by simp [hb1])))⟩
  | flags ls =>
    cases v <;> simp only [Holds] at h ⊢ <;> try exact h.elim
    rw [elemSize] at hw
    obtain ⟨h1, x, h3, h4⟩ := h
    exact ⟨h1, x, h3.win hl hw, h4⟩
  | errorContext | own | borrow | stream | future => simp [PlainT] at hp
theorem fields_win (fs : List (String × ValType)) (hp : PlainFs fs) {b s : Nat} (ha : alignmentRecord cx fs ∣ b) {vs : List (String × Val)} {L : Blks}
    (h : HoldsFields cx M fs (b + s) vs L) (hl : M.length ≤ M'.length) (hw : Win M M' (b + s) (elemSizeFields cx fs s - s)) (hb : WinB M M' L) :
    HoldsFields cx M' fs (b + s) vs L := by
  match fs, vs with
  | [], vs => simpa only [HoldsFields] using h
  | (l, t) :: fs, [] => simp only [HoldsFields] at h
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [HoldsFields] at h ⊢
    simp only [PlainFs, Bool.and_eq_true] at hp
    rw [alignmentRecord] at ha; rw [elemSizeFields] at hw
    have a1 := al (cx := cx) t hp.1
    have a2 := alFs (cx := cx) fs hp.2
    have e := alignTo_base (s := s) a1.pos (Nat.dvd_trans (a1.dvd_max_l a2) ha)
    have g1 := le_alignTo s _ a1.pos
    have g2 := fields_ge (cx := cx) fs (alignTo s (alignment cx t) + elemSize cx t) hp.2
    obtain ⟨h1, L1, L2, rfl, h2, h3⟩ := h
    refine ⟨h1, L1, L2, rfl, holds_win t hp.1 (alignTo_dvd ..) h2 hl (hw.sub (by omega) (by omega)) hb.left, ?_⟩
    rw [e, Nat.add_assoc] at h3 ⊢
    exact fields_win fs hp.2 (Nat.dvd_trans (a1.dvd_max_r a2) ha) h3 hl (hw.sub (by omega) (by omega)) hb.right
theorem tuple_win (ts : List ValType) (hp : PlainTs ts) {b s i : Nat} (ha : alignmentTuple cx ts ∣ b) {vs : List (String × Val)} {L : Blks}
    (h : HoldsTuple cx M ts (b + s) i vs L) (hl : M.length ≤ M'.length) (hw : Win M M' (b + s) (elemSizeTuple cx ts s - s)) (hb : WinB M M' L) :
    HoldsTuple cx M' ts (b + s) i vs L := by
  match ts, vs with
  | [], vs => simpa only [HoldsTuple] using h
  | t :: ts, [] => simp only [HoldsTuple] at h
  | t :: ts, (l', v) :: vs =>
    simp only [HoldsTuple] at h ⊢
    simp only [PlainTs, Bool.and_eq_true] at hp
    rw [alignmentTuple] at ha; rw [elemSizeTuple] at hw
    have a1 := al (cx := cx) t hp.1
    have a2 := alTs (cx := cx) ts hp.2
    have e := alignTo_base (s := s) a1.pos (Nat.dvd_trans (a1.dvd_max_l a2) ha)
    have g1 := le_alignTo s _ a1.pos
    have g2 := tuple_ge (cx := cx) ts (alignTo s (alignment cx t) + elemSize cx t) hp.2
    obtain ⟨h1, L1, L2, rfl, h2, h3⟩ := h
    refine ⟨h1, L1, L2, rfl, holds_win t hp.1 (alignTo_dvd ..) h2 hl (hw.sub (by omega) (by omega)) hb.left, ?_⟩
    rw [e, Nat.add_assoc] at h3 ⊢
    exact tuple_win ts hp.2 (Nat.dvd_trans (a1.dvd_max_r a2) ha) h3 hl (hw.sub (by omega) (by omega)) hb.right
theorem case_win (cs : List (String × Option ValType)) (hp : PlainCs cs) {p k : Nat} (ha : maxCaseAlignment cx cs ∣ p) {l : String} {v : Option Val} {L : Blks}
    (h : HoldsCase cx M cs p k l v L) (hl : M.length ≤ M'.length) (hw : Win M M' p (maxCaseSize cx cs)) (hb : WinB M M' L) : HoldsCase cx M' cs p k l v L := by
  match cs, k with
  | [], _ => simp only [HoldsCase] at h
  | (l', t) :: cs, 0 =>
    simp only [HoldsCase] at h ⊢
    simp only [PlainCs, Bool.and_eq_true] at hp
    rw [maxCaseAlignment] at ha; rw [maxCaseSize] at hw
    exact ⟨h.1, opt_win t hp.1 (Nat.dvd_trans ((alO (cx := cx) t hp.1).dvd_max_l (alCs cs hp.2)) ha) h.2 hl (hw.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_left ..) _)) hb⟩
  | (l', t) :: cs, k + 1 =>
    simp only [HoldsCase] at h ⊢
    simp only [PlainCs, Bool.and_eq_true] at hp
    rw [maxCaseAlignment] at ha; rw [maxCaseSize] at hw
    exact case_win cs hp.2 (Nat.dvd_trans ((alO (cx := cx) t hp.1).dvd_max_r (alCs cs hp.2)) ha) h hl (hw.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right ..) _)) hb
theorem opt_win (t : Option ValType) (hp : PlainO t) {p : Nat} (ha : alignmentOpt cx t ∣ p) {v : Option Val} {L : Blks}
    (h : HoldsOpt cx M t p v L) (hl : M.length ≤ M'.length) (hw : Win M M' p (elemSizeOpt cx t)) (hb : WinB M M' L) : HoldsOpt cx M' t p v L := by
  match t, v with
  | none, v => simpa only [HoldsOpt] using h
  | some t, none => simp only [HoldsOpt] at h
  | some t, some v =>
    simp only [HoldsOpt] at h ⊢
    rw [alignmentOpt] at ha; rw [elemSizeOpt] at hw
    exact holds_win t (by simpa [PlainO] using hp) ha h hl hw hb
end
end
end Jeongbon.Lib
