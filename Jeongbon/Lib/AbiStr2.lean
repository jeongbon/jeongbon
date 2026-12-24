import Jeongbon.Lib.AbiStr

/-! # 문자열 내리기: 짝마다의 알고리즘 (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop} {cx : Opts}
  (A : Arena K cn T m W) (hc : CxOk cx cn)
include A hc

theorem utf16_ok {M : List Nat} {r : Nat} {str : String} (he : cx.stringEncoding = .utf16) (hr : 2 ∣ r) (hb : r + (utf16Encode str).length ≤ M.length)
    (h : (M.drop r).take (utf16Encode str).length = utf16Encode str) : StrAt cx M r ((utf16Encode str).length / 2) str (utf16Encode str).length := by
  refine ⟨hb, ?_⟩
  rw [he]
  have := (u8_u16 str.toList).2.2.2.2
  exact ⟨by unfold utf16Encode; unfold u16 at this; omega, by omega, h⟩

theorem tagged_ok {M : List Nat} {r : Nat} {str : String} (he : cx.stringEncoding = .latin1utf16) (hr : 2 ∣ r) (hb : r + (utf16Encode str).length ≤ M.length)
    (hn : (utf16Encode str).length / 2 < 2 ^ (8 * cx.ptrSize - 1))
    (h : (M.drop r).take (utf16Encode str).length = utf16Encode str) : StrAt cx M r ((utf16Encode str).length / 2 ||| utf16Tag cx) str (utf16Encode str).length := by
  refine ⟨hb, ?_⟩
  rw [he]
  have := (u8_u16 str.toList).2.2.2.2
  obtain ⟨t1, t2, -⟩ := tag_or hn
  dsimp only
  rw [tag_eq]
  exact ⟨by omega, .inr ⟨t1, by rw [t2]; unfold utf16Encode; unfold u16 at this; omega, h⟩⟩

theorem latin_ok {M : List Nat} {r : Nat} {str : String} (he : cx.stringEncoding = .latin1utf16) (hr : 2 ∣ r) (hl : ∀ c ∈ str.toList, c.toNat < 256)
    (hb : r + (latin1Encode str).length ≤ M.length) (hn : (latin1Encode str).length < 2 ^ (8 * cx.ptrSize - 1))
    (h : (M.drop r).take (latin1Encode str).length = latin1Encode str) : StrAt cx M r (latin1Encode str).length str (latin1Encode str).length := by
  refine ⟨hb, ?_⟩
  rw [he]
  dsimp only
  rw [tag_eq]
  exact ⟨by omega, .inl ⟨(tag_or hn).2.2.1, rfl, hl, h⟩⟩

/-- 그대로 옮겨 적기 -/
theorem copy_ok {s : store} {L : Blks} {str : String} {cu sz al : Nat} {enc : String → List Nat} (w : W s L) (ha : Al al) (hsz : 0 < sz) (hl : (enc str).length = sz * cu)
    (h : ∀ M r, al ∣ r → sz * cu < 2 ^ (8 * cx.ptrSize - 1) → r + sz * cu ≤ M.length → (M.drop r).take (sz * cu) = enc str → StrAt cx M r cu str (sz * cu)) :
    VWP K cn T (storeStringCopy cx str cu sz al enc) (StrPost cx m W s L str) s := by
  unfold storeStringCopy
  refine vwp_bind (Buf.alloc A hc w ha fun r s1 b => ?_)
  rw [hc.mem]
  refine vwp_bind (b.write A (k := 0) (by omega) fun s2 b2 h2 => vwp_ret ?_)
  refine b2.done A (half_lt cx (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hsz) b2.n)) fun hb => h _ _ b2.al b2.n hb ?_
  exact win_of_cell hl fun j hj => by rw [h2 j, if_pos (by omega)]; rfl

variable (V : Mover K cn T m W)
include V

theorem utf8_loop {s0 : store} {L : Blks} {str : String} {cu worst : Nat} (he : cx.stringEncoding = .utf8)
    (h1 : (∀ c ∈ str.toList, c.toNat < 2 ^ 7) → cu = str.toList.length) (h2 : str.toList.length ≤ cu) (h3 : (utf8Encode str).length ≤ worst) :
    ∀ (cs pre : List Char) (r : Nat) (s : store), str.toList = pre ++ cs → (∀ c ∈ pre, c.toNat < 2 ^ 7) → Buf cx m W s0 L 1 r cu s →
      (∀ j, j < pre.length → cell m s r j = (pre.map Char.toNat)[j]?) →
      VWP K cn T (storeStringToUtf8Loop cx str cu worst r pre.length cs) (StrPost cx m W s0 L str) s := by
  intro cs
  induction cs with
  | nil =>
    intro pre r s e hp b hm
    rw [List.append_nil] at e
    have h1 := h1 (by rw [e]; exact hp)
    unfold storeStringToUtf8Loop
    refine vwp_ret (b.done A (half_lt cx b.n) fun hb => ⟨hb, ?_⟩)
    rw [he]
    have hu : utf8Encode str = pre.map Char.toNat := by rw [← u8_ascii hp, ← e]; rfl
    exact ⟨rfl, by rw [hu]; exact win_of_cell (by rw [h1, e, List.length_map]) fun j hj => hm j (by rw [h1, e] at hj; exact hj)⟩
  | cons c cs ih =>
    intro pre r s e hp b hm
    have hlen : str.toList.length = pre.length + (cs.length + 1) := by rw [e]; simp
    unfold storeStringToUtf8Loop
    split
    · rename_i hc7
      rw [hc.mem]
      refine vwp_bind (b.write A (k := pre.length) (by simp; omega) fun s2 b2 g => ?_)
      have := ih (pre ++ [c]) r s2 (by rw [e]; simp) (by
        intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hp x hx
        · rw [List.mem_singleton.mp hx]; exact hc7) b2 (by
        intro j hj
        rw [g j]
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        by_cases hj' : j < pre.length
        · rw [if_neg (by omega), hm j hj', List.map_append, List.getElem?_append_left (by simpa using hj')]
        · obtain rfl : j = pre.length := by omega
          rw [if_pos (by simp), List.map_append, List.getElem?_append_right (by simp)]; simp)
      rw [List.length_append] at this
      exact this
    · refine vwp_bind (b.move A V hc (.inl rfl) fun r1 s1 b1 g1 => ?_)
      have hu : utf8Encode str = pre.map Char.toNat ++ u8 (c :: cs) := by
        rw [← u8_ascii hp]; unfold utf8Encode u8; rw [e, List.flatMap_append]
      have hul : pre.length ≤ (utf8Encode str).length := by rw [hu]; simp
      dsimp only
      rw [hc.mem]
      refine vwp_bind (b1.write A (k := pre.length) (by simp; omega) fun s2 b2 g2 => ?_)
      refine b2.shrink A V hc (l := utf8Encode str) (.inl rfl) h3 (fun j hj => ?_) (fun r3 s3 b3 g3 => vwp_ret ?_) ?_
      rotate_right
      · intro h0; omega
      · rw [g2 j]
        by_cases hj' : j < pre.length
        · rw [if_neg (by omega), g1 j (by omega) (by omega), hm j hj', hu, List.getElem?_append_left (by simpa using hj')]
        · rw [if_pos (by simp; omega), List.getElem?_drop]; congr 1; omega
      · refine b3.done A (half_lt cx b3.n) fun hb => ⟨hb, ?_⟩
        rw [he]; exact ⟨rfl, g3⟩

theorem to_utf8 {s0 : store} {L : Blks} {str : String} {cu worst : Nat} (he : cx.stringEncoding = .utf8) (w : W s0 L)
    (h1 : (∀ c ∈ str.toList, c.toNat < 2 ^ 7) → cu = str.toList.length) (h2 : str.toList.length ≤ cu) (h3 : (utf8Encode str).length ≤ worst) :
    VWP K cn T (storeStringToUtf8 cx str cu worst) (StrPost cx m W s0 L str) s0 := by
  unfold storeStringToUtf8
  exact vwp_bind (Buf.alloc A hc w (.inl rfl) fun r s1 b => utf8_loop A hc V he h1 h2 h3 str.toList [] r s1 rfl (by simp) b (by simp))

theorem utf8_utf16 {s0 : store} {L : Blks} {str : String} {cu : Nat} (he : cx.stringEncoding = .utf16) (w : W s0 L) (hcu : cu = (utf8Encode str).length) :
    VWP K cn T (storeUtf8ToUtf16 cx str cu) (StrPost cx m W s0 L str) s0 := by
  have hl := u8_u16 str.toList
  have e1 : (u8 str.toList) = utf8Encode str := rfl
  have e2 : (u16 str.toList) = utf16Encode str := rfl
  rw [e1, e2] at hl
  unfold storeUtf8ToUtf16
  refine vwp_bind (Buf.alloc A hc w (.inr (.inl rfl)) fun r s1 b => ?_)
  dsimp only
  rw [hc.mem]
  refine vwp_bind (b.write A (k := 0) (by omega) fun s2 b2 g2 => ?_)
  refine b2.shrink A V hc (l := utf16Encode str) (.inr (.inl rfl)) (by omega) (fun j hj => by rw [g2 j, if_pos (by omega)]; rfl) (fun r3 s3 b3 g3 => vwp_ret ?_) ?_
  rotate_right
  · intro h0; omega
  exact b3.done A (half_lt cx (Nat.lt_of_le_of_lt (Nat.div_le_self ..) b3.n)) fun hb => utf16_ok A hc he b3.al hb g3

/-- Latin-1 바이트들을 제자리에서 UTF-16으로 벌린다 -/
theorem widen_ok {s0 : store} {L : Blks} {al r n : Nat} {l : List Nat} {Q : Unit → store → Prop} (hn : 2 * l.length ≤ n) :
    ∀ (k : Nat) (s : store), k ≤ l.length → Buf cx m W s0 L al r n s → (∀ j, j < k → cell m s r j = l[j]?) →
      (∀ j, 2 * k ≤ j → j < 2 * l.length → cell m s r j = (wide l)[j]?) →
      (∀ s', Buf cx m W s0 L al r n s' → (∀ j, j < 2 * l.length → cell m s' r j = (wide l)[j]?) → Q () s') →
      VWP K cn T (widenLatin1 cx r k) Q s := by
  intro k
  induction k with
  | zero => intro s _ b _ h2 h; exact vwp_ret (h s b fun j hj => h2 j (by omega) hj)
  | succ k ih =>
    intro s hk b h1 h2 h
    unfold widenLatin1
    rw [hc.mem]
    have hv := h1 k (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hv
    refine vwp_bind (b.read A (by omega) hv ?_)
    refine vwp_bind (b.write A (k := 2 * k) (by simp; omega) fun s1 b1 g1 => ?_)
    refine vwp_bind (b1.write A (k := 2 * k + 1) (by simp; omega) fun s2 b2 g2 => ?_)
    simp only [List.length_cons, List.length_nil] at g1 g2
    refine ih s2 (by omega) b2 (fun j hj => ?_) (fun j hj hj' => ?_) h
    · rw [g2 j, if_neg (by omega), g1 j, if_neg (by omega)]; exact h1 j (by omega)
    · have hw := wide_get l k
      rw [List.getElem?_eq_getElem (show k < l.length by omega)] at hw
      rw [g2 j]
      split
      · obtain rfl : j = 2 * k + 1 := by omega
        rw [hw.2]; simp
      · rw [g1 j]
        split
        · obtain rfl : j = 2 * k := by omega
          rw [hw.1]; simp
        · exact h2 j (by omega) hj'

theorem latin_loop {s0 : store} {L : Blks} {str : String} {cu : Nat} (he : cx.stringEncoding = .latin1utf16)
    (h2 : str.toList.length ≤ cu) (h3 : (utf16Encode str).length ≤ 2 * cu) :
    ∀ (cs pre : List Char) (r : Nat) (s : store), str.toList = pre ++ cs → (∀ c ∈ pre, c.toNat < 2 ^ 8) → Buf cx m W s0 L 2 r cu s →
      (∀ j, j < pre.length → cell m s r j = (pre.map Char.toNat)[j]?) →
      VWP K cn T (storeLatin1OrUtf16Loop cx str cu r pre.length cs) (StrPost cx m W s0 L str) s := by
  intro cs
  induction cs with
  | nil =>
    intro pre r s e hp b hm
    rw [List.append_nil] at e
    have hu : latin1Encode str = pre.map Char.toNat := by unfold latin1Encode; rw [e]
    have hul : (latin1Encode str).length = pre.length := by rw [hu]; simp
    have : str.toList.length = pre.length := by rw [e]
    unfold storeLatin1OrUtf16Loop
    rw [← hul]
    refine b.shrink A V hc (l := latin1Encode str) (.inr (.inl rfl)) (by omega) (fun j hj => by rw [hu]; exact hm j (by omega)) (fun r3 s3 b3 g3 => vwp_ret ?_) ?_
    rotate_right
    · intro h0; omega
    exact b3.done A (half_lt cx b3.n) fun hb => latin_ok A hc he b3.al (by rw [e]; exact hp) hb b3.n g3
  | cons c cs ih =>
    intro pre r s e hp b hm
    have hlen : str.toList.length = pre.length + (cs.length + 1) := by rw [e]; simp
    unfold storeLatin1OrUtf16Loop
    split
    · rename_i hc7
      rw [hc.mem]
      refine vwp_bind (b.write A (k := pre.length) (by simp; omega) fun s2 b2 g => ?_)
      have := ih (pre ++ [c]) r s2 (by rw [e]; simp) (by
        intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hp x hx
        · rw [List.mem_singleton.mp hx]; exact hc7) b2 (by
        intro j hj
        rw [g j]
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        by_cases hj' : j < pre.length
        · rw [if_neg (by omega), hm j hj', List.map_append, List.getElem?_append_left (by simpa using hj')]
        · obtain rfl : j = pre.length := by omega
          rw [if_pos (by simp), List.map_append, List.getElem?_append_right (by simp)]; simp)
      rw [List.length_append] at this
      exact this
    · refine vwp_bind (b.move A V hc (.inr (.inl rfl)) fun r1 s1 b1 g1 => ?_)
      have hu : utf16Encode str = wide (pre.map Char.toNat) ++ u16 (c :: cs) := by
        rw [← u16_latin hp]; unfold utf16Encode u16; rw [e, List.flatMap_append]
      have hwl : (wide (pre.map Char.toNat)).length = 2 * pre.length := by rw [wide_len, List.length_map]
      have hul : 2 * pre.length ≤ (utf16Encode str).length := by rw [hu, List.length_append]; omega
      refine vwp_bind (widen_ok A hc V (l := pre.map Char.toNat) (by simp; omega) pre.length s1 (by simp) b1
        (fun j hj => by rw [g1 j (by omega) (by omega)]; exact hm j hj) (fun j h1 h2 => by simp at h2; omega) fun s2 b2 g2 => ?_)
      simp only [List.length_map] at g2
      dsimp only
      rw [hc.mem]
      refine vwp_bind (b2.write A (k := 2 * pre.length) (by simp; omega) fun s3 b3 g3 => ?_)
      refine b3.shrink A V hc (l := utf16Encode str) (.inr (.inl rfl)) h3 (fun j hj => ?_) (fun r4 s4 b4 g4 => vwp_ret ?_) ?_
      rotate_right
      · intro h0; omega
      · rw [g3 j]
        by_cases hj' : j < 2 * pre.length
        · rw [if_neg (by omega), g2 j hj', hu, List.getElem?_append_left (by omega)]
        · rw [if_pos (by simp; omega), List.getElem?_drop]; congr 1; omega
      · have hn := Nat.lt_of_le_of_lt (Nat.div_le_self (utf16Encode str).length 2) b4.n
        refine b4.done A (by rw [tag_eq, ← ptr_bits cx]; exact (tag_or hn).2.2.2) fun hb => tagged_ok A hc he b4.al hb hn g4

theorem to_latin {s0 : store} {L : Blks} {str : String} {cu : Nat} (he : cx.stringEncoding = .latin1utf16) (w : W s0 L)
    (h2 : str.toList.length ≤ cu) (h3 : (utf16Encode str).length ≤ 2 * cu) :
    VWP K cn T (storeStringToLatin1OrUtf16 cx str cu) (StrPost cx m W s0 L str) s0 := by
  unfold storeStringToLatin1OrUtf16
  exact vwp_bind (Buf.alloc A hc w (.inr (.inl rfl)) fun r s1 b => latin_loop A hc V he h2 h3 str.toList [] r s1 rfl (by simp) b (by simp))

/-- UTF-16으로 적은 Latin-1 글을 제자리에서 좁힌다 -/
theorem narrow_ok {s0 : store} {L : Blks} {al r n : Nat} {l : List Nat} {Q : Unit → store → Prop} (hn : 2 * l.length ≤ n) :
    ∀ (k i : Nat) (s : store), i + k = l.length → Buf cx m W s0 L al r n s → (∀ j, j < i → cell m s r j = l[j]?) →
      (∀ j, 2 * i ≤ j → j < 2 * l.length → cell m s r j = (wide l)[j]?) →
      (∀ s', Buf cx m W s0 L al r n s' → (∀ j, j < l.length → cell m s' r j = l[j]?) → Q () s') →
      VWP K cn T (narrowUtf16 cx r i k) Q s := by
  intro k
  induction k with
  | zero => intro i s hi b h1 _ h; unfold narrowUtf16; exact vwp_ret (h s b fun j hj => h1 j (by omega))
  | succ k ih =>
    intro i s hi b h1 h2 h
    unfold narrowUtf16
    rw [hc.mem]
    have hv := h2 (2 * i) (Nat.le_refl _) (by omega)
    rw [(wide_get l i).1, List.getElem?_eq_getElem (by omega)] at hv
    refine vwp_bind (b.read A (by omega) hv ?_)
    refine vwp_bind (b.write A (k := i) (by simp; omega) fun s1 b1 g1 => ?_)
    simp only [List.length_cons, List.length_nil] at g1
    refine ih (i + 1) s1 (by omega) b1 (fun j hj => ?_) (fun j hj hj' => ?_) h
    · rw [g1 j]; split
      · obtain rfl : j = i := by omega
        rw [List.getElem?_eq_getElem (show j < l.length by omega)]; simp
      · exact h1 j (by omega)
    · rw [g1 j, if_neg (by omega)]; exact h2 j (by omega) hj'

theorem from_utf16 {s0 : store} {L : Blks} {str : String} {cu : Nat} (he : cx.stringEncoding = .latin1utf16) (w : W s0 L) (hcu : 2 * cu = (utf16Encode str).length) :
    VWP K cn T (storeProbablyUtf16ToLatin1OrUtf16 cx str cu) (StrPost cx m W s0 L str) s0 := by
  unfold storeProbablyUtf16ToLatin1OrUtf16
  refine vwp_bind (Buf.alloc A hc w (.inr (.inl rfl)) fun r s1 b => ?_)
  dsimp only
  rw [hc.mem]
  refine vwp_bind (b.write A (k := 0) (by omega) fun s2 b2 g2 => ?_)
  have g2 : ∀ j, j < 2 * cu → cell m s2 r j = (utf16Encode str)[j]? := fun j hj => by rw [g2 j, if_pos (by omega)]; rfl
  split
  · rw [hcu] at b2 g2
    have hn := Nat.lt_of_le_of_lt (Nat.div_le_self (utf16Encode str).length 2) b2.n
    exact vwp_ret (b2.done A (by rw [tag_eq, ← ptr_bits cx]; exact (tag_or hn).2.2.2) fun hb => tagged_ok A hc he b2.al hb hn (win_of_cell rfl g2))
  · rename_i hany
    have hl : ∀ c ∈ str.toList, c.toNat < 2 ^ 8 := by
      intro c hcm; apply Nat.lt_of_not_le; intro hge
      exact hany (List.any_eq_true.mpr ⟨c, hcm, by simpa using hge⟩)
    have hu : utf16Encode str = wide (latin1Encode str) := u16_latin hl
    have hul : (utf16Encode str).length / 2 = (latin1Encode str).length := by rw [hu, wide_len]; omega
    have hwl := wide_len (latin1Encode str)
    rw [← hu] at hwl
    rw [hul]
    refine vwp_bind (narrow_ok A hc V (l := latin1Encode str) (by omega) (latin1Encode str).length 0 s2 (by omega) b2 (by simp) (fun j _ hj => by rw [g2 j (by omega), hu]) fun s3 b3 g3 => ?_)
    refine vwp_bind (b3.move A V hc (.inr (.inl rfl)) fun r4 s4 b4 g4 => vwp_ret ?_)
    exact b4.done A (half_lt cx b4.n) fun hb => latin_ok A hc he b4.al hl hb b4.n (win_of_cell rfl fun j hj => by rw [g4 j (by omega) hj]; exact g3 j hj)

omit V in
/-- **문자열 내리기**: 힌트와 부호화의 모든 짝. 같은 부호화면 `realloc`의 새 자리만 쓴다. -/
theorem string_ok {s : store} {L : Blks} {str : String} {h : StringHint} {n : Nat} (w : W s L) (hs : StrOk str h n)
    (hV : (cx.stringEncoding = .utf8 ∧ h = .UTF8) ∨ Mover K cn T m W) :
    VWP K cn T (storeStringIntoRange cx str h n) (StrPost cx m W s L str) s := by
  have hl := u8_u16 str.toList
  rw [show u8 str.toList = utf8Encode str from rfl, show u16 str.toList = utf16Encode str from rfl] at hl
  have hle : str.length = str.toList.length := (String.length_toList ..).symm
  unfold storeStringIntoRange
  cases he : cx.stringEncoding with
  | utf8 =>
    have asc : (∀ c ∈ str.toList, c.toNat < 2 ^ 7) → (utf16Encode str).length = 2 * str.toList.length := fun ha => by
      show (u16 str.toList).length = _
      rw [u16_latin fun c hc => Nat.lt_trans (ha c hc) (by decide), wide_len, List.length_map]
    cases h with
    | UTF8 =>
      exact copy_ok A hc w (.inl rfl) (by decide) (by rw [Nat.one_mul]; exact hs.symm) fun M r _ _ h1 h2 => ⟨h1, by rw [he]; exact ⟨by omega, h2⟩⟩
    | UTF16 =>
      have hs : 2 * n = _ := hs
      exact to_utf8 A hc (hV.resolve_left (by simp)) he w (fun ha => by have := asc ha; omega) (by omega) (by omega)
    | DYNAMIC_UTF16 =>
      have hs : 2 * n = _ := hs
      exact to_utf8 A hc (hV.resolve_left (by simp)) he w (fun ha => by have := asc ha; omega) (by omega) (by omega)
    | DYNAMIC_LATIN1 =>
      have := u8_latin hs.1
      rw [show u8 str.toList = utf8Encode str from rfl] at this
      have hs := hs.2
      exact to_utf8 A hc (hV.resolve_left (by simp)) he w (fun _ => by omega) (by omega) (by omega)
  | utf16 =>
    have cp : 2 * n = (utf16Encode str).length → VWP K cn T (storeStringCopy cx str n 2 2 utf16Encode) (StrPost cx m W s L str) s := fun hs =>
      copy_ok A hc w (.inr (.inl rfl)) (by decide) hs.symm fun M r h1 _ h2 h3 => by
        have := utf16_ok (str := str) A hc he h1 (hs ▸ h2) (hs ▸ h3)
        rwa [← hs, Nat.mul_div_cancel_left _ (by decide)] at this
    cases h with
    | UTF8 => exact utf8_utf16 A hc (hV.resolve_left (by simp [he])) he w hs
    | UTF16 | DYNAMIC_UTF16 => exact cp hs
    | DYNAMIC_LATIN1 =>
      refine cp ?_
      have h1 : (u16 str.toList).length = _ := congrArg _ (u16_latin hs.1)
      rw [wide_len, List.length_map] at h1
      have := hs.2; show _ = (u16 str.toList).length; omega
  | latin1utf16 =>
    cases h with
    | UTF8 => have hs : n = _ := hs; exact to_latin A hc (hV.resolve_left (by simp [he])) he w (by omega) (by omega)
    | UTF16 => have hs : 2 * n = _ := hs; exact to_latin A hc (hV.resolve_left (by simp [he])) he w (by omega) (by omega)
    | DYNAMIC_UTF16 => exact from_utf16 A hc (hV.resolve_left (by simp [he])) he w hs
    | DYNAMIC_LATIN1 =>
      have e1 : (latin1Encode str).length = 1 * n := by unfold latin1Encode; rw [List.length_map]; have := hs.2; omega
      exact copy_ok A hc w (.inr (.inl rfl)) (by decide) e1 fun M r h1 h2 h3 h4 => by
        rw [Nat.one_mul] at e1 h2 h3 h4 ⊢
        rw [← e1] at h2 h3 h4 ⊢
        exact latin_ok A hc (str := str) (M := M) (r := r) he h1 hs.1 h3 h2 h4
end
end Jeongbon.Lib
