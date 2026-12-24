import Jeongbon.Lib.AbiArena

/-! # 문자열 내리기: 힌트와 부호화의 모든 짝 (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-! ## 길이 -/

theorem u8c_len (c : Char) : 1 ≤ (utf8EncodeChar c).length ∧ (utf8EncodeChar c).length ≤ 4 := by
  unfold utf8EncodeChar; dsimp only; (repeat' split) <;> simp
theorem u16c_len (c : Char) : (utf16EncodeChar c).length = 2 ∨ (utf16EncodeChar c).length = 4 := by
  unfold utf16EncodeChar; dsimp only; split <;> simp
theorem u8c_ascii {c : Char} (h : c.toNat < 2 ^ 7) : utf8EncodeChar c = [c.toNat] := by
  unfold utf8EncodeChar; simp only; rw [if_pos (by omega)]
theorem u16c_latin {c : Char} (h : c.toNat < 2 ^ 8) : utf16EncodeChar c = [c.toNat, 0] := by
  unfold utf16EncodeChar; simp only; rw [if_pos (by omega)]; congr 1 <;> simp <;> omega
theorem u8c_u16c (c : Char) : 2 * (utf8EncodeChar c).length ≤ 3 * (utf16EncodeChar c).length ∧ (utf16EncodeChar c).length ≤ 2 * (utf8EncodeChar c).length := by
  unfold utf8EncodeChar utf16EncodeChar; dsimp only; (repeat' split) <;> simp <;> omega
theorem u8c_latin {c : Char} (h : c.toNat < 256) : (utf8EncodeChar c).length ≤ 2 := by
  unfold utf8EncodeChar; dsimp only; (repeat' split) <;> simp <;> omega

def u8 (l : List Char) : List Nat := l.flatMap utf8EncodeChar
def u16 (l : List Char) : List Nat := l.flatMap utf16EncodeChar

theorem u8_u16 (l : List Char) : 2 * (u8 l).length ≤ 3 * (u16 l).length ∧ (u16 l).length ≤ 2 * (u8 l).length ∧ 2 * l.length ≤ (u16 l).length ∧
    l.length ≤ (u8 l).length ∧ (u16 l).length % 2 = 0 := by
  induction l with
  | nil => simp [u8, u16]
  | cons c l ih =>
    have h1 := u8c_u16c c; have h2 := u16c_len c; have h3 := u8c_len c
    simp only [u8, u16, List.flatMap_cons, List.length_append, List.length_cons] at *; omega

theorem u8_ascii {l : List Char} (h : ∀ c ∈ l, c.toNat < 2 ^ 7) : u8 l = l.map Char.toNat := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [u8, List.flatMap_cons, List.map_cons] at *; rw [u8c_ascii (h c (by simp)), ih fun c hc => h c (by simp [hc])]; rfl

theorem u8_latin {l : List Char} (h : ∀ c ∈ l, c.toNat < 256) : (u8 l).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [u8]
  | cons c l ih =>
    have := u8c_latin (h c (by simp)); have := ih fun c hc => h c (by simp [hc])
    simp only [u8, List.flatMap_cons, List.length_append, List.length_cons] at *; omega

/-- Latin-1 글의 UTF-16은 바이트마다 0을 끼운 것이다 -/
def wide : List Nat → List Nat
  | [] => []
  | b :: bs => b :: 0 :: wide bs

theorem wide_len (l : List Nat) : (wide l).length = 2 * l.length := by induction l <;> simp [wide] <;> omega
theorem u16_latin {l : List Char} (h : ∀ c ∈ l, c.toNat < 2 ^ 8) : u16 l = wide (l.map Char.toNat) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [u16, List.flatMap_cons, List.map_cons] at *; rw [u16c_latin (h c (by simp)), ih fun c hc => h c (by simp [hc])]; rfl
theorem wide_get (l : List Nat) (i : Nat) : (wide l)[2 * i]? = l[i]? ∧ (wide l)[2 * i + 1]? = (l[i]?).map fun _ => 0 := by
  induction l generalizing i with
  | nil => simp [wide]
  | cons b l ih => cases i with
    | zero => simp [wide]
    | succ i => have := ih i; rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; simpa [wide] using this

/-! ## 꼬리표 -/

theorem tag_or {n k : Nat} (h : n < 2 ^ k) : (n ||| 2 ^ k) &&& 2 ^ k ≠ 0 ∧ (n ||| 2 ^ k) ^^^ 2 ^ k = n ∧ n &&& 2 ^ k = 0 ∧ n ||| 2 ^ k < 2 ^ (k + 1) := by
  have hb : n.testBit k = false := Nat.testBit_lt_two_pow h
  refine ⟨fun h0 => ?_, ?_, ?_, ?_⟩
  · have := congrArg (·.testBit k) h0; simp [Nat.testBit_two_pow] at this
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; simp [hb]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; simp [hb]
    · simp [hi]
  · exact Nat.or_lt_two_pow (Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by omega))) (Nat.pow_lt_pow_right (by decide) (by omega))

theorem tag_eq (cx : Opts) : utf16Tag cx = 2 ^ (8 * cx.ptrSize - 1) := by unfold utf16Tag; rw [Nat.mul_comm]
theorem ptr_bits (cx : Opts) : 8 * cx.ptrSize - 1 + 1 = 8 * cx.ptrSize := by have := (Al.ptr (cx := cx)).pos; omega


/-! ## 새 블록 하나를 채우는 동안 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop} {cx : Opts}

/-- 내리기의 문맥이 이 `canon`의 메모리를 쓴다 -/
structure CxOk (cx : Opts) (cn : Canon) : Prop where
  mem : cx.mem = 0
  m64 : cx.mem64 = cn.cx.mem64

theorem CxOk.ps (h : CxOk cx cn) : cx.ptrSize = cn.cx.ptrSize := by unfold Opts.ptrSize; rw [h.m64]
theorem CxOk.re (h : CxOk cx cn) (A : Arena K cn T m W) (a b c d : Nat) : reallocate cx a b c d = reallocate cn.cx a b c d := by
  unfold reallocate; rw [h.mem, A.cmem]

/-- 처음 `s0`에서 블록 `(r, n)`을 얻어 채우는 중 -/
structure Buf (cx : Opts) (m : moduleinst) (W : store → Blks → Prop) (s0 : store) (L : Blks) (al r n : Nat) (s : store) : Prop where
  w : W s ((r, n) :: L)
  al : al ∣ r
  r : r < 2 ^ (8 * cx.ptrSize)
  n : n < 2 ^ (8 * cx.ptrSize - 1)
  len : mlen s0 m ≤ mlen s m
  win : WinB (membytes s0 m) (membytes s m) L

/-- 블록의 `j`번째 바이트 -/
def cell (m : moduleinst) (s : store) (r j : Nat) : Option Nat := (membytes s m)[r + j]?

theorem Buf.alloc (A : Arena K cn T m W) (hc : CxOk cx cn) {s : store} {L : Blks} {al n : Nat} {Q : Nat → store → Prop} (w : W s L) (ha : Al al)
    (h : ∀ r s', Buf cx m W s L al r n s' → Q r s') : VWP K cn T (allocate cx al n) Q s := by
  unfold allocate; rw [hc.re A]
  exact A.alloc w ha fun r s' h1 h2 h3 h4 h5 h6 => h r s' ⟨h1, h2, by rw [hc.ps]; exact h3, by rw [hc.ps]; exact h4, h5, h6⟩

theorem Buf.move (A : Arena K cn T m W) (V : Mover K cn T m W) (hc : CxOk cx cn) {s0 s : store} {L : Blks} {al al' r n n' : Nat} {Q : Nat → store → Prop} (b : Buf cx m W s0 L al' r n s) (ha : Al al)
    (h : ∀ r' s', Buf cx m W s0 L al r' n' s' → (∀ j, j < n → j < n' → cell m s' r' j = cell m s r j) → Q r' s') : VWP K cn T (reallocate cx r n al n') Q s := by
  rw [hc.re A]
  exact V b.w ha fun r' s' h1 h2 h3 h4 h5 h6 h7 => h r' s' ⟨h1, h2, by rw [hc.ps]; exact h3, by rw [hc.ps]; exact h4, Nat.le_trans b.len h5,
    fun x hx a h8 h9 => (h6 x hx a h8 h9).trans (b.win x hx a h8 h9)⟩ h7

theorem Buf.write (A : Arena K cn T m W) {s0 s : store} {L : Blks} {al r n k : Nat} {bs : List Nat} {Q : Unit → store → Prop} (b : Buf cx m W s0 L al r n s) (hk : k + bs.length ≤ n)
    (h : ∀ s', Buf cx m W s0 L al r n s' → (∀ j, cell m s' r j = if k ≤ j ∧ j < k + bs.length then bs[j - k]? else cell m s r j) → Q () s') :
    VWP K cn T (writeMem 0 (r + k) bs) Q s := by
  refine vwp_write A.mem0 fun hb => vwp_ret (h _ ⟨A.put b.w (List.mem_cons_self ..) (by dsimp only; omega) (by dsimp only; omega), b.al, b.r, b.n, by rw [mlen_put hb]; exact b.len, ?_⟩ ?_)
  · intro x hx a h1 h2
    rw [membytes_put hb, ← b.win x hx a h1 h2]
    split
    · rename_i hi
      have := (List.pairwise_cons.mp (A.sep b.w)).1 x hx
      unfold Apart at this; dsimp only at this; omega
    · rfl
  · intro j; unfold cell
    rw [membytes_put hb]
    by_cases hj : k ≤ j ∧ j < k + bs.length
    · rw [if_pos hj, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hj, if_neg (by omega)]

theorem Buf.read (A : Arena K cn T m W) {s0 s : store} {L : Blks} {al r n k c : Nat} {Q : List Nat → store → Prop} (b : Buf cx m W s0 L al r n s) (hk : k < n)
    (hv : cell m s r k = some c) (h : Q [c] s) : VWP K cn T (readMem 0 (r + k) 1) Q s := by
  have hb := A.inb b.w (List.mem_cons_self ..)
  refine vwp_read A.mem0 fun _ => vwp_ret ?_
  rw [← membytes_txt (by omega)]
  have : ((membytes s m).drop (r + k)).take 1 = [c] := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hv
    rw [List.drop_eq_getElem_cons h1, h2]; rfl
  rw [this]; exact h

theorem win_of_cell {s : store} {r n : Nat} {l : List Nat} (hl : l.length = n) (h : ∀ j, j < n → cell m s r j = l[j]?) : ((membytes s m).drop r).take n = l := by
  apply List.ext_getElem?; intro j
  by_cases hj : j < n
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop]; exact h j hj
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- 문자열을 내린 결과 -/
def StrPost (cx : Opts) (m : moduleinst) (W : store → Blks → Prop) (s : store) (L : Blks) (str : String) (x : Nat × Nat) (s' : store) : Prop :=
  ∃ b, W s' ((x.1, b) :: L) ∧ x.1 < 2 ^ (8 * cx.ptrSize) ∧ x.2 < 2 ^ (8 * cx.ptrSize) ∧ mlen s m ≤ mlen s' m ∧ WinB (membytes s m) (membytes s' m) L ∧
    StrAt cx (membytes s' m) x.1 x.2 str b

theorem half_lt (cx : Opts) {n : Nat} (h : n < 2 ^ (8 * cx.ptrSize - 1)) : n < 2 ^ (8 * cx.ptrSize) :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by have := ptr_bits cx; omega))

/-- 다 채운 블록 -/
theorem Buf.done (A : Arena K cn T m W) {s0 s : store} {L : Blks} {al r n k : Nat} {str : String} (b : Buf cx m W s0 L al r n s) (hk : k < 2 ^ (8 * cx.ptrSize))
    (h : r + n ≤ (membytes s m).length → StrAt cx (membytes s m) r k str n) : StrPost cx m W s0 L str (r, k) s :=
  ⟨n, b.w, b.r, hk, b.len, b.win, h (by rw [membytes_len]; exact A.inb b.w (List.mem_cons_self ..))⟩

/-- 남는 자리를 줄인다 (`do`가 뒷부분 `f`를 갈래 안으로 넣은 꼴) -/
theorem Buf.shrink (A : Arena K cn T m W) (V : Mover K cn T m W) (hc : CxOk cx cn) {s0 s : store} {L : Blks} {al r n : Nat} {l : List Nat} {c : Prop} [Decidable c] {β : Type}
    {f : Nat → Prog β} {Q : β → store → Prop} (b : Buf cx m W s0 L al r n s) (ha : Al al) (hn : l.length ≤ n) (hl : ∀ j, j < l.length → cell m s r j = l[j]?)
    (h : ∀ r' s', Buf cx m W s0 L al r' l.length s' → ((membytes s' m).drop r').take l.length = l → VWP K cn T (f r') Q s') (hcn : ¬ c → l.length = n) :
    VWP K cn T (if c then (reallocate cx r n al l.length).bind f else (Prog.ret r).bind f) Q s := by
  split
  · exact vwp_bind (b.move A V hc ha fun r' s' b' h1 => h r' s' b' (win_of_cell rfl fun j hj => by rw [h1 j (by omega) hj]; exact hl j hj))
  · rename_i h0
    have := hcn h0
    exact h r s (by rw [this]; exact b) (win_of_cell rfl hl)
end

end Jeongbon.Lib
