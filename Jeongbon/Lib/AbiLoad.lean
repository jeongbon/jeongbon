import Jeongbon.Lib.AbiHolds2

/-! # 놓인 값 읽기: 모든 타입 (무신뢰, design.md 8.12.1의 1) -/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-! ## 부호화의 왕복 -/

theorem utf16Decode_char (c : Char) (r : List Nat) : utf16Decode (utf16EncodeChar c ++ r) = (utf16Decode r).map (c :: ·) := by
  have h := char_lt c
  have hk := mkChar_toNat c
  unfold utf16EncodeChar
  generalize c.toNat = n at h hk
  dsimp only
  split <;> simp only [List.cons_append, List.nil_append]
  · rw [utf16Decode.eq_def]; dsimp only
    rw [show n % 256 + 256 * (n / 256) = n by omega, if_neg (by omega), hk]; rfl
  · rw [utf16Decode.eq_def]; dsimp only
    rw [show (0xD800 + (n - 0x10000) / 1024) % 256 + 256 * ((0xD800 + (n - 0x10000) / 1024) / 256) = 0xD800 + (n - 0x10000) / 1024 by omega,
      show (0xDC00 + (n - 0x10000) % 1024) % 256 + 256 * ((0xDC00 + (n - 0x10000) % 1024) / 256) = 0xDC00 + (n - 0x10000) % 1024 by omega,
      if_pos (by omega), if_pos (by omega),
      show 0x10000 + (0xD800 + (n - 0x10000) / 1024 - 0xD800) * 1024 + (0xDC00 + (n - 0x10000) % 1024 - 0xDC00) = n by omega, hk]; rfl

theorem utf16Decode_encode (s : String) : utf16Decode (utf16Encode s) = some s.toList := by
  unfold utf16Encode
  induction s.toList with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, utf16Decode_char, ih]; rfl

theorem latin1Decode_encode (s : String) : latin1Decode (latin1Encode s) = some s.toList := by
  unfold latin1Encode latin1Decode
  induction s.toList with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.mapM_cons, mkChar_toNat, ih]; rfl

/-! ## 계산의 비교

`r ⊑[X] r'`: `r`은 `r'`이거나, trap이 허락될 때(`X`) trap이다. 들어올리는 값이 ABI의 상한을 넘으면 trap하는데, 그때도 한 정리로 말한다. -/

def LeT {α : Type} (X : Prop) (r r' : Option (Option α)) : Prop := r = r' ∨ (X ∧ r = some none)
scoped notation:50 r:51 " ⊑[" X "] " r':51 => LeT X r r'
theorem LeT.rfl {α : Type} {X : Prop} {r : Option (Option α)} : r ⊑[X] r := .inl (Eq.refl _)
theorem LeT.trans {α : Type} {X : Prop} {a b c : Option (Option α)} (h : a ⊑[X] b) (h' : b ⊑[X] c) : a ⊑[X] c := by
  rcases h with h | h
  · rw [h]; exact h'
  · exact .inr h

/-! ## 계산의 조각 -/

section
variable {cx : Opts} {M : List Nat} {α β : Type} {X : Prop}

theorem ev_bind {p : Prog α} {f : α → Prog β} {a : α} (h : evalR M p ⊑[X] some (some a)) : evalR M (p.bind f) ⊑[X] evalR M (f a) := by
  rcases h with h | ⟨hx, h⟩
  · exact .inl (by rw [evalR_bind, h])
  · exact .inr ⟨hx, by rw [evalR_bind, h]⟩

theorem ev_map {p : Prog α} {f : α → β} {a : α} (h : evalR M p ⊑[X] some (some a)) : evalR M (f <$> p) ⊑[X] some (some (f a)) := ev_bind h

theorem ev_read {p n : Nat} (h : p + n ≤ M.length) : evalR M (readMem 0 p n) ⊑[X] some (some ((M.drop p).take n)) :=
  .inl (by simp only [readMem, evalR, if_pos h])

theorem ev_int {p n x : Nat} (h : IntAt M p n x) : evalR M (loadInt 0 p n) ⊑[X] some (some (x : Int)) := by
  obtain ⟨h1, rfl⟩ := h
  exact (ev_bind (ev_read h1)).trans .rfl

theorem ev_sint {p n x : Nat} (h : IntAt M p n x) : evalR M (loadInt 0 p n true) ⊑[X] some (some (toSigned x (8 * n))) := by
  obtain ⟨h1, rfl⟩ := h
  exact (ev_bind (ev_read h1)).trans .rfl

/-- 검사에 걸리면 trap이 허락되어 있다 -/
theorem ev_trapX {p : Prop} [Decidable p] (h : X ∨ ¬ p) : evalR M (trapIf p) ⊑[X] some (some ()) := by
  unfold trapIf
  by_cases hp : p
  · rw [if_pos hp]; exact .inr ⟨h.resolve_right (fun h => h hp), rfl⟩
  · rw [if_neg hp]; exact .rfl
theorem ev_trap {p : Prop} [Decidable p] (h : ¬ p) : evalR M (trapIf p) ⊑[X] some (some ()) := ev_trapX (.inr h)
theorem ev_len : evalR M (memLen 0) ⊑[X] some (some M.length) := .rfl

theorem ev_char {c : Char} : evalR M (convertI32ToChar c.toNat) ⊑[X] some (some c) := by
  unfold convertI32ToChar; rw [if_pos (char_lt c)]; exact .inl (by simp [evalR])

/-- 블록이 모두 ABI의 상한 안이다 -/
def SmallB (L : Blks) : Prop := ∀ b ∈ L, b.2 ≤ MAX_LIST_BYTE_LENGTH

theorem SmallB.left {A B : Blks} (h : SmallB (A ++ B)) : SmallB A := fun b hb => h b (by simp [hb])
theorem SmallB.right {A B : Blks} (h : SmallB (A ++ B)) : SmallB B := fun b hb => h b (by simp [hb])

theorem Same.str {s : String} {h g : StringHint} {n k : Nat} : Same (.string s h n) (.string s g k) := by rw [Same]; exact ⟨_, _, rfl⟩
theorem Same.list {vs ws : List Val} (h : SameL vs ws) : Same (.list vs) (.list ws) := by rw [Same]; exact ⟨_, rfl, h⟩
theorem Same.record {vs ws : List (String × Val)} (h : SameF vs ws) : Same (.record vs) (.record ws) := by rw [Same]; exact ⟨_, rfl, h⟩
theorem Same.variant {l : String} {v w : Option Val} (h : SameO v w) : Same (.variant l v) (.variant l w) := by rw [Same]; exact ⟨_, rfl, h⟩
theorem SameL.nil : SameL [] [] := by rw [SameL]
theorem SameL.cons {v w : Val} {vs ws : List Val} (h : Same v w) (h' : SameL vs ws) : SameL (v :: vs) (w :: ws) := by rw [SameL]; exact ⟨_, _, rfl, h, h'⟩
theorem SameF.nil : SameF [] [] := by rw [SameF]
theorem SameF.cons {l : String} {v w : Val} {vs ws : List (String × Val)} (h : Same v w) (h' : SameF vs ws) : SameF ((l, v) :: vs) ((l, w) :: ws) := by
  rw [SameF]; exact ⟨_, _, rfl, h, h'⟩
theorem SameO.none : SameO none none := by rw [SameO]
theorem SameO.some {v w : Val} (h : Same v w) : SameO (some v) (some w) := by rw [SameO]; exact ⟨_, rfl, h⟩

theorem ev_seq {f : Nat → Val → Blks → Prop} {sz : Nat} : ∀ {vs : List Val} {p : Nat} {L : Blks} {g : Nat → Prog Val}, HoldsSeq f sz p vs L →
    (∀ i v L1, i < vs.length → (∀ b ∈ L1, b ∈ L) → f (p + i * sz) v L1 → ∃ w, evalR M (g i) ⊑[X] some (some w) ∧ Same v w) →
    ∃ ws, evalR M ((List.range vs.length).mapM g) ⊑[X] some (some ws) ∧ SameL vs ws
  | [], _, _, _, _, _ => ⟨[], by simp only [List.length_nil, List.range_zero, List.mapM_nil]; exact .rfl, .nil⟩
  | v :: vs, p, L, g, ⟨L1, L2, e, h1, h2⟩, h => by
    obtain ⟨w, hw, hs⟩ := h 0 v L1 (by simp) (fun b hb => by rw [e]; simp [hb]) (by simpa using h1)
    obtain ⟨ws, hws, hss⟩ := ev_seq (g := fun i => g (i + 1)) h2 fun i v L3 hi hL hf => h (i + 1) v L3 (by simp; omega) (fun b hb => by rw [e]; simp [hL b hb])
      (by rw [show p + (i + 1) * sz = p + sz + i * sz by rw [Nat.succ_mul]; omega]; exact hf)
    refine ⟨w :: ws, ?_, .cons hs hss⟩
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons]
    refine (ev_bind hw).trans ?_
    rw [List.mapM_map]
    exact (ev_bind hws).trans .rfl

theorem ev_str {q n b : Nat} {s : String} (h0 : cx.mem = 0) (h : StrAt cx M q n s b) (hb : X ∨ b ≤ MAX_STRING_BYTE_LENGTH) :
    ∃ g u, evalR M (loadStringFromRange cx q n) ⊑[X] some (some (.string s g u)) := by
  have fin : ∀ (a u : Nat) (d : List Nat → Option (List Char)) (g : StringHint), alignTo q a = q → d ((M.drop q).take b) = some s.toList →
      evalR M ((trapIf (b > MAX_STRING_BYTE_LENGTH)).bind fun _ => (trapIf (q ≠ alignTo q a)).bind fun _ => (memLen 0).bind fun len =>
        (trapIf (q + b > len)).bind fun _ => (readMem 0 q b).bind fun bs =>
          match d bs with | some cs => Prog.ret (Val.string (String.ofList cs) g u) | none => Prog.trap) ⊑[X] some (some (.string s g u)) := by
    intro a u d g h1 h2
    refine (ev_bind (ev_trapX (hb.imp_right Nat.not_lt.mpr))).trans ((ev_bind (ev_trap (fun h => h h1.symm))).trans ((ev_bind ev_len).trans
      ((ev_bind (ev_trap (Nat.not_lt.mpr h.1))).trans ((ev_bind (ev_read h.1)).trans ?_))))
    simp only [h2, evalR, String.ofList_toList]; exact .rfl
  obtain ⟨h1, h2⟩ := h
  unfold loadStringFromRange
  rw [h0]
  dsimp only
  split at h2 <;> rename_i he <;> rw [he]
  · obtain ⟨rfl, h3⟩ := h2
    exact ⟨_, _, fin 1 _ _ _ (alignTo_one q) (by rw [h3]; exact utf8Decode_encode s)⟩
  · obtain ⟨rfl, h3, h4⟩ := h2
    exact ⟨_, _, fin 2 _ _ _ (alignTo_self (by decide) (Nat.dvd_of_mod_eq_zero h3)) (by rw [h4]; exact utf16Decode_encode s)⟩
  · obtain ⟨h3, ⟨h4, rfl, -, h5⟩ | ⟨h4, rfl, h5⟩⟩ := h2
    · dsimp only; rw [if_neg (by simp [h4])]
      exact ⟨_, _, fin 2 _ _ _ (alignTo_self (by decide) (Nat.dvd_of_mod_eq_zero h3)) (by rw [h5]; exact latin1Decode_encode s)⟩
    · dsimp only; rw [if_pos (by simpa using h4)]
      exact ⟨_, _, fin 2 _ _ _ (alignTo_self (by decide) (Nat.dvd_of_mod_eq_zero h3)) (by rw [h5]; exact utf16Decode_encode s)⟩

theorem caseAt_enum {ls : List String} : ∀ {k : Nat} {l : String}, ls[k]? = some l → caseAt (ls.map fun l => (l, ())) k = some (l, ()) := by
  induction ls with
  | nil => intro k l h; simp at h
  | cons a ls ih => intro k l h; cases k with
    | zero => simp at h; subst h; rfl
    | succ k => exact ih (by simpa using h)

mutual
/-- **놓인 값을 읽으면 그 값이다** (문자열 힌트만 부호화가 정한다) -/
theorem ev_load (h0 : cx.mem = 0) (t : ValType) {p : Nat} {v : Val} {L : Blks} (h : Holds cx M t p v L) (hS : X ∨ SmallB L) :
    ∃ w, evalR M (load cx p t) ⊑[X] some (some w) ∧ Same v w := by
  cases t with
  | bool =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨-, x, h1, rfl⟩ := h
    rw [load, h0]
    exact ⟨_, (ev_bind (ev_int h1)).trans .rfl, by simp [Same]⟩
  | u8 | u16 | u32 | u64 =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨-, x, h1, rfl⟩ := h
    rw [load, h0]
    exact ⟨_, ev_map (ev_int h1), by simp only [Same]⟩
  | s8 | s16 | s32 | s64 =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨-, x, h1, rfl⟩ := h
    rw [load, h0]
    exact ⟨_, ev_map (ev_sint h1), by simp only [Same]⟩
  | f32 | f64 =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨-, x, h1, rfl⟩ := h
    rw [load, h0]
    exact ⟨_, (ev_bind (ev_int h1)).trans .rfl, by simp only [Same, Int.toNat_natCast]⟩
  | char =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    rw [load, h0]
    exact ⟨_, (ev_bind (ev_int h.2)).trans (ev_map ev_char), by simp only [Same]⟩
  | string =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨q, n, b, rfl, h1, h2, h3⟩ := h
    obtain ⟨g, u, h4⟩ := ev_str h0 h3 (hS.imp_right fun hS => hS (q, b) (by simp))
    rw [load, loadString, h0]
    exact ⟨_, (ev_bind (ev_int h1)).trans ((ev_bind (ev_int h2)).trans h4), .str⟩
  | list t l =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    rename_i vs
    cases l with
    | some n =>
      obtain ⟨rfl, h1⟩ := h
      obtain ⟨ws, h2, h3⟩ := ev_seq (M := M) (g := fun i => load cx (p + i * elemSize cx t) t) h1 fun i v L1 _ hL hf => ev_load h0 t hf (hS.imp_right fun hS b hb => hS b (hL b hb))
      rw [load]
      exact ⟨_, ev_map h2, .list h3⟩
    | none =>
      obtain ⟨q, L', rfl, h1, h2, h3, h4, h5⟩ := h
      obtain ⟨ws, h6, h7⟩ := ev_seq (M := M) (g := fun i => load cx (q + i * elemSize cx t) t) h5 fun i v L1 _ hL hf => ev_load h0 t hf (hS.imp_right fun hS b hb => hS b (by simp [hL b hb]))
      rw [load, h0]
      exact ⟨_, (ev_bind (ev_int h1)).trans ((ev_bind (ev_int h2)).trans ((ev_bind (ev_trapX (hS.imp_right fun hS => Nat.not_lt.mpr (hS _ (List.mem_cons_self ..))))).trans
        ((ev_bind (ev_trap (fun h => h h3))).trans ((ev_bind ev_len).trans ((ev_bind (ev_trap (Nat.not_lt.mpr h4))).trans (ev_map h6)))))), .list h7⟩
  | record fs =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨ws, h1, h2⟩ := ev_fields h0 fs h hS
    rw [load]; exact ⟨_, ev_map h1, .record h2⟩
  | tuple ts =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨ws, h1, h2⟩ := ev_tuple h0 ts h hS
    rw [load]; exact ⟨_, ev_map h1, .record h2⟩
  | variant cs =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨k, h1, h2⟩ := h
    obtain ⟨w, h3, h4⟩ := ev_case h0 cs h2 hS
    rw [load, h0]; exact ⟨_, (ev_bind (ev_int h1)).trans h3, .variant h4⟩
  | enum ls =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨-, rfl, k, h1, h2⟩ := h
    rw [load, h0]
    refine ⟨_, (ev_bind (ev_int h1)).trans ?_, .variant .none⟩
    simp only [Int.toNat_natCast, caseAt_enum h2]; exact .rfl
  | option t =>
    cases v with
    | variant l v =>
      cases v <;> simp only [Holds] at h
      · obtain ⟨rfl, -, h1⟩ := h
        rw [load, h0]
        exact ⟨_, (ev_bind (ev_int h1)).trans .rfl, .variant .none⟩
      · obtain ⟨rfl, h1, h2⟩ := h
        obtain ⟨w, h3, h4⟩ := ev_load h0 t h2 hS
        rw [load, h0]
        exact ⟨_, (ev_bind (ev_int h1)).trans ((ev_bind h3).trans .rfl), .variant (.some h4)⟩
    | _ => simp only [Holds] at h
  | result a b =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    rw [load, h0]
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · obtain ⟨w, h3, h4⟩ := ev_opt h0 a h2 hS
      exact ⟨_, (ev_bind (ev_int h1)).trans (ev_map h3), .variant h4⟩
    · obtain ⟨w, h3, h4⟩ := ev_opt h0 b h2 hS
      exact ⟨_, (ev_bind (ev_int h1)).trans (ev_map h3), .variant h4⟩
  | map k v =>
    rename_i w
    cases w <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨q, L', rfl, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨ws, h6, h7⟩ := ev_seq (M := M) (g := fun i => do
        let p := q + i * elemSize cx (.tuple [k, v])
        let kv ← load cx p k
        let vv ← load cx (alignTo (p + elemSize cx k) (alignment cx v)) v
        pure (.record [("0", kv), ("1", vv)])) h5 fun i e L1 _ hL hf => by
      obtain ⟨a, b, L2, L3, rfl, rfl, g1, g2⟩ := hf
      obtain ⟨w1, g3, g4⟩ := ev_load h0 k g1 (hS.imp_right fun hS b hb => hS b (by simp [hL b (by simp [hb])]))
      obtain ⟨w2, g5, g6⟩ := ev_load h0 v g2 (hS.imp_right fun hS b hb => hS b (by simp [hL b (by simp [hb])]))
      exact ⟨_, (ev_bind g3).trans ((ev_bind g5).trans .rfl), .record (.cons g4 (.cons g6 .nil))⟩
    rw [load, h0]
    exact ⟨_, (ev_bind (ev_int h1)).trans ((ev_bind (ev_int h2)).trans ((ev_bind (ev_trapX (hS.imp_right fun hS => Nat.not_lt.mpr (hS _ (List.mem_cons_self ..))))).trans
      ((ev_bind (ev_trap (fun h => h h3))).trans ((ev_bind ev_len).trans ((ev_bind (ev_trap (Nat.not_lt.mpr h4))).trans (ev_map h6)))))), .list h7⟩
  | flags ls =>
    cases v <;> simp only [Holds] at h <;> try exact h.elim
    obtain ⟨-, x, h1, rfl⟩ := h
    rw [load, h0]
    exact ⟨_, (ev_bind (ev_int h1)).trans .rfl, by simp only [Same, Int.toNat_natCast]⟩
  | errorContext | own | borrow | stream | future => simp only [Holds] at h
theorem ev_fields (h0 : cx.mem = 0) (fs : List (String × ValType)) {p : Nat} {vs : List (String × Val)} {L : Blks} (h : HoldsFields cx M fs p vs L) (hS : X ∨ SmallB L) :
    ∃ ws, evalR M (loadFields cx p fs) ⊑[X] some (some ws) ∧ SameF vs ws := by
  match fs, vs with
  | [], vs => simp only [HoldsFields] at h; obtain ⟨rfl, -⟩ := h; rw [loadFields]; exact ⟨_, .rfl, .nil⟩
  | (l, t) :: fs, [] => simp only [HoldsFields] at h
  | (l, t) :: fs, (l', v) :: vs =>
    simp only [HoldsFields] at h
    obtain ⟨rfl, L1, L2, rfl, h1, h2⟩ := h
    obtain ⟨w, h3, h4⟩ := ev_load h0 t h1 (hS.imp_right SmallB.left)
    obtain ⟨ws, h5, h6⟩ := ev_fields h0 fs h2 (hS.imp_right SmallB.right)
    rw [loadFields]
    exact ⟨_, (ev_bind h3).trans ((ev_bind h5).trans .rfl), .cons h4 h6⟩
theorem ev_tuple (h0 : cx.mem = 0) (ts : List ValType) {p i : Nat} {vs : List (String × Val)} {L : Blks} (h : HoldsTuple cx M ts p i vs L) (hS : X ∨ SmallB L) :
    ∃ ws, evalR M (loadTuple cx p i ts) ⊑[X] some (some ws) ∧ SameF vs ws := by
  match ts, vs with
  | [], vs => simp only [HoldsTuple] at h; obtain ⟨rfl, -⟩ := h; rw [loadTuple]; exact ⟨_, .rfl, .nil⟩
  | t :: ts, [] => simp only [HoldsTuple] at h
  | t :: ts, (l', v) :: vs =>
    simp only [HoldsTuple] at h
    obtain ⟨rfl, L1, L2, rfl, h1, h2⟩ := h
    obtain ⟨w, h3, h4⟩ := ev_load h0 t h1 (hS.imp_right SmallB.left)
    obtain ⟨ws, h5, h6⟩ := ev_tuple h0 ts h2 (hS.imp_right SmallB.right)
    rw [loadTuple]
    exact ⟨_, (ev_bind h3).trans ((ev_bind h5).trans .rfl), .cons h4 h6⟩
theorem ev_case (h0 : cx.mem = 0) (cs : List (String × Option ValType)) {p k : Nat} {l : String} {v : Option Val} {L : Blks} (h : HoldsCase cx M cs p k l v L) (hS : X ∨ SmallB L) :
    ∃ w, evalR M (loadCase cx p cs k) ⊑[X] some (some (.variant l w)) ∧ SameO v w := by
  match cs, k with
  | [], _ => simp only [HoldsCase] at h
  | (l', t) :: cs, 0 =>
    simp only [HoldsCase] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨w, h1, h2⟩ := ev_opt h0 t h hS
    rw [loadCase]; exact ⟨w, ev_map h1, h2⟩
  | (l', t) :: cs, k + 1 =>
    simp only [HoldsCase] at h
    rw [loadCase]; exact ev_case h0 cs h hS
theorem ev_opt (h0 : cx.mem = 0) (t : Option ValType) {p : Nat} {v : Option Val} {L : Blks} (h : HoldsOpt cx M t p v L) (hS : X ∨ SmallB L) :
    ∃ w, evalR M (loadOpt cx p t) ⊑[X] some (some w) ∧ SameO v w := by
  match t, v with
  | none, v => simp only [HoldsOpt] at h; obtain ⟨rfl, -⟩ := h; rw [loadOpt]; exact ⟨_, .rfl, .none⟩
  | some t, none => simp only [HoldsOpt] at h
  | some t, some v =>
    simp only [HoldsOpt] at h
    obtain ⟨w, h1, h2⟩ := ev_load h0 t h hS
    rw [loadOpt]; exact ⟨_, ev_map h1, .some h2⟩
end
end
end Jeongbon.Lib
