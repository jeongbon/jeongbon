import Jeongbon.Decode.Gen3

/-! # 손으로 쓴 파서 3: 이름(UTF-8)

`$utf8`은 단사다: 거꾸로 읽는 `udec`가 있고 `udec (utf8 cs) = some cs`. 그래서 이름 파서는
바이트를 읽은 뒤 `udec`로 글자를 되살린다. -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

theorem guessC_some {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} {r : R}
    (h : guessC ok k = some (some r)) : ∃ g, ok g ∧ k g = some (some r) := by
  unfold guessC at h
  split at h
  · rename_i hx
    have := Classical.choose_spec hx
    simp only [Option.some.injEq] at h
    subst h
    exact this
  · split at h <;> simp at h

def udec : List byte → Option (List char)
  | [] => some []
  | .«%» n :: r =>
    if n < 128 then (udec r).map (.«%» n :: ·)
    else if n < 224 then match r with
      | .«%» b2 :: r => (udec r).map (.«%» (64 * (n - 192) + (b2 - 128)) :: ·)
      | [] => none
    else if n < 240 then match r with
      | .«%» b2 :: .«%» b3 :: r => (udec r).map (.«%» (4096 * (n - 224) + 64 * (b2 - 128) + (b3 - 128)) :: ·)
      | _ => none
    else match r with
      | .«%» b2 :: .«%» b3 :: .«%» b4 :: r =>
        (udec r).map (.«%» (262144 * (n - 240) + 4096 * (b2 - 128) + 64 * (b3 - 128) + (b4 - 128)) :: ·)
      | _ => none

/-- 가지 하나: `match guessC … with | none => 다음 | some v => v` 가 `some bs`이면 -/
theorem branch {G : Type} {ok : G → Prop} {k : G → Option (Option (List byte))} {nx : Option (List byte)} {bs : List byte}
    (h : (match guessC ok k with | none => nx | some v => v) = some bs) :
    nx = some bs ∨ ∃ g, ok g ∧ k g = some (some bs) := by
  split at h
  · exact Or.inl h
  · subst h; exact Or.inr (guessC_some (by assumption))

theorem udec1 {n : Nat} {r : List byte} (h : n < 128) :
    udec (.«%» n :: r) = (udec r).map (.«%» n :: ·) := by
  rw [udec.eq_def]; dsimp only; rw [if_pos h]
theorem udec2 {n1 n2 c : Nat} {r : List byte} (h1 : 128 ≤ n1) (h2 : n1 < 224) (hc : 64 * (n1 - 192) + (n2 - 128) = c) :
    udec (.«%» n1 :: .«%» n2 :: r) = (udec r).map (.«%» c :: ·) := by
  simp only [udec]; rw [if_neg (by omega), if_pos h2, hc]
theorem udec3 {n1 n2 n3 c : Nat} {r : List byte} (h1 : 224 ≤ n1) (h2 : n1 < 240)
    (hc : 4096 * (n1 - 224) + 64 * (n2 - 128) + (n3 - 128) = c) :
    udec (.«%» n1 :: .«%» n2 :: .«%» n3 :: r) = (udec r).map (.«%» c :: ·) := by
  simp only [udec]; rw [if_neg (by omega), if_neg (by omega), if_pos h2, hc]
theorem udec4 {n1 n2 n3 n4 c : Nat} {r : List byte} (h1 : 240 ≤ n1)
    (hc : 262144 * (n1 - 240) + 4096 * (n2 - 128) + 64 * (n3 - 128) + (n4 - 128) = c) :
    udec (.«%» n1 :: .«%» n2 :: .«%» n3 :: .«%» n4 :: r) = (udec r).map (.«%» c :: ·) := by
  simp only [udec]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hc]

theorem cont_eq (n : Nat) : «$cont» (byte.«%» n) = if 128 ≤ n ∧ n < 192 then some (n - 128) else none := by
  unfold «$cont»
  simp only [intToNat]
  by_cases h : 128 ≤ n ∧ n < 192
  · simp only [h, and_self, decide_true, Bool.and_self, ↓reduceIte, bind_some_eq]
    have h0 : (0 : Int) ≤ (n : Int) - ((128 : Nat) : Int) := by omega
    refine ⟨n - 128, ?_, rfl⟩
    rw [if_pos h0]
    exact congrArg some (by omega)
  · simp only [h, ↓reduceIte]
    have : (decide (128 ≤ n) && decide (n < 192)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [this]

set_option hygiene false in
macro "utf8_tail" : tactic => `(tactic| (
  split at hk
  · split at hk
    · simp at hk
    · rename_i heq
      split at hk
      · simp only [Option.some.injEq, List.cons.injEq] at hk
        subst hk
        simp only [cont_eq, bind_some_eq, Option.ite_none_right_eq_some, Option.some.injEq] at heq
        destr
        simp only [Nat.reducePow] at *
        simp only [List.cons_append, List.nil_append]
        first
          | (rw [udec4] <;> omega)
          | (rw [udec3] <;> omega)
          | (rw [udec2] <;> omega)
      · simp at hk
  · simp at hk))

theorem udec_single (ch : char) (bs : List byte) (h : «$utf8single» ch = some bs) (r : List byte) :
    udec (bs ++ r) = (udec r).map (ch :: ·) := by
  cases ch with | «%» c =>
  unfold «$utf8single» at h
  simp only [] at h
  split at h
  · rename_i hc
    simp only [bind_some_eq] at h
    destr
    simp only [List.cons_append, List.nil_append]
    exact udec1 hc
  rcases branch h with h | ⟨⟨b1, b2⟩, ⟨w1, w2⟩, hk⟩
  · rcases branch h with h | ⟨⟨b1, b2, b3⟩, ⟨w1, w2, w3⟩, hk⟩
    · rcases branch h with h | ⟨⟨b1, b2, b3, b4⟩, ⟨w1, w2, w3, w4⟩, hk⟩
      · simp at h
      · cases w1; cases w2; cases w3; cases w4
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
        utf8_tail
    · cases w1; cases w2; cases w3
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
      utf8_tail
  · cases w1; cases w2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
    utf8_tail

theorem udec_map {cs : List char} {bss : List (List byte)} (h : List.mapM «$utf8single» cs = some bss) (r : List byte) :
    udec (bss.flatten ++ r) = (udec r).map (cs ++ ·) := by
  induction cs generalizing bss with
  | nil => simp at h; subst h; simp
  | cons c cs ih =>
    simp only [List.mapM_cons, bind_some_eq] at h
    destr
    rename_i bs h1 bss' h2 h3
    simp only [pure, Option.some.injEq] at h3
    subst h3
    simp only [List.flatten_cons, List.append_assoc, udec_single c bs h1, ih h2, Option.map_map]
    rfl

theorem concat_eq {X : Type} (l : List (List X)) : «$concat_» X l = l.flatten := by
  induction l with
  | nil => simp [«$concat_»]
  | cons a l ih => simp only [«$concat_», List.map_id', ih, List.flatten_cons]; rfl

theorem udec_utf8 {cs : List char} {bs : List byte} (h : «$utf8» cs = some bs) : udec bs = some cs := by
  unfold «$utf8» at h
  simp only [bind_some_eq] at h
  destr
  rename_i bss h1
  have := udec_map h1 []
  simp only [List.append_nil] at this
  rw [concat_eq, this]
  rw [udec.eq_def]
  simp

theorem guessC_eq {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} {r : R} (g0 : G)
    (h0 : ok g0 ∧ k g0 = some (some r)) (hu : ∀ g r', ok g → k g = some (some r') → r' = r) :
    guessC ok k = some (some r) := by
  have hx : ∃ r g, ok g ∧ k g = some (some r) := ⟨r, g0, h0⟩
  unfold guessC
  rw [dif_pos hx]
  obtain ⟨g, hg, hk⟩ := Classical.choose_spec hx
  rw [hu g _ hg hk]

theorem guessC_none {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} (g0 : G)
    (h0 : ok g0 ∧ k g0 = none) (hn : ∀ g, k g = none) : guessC ok k = none := by
  unfold guessC
  rw [dif_neg (by rintro ⟨r, g, _, hk⟩; rw [hn g] at hk; cases hk), if_pos ⟨g0, h0⟩]

def uenc1 (c : Nat) : List Nat :=
  if c < 128 then [c]
  else if c < 2048 then [192 + c / 64, 128 + c % 64]
  else if c < 65536 then [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]
  else [240 + c / 262144, 128 + c / 4096 % 64, 128 + c / 64 % 64, 128 + c % 64]

def charOk (c : Nat) : Bool := c < 55296 || (57344 ≤ c && c < 1114112)

set_option hygiene false in
/-- guessC 가지에서 유일한 바이트열을 고른다 -/
macro "enc_ok" : tactic => `(tactic| (
  constructor
  · refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> exact byte.wf.«%» (by simp; omega)
  · simp only [cont_eq]
    simp (disch := omega) only [if_pos]
    simp
    omega))

set_option hygiene false in
macro "enc_uniq" : tactic => `(tactic| (
  intro hk
  simp only [cont_eq] at hk
  rw [if_pos (by simp; omega)] at hk
  split at hk
  · simp at hk
  · rename_i heq
    split at hk
    · simp only [Option.some.injEq] at hk
      subst hk
      rename_i hv
      subst hv
      simp only [bind_some_eq] at heq
      destr
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at *
      destr
      simp only [List.cons.injEq, byte.«%».injEq, and_true]
      simp only [decide_eq_true_eq, Nat.reducePow, Bool.and_eq_true, Bool.or_eq_true] at *
      omega
    · simp at hk))

set_option hygiene false in
macro "enc_skip" : tactic => `(tactic| (
  intro g
  simp only []
  rw [if_neg (by simp; omega)]))

theorem b0wf : byte.wf (.«%» 0) := byte.wf.«%» (by decide)

theorem enc1 (c : Nat) (h : c < 128) : «$utf8single» (char.«%» c) = some [.«%» c] := by
  unfold «$utf8single»
  simp only []
  rw [if_pos (by simp; omega)]
  simp only [byte.«%».ok?]
  rw [if_pos (by simp; omega)]
  rfl

theorem enc2 (c : Nat) (h1 : 128 ≤ c) (h2 : c < 2048) :
    «$utf8single» (char.«%» c) = some [.«%» (192 + c / 64), .«%» (128 + c % 64)] := by
  unfold «$utf8single»
  simp only []
  rw [if_neg (by simp; omega)]
  rw [guessC_eq (byte.«%» (192 + c / 64), byte.«%» (128 + c % 64))]
  · enc_ok
  · intro g r' hg hk
    obtain ⟨⟨n1⟩, ⟨n2⟩⟩ := g
    obtain ⟨w1, w2⟩ := hg
    cases w1 with | «%» w1 =>
    cases w2 with | «%» w2 =>
    revert hk
    enc_uniq

theorem enc3 (c : Nat) (h1 : 2048 ≤ c) (h2 : c < 65536) (h3 : c < 55296 ∨ 57344 ≤ c) :
    «$utf8single» (char.«%» c) = some [.«%» (224 + c / 4096), .«%» (128 + c / 64 % 64), .«%» (128 + c % 64)] := by
  unfold «$utf8single»
  simp only []
  rw [if_neg (by simp; omega)]
  rw [guessC_none ((byte.«%» 0, byte.«%» 0) : byte × byte) ⟨⟨b0wf, b0wf⟩, by simp only []; rw [if_neg (by simp; omega)]⟩
    (fun g => by obtain ⟨_, _⟩ := g; simp only []; rw [if_neg (by simp; omega)])]
  simp only []
  rw [guessC_eq (byte.«%» (224 + c / 4096), byte.«%» (128 + c / 64 % 64), byte.«%» (128 + c % 64))]
  · enc_ok
  · intro g r' hg hk
    obtain ⟨⟨n1⟩, ⟨n2⟩, ⟨n3⟩⟩ := g
    obtain ⟨w1, w2, w3⟩ := hg
    cases w1 with | «%» w1 =>
    cases w2 with | «%» w2 =>
    cases w3 with | «%» w3 =>
    revert hk
    enc_uniq

theorem enc4 (c : Nat) (h1 : 65536 ≤ c) (h2 : c < 1114112) :
    «$utf8single» (char.«%» c) = some [.«%» (240 + c / 262144), .«%» (128 + c / 4096 % 64), .«%» (128 + c / 64 % 64),
      .«%» (128 + c % 64)] := by
  unfold «$utf8single»
  simp only []
  rw [if_neg (by simp; omega)]
  rw [guessC_none ((byte.«%» 0, byte.«%» 0) : byte × byte) ⟨⟨b0wf, b0wf⟩, by simp only []; rw [if_neg (by simp; omega)]⟩
    (fun g => by obtain ⟨_, _⟩ := g; simp only []; rw [if_neg (by simp; omega)])]
  simp only []
  rw [guessC_none ((byte.«%» 0, byte.«%» 0, byte.«%» 0) : byte × byte × byte) ⟨⟨b0wf, b0wf, b0wf⟩, by simp only []; rw [if_neg (by simp; omega)]⟩
    (fun g => by obtain ⟨_, _, _⟩ := g; simp only []; rw [if_neg (by simp; omega)])]
  simp only []
  rw [guessC_eq (byte.«%» (240 + c / 262144), byte.«%» (128 + c / 4096 % 64), byte.«%» (128 + c / 64 % 64), byte.«%» (128 + c % 64))]
  · enc_ok
  · intro g r' hg hk
    obtain ⟨⟨n1⟩, ⟨n2⟩, ⟨n3⟩, ⟨n4⟩⟩ := g
    obtain ⟨w1, w2, w3, w4⟩ := hg
    cases w1 with | «%» w1 =>
    cases w2 with | «%» w2 =>
    cases w3 with | «%» w3 =>
    cases w4 with | «%» w4 =>
    revert hk
    enc_uniq

theorem enc_eq (c : Nat) (h : charOk c = true) : «$utf8single» (char.«%» c) = some ((uenc1 c).map byte.«%») := by
  simp only [charOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold uenc1
  by_cases a1 : c < 128
  · rw [if_pos a1]; exact enc1 c a1
  rw [if_neg a1]
  by_cases a2 : c < 2048
  · rw [if_pos a2]; exact enc2 c (by omega) a2
  rw [if_neg a2]
  by_cases a3 : c < 65536
  · rw [if_pos a3]; exact enc3 c (by omega) a3 (by omega)
  rw [if_neg a3]
  exact enc4 c (by omega) (by omega)

/-- `$utf8single`이 되면 글자는 적격(charOk) -/
theorem single_ok {c : Nat} {bs : List byte} (h : «$utf8single» (char.«%» c) = some bs) : charOk c = true := by
  simp only [charOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  apply Classical.byContradiction
  intro hn
  unfold «$utf8single» at h
  simp only [] at h
  rw [if_neg (by simp; omega)] at h
  rw [guessC_none ((byte.«%» 0, byte.«%» 0) : byte × byte) ⟨⟨b0wf, b0wf⟩, by simp only []; rw [if_neg (by simp; omega)]⟩
    (fun g => by obtain ⟨_, _⟩ := g; simp only []; rw [if_neg (by simp; omega)])] at h
  simp only [] at h
  rw [guessC_none ((byte.«%» 0, byte.«%» 0, byte.«%» 0) : byte × byte × byte) ⟨⟨b0wf, b0wf, b0wf⟩, by simp only []; rw [if_neg (by simp; omega)]⟩
    (fun g => by obtain ⟨_, _, _⟩ := g; simp only []; rw [if_neg (by simp; omega)])] at h
  simp only [] at h
  rw [guessC_none ((byte.«%» 0, byte.«%» 0, byte.«%» 0, byte.«%» 0) : byte × byte × byte × byte)
    ⟨⟨b0wf, b0wf, b0wf, b0wf⟩, by simp only []; rw [if_neg (by simp; omega)]⟩
    (fun g => by obtain ⟨_, _, _, _⟩ := g; simp only []; rw [if_neg (by simp; omega)])] at h
  cases h

def cval : char → Nat
  | .«%» n => n

theorem bval_inj {bs : List byte} {l : List Nat} (h : bs.map bval = l) : bs = l.map byte.«%» := by
  induction bs generalizing l with
  | nil => subst h; rfl
  | cons b bs ih =>
    subst h
    cases b with | «%» n =>
    simp only [List.map_cons, bval, List.cons.injEq, true_and]
    exact ih rfl

theorem utf8_of_ok {cs : List char} (h : cs.all (fun ch => charOk (cval ch)) = true) :
    «$utf8» cs = some ((cs.flatMap fun ch => uenc1 (cval ch)).map byte.«%») := by
  have hm : List.mapM «$utf8single» cs = some (cs.map fun ch => (uenc1 (cval ch)).map byte.«%») := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases c with | «%» n =>
      simp only [List.mapM_cons, enc_eq n h.1, ih h.2, List.map_cons]
      rfl
  unfold «$utf8»
  simp only [hm, concat_eq, Option.bind_eq_bind, Option.bind_some]
  simp [List.flatMap, List.map_flatten, Function.comp_def]

theorem ok_of_utf8 {cs : List char} {bs : List byte} (h : «$utf8» cs = some bs) :
    cs.all (fun ch => charOk (cval ch)) = true := by
  unfold «$utf8» at h
  simp only [bind_some_eq] at h
  destr
  rename_i bss h1
  revert h1
  generalize bss = bss
  intro h1
  induction cs generalizing bss with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mapM_cons, bind_some_eq] at h1
    destr
    rename_i b1 hb bss' h2 h3
    cases c with | «%» n =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨single_ok hb, ih _ h2⟩

/-- 이름: 바이트 목록을 읽고 UTF-8로 되살린 뒤, 글자가 적격이고 다시 인코딩하면 같은지 확인한다(엄격) -/
def pname (f : Nat) : P name := fun s =>
  match plist (fun f => pbyteF f) f s with
  | some (bs, s) =>
    match udec bs with
    | some cs =>
      if (cs.all fun ch => charOk (cval ch)) && ((cs.flatMap fun ch => uenc1 (cval ch)) == bs.map bval) then
        some (name.«%» cs, s)
      else none
    | none => none
  | none => none

theorem cons_Bname {b : List Nat} {v : name} (h : Bname b v) : ∀ r f, b.length < f → pname f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 =>
    intro r f hf
    simp only [bind_some_eq] at h4
    destr
    rename_i v3 h5
    cases v with | «%» cs =>
    simp only [] at h5
    have hu := udec_utf8 h5
    have hok := ok_of_utf8 h5
    have he := utf8_of_ok hok
    rw [h5] at he
    simp only [Option.some.injEq] at he
    have hb : v3.map bval = cs.flatMap fun ch => uenc1 (cval ch) := by
      rw [he, List.map_map]; simp [Function.comp_def, bval]
    simp only [pname, cons_Blist (fun h => cons_BbyteF h) h3 r f hf, hu, hok, hb, beq_self_eq_true, Bool.and_self,
      ↓reduceIte]

end Jeongbon.Decode
