import Jeongbon.Decode.Hand3
import Jeongbon.Valid.Deq

/-! # UTF-8 길이 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 2)

`$utf8single`은 바이트를 고전적 선택(`guessC`)으로 고른다. 커널은 이것을 계산하지 못한다.
그러나 어떤 바이트가 골라지든 그 개수는 문자의 범위로 정해진다. 그래서 이름의 적격성
(`$utf8` 결과의 길이 < 2^32)은 `utf8Len`으로 계산하고, 그 값이 명세와 같음을 여기서 보인다.
-/

namespace Jeongbon.Valid
open Jeongbon.Wasm Jeongbon.Decode

def utf8Len : char → Nat
  | .«%» n => if n < 128 then 1 else if n < 2048 then 2 else if n < 65536 then 3 else 4

theorem guessC_pick {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} (g : G) (hg : ok g) {r0 : R}
    (hk : k g = some (some r0)) : ∃ r, guessC ok k = some (some r) ∧ ∃ g, ok g ∧ k g = some (some r) := by
  have h : ∃ r g, ok g ∧ k g = some (some r) := ⟨r0, g, hg, hk⟩
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  unfold guessC
  rw [dif_pos h]

theorem bwf {n : Nat} (h : n ≤ 255) : byte.wf (.«%» n) := byte.wf.«%» (by simp; omega)

theorem pick_len {G : Type} {ok : G → Prop} {k : G → Option (Option (List byte))} {nx : Option (List byte)} {L : Nat}
    (g : G) (hg : ok g) {r0 : List byte} (hk : k g = some (some r0))
    (hl : ∀ g r, k g = some (some r) → r.length = L) :
    ∃ bs, (match guessC ok k with | none => nx | some v => v) = some bs ∧ bs.length = L := by
  obtain ⟨r, hr, g', _, hk'⟩ := guessC_pick g hg hk
  exact ⟨r, by rw [hr], hl _ _ hk'⟩

theorem pick_skip {G : Type} {ok : G → Prop} {k : G → Option (Option (List byte))} {nx : Option (List byte)}
    {L : Nat} (g : G) (hg : ok g) (hk : ∀ g, k g = none) (hn : ∃ bs, nx = some bs ∧ bs.length = L) :
    ∃ bs, (match guessC ok k with | none => nx | some v => v) = some bs ∧ bs.length = L := by
  have : guessC ok k = none := by
    unfold guessC
    rw [dif_neg (by intro ⟨r, g', _, h⟩; rw [hk] at h; cases h), if_pos ⟨g, hg, hk g⟩]
  rw [this]; exact hn

set_option hygiene false in
macro "kval" : tactic => `(tactic| (
  simp only [cont_eq]
  repeat' rw [if_pos (by first | omega | (simp; omega))]
  simp only [Bind.bind, Option.bind]
  rw [if_pos (by simp; omega)]))

set_option hygiene false in
macro "klen" : tactic => `(tactic| (
  simp only [] at hk
  split at hk
  · split at hk
    · simp at hk
    · split at hk
      · simp only [Option.some.injEq] at hk; subst hk; rfl
      · simp at hk
  · simp at hk))

set_option maxHeartbeats 4000000 in
theorem utf8single_len (c : char) (hw : char.wf c) :
    ∃ bs, «$utf8single» c = some bs ∧ bs.length = utf8Len c := by
  cases hw with
  | «%» hc =>
  rename_i n
  have hc : n ≤ 55295 ∨ (57344 ≤ n ∧ n ≤ 1114111) := by simp at hc; omega
  unfold «$utf8single»
  simp only [utf8Len]
  by_cases h0 : n < 128
  · simp only [h0, decide_true, ↓reduceIte, byte.«%».ok?]
    rw [if_pos (by simp; omega)]
    simp
  rw [if_neg (by simpa using h0), if_neg h0]
  by_cases h1 : n < 2048
  · rw [if_pos h1]
    refine pick_len (.«%» (192 + n / 64), .«%» (128 + n % 64)) ⟨bwf (by omega), bwf (by omega)⟩
      (r0 := [.«%» (192 + n / 64), .«%» (128 + n % 64)]) (by kval) (fun ⟨b1, b2⟩ r hk => by klen)
  rw [if_neg h1]
  refine pick_skip ((.«%» 0, .«%» 0) : byte × byte) ⟨bwf (by omega), bwf (by omega)⟩
    (fun ⟨b1, b2⟩ => by simp only []; rw [if_neg (by simp; omega)]) ?_
  by_cases h2 : n < 65536
  · rw [if_pos h2]
    refine pick_len (.«%» (224 + n / 4096), .«%» (128 + n / 64 % 64), .«%» (128 + n % 64))
      ⟨bwf (by omega), bwf (by omega), bwf (by omega)⟩
      (r0 := [.«%» (224 + n / 4096), .«%» (128 + n / 64 % 64), .«%» (128 + n % 64)]) (by kval)
      (fun ⟨b1, b2, b3⟩ r hk => by klen)
  rw [if_neg h2]
  refine pick_skip ((.«%» 0, .«%» 0, .«%» 0) : byte × byte × byte) ⟨bwf (by omega), bwf (by omega), bwf (by omega)⟩
    (fun ⟨b1, b2, b3⟩ => by simp only []; rw [if_neg (by simp; omega)]) ?_
  refine pick_len (.«%» (240 + n / 262144), .«%» (128 + n / 4096 % 64), .«%» (128 + n / 64 % 64), .«%» (128 + n % 64))
    ⟨bwf (by omega), bwf (by omega), bwf (by omega), bwf (by omega)⟩
    (r0 := [.«%» (240 + n / 262144), .«%» (128 + n / 4096 % 64), .«%» (128 + n / 64 % 64), .«%» (128 + n % 64)]) (by kval)
    (fun ⟨b1, b2, b3, b4⟩ r hk => by klen)

theorem mapM_len : ∀ (cs : List char), (∀ c ∈ cs, char.wf c) →
    ∃ bss, List.mapM «$utf8single» cs = some bss ∧ (bss.map List.length).sum = (cs.map utf8Len).sum
  | [], _ => ⟨[], rfl, rfl⟩
  | c :: cs, h => by
    obtain ⟨bs, e1, l1⟩ := utf8single_len c (h c (by simp))
    obtain ⟨bss, e2, l2⟩ := mapM_len cs (fun c hc => h c (by simp [hc]))
    refine ⟨bs :: bss, ?_, ?_⟩
    · simp [List.mapM_cons, e1, e2]
    · simp [l1, l2]

/-- 이름의 UTF-8 바이트 수(계산됨). 명세의 `$utf8` 결과 길이와 같다. -/
theorem utf8_len {cs : List char} (h : ∀ c ∈ cs, char.wf c) :
    ((«$utf8» cs) >>= fun v => some (List.length v)) = some (cs.map utf8Len).sum := by
  obtain ⟨bss, e, l⟩ := mapM_len cs h
  unfold «$utf8»
  simp only []
  simp [e, concat_eq, List.length_flatten, l]

end Jeongbon.Valid
