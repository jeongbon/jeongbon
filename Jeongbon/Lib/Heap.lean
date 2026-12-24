import Jeongbon.Lib.Mem

/-!
# 크기 등급 할당자의 불변식 (무신뢰, design.md 단계 6)

`AI H m S L`: 저장소 `S`에서 할당자가 건강하고, 지금 쓰이는 블록이 `L`(주소, 등급)이다.
빈 블록은 등급마다 메모리 안의 사슬이다. 쓰이는 블록과 빈 블록은 모두 서로 겹치지 않고 `[lo, TOP)` 안에 있다.
`L`은 목록이라 순서만 바꿔도 된다(`AI.perm`). 계약은 나머지 블록 `L0`을 매개변수로 두어 여러 `Vec`이 함께 산다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

/-- 할당자의 정적 자리: 등급별 머리 표 `fb`(4바이트씩), 끝 표시 `ta`, 블록이 시작되는 하한 `lo` -/
structure HL where
  fb : Nat
  ta : Nat
  lo : Nat
  h1 : ta + 4 ≤ fb
  h2 : fb + 128 ≤ lo

/-- 크기의 등급 -/
def cls (n : Nat) : Nat := if max n 8 - 1 = 0 then 0 else (max n 8 - 1).log2 + 1

theorem cls_ge (n : Nat) : 3 ≤ cls n := by
  unfold cls
  have h : max n 8 - 1 ≠ 0 := by omega
  rw [if_neg h]
  have : 2 ≤ (max n 8 - 1).log2 := (Nat.le_log2 h).mpr (by omega)
  omega

theorem le_cls (n : Nat) : n ≤ 2 ^ cls n := by
  unfold cls
  have h : max n 8 - 1 ≠ 0 := by omega
  rw [if_neg h]
  have := Nat.lt_log2_self (n := max n 8 - 1)
  omega

theorem cls_le {n : Nat} (hn : n ≤ 268435456) : cls n ≤ 28 := by
  unfold cls
  have h : max n 8 - 1 ≠ 0 := by omega
  rw [if_neg h]
  have : (max n 8 - 1).log2 < 28 := (Nat.log2_lt h).mpr (by omega)
  omega

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

variable {H : HL} {m : moduleinst} {S S' : store} {L : List (Nat × Nat)}

/-- 빈 블록의 사슬 -/
def Chain (m : moduleinst) (S : store) : Nat → List Nat → Prop
  | p, [] => p = 0
  | p, q :: l => p = q ∧ q ≠ 0 ∧ Chain m S (sld32 S m x0 q) l

theorem Chain.congr {l : List Nat} (h : ∀ q ∈ l, sld32 S' m x0 q = sld32 S m x0 q) :
    ∀ {p}, Chain m S p l → Chain m S' p l := by
  induction l with
  | nil => intro p hp; exact hp
  | cons q l ih =>
    intro p ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [h q (by simp)]
    exact ih (fun r hr => h r (by simp [hr])) h3

/-- 블록 (쓰이는 것과 빈 것) -/
def Blk (L : List (Nat × Nat)) (F : Nat → List Nat) (p c : Nat) : Prop := (p, c) ∈ L ∨ (c ≤ 28 ∧ p ∈ F c)

/-- 두 블록이 겹치지 않는다 -/
def Sep (p c p' c' : Nat) : Prop := p + 2 ^ c ≤ p' ∨ p' + 2 ^ c' ≤ p

theorem Sep.symm {p c p' c' : Nat} (h : Sep p c p' c') : Sep p' c' p c := Or.symm h

structure AIF (H : HL) (m : moduleinst) (S : store) (L : List (Nat × Nat)) (F : Nat → List Nat) : Prop where
  lo : H.lo ≤ mlen S m
  top : sld32 S m x0 H.ta ≤ mlen S m
  cap : mlen S m ≤ capB
  tlo : sld32 S m x0 H.ta = 0 ∨ H.lo ≤ sld32 S m x0 H.ta
  chain : ∀ c, 3 ≤ c → c ≤ 28 → Chain m S (sld32 S m x0 (H.fb + 4 * c)) (F c)
  rng : ∀ p c, Blk L F p c → H.lo ≤ p ∧ p + 2 ^ c ≤ sld32 S m x0 H.ta ∧ 3 ≤ c ∧ c ≤ 28
  /-- 블록은 제 크기에 맞춰 정렬된다 (새 쪽에서 떼면 64 KiB까지) -/
  al : ∀ p c, Blk L F p c → 2 ^ min c 16 ∣ p
  sepL : L.Pairwise fun a b => Sep a.1 a.2 b.1 b.2
  sepLF : ∀ p c p' c', (p, c) ∈ L → c' ≤ 28 → p' ∈ F c' → Sep p c p' c'
  sepF : ∀ c, c ≤ 28 → (F c).Pairwise fun a b => Sep a c b c
  sepFF : ∀ p c p' c', c ≤ 28 → c' ≤ 28 → c ≠ c' → p ∈ F c → p' ∈ F c' → Sep p c p' c'

def AI (H : HL) (m : moduleinst) (S : store) (L : List (Nat × Nat)) : Prop := ∃ F, AIF H m S L F

/-- 할당자가 쓰는 정적 자리 -/
def Meta (H : HL) (a : Nat) : Prop := (H.ta ≤ a ∧ a < H.ta + 4) ∨ (H.fb ≤ a ∧ a < H.fb + 128)

/-- 쓰이는 블록 안의 주소 -/
def InL (L : List (Nat × Nat)) (a : Nat) : Prop := ∃ b ∈ L, b.1 ≤ a ∧ a < b.1 + 2 ^ b.2

/-- 할당자가 건드리지 않는 주소: 정적 자리 밖의 낮은 주소와 쓰이는 블록 -/
def Kept (H : HL) (L : List (Nat × Nat)) (a : Nat) : Prop := ¬ Meta H a ∧ (a < H.lo ∨ InL L a)

theorem two_le {c : Nat} (h : 3 ≤ c) : 8 ≤ 2 ^ c := Nat.pow_le_pow_right (n := 2) (by decide) h
theorem two_ub {c : Nat} (h : c ≤ 28) : 2 ^ c ≤ 268435456 := Nat.pow_le_pow_right (n := 2) (by decide) h

theorem AI.perm {L' : List (Nat × Nat)} (h : AI H m S L) (hp : L.Perm L') : AI H m S L' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F, h.lo, h.top, h.cap, h.tlo, h.chain, fun p c hb => h.rng p c (hb.imp_left hp.mem_iff.mpr), fun p c hb => h.al p c (hb.imp_left hp.mem_iff.mpr), ?_,
    fun p c p' c' hb => h.sepLF p c p' c' (hp.mem_iff.mpr hb), h.sepF, h.sepFF⟩
  exact (hp.pairwise_iff (fun h => Sep.symm h)).mp h.sepL

/-- 할당자의 자리와 빈 블록이 그대로면 불변식이 유지된다 -/
theorem AIF.congr {F : Nat → List Nat} (h : AIF H m S L F) (hl : mlen S m ≤ mlen S' m) (hc : mlen S m ≤ capB → mlen S' m ≤ capB)
    (ht : sld32 S' m x0 H.ta = sld32 S m x0 H.ta)
    (hf : ∀ c, 3 ≤ c → c ≤ 28 → sld32 S' m x0 (H.fb + 4 * c) = sld32 S m x0 (H.fb + 4 * c))
    (hq : ∀ c q, 3 ≤ c → c ≤ 28 → q ∈ F c → sld32 S' m x0 q = sld32 S m x0 q) : AIF H m S' L F where
  lo := Nat.le_trans h.lo hl
  top := by rw [ht]; exact Nat.le_trans h.top hl
  cap := hc h.cap
  tlo := by rw [ht]; exact h.tlo
  chain c h3 h28 := by rw [hf c h3 h28]; exact (h.chain c h3 h28).congr fun q hq' => hq c q h3 h28 hq'
  rng p c hb := by rw [ht]; exact h.rng p c hb
  al := h.al
  sepL := h.sepL
  sepLF := h.sepLF
  sepF := h.sepF
  sepFF := h.sepFF

/-- 낮은 주소(정적 자리 밖)나 쓰이는 블록에만 쓴 변화는 할당자를 깨지 않는다 -/
theorem AI.eff {P : Nat → Prop} (h : AI H m S L) (e : Eff m S S' P)
    (hp : ∀ a, (Meta H a ∨ (H.lo ≤ a ∧ ¬ InL L a)) → P a) : AI H m S' L := by
  obtain ⟨F, h⟩ := h
  have := H.h1; have := H.h2; have := h.lo
  refine ⟨F, h.congr e.len e.cap (e.ld _ (by omega) fun j hj => hp _ (.inl (by unfold Meta; omega)))
    (fun c h3 h28 => e.ld _ (by omega) fun j hj => hp _ (.inl (by unfold Meta; omega))) fun c q h3 h28 hq => ?_⟩
  obtain ⟨r1, r2, -, -⟩ := h.rng q c (.inr ⟨h28, hq⟩)
  have := two_le h3; have := h.top
  refine e.ld _ (by omega) fun j hj => hp _ (.inr ⟨by omega, ?_⟩)
  rintro ⟨b, hb, h5, h6⟩
  have := h.sepLF b.1 b.2 q c hb h28 hq
  unfold Sep at this; omega

theorem AI.nonzero {p c : Nat} (h : AI H m S L) (hb : (p, c) ∈ L) :
    H.lo ≤ p ∧ p + 2 ^ c ≤ mlen S m ∧ p + 2 ^ c ≤ capB ∧ 3 ≤ c ∧ c ≤ 28 := by
  obtain ⟨F, h⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := h.rng p c (.inl hb)
  have := h.top; have := h.cap
  exact ⟨h1, by omega, by omega, h3, h4⟩

theorem AI.al {p c : Nat} (h : AI H m S L) (hb : (p, c) ∈ L) : 2 ^ min c 16 ∣ p := by
  obtain ⟨F, h⟩ := h; exact h.al p c (.inl hb)

theorem AI.al8 {p c : Nat} (h : AI H m S L) (hb : (p, c) ∈ L) : 8 ∣ p :=
  Nat.dvd_trans (Nat.pow_dvd_pow (m := 3) 2 (by have := h.nonzero hb; omega)) (h.al hb)

theorem AI.sep {p c : Nat} (h : AI H m S ((p, c) :: L)) {a : Nat} (ha : InL L a) : a < p ∨ p + 2 ^ c ≤ a := by
  obtain ⟨F, h⟩ := h
  obtain ⟨b, hb, h1, h2⟩ := ha
  have := (List.pairwise_cons.mp h.sepL).1 b hb
  unfold Sep at this; simp only at this; omega

/-- 등급 `c`의 머리 자리 -/
abbrev slot (H : HL) (c : Nat) : Nat := H.fb + 4 * c

/-- 빈 블록 하나를 꺼낸다 -/
theorem AI.pop {c : Nat} (h : AI H m S L) (h3 : 3 ≤ c) (h28 : c ≤ 28) (hne : sld32 S m x0 (slot H c) ≠ 0)
    (e : Eff m S S' (fun a => a < slot H c ∨ slot H c + 4 ≤ a))
    (hv : sld32 S' m x0 (slot H c) = sld32 S m x0 (sld32 S m x0 (slot H c))) :
    AI H m S' ((sld32 S m x0 (slot H c), c) :: L) := by
  obtain ⟨F, h⟩ := h
  have := H.h1; have := H.h2; have := h.lo; have := h.top
  have hc := h.chain c h3 h28
  generalize hp : sld32 S m x0 (slot H c) = p at *
  cases hF : F c with
  | nil => rw [hF] at hc; exact absurd hc hne
  | cons q rest =>
    rw [hF] at hc
    obtain ⟨rfl, -, hc⟩ := hc
    have hb : ∀ p' c', c' ≤ 28 → p' ∈ (if c' = c then rest else F c') → p' ∈ F c' := by
      intro p' c' _ hq
      by_cases hcc : c' = c
      · subst hcc; rw [if_pos rfl] at hq; rw [hF]; exact List.mem_cons_of_mem _ hq
      · rwa [if_neg hcc] at hq
    have hpF : p ∈ F c := by rw [hF]; simp
    have ht : sld32 S' m x0 H.ta = sld32 S m x0 H.ta := e.ld _ (by omega) fun j hj => .inl (by unfold slot; omega)
    have hw : ∀ c' q, 3 ≤ c' → c' ≤ 28 → q ∈ F c' → sld32 S' m x0 q = sld32 S m x0 q := by
      intro c' q h3' h28' hq
      obtain ⟨r1, r2, -, -⟩ := h.rng q c' (.inr ⟨h28', hq⟩)
      have := two_le h3'
      exact e.ld _ (by omega) fun j hj => .inr (by unfold slot; omega)
    have hpw := h.sepF c h28
    rw [hF, List.pairwise_cons] at hpw
    refine ⟨fun c' => if c' = c then rest else F c', Nat.le_trans h.lo e.len, by rw [ht]; exact Nat.le_trans h.top e.len,
      e.cap h.cap, by rw [ht]; exact h.tlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c' h3' h28'
      by_cases hcc : c' = c
      · subst hcc
        simp only [if_true]
        rw [show H.fb + 4 * c' = slot H c' from rfl, hv]
        exact hc.congr fun q hq => hw c' q h3 h28 (by rw [hF]; exact List.mem_cons_of_mem _ hq)
      · simp only [hcc, if_false]
        rw [e.ld _ (by omega) fun j hj => by unfold slot; omega]
        exact (h.chain c' h3' h28').congr fun q hq => hw c' q h3' h28' hq
    · intro p' c' hb'
      rw [ht]
      refine h.rng p' c' ?_
      rcases hb' with hb' | ⟨h1, h2⟩
      · rcases List.mem_cons.mp hb' with hb' | hb'
        · cases hb'; exact .inr ⟨h28, hpF⟩
        · exact .inl hb'
      · exact .inr ⟨h1, hb p' c' h1 h2⟩
    · intro p' c' hb'
      refine h.al p' c' ?_
      rcases hb' with hb' | ⟨h1, h2⟩
      · rcases List.mem_cons.mp hb' with hb' | hb'
        · cases hb'; exact .inr ⟨h28, hpF⟩
        · exact .inl hb'
      · exact .inr ⟨h1, hb p' c' h1 h2⟩
    · refine List.pairwise_cons.mpr ⟨fun b hb' => ?_, h.sepL⟩
      exact (h.sepLF b.1 b.2 p c hb' h28 hpF).symm
    · intro p1 c1 p' c' h1 h2 h5
      rcases List.mem_cons.mp h1 with h1 | h1
      · cases h1
        by_cases hcc : c' = c
        · subst hcc; simp only [if_true] at h5; exact hpw.1 p' h5
        · simp only [hcc, if_false] at h5; exact h.sepFF p c p' c' h28 h2 (Ne.symm hcc) hpF h5
      · exact h.sepLF p1 c1 p' c' h1 h2 (hb p' c' h2 h5)
    · intro c' h1
      by_cases hcc : c' = c
      · subst hcc; simp only [if_true]; exact hpw.2
      · simp only [hcc, if_false]; exact h.sepF c' h1
    · intro p1 c1 p2 c2 h1 h2 h5 h6 h7
      exact h.sepFF p1 c1 p2 c2 h1 h2 h5 (hb _ _ h1 h6) (hb _ _ h2 h7)

/-- 끝에서 새 블록을 떼어 낸다 -/
theorem AI.bump {p c : Nat} (h : AI H m S L) (h3 : 3 ≤ c) (h28 : c ≤ 28)
    (e : Eff m S S' (fun a => a < H.ta ∨ H.ta + 4 ≤ a)) (hv : sld32 S' m x0 H.ta = p + 2 ^ c)
    (hlo : H.lo ≤ p) (ht : sld32 S m x0 H.ta ≤ p) (hl : p + 2 ^ c ≤ mlen S' m) (hal : 2 ^ min c 16 ∣ p) :
    AI H m S' ((p, c) :: L) := by
  have := two_le h3
  obtain ⟨F, h⟩ := h
  have := H.h1; have := H.h2; have := h.lo; have := h.top
  refine ⟨F, Nat.le_trans h.lo e.len, by rw [hv]; exact hl, e.cap h.cap, by rw [hv]; exact .inr (by omega), ?_, ?_, ?_, ?_, ?_, h.sepF, h.sepFF⟩
  · intro c' h3' h28'
    rw [e.ld _ (by omega) fun j hj => by omega]
    refine (h.chain c' h3' h28').congr fun q hq => ?_
    obtain ⟨r1, r2, -, -⟩ := h.rng q c' (.inr ⟨h28', hq⟩)
    have := two_le h3'
    exact e.ld _ (by omega) fun j hj => .inr (by omega)
  · intro p' c' hb'
    rw [hv]
    rcases hb' with hb' | hb'
    · rcases List.mem_cons.mp hb' with hb' | hb'
      · cases hb'; exact ⟨hlo, Nat.le_refl _, h3, h28⟩
      · obtain ⟨r1, r2, r3, r4⟩ := h.rng p' c' (.inl hb'); exact ⟨r1, by omega, r3, r4⟩
    · obtain ⟨r1, r2, r3, r4⟩ := h.rng p' c' (.inr hb'); exact ⟨r1, by omega, r3, r4⟩
  · intro p' c' hb'
    rcases hb' with hb' | hb'
    · rcases List.mem_cons.mp hb' with hb' | hb'
      · cases hb'; exact hal
      · exact h.al p' c' (.inl hb')
    · exact h.al p' c' (.inr hb')
  · refine List.pairwise_cons.mpr ⟨fun b hb' => ?_, h.sepL⟩
    obtain ⟨r1, r2, r3, r4⟩ := h.rng b.1 b.2 (.inl hb')
    exact .inr (by simp only; omega)
  · intro p1 c1 p' c' h1 h2 h5
    rcases List.mem_cons.mp h1 with h1 | h1
    · cases h1
      obtain ⟨r1, r2, r3, r4⟩ := h.rng p' c' (.inr ⟨h2, h5⟩)
      exact .inr (by omega)
    · exact h.sepLF p1 c1 p' c' h1 h2 h5

/-- 블록 하나를 돌려준다 -/
theorem AI.push {p c : Nat} (h : AI H m S ((p, c) :: L))
    (e : Eff m S S' (fun a => (a < slot H c ∨ slot H c + 4 ≤ a) ∧ (a < p ∨ p + 4 ≤ a)))
    (hv : sld32 S' m x0 (slot H c) = p) (hw : sld32 S' m x0 p = sld32 S m x0 (slot H c)) : AI H m S' L := by
  obtain ⟨F, h⟩ := h
  have := H.h1; have := H.h2; have := h.lo; have := h.top
  obtain ⟨q1, q2, h3, h28⟩ := h.rng p c (.inl (by simp))
  have hp8 := two_le h3
  have hsl := List.pairwise_cons.mp h.sepL
  have ht : sld32 S' m x0 H.ta = sld32 S m x0 H.ta := e.ld _ (by omega) fun j hj => by unfold slot; omega
  have hsp : ∀ p' c', c' ≤ 28 → p' ∈ F c' → Sep p c p' c' := fun p' c' h1 h2 => h.sepLF p c p' c' (by simp) h1 h2
  have hw' : ∀ c' q, 3 ≤ c' → c' ≤ 28 → q ∈ F c' → sld32 S' m x0 q = sld32 S m x0 q := by
    intro c' q h3' h28' hq
    obtain ⟨r1, r2, -, -⟩ := h.rng q c' (.inr ⟨h28', hq⟩)
    have := two_le h3'
    have hs := hsp q c' h28' hq
    unfold Sep at hs
    exact e.ld _ (by omega) fun j hj => by unfold slot; omega
  have hm' : ∀ p' c', c' ≤ 28 → p' ∈ (if c' = c then p :: F c else F c') → (p' = p ∧ c' = c) ∨ p' ∈ F c' := by
    intro p' c' _ hq
    by_cases hcc : c' = c
    · subst hcc; rw [if_pos rfl] at hq; rcases List.mem_cons.mp hq with hq | hq
      · exact .inl ⟨hq, rfl⟩
      · exact .inr hq
    · rw [if_neg hcc] at hq; exact .inr hq
  refine ⟨fun c' => if c' = c then p :: F c else F c', Nat.le_trans h.lo e.len, by rw [ht]; exact Nat.le_trans h.top e.len,
    e.cap h.cap, by rw [ht]; exact h.tlo, ?_, ?_, ?_, hsl.2, ?_, ?_, ?_⟩
  · intro c' h3' h28'
    by_cases hcc : c' = c
    · subst hcc
      simp only [if_true]
      rw [show H.fb + 4 * c' = slot H c' from rfl, hv]
      refine ⟨rfl, by omega, ?_⟩
      rw [hw]
      exact (h.chain c' h3 h28).congr fun q hq => hw' c' q h3 h28 hq
    · simp only [hcc, if_false]
      rw [e.ld _ (by omega) fun j hj => by unfold slot; omega]
      exact (h.chain c' h3' h28').congr fun q hq => hw' c' q h3' h28' hq
  · intro p' c' hb'
    rw [ht]
    refine h.rng p' c' ?_
    rcases hb' with hb' | ⟨h1, h2⟩
    · exact .inl (List.mem_cons_of_mem _ hb')
    · rcases hm' p' c' h1 h2 with ⟨rfl, rfl⟩ | h2
      · exact .inl (by simp)
      · exact .inr ⟨h1, h2⟩
  · intro p' c' hb'
    refine h.al p' c' ?_
    rcases hb' with hb' | ⟨h1, h2⟩
    · exact .inl (List.mem_cons_of_mem _ hb')
    · rcases hm' p' c' h1 h2 with ⟨rfl, rfl⟩ | h2
      · exact .inl (by simp)
      · exact .inr ⟨h1, h2⟩
  · intro p1 c1 p' c' h1 h2 h5
    rcases hm' p' c' h2 h5 with ⟨rfl, rfl⟩ | h5
    · exact (hsl.1 (p1, c1) h1).symm
    · exact h.sepLF p1 c1 p' c' (List.mem_cons_of_mem _ h1) h2 h5
  · intro c' h1
    by_cases hcc : c' = c
    · subst hcc; simp only [if_true]
      exact List.pairwise_cons.mpr ⟨fun q hq => hsp q c' h1 hq, h.sepF c' h1⟩
    · simp only [hcc, if_false]; exact h.sepF c' h1
  · intro p1 c1 p2 c2 h1 h2 h5 h6 h7
    rcases hm' p1 c1 h1 h6 with ⟨rfl, rfl⟩ | k6 <;> rcases hm' p2 c2 h2 h7 with ⟨rfl, rfl⟩ | k7
    · exact absurd rfl h5
    · exact hsp p2 c2 h2 k7
    · exact (hsp p1 c1 h1 k6).symm
    · exact h.sepFF p1 c1 p2 c2 h1 h2 h5 k6 k7

/-- 처음 상태: 머리와 끝 표시가 모두 0이면 건강하다 -/
theorem AI.init (hl : H.lo ≤ mlen S m) (hc : mlen S m ≤ capB) (ht : sld32 S m x0 H.ta = 0)
    (hf : ∀ c, 3 ≤ c → c ≤ 28 → sld32 S m x0 (H.fb + 4 * c) = 0) : AI H m S [] := by
  refine ⟨fun _ => [], hl, by omega, hc, .inl ht, fun c h3 h28 => hf c h3 h28, ?_, ?_, .nil, ?_, fun _ _ => .nil, ?_⟩
  · rintro p c (h | ⟨-, h⟩) <;> simp at h
  · rintro p c (h | ⟨-, h⟩) <;> simp at h
  · intro p c p' c' h; simp at h
  · intro p c p' c' _ _ _ h; simp at h

end
end Jeongbon.Lib
