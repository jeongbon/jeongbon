import Jeongbon.Logic.WSof

/-!
# 스핀 락 부품 (무신뢰, design.md 8.9)

락 불변식 `ι`(위치 `y`, 뜻 `lockM y P tok`):
- 풀림(모든 바이트 0): 내용은 보호 자원(`P`를 만족하는 칸과 앎)과 열쇠 고스트 `tok`.
- 잠김(어떤 바이트가 0 아님): 내용은 비어 있다.
열쇠는 둘이 함께 유효할 수 없다(`¬ valid (tok ⊙ tok)`).

- `lock_acquire`: 0을 읽고 0 아닌 값을 쓰는 정확한 순차 일관 읽기-수정-쓰기(CAS 성공)는
  보호 자원과 열쇠를 가져온다. 읽은 값이 0이라는 것에서 풀림 쪽 뜻이 나온다(`read_val`).
- `lock_release`: 열쇠를 쥔 주인의 정확한 순차 일관 0 쓰기는 보호 자원과 열쇠를 돌려놓는다.
  열쇠를 쥐었으니 락은 잠김 쪽이고 내용이 비어 있다(읽지 않고 써도 된다).
둘 다 `stepW_exchange`와 `wsOf_swap`으로 스텝 의무를 낸다. 다른 불변식의 뜻은 건드리지 않는다.
-/

namespace Jeongbon.Catalog.SpinLock

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed Jeongbon.Logic Jeongbon.Logic.Conc RA

variable {G : Type} [RA G]

def lockM (y : ILoc) (P : SHeap → Know → Prop) (tok : G) : Meaning G := fun f h g k =>
  ((∀ i, inY y i → f i = 0) ∧ P h k ∧ g = tok) ∨
  ((∃ i, inY y i ∧ f i ≠ 0) ∧ h = RA.unit ∧ g = RA.unit ∧ k = fun _ => none)

/-- 앎 합치기: 자기 것을 먼저 -/
def mergeK (k1 k2 : Know) : Know := fun ι => match k1 ι with
  | some p => some p
  | none => k2 ι

theorem cell_src {h1 h2 : SHeap} {c : Nat × Nat} {q : Rat} {v : Nat} (h : (h1 ⊙ h2) c = .own q v) :
    (∃ q0, h1 c = .own q0 v) ∨ (∃ q0, h2 c = .own q0 v) := by
  change CellR.op (h1 c) (h2 c) = .own q v at h
  cases h1' : h1 c <;> cases h2' : h2 c <;> rw [h1', h2'] at h <;> simp only [CellR.op] at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl ⟨_, rfl⟩)
    | (cases h; exact .inr ⟨_, rfl⟩)
    | (split at h
       · cases h; rename_i hc; exact .inl ⟨_, by rw [hc.1]⟩
       · cases h)

theorem cell_left {h1 h2 : SHeap} {c : Nat × Nat} (hv : CellR.valid ((h1 ⊙ h2) c)) {q : Rat} {v : Nat}
    (h : h1 c = .own q v) : ∃ q', (h1 ⊙ h2) c = .own q' v := by
  change CellR.valid (CellR.op (h1 c) (h2 c)) at hv
  show ∃ q', CellR.op (h1 c) (h2 c) = .own q' v
  rw [h] at hv ⊢
  cases h2' : h2 c with
  | none => exact ⟨q, rfl⟩
  | bad => rw [h2'] at hv; simp [CellR.op, CellR.valid] at hv
  | own q2 v2 =>
    rw [h2'] at hv
    simp only [CellR.op] at hv ⊢
    split
    · exact ⟨_, rfl⟩
    · rename_i hn; simp only [hn, ↓reduceIte] at hv; exact hv.elim

theorem inY_range {y : ILoc} {b : Act} (hex : ExactSC y b) {i : Nat} (hi : inY y i) : i ∈ range b := by
  rw [hex.2, List.mem_range'_1]; exact hi

variable {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : Conc.World G}
  {yy : Actor × WAct} {e : Relaxed.Event} {K : Nat → Meaning G} {P : SHeap → Know → Prop} {tok : G}

/-- **락 획득** (CAS 0 → 0 아닌 값의 성공) -/
theorem lock_acquire (hs : SIw (WSof K) acts n rs W) (hA : StepA acts n t rs W yy e)
    (hsc : ScAt (upd acts n (some yy)) n)
    {ι c : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c)) (hkn : (rs (some t)).know ι = some (y, c))
    (hK : K ι = lockM y P tok)
    {b : Act} (hb : actAt (dataReg y.a) e = some b) (hex : ExactSC y b) (hrd : reading b)
    (hoff : offset b = y.off)
    (hr0 : ∀ i, inY y i → i - y.off < (read b).length ∧ (read b)[i - y.off]? = some 0)
    (hwv : ∀ i, inY y i → ∃ v, (write b)[i - y.off]? = some v)
    (hw1 : ∃ i, inY y i ∧ ∃ v, v ≠ 0 ∧ (write b)[i - y.off]? = some v)
    (hwr : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → writing x0 → a = y.a ∧ inY y k)
    (huniq : ∀ ι' y' c', W.reg ι' = some (y', c') → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι) :
    P (W.ri ι) (W.ki ι) ∧
    StepW (WSof K) acts n t rs W yy e none
      ⟨(rs (some t)).heap ⊙ W.ri ι, mergeK (rs (some t)).know (W.ki ι), (rs (some t)).ghost ⊙ tok⟩
      (W.swap ι RA.unit RA.unit fun _ => none) := by
  obtain ⟨f, hval, hKm⟩ := hs.ws ι y c hreg
  rw [hK] at hKm
  have hop : Opens rs W t e ι := ⟨y, c, b, hreg, hkn, hb, hrd, hex⟩
  obtain ⟨hP, hg⟩ : P (W.ri ι) (W.ki ι) ∧ W.gi ι = tok := by
   rcases hKm with ⟨-, hP, hg⟩ | ⟨⟨i, hi, hfi⟩, -⟩
   · exact ⟨hP, hg⟩
   · exfalso
     have hrv := read_val hsc hA.he hb hrd (hr0 i hi).1 (v := f i) (by
       have : offset b + (i - y.off) = i := by rw [hoff]; have := hi.1; omega
       rw [this]; exact hval i hi)
     rw [(hr0 i hi).2] at hrv; exact hfi (Option.some.inj hrv).symm
  refine ⟨hP, ?_⟩
  obtain ⟨i1, hi1, v1, hv1, hw1'⟩ := hw1
  have hwy : WritesY (upd acts n (some yy)) y n := by
    refine ⟨e, b, i1, hA.he, hb, ?_, inY_range hex hi1, hi1⟩
    intro h; rw [h] at hw1'; simp at hw1'
  let f' : Nat → Nat := fun i => ((write b)[i - y.off]?).getD 0
  have hf' : ∀ i, inY y i → (write b)[i - offset b]? = some (f' i) := by
    intro i hi
    obtain ⟨v, hv⟩ := hwv i hi
    simp only [f', hoff, hv, Option.getD_some]
  refine stepW_exchange hs hA hreg hkn hwr huniq (ri' := RA.unit) (gi' := RA.unit) (ki' := fun _ => none)
    ?hH ?hI ?hK ?hKI (fun hn => absurd hwy hn) (fun hn => absurd hop hn) ?hh ?hg ?hws
  case hH =>
    intro a k q v hq
    rcases cell_src hq with h1 | h1
    · exact .inl h1
    · exact .inr ⟨hop, h1⟩
  case hI =>
    intro a k q v hq; cases hq
  case hK =>
    intro ι' p hp
    simp only [mergeK] at hp
    split at hp
    · rename_i h1; cases hp; exact .inl h1
    · exact .inr ⟨hop, hp⟩
  case hKI => intro ι' p hp; cases hp
  case hh => rw [RA.op_unit]; exact Upd.refl _
  case hg => rw [RA.op_unit, hg]; exact Upd.refl _
  case hws =>
    refine wsOf_swap hs.ws hA.he hreg hwr huniq ⟨f', fun i hi => memIs_written hA.he hb (inY_range hex hi) (hf' i hi), ?_⟩
    rw [hK]
    refine .inr ⟨⟨i1, hi1, ?_⟩, rfl, rfl, rfl⟩
    simp only [f', hw1', Option.getD_some]; exact hv1

/-- **락 해제** (열쇠를 쥔 주인의 0 쓰기) -/
theorem lock_release (hs : SIw (WSof K) acts n rs W) (hA : StepA acts n t rs W yy e)
    {ι c : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c)) (hkn : (rs (some t)).know ι = some (y, c))
    (hK : K ι = lockM y P tok) (htok : ¬ RA.valid (tok ⊙ tok))
    {hR hrest : SHeap} {kR : Know} {g0 : G}
    (hheap : (rs (some t)).heap = hrest ⊙ hR) (hgh : (rs (some t)).ghost = tok ⊙ g0)
    (hP : P hR kR) (hkR : ∀ ι' p, kR ι' = some p → (rs (some t)).know ι' = some p)
    {b : Act} (hb : actAt (dataReg y.a) e = some b) (hex : ExactSC y b) (hnr : ¬ reading b)
    (hoff : offset b = y.off) (hylen : 0 < y.len)
    (hw0 : ∀ i, inY y i → (write b)[i - y.off]? = some 0)
    (hwr : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → writing x0 → a = y.a ∧ inY y k)
    (huniq : ∀ ι' y' c', W.reg ι' = some (y', c') → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι) :
    StepW (WSof K) acts n t rs W yy e none ⟨hrest, (rs (some t)).know, g0⟩ (W.swap ι hR tok kR) := by
  obtain ⟨f, -, hKm⟩ := hs.ws ι y c hreg
  rw [hK] at hKm
  rcases hKm with ⟨-, -, hg⟩ | ⟨-, hri, hgi, -⟩
  · exfalso
    have hv := (hs.compat [some t] [ι] (by simp) (by simp)).2
    simp only [List.map, RA.big, RA.op_unit, hgh, hg] at hv
    apply htok
    rw [RA.op_assoc, RA.op_comm g0 tok, ← RA.op_assoc] at hv
    exact RA.valid_op _ _ hv
  have hop : ¬ Opens rs W t e ι := by
    rintro ⟨y', c', b', hreg', -, hb', hrd', -⟩
    rw [hreg] at hreg'; cases hreg'
    rw [hb] at hb'; cases hb'
    exact hnr hrd'
  have hi0 : inY y y.off := ⟨Nat.le_refl _, by omega⟩
  have hwy : WritesY (upd acts n (some yy)) y n := by
    refine ⟨e, b, y.off, hA.he, hb, ?_, inY_range hex hi0, hi0⟩
    intro h; have := hw0 y.off hi0; rw [h] at this; simp at this
  have hvt : RA.valid (hrest ⊙ hR) := by have := compat2_h hs.compat (some t); rwa [hheap] at this
  refine stepW_exchange hs hA hreg hkn hwr huniq (ri' := hR) (gi' := tok) (ki' := kR)
    ?hH ?hI (fun ι' p hp => .inl hp) (fun ι' p hp => .inl (hkR ι' p hp)) (fun hn => absurd hwy hn)
    (fun _ c => by rw [hri]; rfl) ?hh ?hg ?hws
  case hH =>
    intro a k q v hq
    obtain ⟨q', hq'⟩ := cell_left (hvt (a, k)) hq
    exact .inl ⟨q', by rw [hheap]; exact hq'⟩
  case hI =>
    intro a k q v hq
    have hv' : CellR.valid ((hR ⊙ hrest) (a, k)) := by rw [RA.op_comm]; exact hvt (a, k)
    obtain ⟨q', hq'⟩ := cell_left hv' hq
    exact .inl ⟨q', by rw [hheap, RA.op_comm]; exact hq'⟩
  case hh => rw [hri, RA.op_unit, hheap]; exact Upd.refl _
  case hg => rw [hgi, RA.op_unit, hgh, RA.op_comm]; exact Upd.refl _
  case hws =>
    refine wsOf_swap hs.ws hA.he hreg hwr huniq ⟨fun _ => 0, fun i hi => memIs_written hA.he hb
      (inY_range hex hi) (by rw [hoff]; exact hw0 i hi), ?_⟩
    rw [hK]
    exact .inl ⟨fun _ _ => rfl, hP, rfl⟩

end Jeongbon.Catalog.SpinLock
