import Jeongbon.Logic.Quiet

/-!
# 불변식 위치를 읽기만 하는 스텝 (무신뢰, design.md 8.7)

`memory.atomic.wait`의 스텝은 IL 스텝이 아니라 동작을 바로 낸다: 길이 읽기, 순차 일관 읽기, 큐에 들기. 아는 불변식의 위치면
레이스가 없고, 읽은 값은 지금 값이며, 아무 자원도 바뀌지 않는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA

section
set_option linter.unusedSectionVars false

variable {G : Type} [RA G] {K : Nat → Meaning G}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event} {y : ILoc} {bs : List byte}

/-- 길이와 위치 `y`를 읽고, 나머지는 큐 동작이다 -/
def RdA (acts : List Act) (y : ILoc) (bs : List byte) : Prop :=
  ∃ ma v q, acts = lenRd ma v :: .RD .SEQCST (dataLoc y.a y.off) (bsv bs) false :: q ∧ ∀ x ∈ q, isQueue x = true

theorem rda_mem (h : RdA yy.2.mem y bs) (he : trace (upd acts n (some yy)) n = some e) {r : Reg} {x : Act} (hx : actAt r e = some x) :
    (∃ ma v, x = lenRd ma v) ∨ (x = .RD .SEQCST (dataLoc y.a y.off) (bsv bs) false ∧ r = dataReg y.a) := by
  obtain ⟨ma, v, q, h1, h2⟩ := h
  obtain ⟨g1, g2, g3⟩ := actAt_spec hx
  rw [trace_acts he, h1] at g1
  simp only [List.mem_cons] at g1
  rcases g1 with rfl | rfl | g1
  · exact .inl ⟨_, _, rfl⟩
  · refine .inr ⟨rfl, ?_⟩
    simp only [loc?, Option.map_some, Option.some.injEq] at g3; exact g3.symm
  · rw [h2 _ g1] at g2; cases g2

theorem rda_at (h : RdA yy.2.mem y bs) (he : trace (upd acts n (some yy)) n = some e) :
    actAt (dataReg y.a) e = some (.RD .SEQCST (dataLoc y.a y.off) (bsv bs) false) := by
  obtain ⟨ma, v, q, h1, -⟩ := h
  unfold actAt
  rw [trace_acts he, h1, List.find?_cons_of_neg (by simp [lenRd, loc?, lenLoc, dataReg]), List.find?_cons_of_pos (by simp [loc?, dataLoc, dataReg, isQueue])]

theorem rda_dat (h : RdA yy.2.mem y bs) (he : trace (upd acts n (some yy)) n = some e) {a : Nat} {x : Act} (hx : actAt (dataReg a) e = some x) :
    a = y.a ∧ x = .RD .SEQCST (dataLoc y.a y.off) (bsv bs) false := by
  rcases rda_mem h he hx with ⟨ma, v, rfl⟩ | ⟨h1, h2⟩
  · have := (actAt_spec hx).2.2; simp [lenRd, loc?, lenLoc, dataReg] at this
  · exact ⟨by simpa [dataReg] using h2, h1⟩

theorem rd_range (hl : bs.length = y.len) : range (.RD .SEQCST (dataLoc y.a y.off) (bsv bs) false) = List.range' y.off y.len := by
  simp [range, loc?, dataLoc, Relaxed.read, Relaxed.write, bsv, StoreVal.elems, hl]

theorem rda_nw (h : RdA yy.2.mem y bs) (he : trace (upd acts n (some yy)) n = some e) {a k : Nat} :
    ¬ WritesAt (upd acts n (some yy)) (dataReg a) k n := by
  rintro ⟨e', he', x, hx, hw, -⟩
  rw [he] at he'; cases he'
  obtain ⟨-, rfl⟩ := rda_dat h he hx
  exact hw rfl

/-- **읽기만 하는 스텝** -/
theorem read_step {B : store} (hs : SIw (WSof K) acts n rs W) (hLC : LenC acts n B) (hD : DatC acts n B) (ho : owner yy.1 yy.2 = some t)
    (h : RdA yy.2.mem y bs) (hl : bs.length = y.len) (hpos : 0 < y.len) {ι c : Nat} (hreg : W.reg ι = some (y, c))
    (hkn : (rs (some t)).know ι = some (y, c)) :
    NoRaceAt (upd acts n (some yy)) n ∧ SIw (WSof K) (upd acts n (some yy)) (n + 1) rs W ∧
      LenC (upd acts n (some yy)) (n + 1) B ∧ DatC (upd acts n (some yy)) (n + 1) B ∧
      (∀ a k v, MemIs acts n a k v → MemIs (upd acts n (some yy)) (n + 1) a k v) ∧
      (ScAt (upd acts n (some yy)) n → ∃ f0, ValY acts n y f0 ∧ K ι f0 (W.ri ι) (W.gi ι) (W.ki ι) ∧
        ∀ i, i < y.len → (bs[i]?).map byteVal = some (f0 (y.off + i))) := by
  obtain ⟨e, he, -⟩ := trace_new (acts := acts) (n := n) (yy := yy)
  have hrg := rd_range (y := y) hl
  have hex : ExactSC y (.RD .SEQCST (dataLoc y.a y.off) (bsv bs) false) := ⟨rfl, hrg⟩
  have hop : ∀ ι', Opens rs W t e ι' ∨ Tch (upd acts n (some yy)) n W W ι' → Opens rs W t e ι' := by
    rintro ι' (h1 | ⟨y', c', h1, h2 | h2⟩)
    · exact h1
    · obtain ⟨e', x', k, he', hx', hw, -⟩ := h2
      rw [he] at he'; cases he'
      obtain ⟨-, rfl⟩ := rda_dat h he hx'
      exact absurd rfl hw
    · rw [h1] at h2; cases h2
  have hnt : ∀ ι', ¬ Tch (upd acts n (some yy)) n W W ι' := by
    rintro ι' ⟨y', c', h1, h2 | h2⟩
    · obtain ⟨e', x', k, he', hx', hw, -⟩ := h2
      rw [he] at he'; cases he'
      obtain ⟨-, rfl⟩ := rda_dat h he hx'
      exact hw rfl
    · rw [h1] at h2; cases h2
  have hA : StepA acts n t rs W yy e := by
    refine ⟨ho, he, fun a x0 k h1 _ _ => ?_, fun r b hb hi => ?_, fun z hz => ?_⟩
    · obtain ⟨rfl, rfl⟩ := rda_dat h he h1
      exact .inr (.inl ⟨ι, y, c, hreg, hkn, rfl, hex⟩)
    · rcases rda_mem h he hb with ⟨_, _, rfl⟩ | ⟨rfl, -⟩ <;> simp [lenRd, ord?] at hi
    · obtain ⟨ma, v, q, h1, h2⟩ := h
      rw [h1] at hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact lenOk_lenRd _ _
      · exact lenOk_dataLoc rfl
      · exact lenOk_queue (h2 _ hz)
  have hkeep : ∀ a k v, MemIs acts n a k v → MemIs (upd acts n (some yy)) (n + 1) a k v := fun a k v hm => memIs_keep hm (rda_nw h he)
  have hself : setR rs (some t) (rs (some t)) = rs := by funext v; simp only [setR]; split <;> simp_all
  have hW : StepW (WSof K) acts n t rs W yy e none (rs (some t)) W := by
    refine StepW.mk hA.ho hA.he hA.acc hA.fresh hA.len (fun a k M hM hO => .inr ⟨M, hM, fun ι' hι => hop ι' (hO ι' hι), Rat.le_refl⟩)
      (fun _ _ h => .inl h) (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun ι _ => ⟨fun a k q v hq => ⟨q, hq, Rat.le_refl⟩, fun _ _ h => h⟩) (fun ι' ht => absurd ht (hnt ι'))
      (fun ι' y' c' hr k hin => ⟨(hs.excl ι' y' c' hr k hin).1 _, (hs.excl ι' y' c' hr k hin).2⟩)
      (by rw [hself]; exact hs.compat) (fun a k q v hq => hkeep a k v (hs.agree _ a k q v hq)) (fun ι' ht => absurd ht (hnt ι'))
      (wsOf_keep hs.ws he fun ι' y' c' _ x0 k hx _ hw => ?_)
    obtain ⟨-, rfl⟩ := rda_dat h he hx
    exact absurd rfl hw
  refine ⟨siw_race hs hA, by have := (siw_step hs hW).2; rwa [hself] at this, lenC_step hLC he (fun _ => rfl) (fun a x hx => ?_),
    datC_step hD he (fun _ => rfl) (fun a x hx k hk => ?_), hkeep, fun hsc => ?_⟩
  · rcases rda_mem h he hx with ⟨_, _, rfl⟩ | ⟨rfl, -⟩ <;> rfl
  · obtain ⟨rfl, rfl⟩ := rda_dat h he hx
    rw [hrg, List.mem_range'_1] at hk
    obtain ⟨j, hj, eW, heW, xW, hxW, -, hkW⟩ := hs.inited ι y c hreg k ⟨hk.1, hk.2⟩
    exact hD j eW y.a xW hj heW hxW _ hkW
  · obtain ⟨f0, hval, hK0⟩ := hs.ws ι y c hreg
    refine ⟨f0, hval, hK0, fun i hi => ?_⟩
    have hrd : read (.RD .SEQCST (dataLoc y.a y.off) (bsv bs) false) = bs.map byteVal := rfl
    have h1 := read_val hsc he (rda_at h he) (by intro h; rw [hrd] at h; have := congrArg List.length h; rw [List.length_map, List.length_nil] at this; omega) (p := i)
      (by rw [hrd]; simp; omega) (v := f0 (y.off + i)) (hval _ ⟨by simp [offset, loc?, dataLoc], by simp [offset, loc?, dataLoc]; exact hi⟩)
    rw [hrd, List.getElem?_map] at h1; exact h1

end
end Jeongbon.Logic.Conc
