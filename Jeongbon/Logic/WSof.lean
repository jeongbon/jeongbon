import Jeongbon.Logic.Exchange

/-!
# 불변식별 뜻으로 세운 세계 해석 (무신뢰, design.md 8.6·8.9)

세계 해석 `WS`는 부품마다 따로 증명할 수 있어야 한다. 그래서 이름마다 뜻 `K ι`를 붙인다.
뜻은 위치 `y`의 현재 바이트 값(`f`)과 불변식의 내용(칸, 고스트, 앎)에 대한 술어다.

- `ValY acts n y f`: `y`의 바이트마다 현재 값이 `f k`다.
- `WSof K`: 등록된 불변식마다 어떤 `f`로 `ValY`와 뜻이 선다.
- `wsOf_swap`: 한 불변식 `ι`의 위치 안에만 쓰고 그 내용만 바꾸는 스텝은 다른 불변식의 뜻을 그대로 둔다.
  부품은 자기 `ι`의 새 뜻만 보이면 된다.
- `wsOf_keep`: 불변식 위치에 쓰지 않고 세계를 바꾸지 않는 스텝은 세계 해석을 그대로 둔다.
- `read_val`: 순차 일관 스텝의 읽기 값은 현재 바이트 값이다. `memIs_written`: 쓴 값이 현재 값이 된다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA

/-- 불변식의 뜻: 위치 바이트 값, 내용 칸, 내용 고스트, 내용 앎에 대한 술어 -/
abbrev Meaning (G : Type) := (Nat → Nat) → SHeap → G → Know → Prop

def ValY (acts : Nat → Option (Actor × WAct)) (n : Nat) (y : ILoc) (f : Nat → Nat) : Prop :=
  ∀ k, inY y k → MemIs acts n y.a k (f k)

/-- 이름마다 붙은 뜻으로 세운 세계 해석 -/
def WSof {G : Type} (K : Nat → Meaning G) (acts : Nat → Option (Actor × WAct)) (n : Nat) (W : World G) :
    Prop :=
  ∀ ι y c, W.reg ι = some (y, c) → ∃ f, ValY acts n y f ∧ K ι f (W.ri ι) (W.gi ι) (W.ki ι)

section

variable {acts : Nat → Option (Actor × WAct)} {n : Nat} {yy : Actor × WAct} {e : Relaxed.Event}

/-- 바이트의 마지막 쓰기는 하나다 -/
theorem lastWriter_uniq {r : Reg} {k i j j' : Nat} (h : LastWriter acts r k i j) (h' : LastWriter acts r k i j') :
    j = j' := by
  obtain ⟨hj, hw, hl⟩ := h
  obtain ⟨hj', hw', hl'⟩ := h'
  rcases Nat.lt_trichotomy j j' with c | c | c
  · exact absurd hw' (hl j' c hj')
  · exact c
  · exact absurd hw (hl' j c hj)

/-- 순차 일관 스텝의 읽기 값은 현재 바이트 값이다 -/
theorem read_val (hsc : ScAt (upd acts n (some yy)) n) (he : trace (upd acts n (some yy)) n = some e)
    {a : Nat} {b : Act} (hb : actAt (dataReg a) e = some b) (hr : reading b) {p : Nat}
    (hp : p < (read b).length) {v : Nat} (hm : MemIs acts n a (offset b + p) v) : (read b)[p]? = some v := by
  obtain ⟨j, eW, hok, hW, aR, aW, haR, haW, j', v', hrv, hwv, hk1, hk2⟩ := hsc e (dataReg a) b he hb hr p hp
  rw [hb] at haR; cases haR
  have hlw := hok.2 (by simp [LenRd, dataReg])
  obtain ⟨j0, e0, x0, hlw0, he0, hx0, hv0⟩ := hm
  have hlw' : LastWriter acts (dataReg a) (offset b + p) n j := by
    obtain ⟨hjn, hwj, hl⟩ := hlw
    refine ⟨hjn, (writesAt_upd_lt hjn).mp hwj, fun j2 h1 h2 hw2 => hl j2 h1 h2 ((writesAt_upd_lt h2).mpr hw2)⟩
  have := lastWriter_uniq hlw' hlw0
  subst this
  rw [trace_upd_lt hlw'.1, he0] at hW; cases hW
  obtain rfl : x0 = aW := Option.some.inj (hx0.symm.trans haW)
  have : offset b + p - offset x0 = j' := by omega
  rw [this, hwv] at hv0; cases hv0
  exact hrv

/-- 새 스텝이 쓴 값이 현재 바이트 값이 된다 -/
theorem memIs_written (he : trace (upd acts n (some yy)) n = some e) {a k v : Nat} {x : Act}
    (hx : actAt (dataReg a) e = some x) (hk : k ∈ range x) (hv : (write x)[k - offset x]? = some v) :
    MemIs (upd acts n (some yy)) (n + 1) a k v := by
  have hw : writing x := by
    intro h; rw [h] at hv; simp at hv
  exact ⟨n, e, x, ⟨by omega, ⟨e, he, x, hx, hw, hk⟩, fun j' h1 h2 => by omega⟩, he, hx, hv⟩

end

section

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event} {K : Nat → Meaning G}

/-- 한 불변식의 위치 안에만 쓰고 그 내용만 바꾸면, 다른 불변식의 뜻은 그대로다 -/
theorem wsOf_swap (hws : WSof K acts n W) (he : trace (upd acts n (some yy)) n = some e)
    {ι c : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c))
    (hwr : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → writing x0 → a = y.a ∧ inY y k)
    (huniq : ∀ ι' y' c', W.reg ι' = some (y', c') → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι)
    {ri' : SHeap} {gi' : G} {ki' : Know}
    (hnew : ∃ f, ValY (upd acts n (some yy)) (n + 1) y f ∧ K ι f ri' gi' ki') :
    WSof K (upd acts n (some yy)) (n + 1) (W.swap ι ri' gi' ki') := by
  intro ι' y' c' hreg'
  change W.reg ι' = some (y', c') at hreg'
  by_cases hι : ι' = ι
  · subst hι
    rw [hreg] at hreg'; cases hreg'
    simpa [World.swap, upd] using hnew
  · obtain ⟨f, hval, hK⟩ := hws ι' y' c' hreg'
    refine ⟨f, fun k hk => ?_, by simpa [World.swap, upd, hι] using hK⟩
    apply memIs_keep (hval k hk)
    rintro ⟨e', he', x', hx', hw, hkx⟩
    rw [he] at he'; cases he'
    obtain ⟨ha, hin⟩ := hwr _ x' k hx' hkx hw
    exact hι (huniq ι' y' c' hreg' ha ⟨k, hin, hk⟩)

/-- 불변식 위치에 쓰지 않는 스텝은 세계 해석을 그대로 둔다 -/
theorem wsOf_keep (hws : WSof K acts n W) (he : trace (upd acts n (some yy)) n = some e)
    (hnw : ∀ ι y c, W.reg ι = some (y, c) → ∀ x0 k, actAt (dataReg y.a) e = some x0 → k ∈ range x0 →
      writing x0 → ¬ inY y k) :
    WSof K (upd acts n (some yy)) (n + 1) W := by
  intro ι y c hreg
  obtain ⟨f, hval, hK⟩ := hws ι y c hreg
  refine ⟨f, fun k hk => ?_, hK⟩
  apply memIs_keep (hval k hk)
  rintro ⟨e', he', x', hx', hw, hkx⟩
  rw [he] at he'; cases he'
  exact hnw ι y c hreg x' k hx' hkx hw hk

end

end Jeongbon.Logic.Conc
