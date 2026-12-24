import Jeongbon.Logic.SI

/-!
# 원자 위치에 매인 불변식 (무신뢰, design.md 8.6 "불변식은 원자 위치에 매인다")

불변식 `ι`는 위치 `y`(메모리 `y.a`의 `y.off`부터 `y.len`바이트)에 붙고, 만든 스텝 `c`를 출처로 갖는다.

- `AtomLoc acts n y c`: `y`에 대한 앞선 접근은 `c` 뒤의 정확한 범위 순차 일관 접근이거나, `c`이거나,
  `c`에 이르거나(`HbTo`), 초기화 쓰기다. 만든 뒤에는 불변식만 `y`를 다루기 때문이다.
- `Anchor acts n y c w`: 불변식 내용이 이르는 자리. `c` 뒤 `y`의 마지막 쓰기가 정확한 범위의 순차 일관 쓰기 `w`이거나,
  `c` 뒤 `y`에 쓴 것이 없으면 `c`.
- `OwnInv acts n y c h`: 내용 `h`의 바이트에 대한 앞선 접근은 모두 닻(`Anchor`)에 이른다.

정리:
- `hbTo_open`: `c`에 이르는 주인이 `y`를 정확히 순차 일관으로 읽으면, 닻에 이르는 모든 접근이 그 읽기에 이른다
  (닻이 `c`면 출처로, 쓰기면 동기 간선으로). 그래서 내용을 꺼내 자기 자원으로 삼을 수 있다(`reach_open`).
- `anchor_write`: `y`에 정확히 순차 일관으로 쓴 스텝은 새 닻이다. 그 주인에게 이르는 접근은 새 닻에 이른다.
- `anchor_keep`, `hbTo_keep`: `y`에 쓰지 않는 스텝을 지나도 닻이 남는다.
- `noRace_atom`: `c`에 이르는 주인의 정확한 순차 일관 접근은 `AtomLoc` 아래서 앞선 스텝과 레이스가 없다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-- 원자 위치 -/
structure ILoc where
  a : Nat
  off : Nat
  len : Nat

def inY (y : ILoc) (k : Nat) : Prop := y.off ≤ k ∧ k < y.off + y.len

/-- 정확히 `y` 범위의 순차 일관 동작 -/
def ExactSC (y : ILoc) (x : Act) : Prop := ord? x = some .SEQCST ∧ range x = List.range' y.off y.len

section

variable (acts : Nat → Option (Actor × WAct))

def WritesY (y : ILoc) (j : Nat) : Prop :=
  ∃ e x k, trace acts j = some e ∧ actAt (dataReg y.a) e = some x ∧ writing x ∧ k ∈ range x ∧ inY y k

def WritesExact (y : ILoc) (w : Nat) : Prop :=
  ∃ e x, trace acts w = some e ∧ actAt (dataReg y.a) e = some x ∧ writing x ∧ ExactSC y x

def AtomLoc (n : Nat) (y : ILoc) (c : Nat) : Prop :=
  c < n ∧ ∀ j e x, j < n → trace acts j = some e → actAt (dataReg y.a) e = some x →
    (∃ k ∈ range x, inY y k) →
    (c < j ∧ ExactSC y x) ∨ j = c ∨ HbTo acts n j c ∨ ord? x = some .INIT

def Anchor (n : Nat) (y : ILoc) (c w : Nat) : Prop :=
  (w = c ∧ ∀ j, c < j → j < n → ¬ WritesY acts y j) ∨
  (c < w ∧ w < n ∧ WritesExact acts y w ∧ ∀ j, w < j → j < n → ¬ WritesY acts y j)

def OwnInv (n : Nat) (y : ILoc) (c : Nat) (h : SHeap) : Prop :=
  ∀ a k q v, h (a, k) = .own q v → ∀ j e x, j < n → trace acts j = some e →
    actAt (dataReg a) e = some x → k ∈ range x → ord? x ≠ some .INIT → (writing x ∨ q = 1) →
    ∃ w, Anchor acts n y c w ∧ (j = w ∨ HbTo acts n j w)

end

variable {acts : Nat → Option (Actor × WAct)}

theorem prevStep_agree {f g : Nat → Option (Actor × WAct)} {m k : Nat} (h : ∀ i, i < m → f i = g i)
    (hk : k < m) : prevStep f k = prevStep g k := by
  unfold prevStep
  apply find?_congr
  intro i hi
  have : i < k := by simp at hi; omega
  exact decide_eq_decide.mpr (by rw [h i (by omega), h k hk])

theorem trace_agree {f g : Nat → Option (Actor × WAct)} {m k : Nat} (h : ∀ i, i < m → f i = g i)
    (hk : k < m) : trace f k = trace g k := by
  unfold trace; rw [prevStep_agree h hk, h k hk]

/-- 기록을 이어 붙인 것은 이어 붙이기 전과 앞부분이 같다 -/
theorem agree_ext {n : Nat} {yy : Actor × WAct} {acts'' : Nat → Option (Actor × WAct)}
    (hag : ∀ i, i < n + 1 → acts'' i = upd acts n (some yy) i) : ∀ i, i < n → acts'' i = acts i := by
  intro i hi; rw [hag i (by omega)]; simp [upd, show i ≠ n by omega]

theorem range_mem_inY {y : ILoc} {x : Act} (h : range x = List.range' y.off y.len) {k : Nat}
    (hk : k ∈ range x) : inY y k := by
  rw [h, List.mem_range'_1] at hk; exact hk

/-- 닻에 이르는 접근은, `c`에 이르는 주인의 정확한 순차 일관 읽기에 이른다 -/
theorem hbTo_open {n t c w j : Nat} {y : ILoc} {yy : Actor × WAct} (ho : owner yy.1 yy.2 = some t)
    (hc : Reach acts n c (some t)) (hanc : Anchor acts n y c w) (hj : j = w ∨ HbTo acts n j w)
    (hR : ∀ e, trace (upd acts n (some yy)) n = some e →
      ∃ b, actAt (dataReg y.a) e = some b ∧ reading b ∧ ExactSC y b) :
    HbTo (upd acts n (some yy)) (n + 1) j n := by
  intro acts'' hag hs
  have hag' := agree_ext hag
  have hyn : acts'' n = some yy := by rw [hag n (by omega)]; simp [upd]
  have hwn : hbMin acts'' w n := by
    rcases hanc with ⟨rfl, _⟩ | ⟨hcw, hwn, ⟨eW, xW, heW, hxW, hwW, hexW⟩, hlast⟩
    · exact hbMin_of_reach hc hag' hyn ho
    · have heN : trace acts'' n = trace (upd acts n (some yy)) n := trace_agree hag (by omega)
      obtain ⟨eN, heN'⟩ : ∃ e, trace acts'' n = some e := by
        unfold trace; rw [hyn]; exact ⟨_, rfl⟩
      obtain ⟨b, hb, hrb, hexb⟩ := hR eN (heN ▸ heN')
      have heW' : trace acts'' w = some eW := (trace_agree hag' hwn).trans heW
      refine .single (.sw (r := dataReg y.a) hwn hs (by rw [heW']; exact hxW) (by rw [heN']; exact hb)
        hwW hrb ⟨by unfold same; rw [hexW.2, hexb.2], hexW.1, hexb.1⟩ ?_)
      intro k hk
      refine ⟨hwn, ⟨eW, heW', xW, hxW, hwW, by rw [hexW.2]; rw [hexb.2] at hk; exact hk⟩, ?_⟩
      rintro j' h1 h2 ⟨e', he', x', hx', hw', hk'⟩
      exact hlast j' h1 h2 ⟨e', x', k, (trace_agree hag' h2).symm.trans he', hx', hw', hk',
        range_mem_inY hexb.2 hk⟩
  rcases hj with rfl | hto
  · exact hwn
  · exact Relation.TransGen.trans (hto acts'' hag' (by rw [hyn]; rfl)) hwn

/-- 꺼낸 내용은 여는 주인에게 이른다 -/
theorem reach_open {n t c w j : Nat} {y : ILoc} {yy : Actor × WAct} (ho : owner yy.1 yy.2 = some t)
    (hc : Reach acts n c (some t)) (hanc : Anchor acts n y c w) (hj : j = w ∨ HbTo acts n j w)
    (hR : ∀ e, trace (upd acts n (some yy)) n = some e →
      ∃ b, actAt (dataReg y.a) e = some b ∧ reading b ∧ ExactSC y b) :
    Reach (upd acts n (some yy)) (n + 1) j (some t) :=
  ⟨n, ⟨by omega, ⟨yy, by simp [upd], ho⟩, fun _ h1 h2 => by omega⟩, .inr (hbTo_open ho hc hanc hj hR)⟩

/-- `y`에 정확히 순차 일관으로 쓴 스텝은 새 닻이다 -/
theorem anchor_write {n c : Nat} {y : ILoc} {yy : Actor × WAct} (hcn : c < n)
    (hW : ∃ e x, trace (upd acts n (some yy)) n = some e ∧ actAt (dataReg y.a) e = some x ∧
      writing x ∧ ExactSC y x) :
    Anchor (upd acts n (some yy)) (n + 1) y c n := by
  obtain ⟨e, x, he, hx, hw, hex⟩ := hW
  exact .inr ⟨hcn, by omega, ⟨e, x, he, hx, hw, hex⟩, fun j h1 h2 => by omega⟩

/-- 주인에게 이르는 접근은 그 주인의 새 스텝(새 닻)에 이른다 -/
theorem hbTo_step {n t j : Nat} {yy : Actor × WAct} (ho : owner yy.1 yy.2 = some t)
    (hr : Reach acts n j (some t)) : HbTo (upd acts n (some yy)) (n + 1) j n := by
  intro acts'' hag _
  exact hbMin_of_reach hr (agree_ext hag) (by rw [hag n (by omega)]; simp [upd]) ho

theorem writesY_upd_lt {n j : Nat} {y : ILoc} {yy : Actor × WAct} (hj : j < n) :
    WritesY (upd acts n (some yy)) y j ↔ WritesY acts y j := by
  unfold WritesY; rw [trace_upd_lt hj]

/-- `y`에 쓰지 않는 스텝을 지나도 닻이 남는다 -/
theorem anchor_keep {n c w : Nat} {y : ILoc} {yy : Actor × WAct} (hanc : Anchor acts n y c w)
    (hnw : ¬ WritesY (upd acts n (some yy)) y n) : Anchor (upd acts n (some yy)) (n + 1) y c w := by
  rcases hanc with ⟨rfl, hno⟩ | ⟨hcw, hwn, ⟨e, x, he, hx, hw, hex⟩, hlast⟩
  · refine .inl ⟨rfl, fun j h1 h2 hwy => ?_⟩
    by_cases hj : j = n
    · subst hj; exact hnw hwy
    · exact hno j h1 (by omega) ((writesY_upd_lt (by omega)).mp hwy)
  · refine .inr ⟨hcw, by omega, ⟨e, x, (trace_upd_lt hwn).trans he, hx, hw, hex⟩, fun j h1 h2 hwy => ?_⟩
    by_cases hj : j = n
    · subst hj; exact hnw hwy
    · exact hlast j h1 (by omega) ((writesY_upd_lt (by omega)).mp hwy)

theorem hbTo_keep {n j p : Nat} {yy : Actor × WAct} (h : HbTo acts n j p) :
    HbTo (upd acts n (some yy)) (n + 1) j p := by
  intro acts'' hag _
  exact h acts'' (agree_ext hag) (by rw [hag n (by omega)]; simp [upd])

/-- **원자 접근의 레이스 없음**: `c`에 이르는 주인이 `y`에 정확히 순차 일관으로 접근하면,
`AtomLoc` 아래서 `y`와 겹치는 앞선 동작과 레이스가 없다 -/
theorem atom_ok {n t c j : Nat} {y : ILoc} {yy : Actor × WAct} {eJ eN : Relaxed.Event} {a b : Act}
    (ho : owner yy.1 yy.2 = some t) (hc : Reach acts n c (some t)) (hloc : AtomLoc acts n y c)
    (hjn : j < n) (hJ : trace acts j = some eJ) (hN : trace (upd acts n (some yy)) n = some eN)
    (ha : actAt (dataReg y.a) eJ = some a) (hb : actAt (dataReg y.a) eN = some b) (hex : ExactSC y b)
    (hov : overlap a b) (hs : ¬ sync a b) : hbMin (upd acts n (some yy)) j n := by
  obtain ⟨k, hka, hkb⟩ := hov
  have hag : ∀ i, i < n → upd acts n (some yy) i = acts i := fun i hi => by simp [upd, show i ≠ n by omega]
  have hyn : upd acts n (some yy) n = some yy := by simp [upd]
  rcases hloc.2 j eJ a hjn hJ ha ⟨k, hka, range_mem_inY hex.2 hkb⟩ with ⟨_, hexa⟩ | rfl | hto | hinit
  · exact absurd ⟨by unfold same; rw [hexa.2, hex.2], hexa.1, hex.1⟩ hs
  · exact hbMin_of_reach hc hag hyn ho
  · exact .trans (hto _ hag (by rw [hyn]; rfl)) (hbMin_of_reach hc hag hyn ho)
  · exact .single (.init (r := dataReg y.a) hjn (by rw [trace_upd_lt hjn, hJ]; exact ha) hinit
      (by rw [hN]; exact hb) ⟨k, hka, hkb⟩)

end Jeongbon.Logic.Conc
