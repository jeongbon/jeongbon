import Jeongbon.Logic.LenShape

/-!
# 구체 상태 해석 (무신뢰, design.md 8.6 "구체 상태 해석")

자원은 공유 메모리 바이트 칸(`SHeap`)과 고스트 자원 `G`의 곱이다.
`SIc acts cfg n rs`:
- 기록은 길이 `n`이고, 모든 스텝의 길이 영역 동작은 `LenShape`다.
- 모든 주인의 자원이 합성 가능하다(`Compat`).
- 소유권-hb 불변식(`Own`).
- 물리 일치: 주인이 바이트 `(a, k)`에 값 `v`를 쥐면 그 바이트의 마지막 쓰기 값이 `v`다(`MemIs`, SC 메모리).

`si_step`: 주인 `t`의 스텝이 덮여 있고(데이터 접근이 권한 안, 쓰기는 온전한 권한), 초기화 쓰기가 새 영역에만
가고, 새 자원이 권한을 늘리지 않고 합성 가능하며 자기 바이트 값이 맞으면, 레이스가 없고 `SIc`가 다시 선다.
모든 명령어 규칙은 이 정리 하나로 `Safe`의 스텝 조건을 낸다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-- 바이트 `(a, k)`의 마지막 쓰기 값이 `v`다 -/
def MemIs (acts : Nat → Option (Actor × WAct)) (n a k v : Nat) : Prop :=
  ∃ j e x, LastWriter acts (dataReg a) k n j ∧ trace acts j = some e ∧ actAt (dataReg a) e = some x ∧
    (write x)[k - offset x]? = some v

structure SIc {G : Type} [RA G] (acts : Nat → Option (Actor × WAct)) (n : Nat)
    (rs : Option Nat → SHeap × G) : Prop where
  none : ∀ i, n ≤ i → acts i = none
  lenOk : ∀ j y, j < n → acts j = some y → ∀ z ∈ y.2.mem, LenOk z
  compat : Compat rs
  own : Own acts n (fun u => (rs u).1)
  agree : ∀ u a k q v, (rs u).1 (a, k) = .own q v → MemIs acts n a k v

theorem big_fst {α β : Type} [RA α] [RA β] (L : List (α × β)) : (RA.big L).1 = RA.big (L.map (·.1)) := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [RA.big, List.map_cons]; rw [← ih]; rfl

theorem compat_fst {G : Type} [RA G] {rs : Option Nat → SHeap × G} (h : Compat rs) :
    Compat (fun u => (rs u).1) := by
  intro L hL
  have := (h L hL).1
  rw [big_fst, List.map_map] at this
  exact this

theorem setR_fst {G : Type} {rs : Option Nat → SHeap × G} {u : Option Nat} {r : SHeap × G} :
    (fun v => (setR rs u r v).1) = setR (fun v => (rs v).1) u r.1 := by
  funext v; simp only [setR]; split <;> rfl

section

variable {acts : Nat → Option (Actor × WAct)}

theorem writesAt_upd_lt {n j : Nat} {y : Actor × WAct} {r : Reg} {k : Nat} (hj : j < n) :
    WritesAt (upd acts n (some y)) r k j ↔ WritesAt acts r k j := by
  unfold WritesAt; rw [trace_upd_lt hj]

theorem memIs_keep {n a k v : Nat} {y : Actor × WAct} (h : MemIs acts n a k v)
    (hw : ¬ WritesAt (upd acts n (some y)) (dataReg a) k n) : MemIs (upd acts n (some y)) (n + 1) a k v := by
  obtain ⟨j, e, x, ⟨hjn, hwj, hlast⟩, he, hx, hv⟩ := h
  refine ⟨j, e, x, ⟨by omega, (writesAt_upd_lt hjn).mpr hwj, fun j' h1 h2 hw' => ?_⟩,
    (trace_upd_lt hjn).trans he, hx, hv⟩
  by_cases hj' : j' = n
  · subst hj'; exact hw hw'
  · exact hlast j' h1 (by omega) ((writesAt_upd_lt (by omega)).mp hw')

/-- 새 스텝이 쓴 값 -/
theorem memIs_new {n a k : Nat} {y : Actor × WAct} {e : Relaxed.Event} {x : Act} {v : Nat}
    (he : trace (upd acts n (some y)) n = some e) (hx : actAt (dataReg a) e = some x) (hw : writing x)
    (hk : k ∈ range x) (hv : (write x)[k - offset x]? = some v) :
    MemIs (upd acts n (some y)) (n + 1) a k v :=
  ⟨n, e, x, ⟨by omega, ⟨e, he, x, hx, hw, hk⟩, fun _ h1 h2 => by omega⟩, he, hx, hv⟩

end

/-- **스텝 정리**: 덮인 스텝은 레이스가 없고 상태 해석을 다시 세운다 -/
theorem si_step {G : Type} [RA G] {acts : Nat → Option (Actor × WAct)} {n t : Nat}
    {rs : Option Nat → SHeap × G} {α : Actor} {x : WAct} {r' : SHeap × G}
    (hs : SIc acts n rs) (ho : owner α x = some t)
    (hcov : ∀ e, trace (upd acts n (some (α, x))) n = some e → Covered (rs (some t)).1 e)
    (hfresh : ∀ e, trace (upd acts n (some (α, x))) n = some e → InitFresh acts n e)
    (hlen : ∀ z ∈ x.mem, LenOk z)
    (hsub : ∀ a k q v, r'.1 (a, k) = .own q v → ∃ q0 v0, (rs (some t)).1 (a, k) = .own q0 v0 ∧ q ≤ q0)
    (hcomp : Compat (setR rs (some t) r'))
    (hval : ∀ a k q v, r'.1 (a, k) = .own q v → MemIs (upd acts n (some (α, x))) (n + 1) a k v) :
    NoRaceAt (upd acts n (some (α, x))) n ∧ SIc (upd acts n (some (α, x))) (n + 1) (setR rs (some t) r') := by
  have hlen' : ∀ j y, j ≤ n → upd acts n (some (α, x)) j = some y → ∀ z ∈ y.2.mem, LenOk z := by
    intro j y hj hy
    by_cases hjn : j = n
    · subst hjn; simp [upd] at hy; subst hy; exact hlen
    · exact hs.lenOk j y (by omega) (by simpa [upd, hjn] using hy)
  refine ⟨noRace_of_cover hs.none ho hs.own hcov hfresh (lenShape_of hlen'), ?_⟩
  refine ⟨fun i hi => by simp [upd, show i ≠ n by omega, hs.none i (by omega)],
    fun j y hj hy => hlen' j y (by omega) hy, hcomp, ?_, ?_⟩
  · rw [setR_fst]
    exact own_step hs.own (compat_fst hs.compat) ho hcov hsub
  · intro u a k q v hq
    by_cases hu : u = some t
    · simp only [setR, hu, ↓reduceIte] at hq; exact hval a k q v hq
    · simp only [setR, hu, ↓reduceIte] at hq
      apply memIs_keep (hs.agree u a k q v hq)
      rintro ⟨e, he, x', hx', hw, hk⟩
      by_cases hi : ord? x' = some .INIT
      · obtain ⟨j, eW, xW, ⟨hjn, ⟨eW', heW', xW', hxW', hwW', hkW'⟩, _⟩, _⟩ := hs.agree u a k q v hq
        exact hfresh e he (dataReg a) x' hx' hi j eW' xW' hjn heW' hxW' ⟨k, hkW', hk⟩
      · obtain ⟨qt, vt, hqt, hw1⟩ := hcov e he a x' k hx' hk hi
        have := cell_pair (compat_fst hs.compat) hu hq hqt
        have := hw1 hw
        grind

end Jeongbon.Logic.Conc
