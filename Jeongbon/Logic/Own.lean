import Jeongbon.Logic.Conc
import Jeongbon.Logic.Res

/-!
# 소유권-hb 불변식과 레이스 없음 (무신뢰, design.md 8.6 "구체 상태 해석")

- `LastOf acts n u p`: `p`는 `n` 앞에서 주인 `u`의 마지막 스텝이다.
- `HbTo acts n j p`: 기록이 `n`까지 어떻게 이어지든(`n`번 스텝이 있기만 하면) `hbMin j p`.
  마지막 스텝으로 들어오는 동기 간선은 다음 스텝이 있어야 생기므로 이렇게 잰다.
- `Reach acts n j u`: 앞선 스텝 `j`가 주인 `u`의 마지막 스텝에 이른다(같거나 `HbTo`).
  그러면 `u`의 다음 스텝은 프로그램 순서 간선으로 `j`와 `hbMin`으로 이어진다(`hbMin_of_reach`).
- `Reach`는 다른 주인의 스텝에 대해 안정하고(`reach_other`), 자기 스텝을 지나도 남는다(`reach_step`).
- `Own acts n rs`: 주인이 공유 메모리 바이트의 권한을 쥐면, 그 바이트에 대한 앞선 쓰기(온전한 권한이면
  읽기까지)는 모두 그 주인에게 이른다. 초기화 쓰기는 `init` 간선이 맡으므로 빼고 잰다.
- `noRace_of_cover`: 새 스텝의 데이터 접근이 모두 자기 권한 안이고(쓰기는 온전한 권한),
  길이 영역에서는 `LenShape`가 성립하면 새 스텝은 앞선 스텝과 레이스가 없다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-! ## 주인과 프로그램 순서 -/

theorem owner_mem_agents {α : Actor} {x : WAct} {t : Nat} (h : owner α x = some t) :
    t ∈ agents (α, x) := by
  cases α with
  | thread t' => simp only [owner, Option.some.injEq] at h; subst h; simp [agents, actorNum]
  | host h' =>
    simp only [owner] at h
    split at h <;> (cases h) <;> simp_all [agents, actorNum, evTid]

section

variable {acts : Nat → Option (Actor × WAct)}

theorem prevStep_upd {n k : Nat} {v : Option (Actor × WAct)} (hk : k < n) :
    prevStep (upd acts n v) k = prevStep acts k := by
  unfold prevStep
  apply find?_congr
  intro i hi
  have : i < k := by simp at hi; omega
  exact decide_eq_decide.mpr (by simp only [upd, show i ≠ n by omega, show k ≠ n by omega, ↓reduceIte])

theorem trace_upd_lt {n k : Nat} {v : Option (Actor × WAct)} (hk : k < n) :
    trace (upd acts n v) k = trace acts k := by
  unfold trace; rw [prevStep_upd hk]; simp [upd, show k ≠ n by omega]

end

/-! ## 이르기 -/

variable (acts : Nat → Option (Actor × WAct))

def LastOf (n : Nat) (u : Option Nat) (p : Nat) : Prop :=
  p < n ∧ (∃ y, acts p = some y ∧ owner y.1 y.2 = u) ∧
    ∀ p', p < p' → p' < n → ∀ y, acts p' = some y → owner y.1 y.2 ≠ u

def HbTo (n j p : Nat) : Prop :=
  ∀ acts' : Nat → Option (Actor × WAct), (∀ i, i < n → acts' i = acts i) → (acts' n).isSome →
    hbMin acts' j p

def Reach (n j : Nat) (u : Option Nat) : Prop :=
  ∃ p, LastOf acts n u p ∧ (j = p ∨ HbTo acts n j p)

variable {acts}

theorem hbMin_of_reach {n j t : Nat} {y : Actor × WAct} {acts' : Nat → Option (Actor × WAct)}
    (hr : Reach acts n j (some t)) (hag : ∀ i, i < n → acts' i = acts i) (hy : acts' n = some y)
    (ho : owner y.1 y.2 = some t) : hbMin acts' j n := by
  obtain ⟨p, ⟨hpn, ⟨yp, hyp, hop⟩, _⟩, hj⟩ := hr
  have edge : HbEdge acts' p n :=
    .po hpn (by rw [hag p hpn]; exact hyp) hy ⟨t, owner_mem_agents hop, owner_mem_agents ho⟩
  rcases hj with rfl | hto
  · exact .single edge
  · exact .tail (hto acts' hag (by rw [hy]; rfl)) edge

theorem reach_other {n j : Nat} {u : Option Nat} {y : Actor × WAct} (hr : Reach acts n j u)
    (ho : owner y.1 y.2 ≠ u) : Reach (upd acts n (some y)) (n + 1) j u := by
  obtain ⟨p, ⟨hpn, ⟨yp, hyp, hop⟩, hlast⟩, hj⟩ := hr
  refine ⟨p, ⟨by omega, ⟨yp, by simp [upd, show p ≠ n by omega, hyp], hop⟩, ?_⟩, ?_⟩
  · intro p' h1 h2 y' hy'
    by_cases hp' : p' = n
    · subst hp'; simp [upd] at hy'; subst hy'; exact ho
    · exact hlast p' h1 (by omega) y' (by simpa [upd, hp'] using hy')
  · rcases hj with rfl | hto
    · exact .inl rfl
    · refine .inr fun acts'' hag hs => hto acts'' (fun i hi => ?_) ?_
      · rw [hag i (by omega)]; simp [upd, show i ≠ n by omega]
      · rw [hag n (by omega)]; simp [upd]

theorem reach_step {n j t : Nat} {y : Actor × WAct} (ho : owner y.1 y.2 = some t)
    (hj : j = n ∨ Reach acts n j (some t)) : Reach (upd acts n (some y)) (n + 1) j (some t) := by
  refine ⟨n, ⟨by omega, ⟨y, by simp [upd], ho⟩, fun p' h1 h2 => by omega⟩, ?_⟩
  rcases hj with rfl | hr
  · exact .inl rfl
  · refine .inr fun acts'' hag hs => hbMin_of_reach hr (fun i hi => ?_) ?_ ho
    · rw [hag i (by omega)]; simp [upd, show i ≠ n by omega]
    · rw [hag n (by omega)]; simp [upd]

/-! ## 레이스 없음 -/

/-- 새 스텝 `n`의 레이스 없음: 겹치는 앞선 동작마다 주인에게 이르거나 초기화 쓰기다 -/
theorem noRace_of {n t : Nat} {y : Actor × WAct} (hnone : ∀ i, n ≤ i → acts i = none)
    (ho : owner y.1 y.2 = some t)
    (H : ∀ r j eJ eN a b, j < n → trace acts j = some eJ → trace (upd acts n (some y)) n = some eN →
      actAt r eJ = some a → actAt r eN = some b → overlap a b → (writing a ∨ writing b) →
      ¬ sync a b → ¬ LenRd r a → ¬ LenRd r b → Reach acts n j (some t) ∨ ord? a = some .INIT) :
    NoRaceAt (upd acts n (some y)) n := by
  intro r j hr
  obtain ⟨hne, eJ, eN, a, b, hJ, hN, ha, hb, hov, hw, hs, hla, hlb, h1, _⟩ := hr
  have hjn : j < n := by
    rcases Nat.lt_or_ge j n with c | c
    · exact c
    · exfalso
      have : n < j := by omega
      have hn : upd acts n (some y) j = none := by simp [upd, show j ≠ n by omega, hnone j (by omega)]
      simp [trace, hn] at hJ
  rw [trace_upd_lt hjn] at hJ
  rcases H r j eJ eN a b hjn hJ hN ha hb hov hw hs hla hlb with hreach | hinit
  · exact h1 (hbMin_of_reach hreach (fun i hi => by simp [upd, show i ≠ n by omega]) (by simp [upd]) ho)
  · apply h1
    refine .single (.init (r := r) hjn ?_ hinit ?_ hov)
    · rw [trace_upd_lt hjn, hJ]; exact ha
    · rw [hN]; exact hb

/-! ## 소유권-hb 불변식 -/

/-- 공유 메모리 바이트 칸의 자원 -/
abbrev SHeap := Nat × Nat → CellR Nat

/-- 데이터 영역 -/
def dataReg (a : Nat) : Reg := ⟨a, .DATA⟩

/-- 주인의 권한 바이트에 대한 앞선 접근은 그 주인에게 이른다 -/
def Own (acts : Nat → Option (Actor × WAct)) (n : Nat) (rs : Option Nat → SHeap) : Prop :=
  ∀ t a k q v, rs (some t) (a, k) = .own q v → ∀ j e x, j < n → trace acts j = some e →
    actAt (dataReg a) e = some x → k ∈ range x → ord? x ≠ some .INIT → (writing x ∨ q = 1) →
    Reach acts n j (some t)

/-- 길이 영역 동작의 모양: 초기화 쓰기, 길이 읽기, 또는 범위가 `[0]`인 순차 일관 동작 -/
def LenShape (a : Act) : Prop :=
  ord? a = some .INIT ∨ (∃ l v nt, a = .RD .UNORD l v nt) ∨ (ord? a = some .SEQCST ∧ range a = [0])

/-- 새 스텝의 데이터 접근이 주인의 권한 안이다 (쓰기는 온전한 권한) -/
def Covered (rs : SHeap) (e : Relaxed.Event) : Prop :=
  ∀ a x k, actAt (dataReg a) e = some x → k ∈ range x → ord? x ≠ some .INIT →
    ∃ q v, rs (a, k) = .own q v ∧ (writing x → q = 1)

/-- 새 스텝의 초기화 쓰기는 앞선 어떤 동작과도 겹치지 않는다 -/
def InitFresh (acts : Nat → Option (Actor × WAct)) (n : Nat) (e : Relaxed.Event) : Prop :=
  ∀ r b, actAt r e = some b → ord? b = some .INIT →
    ∀ j eJ a, j < n → trace acts j = some eJ → actAt r eJ = some a → ¬ overlap a b

theorem range_val {a : Act} (h : range a = [0]) (k : Nat) (hk : k ∈ range a) : k = 0 := by
  rw [h] at hk; simpa using hk

/-- **소유권에서 레이스 없음** -/
theorem noRace_of_cover {n t : Nat} {y : Actor × WAct} {rs : Option Nat → SHeap}
    (hnone : ∀ i, n ≤ i → acts i = none) (ho : owner y.1 y.2 = some t)
    (hown : Own acts n rs) (hcov : ∀ e, trace (upd acts n (some y)) n = some e → Covered (rs (some t)) e)
    (hfresh : ∀ e, trace (upd acts n (some y)) n = some e → InitFresh acts n e)
    (hlen : ∀ j e r a, j ≤ n → trace (upd acts n (some y)) j = some e → r.fld = .LEN →
      actAt r e = some a → LenShape a) :
    NoRaceAt (upd acts n (some y)) n := by
  apply noRace_of hnone ho
  intro r j eJ eN a b hjn hJ hN ha hb hov hw hs hla hlb
  by_cases hbi : ord? b = some .INIT
  · exact absurd hov (hfresh eN hN r b hb hbi j eJ a hjn hJ ha)
  by_cases hai : ord? a = some .INIT
  · exact .inr hai
  left
  cases hfld : r.fld with
  | DATA =>
    have hr : r = dataReg r.addr := by cases r; simp_all [dataReg]
    obtain ⟨k, hka, hkb⟩ := hov
    rw [hr] at ha hb
    obtain ⟨q, v, hq, hqw⟩ := hcov eN hN r.addr b k hb hkb hbi
    exact hown t r.addr k q v hq j eJ a hjn hJ ha hka hai
      (by rcases hw with h | h; exact .inl h; exact .inr (hqw h))
  | LEN =>
    exfalso
    have hA := hlen j eJ r a (by omega) (by rw [trace_upd_lt hjn]; exact hJ) hfld ha
    have hB := hlen n eN r b (Nat.le_refl n) hN hfld hb
    rcases hA with h | ⟨l, v, nt, rfl⟩ | ⟨hA1, hA2⟩
    · exact hai h
    · exact hla ⟨hfld, l, v, nt, rfl⟩
    rcases hB with h | ⟨l, v, nt, rfl⟩ | ⟨hB1, hB2⟩
    · exact hbi h
    · exact hlb ⟨hfld, l, v, nt, rfl⟩
    exact hs ⟨by unfold same; rw [hA2, hB2], hA1, hB1⟩

/-! ## 합성 가능과 프레임 -/

/-- 모든 유한한 주인 집합의 자원 합이 유효하다 -/
def Compat {R : Type} [RA R] (rs : Option Nat → R) : Prop :=
  ∀ L : List (Option Nat), L.Nodup → RA.valid (RA.big (L.map rs))

theorem compat_pair {R : Type} [RA R] {rs : Option Nat → R} (h : Compat rs) {u u' : Option Nat}
    (hne : u ≠ u') : RA.valid (rs u ⊙ rs u') := by
  have := h [u, u'] (by simp [hne])
  simpa [RA.big, RA.op_unit] using this

theorem compat_one {R : Type} [RA R] {rs : Option Nat → R} (h : Compat rs) (u : Option Nat) :
    RA.valid (rs u) := by
  have := h [u] (by simp)
  simpa [RA.big, RA.op_unit] using this

theorem pair_perm {c1 c2 : CellR Nat} {q1 q2 : Rat} {v1 v2 : Nat} (h1 : c1 = .own q1 v1)
    (h2 : c2 = .own q2 v2) (hv : CellR.valid (CellR.op c1 c2)) : 0 < q1 ∧ 0 < q2 ∧ q1 + q2 ≤ 1 := by
  subst h1 h2
  simp only [CellR.op] at hv
  split at hv
  · simp only [CellR.valid] at hv; grind
  · exact hv.elim

theorem cell_valid {rs : Option Nat → SHeap} (hc : Compat rs) {u : Option Nat} {a k : Nat} {q : Rat}
    {v : Nat} (h : rs u (a, k) = .own q v) : 0 < q ∧ q ≤ 1 := by
  have := compat_one hc u (a, k); rw [h] at this; exact this

theorem cell_pair {rs : Option Nat → SHeap} (hc : Compat rs) {u u' : Option Nat} (hne : u ≠ u')
    {a k : Nat} {q q' : Rat} {v v' : Nat} (h : rs u (a, k) = .own q v) (h' : rs u' (a, k) = .own q' v') :
    0 < q ∧ 0 < q' ∧ q + q' ≤ 1 :=
  pair_perm h h' (compat_pair hc hne (a, k))

/-- **소유권-hb 불변식의 보존**: 주인 `t`가 덮인 스텝을 밟고 권한을 줄이기만 하면(값은 바뀌어도 된다),
모든 주인에 대해 불변식이 남는다. 새로 얻는 권한은 따로(불변식 열기 규칙) 다룬다. -/
theorem own_step {n t : Nat} {y : Actor × WAct} {rs : Option Nat → SHeap} {r' : SHeap}
    (hown : Own acts n rs) (hc : Compat rs) (ho : owner y.1 y.2 = some t)
    (hcov : ∀ e, trace (upd acts n (some y)) n = some e → Covered (rs (some t)) e)
    (hsub : ∀ a k q v, r' (a, k) = .own q v → ∃ q0 v0, rs (some t) (a, k) = .own q0 v0 ∧ q ≤ q0) :
    Own (upd acts n (some y)) (n + 1) (setR rs (some t) r') := by
  intro u a k q v hq j e x hj he hx hk hi hwq
  by_cases hu : some u = some t
  · simp only [setR, hu, ↓reduceIte] at hq
    cases hu
    obtain ⟨q0, v0, hq0, hle⟩ := hsub a k q v hq
    apply reach_step ho
    rcases Nat.lt_or_ge j n with c | c
    · rw [trace_upd_lt c] at he
      refine .inr (hown t a k q0 v0 hq0 j e x c he hx hk hi ?_)
      rcases hwq with h | h
      · exact .inl h
      · exact .inr (by have := (cell_valid hc hq0).2; grind)
    · exact .inl (by omega)
  · simp only [setR, hu, ↓reduceIte] at hq
    rcases Nat.lt_or_ge j n with c | c
    · rw [trace_upd_lt c] at he
      exact reach_other (hown u a k q v hq j e x c he hx hk hi hwq) (by rw [ho]; exact Ne.symm hu)
    · exfalso
      have hjn : j = n := by omega
      subst hjn
      obtain ⟨qt, vt, hqt, hw⟩ := hcov e he a x k hx hk hi
      have := cell_pair hc hu hq hqt
      rcases hwq with h | h
      · have := hw h; grind
      · grind

end Jeongbon.Logic.Conc
