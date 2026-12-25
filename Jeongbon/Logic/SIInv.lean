import Jeongbon.Logic.Frac

/-!
# 불변식을 포함한 상태 해석과 일반 스텝 정리 (무신뢰, design.md 8.6)

주인의 자원(`OwnR`): 공유 메모리 칸, 아는 불변식(이름 → 위치와 출처), 고스트.
세계(`World`): 등록된 불변식(위치와 출처), 불변식마다 내용(칸, 아는 불변식, 고스트).

`SIw WS acts n rs W`:
- 기록은 길이 `n`, 길이 영역 동작은 `LenShape`.
- 주인들과 불변식 내용의 칸·고스트가 함께 합성 가능하다(`Compat2`).
- 주인 칸의 소유권-hb 불변식(`Own`), 아는 불변식의 출처에 이른다(`know`).
- 등록된 불변식마다: 위치 규율(`AtomLoc`), 내용의 칸과 앎이 닻에 이른다(`OwnInv`).
- 불변식 위치의 바이트는 아무 칸에도 없다(`excl`). 두 불변식 위치는 같거나 겹치지 않는다(`disj`).
  불변식 위치의 바이트는 이미 쓰인 적이 있다(`inited`, 그래서 초기화 쓰기가 닿지 않는다).
- 물리 일치(`agree`, `agreeI`)와 세계 해석 `WS`(불변식의 뜻, 매개변수).
- 몫 덮기(`cov`): 앞선 접근에 이르지 못한 쥔 이들의 몫 합은 1보다 작고, 쓰기 뒤면 0이다.
  `own`과 불변식의 `OwnInv`는 여기서 나온다. 그래서 몫을 모아(읽기 권한 조각들을 합쳐)
  온전한 권한을 만들 수 있다.

`siw_step`: 주인 `t`의 스텝이
- 데이터 접근마다 자기 권한 안이거나(쓰기는 온전한 권한) 아는 불변식 위치의 정확한 순차 일관 접근이고,
- 몫이 보존되고(`cons`: 새 주인 몫 + 연·쓴 불변식들의 새 몫 ≤ 옛 주인 몫 + 연 불변식들의 옛 몫;
  `y`에 쓰지 않은 불변식은 줄기만 함), 새 앎은 출처가 있으면(자기 것, 연 불변식의 것, 새로 만든 것),
- 새 불변식은 자기가 온전히 쥔 위치에 만들면,
레이스가 없고 `SIw`가 다시 선다(합성 가능, 물리 일치, 세계 해석, `excl`, `disj`는 규칙이 낸다).
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

abbrev Know := Nat → Option (ILoc × Nat)

structure OwnR (G : Type) where
  heap : SHeap
  know : Know
  ghost : G

structure World (G : Type) where
  reg : Know
  ri : Nat → SHeap
  ki : Nat → Know
  gi : Nat → G
  /-- 맡겨 둔 몫의 닻: 불변식이 아닌 이름(`reg = none`)에 맡긴 몫은 이 사건에 이른다 -/
  anc : Nat → Option Nat := fun _ => none

section

variable {G : Type} [RA G]

def Compat2 (rs : Option Nat → OwnR G) (W : World G) : Prop :=
  ∀ (L : List (Option Nat)) (M : List Nat), L.Nodup → M.Nodup →
    RA.valid (RA.big (L.map fun u => (rs u).heap) ⊙ RA.big (M.map W.ri)) ∧
    RA.valid (RA.big (L.map fun u => (rs u).ghost) ⊙ RA.big (M.map W.gi))

/-- 접근 `j`가 불변식 `ι`의 닻(또는 맡겨 둔 몫의 닻)에 이른다 -/
def RchI (acts : Nat → Option (Actor × WAct)) (n : Nat) (W : World G) (j ι : Nat) : Prop :=
  (∃ y c, W.reg ι = some (y, c) ∧ ∃ w, Anchor acts n y c w ∧ (j = w ∨ HbTo acts n j w)) ∨
  ∃ w, W.anc ι = some w ∧ (j = w ∨ HbTo acts n j w)

/-- 주인 목록 `L`과 불변식 목록 `M`이 칸 `(a, k)`에 쥔 몫의 합 -/
def frS (rs : Option Nat → OwnR G) (W : World G) (L : List (Option Nat)) (M : List Nat) (a k : Nat) : Rat :=
  fsum L (fun u => fr ((rs u).heap (a, k))) + fsum M (fun ι => fr (W.ri ι (a, k)))

/-- **몫 덮기**: 앞선 접근 `j`에 이르지 못한 쥔 이들의 몫 합은 1보다 작고, `j`가 쓰기면 0이다.
(그래서 몫을 모아 온전한 권한을 만든 이는 앞선 모든 읽기에 이른다.) -/
def Cov (acts : Nat → Option (Actor × WAct)) (n : Nat) (rs : Option Nat → OwnR G) (W : World G) : Prop :=
  ∀ j eJ x a k, j < n → trace acts j = some eJ → actAt (dataReg a) eJ = some x → k ∈ range x →
    ord? x ≠ some .INIT → ∀ (L : List (Option Nat)) (M : List Nat), L.Nodup → M.Nodup →
    (∀ u ∈ L, ¬ Reach acts n j u) → (∀ ι ∈ M, ¬ RchI acts n W j ι) →
    frS rs W L M a k < 1 ∧ (writing x → frS rs W L M a k ≤ 0)

structure SIw (WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop)
    (acts : Nat → Option (Actor × WAct)) (n : Nat) (rs : Option Nat → OwnR G) (W : World G) : Prop where
  none : ∀ i, n ≤ i → acts i = none
  lenOk : ∀ j y, j < n → acts j = some y → ∀ z ∈ y.2.mem, LenOk z
  compat : Compat2 rs W
  own : Own acts n fun u => (rs u).heap
  know : ∀ u ι p, (rs u).know ι = some p → W.reg ι = some p ∧ Reach acts n p.2 u
  atom : ∀ ι y c, W.reg ι = some (y, c) → AtomLoc acts n y c ∧ OwnInv acts n y c (W.ri ι) ∧
    ∀ ι' p, W.ki ι ι' = some p → W.reg ι' = some p ∧
      ∃ w, Anchor acts n y c w ∧ (p.2 = w ∨ HbTo acts n p.2 w)
  excl : ∀ ι y c, W.reg ι = some (y, c) → ∀ k, inY y k →
    (∀ u, (rs u).heap (y.a, k) = .none) ∧ ∀ ι', W.ri ι' (y.a, k) = .none
  disj : ∀ ι ι' y y' c c', W.reg ι = some (y, c) → W.reg ι' = some (y', c') → y.a = y'.a →
    (∃ k, inY y k ∧ inY y' k) → y = y'
  inited : ∀ ι y c, W.reg ι = some (y, c) → ∀ k, inY y k → ∃ j, j < n ∧ WritesAt acts (dataReg y.a) k j
  agree : ∀ u a k q v, (rs u).heap (a, k) = .own q v → MemIs acts n a k v
  agreeI : ∀ ι a k q v, W.ri ι (a, k) = .own q v → MemIs acts n a k v
  cov : Cov acts n rs W
  ws : WS acts n W
  pool : ∀ ι w, W.anc ι = some w → W.reg ι = Option.none

theorem compat2_hh {rs : Option Nat → OwnR G} {W : World G} (h : Compat2 rs W) {u u' : Option Nat}
    (hne : u ≠ u') : RA.valid ((rs u).heap ⊙ (rs u').heap) := by
  have := (h [u, u'] [] (by simp [hne]) (by simp)).1
  simpa [RA.big, RA.op_unit] using this

theorem compat2_h {rs : Option Nat → OwnR G} {W : World G} (h : Compat2 rs W) (u : Option Nat) :
    RA.valid (rs u).heap := by
  have := (h [u] [] (by simp) (by simp)).1
  simpa [RA.big, RA.op_unit] using this

theorem compat2_hi {rs : Option Nat → OwnR G} {W : World G} (h : Compat2 rs W) (u : Option Nat)
    (ι : Nat) : RA.valid ((rs u).heap ⊙ W.ri ι) := by
  have := (h [u] [ι] (by simp) (by simp)).1
  simpa [RA.big, RA.op_unit] using this

theorem cellPair {h1 h2 : SHeap} (hv : RA.valid (h1 ⊙ h2)) {a k : Nat} {q1 q2 : Rat} {v1 v2 : Nat}
    (e1 : h1 (a, k) = .own q1 v1) (e2 : h2 (a, k) = .own q2 v2) : 0 < q1 ∧ 0 < q2 ∧ q1 + q2 ≤ 1 :=
  pair_perm e1 e2 (hv (a, k))

theorem cellOne {h : SHeap} (hv : RA.valid h) {a k : Nat} {q : Rat} {v : Nat}
    (e : h (a, k) = .own q v) : 0 < q ∧ q ≤ 1 := by
  have := hv (a, k); rw [e] at this; exact this

end

/-! ## 스텝 정리 -/

section step

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W W' : World G}
  {α : Actor} {x : WAct} {r' : OwnR G}

/-- 바이트에 앞선 접근이 하나도 없다 (인스턴스화가 막 만든 메모리): 여기서만 권한이 새로 생긴다 -/
def Virgin (acts : Nat → Option (Actor × WAct)) (n a k : Nat) : Prop :=
  ∀ j eJ x, j < n → trace acts j = some eJ → actAt (dataReg a) eJ = some x → k ∉ range x

/-- 새 스텝이 불변식 `ι`를 정확히 순차 일관으로 읽어 연다 (주인이 `ι`를 안다) -/
def Opens (rs : Option Nat → OwnR G) (W : World G) (t : Nat) (e : Relaxed.Event) (ι : Nat) : Prop :=
  ∃ y c b, W.reg ι = some (y, c) ∧ (rs (some t)).know ι = some (y, c) ∧ actAt (dataReg y.a) e = some b ∧
    reading b ∧ ExactSC y b

/-- 앎의 출처: 자기 것이거나 연 불변식의 것이거나 이 스텝이 만든 것이거나, 호스트 스텝이면 앞선 외부 사건이 만든 것
(외부 인과로 이어진다: 호출은 인스턴스화가 만든 불변식을 안다) -/
def KSrc (acts : Nat → Option (Actor × WAct)) (yy : Actor × WAct) (rs : Option Nat → OwnR G) (W : World G) (t n : Nat) (e : Relaxed.Event)
    (cre : Option (Nat × ILoc)) (ι' : Nat) (p : ILoc × Nat) : Prop :=
  (rs (some t)).know ι' = some p ∨ (∃ ι, Opens rs W t e ι ∧ W.ki ι ι' = some p) ∨
  (∃ y0, cre = some (ι', y0) ∧ p = (y0, n)) ∨
  (W.reg ι' = some p ∧ p.2 < n ∧ (∃ x, acts p.2 = some x ∧ x.2.ev.isSome) ∧ ∃ h, yy.1 = .host h)

/-- 스텝이 새로 쓰는 불변식: 위치에 쓰거나 이 스텝이 만든 것 -/
def Tch (acts' : Nat → Option (Actor × WAct)) (n : Nat) (W W' : World G) (ι : Nat) : Prop :=
  ∃ y c, W'.reg ι = some (y, c) ∧ (WritesY acts' y n ∨ W.reg ι = none)

/-- 접근 규율: 레이스 없음에 드는 부분 (SC 여부와 상관없이 스텝 때 바로 따진다) -/
structure StepA (acts : Nat → Option (Actor × WAct)) (n t : Nat) (rs : Option Nat → OwnR G) (W : World G)
    (yy : Actor × WAct) (e : Relaxed.Event) : Prop where
  ho : owner yy.1 yy.2 = some t
  he : trace (upd acts n (some yy)) n = some e
  acc : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → ord? x0 ≠ some .INIT →
    (∃ q v, (rs (some t)).heap (a, k) = .own q v ∧ (writing x0 → q = 1)) ∨
    (∃ ι y c, W.reg ι = some (y, c) ∧ (rs (some t)).know ι = some (y, c) ∧ y.a = a ∧ ExactSC y x0) ∨
    Virgin acts n a k
  fresh : InitFresh acts n e
  len : ∀ z ∈ yy.2.mem, LenOk z

/-- 주인 `t`의 스텝 `yy`(사건 `e`)가 지는 의무. `cre`는 이 스텝이 만드는 불변식(이름, 위치). -/
structure StepW (WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop)
    (acts : Nat → Option (Actor × WAct)) (n t : Nat) (rs : Option Nat → OwnR G) (W : World G)
    (yy : Actor × WAct) (e : Relaxed.Event) (cre : Option (Nat × ILoc)) (r' : OwnR G) (W' : World G) :
    Prop where
  ho : owner yy.1 yy.2 = some t
  he : trace (upd acts n (some yy)) n = some e
  acc : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → ord? x0 ≠ some .INIT →
    (∃ q v, (rs (some t)).heap (a, k) = .own q v ∧ (writing x0 → q = 1)) ∨
    (∃ ι y c, W.reg ι = some (y, c) ∧ (rs (some t)).know ι = some (y, c) ∧ y.a = a ∧ ExactSC y x0) ∨
    Virgin acts n a k
  fresh : InitFresh acts n e
  len : ∀ z ∈ yy.2.mem, LenOk z
  cons : ∀ a k (M : List Nat), M.Nodup →
    (∀ ι ∈ M, Opens rs W t e ι ∨ Tch (upd acts n (some yy)) n W W' ι) →
    Virgin acts n a k ∨ ∃ Op : List Nat, Op.Nodup ∧ (∀ ι ∈ Op, Opens rs W t e ι) ∧
      fr (r'.heap (a, k)) + fsum M (fun ι => fr (W'.ri ι (a, k))) ≤
        fr ((rs (some t)).heap (a, k)) + fsum Op (fun ι => fr (W.ri ι (a, k)))
  ksrc : ∀ ι p, r'.know ι = some p → KSrc acts yy rs W t n e cre ι p
  reg : ∀ ι p, W.reg ι = some p → W'.reg ι = some p
  regNew : ∀ ι p, W'.reg ι = some p → W.reg ι = some p ∨ ∃ y0, cre = some (ι, y0) ∧ p = (y0, n)
  creReg : ∀ ι y0, cre = some (ι, y0) → W'.reg ι = some (y0, n)
  creFull : ∀ ι y0, cre = some (ι, y0) → ∀ k, inY y0 k → ∃ v, (rs (some t)).heap (y0.a, k) = .own 1 v
  keep : ∀ ι, ¬ Tch (upd acts n (some yy)) n W W' ι →
    (∀ a k q v, W'.ri ι (a, k) = .own q v → ∃ q0, W.ri ι (a, k) = .own q0 v ∧ q ≤ q0) ∧
    (∀ ι' p, W'.ki ι ι' = some p → W.ki ι ι' = some p)
  isrc : ∀ ι, Tch (upd acts n (some yy)) n W W' ι →
    ∀ ι' p, W'.ki ι ι' = some p → KSrc acts yy rs W t n e cre ι' p
  excl : ∀ ι y c, W'.reg ι = some (y, c) → ∀ k, inY y k →
    r'.heap (y.a, k) = .none ∧ ∀ ι', W'.ri ι' (y.a, k) = .none
  comp : Compat2 (setR rs (some t) r') W'
  val : ∀ a k q v, r'.heap (a, k) = .own q v → MemIs (upd acts n (some yy)) (n + 1) a k v
  valI : ∀ ι, Tch (upd acts n (some yy)) n W W' ι →
    ∀ a k q v, W'.ri ι (a, k) = .own q v → MemIs (upd acts n (some yy)) (n + 1) a k v
  ws : WS (upd acts n (some yy)) (n + 1) W'
  anc : W'.anc = W.anc ∧ ∀ ι y0, cre = some (ι, y0) → W.anc ι = none := by exact ⟨rfl, fun _ _ h => by cases h⟩

end step

/-! ## 증명 -/

section proof

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W W' : World G}
  {yy : Actor × WAct} {e : Relaxed.Event} {cre : Option (Nat × ILoc)} {r' : OwnR G}

theorem compat2_i {rs : Option Nat → OwnR G} {W : World G} (h : Compat2 rs W) (ι : Nat) :
    RA.valid (W.ri ι) := by
  have := (h [] [ι] (by simp) (by simp)).1
  simpa [RA.big, RA.op_unit, RA.unit_op] using this

theorem ri_cell (hs : SIw WS acts n rs W) {ι a k : Nat} {q : Rat} {v : Nat}
    (hq : W.ri ι (a, k) = .own q v) : 0 < q ∧ q ≤ 1 :=
  cellOne (compat2_i hs.compat ι) hq

theorem heap_cell (hs : SIw WS acts n rs W) {u : Option Nat} {a k : Nat} {q : Rat} {v : Nat}
    (hq : (rs u).heap (a, k) = .own q v) : 0 < q ∧ q ≤ 1 :=
  cellOne (compat2_h hs.compat u) hq

/-- 남(다른 주인이나 불변식)이 쥔 칸 -/
def Held (rs : Option Nat → OwnR G) (W : World G) (t a k : Nat) (q : Rat) (v : Nat) : Prop :=
  (∃ u, u ≠ some t ∧ (rs u).heap (a, k) = .own q v) ∨ ∃ ι, W.ri ι (a, k) = .own q v

/-- 새 스텝은 남이 쥔 칸에 쓰지 않고, 남은 온전한 권한을 쥐지 않는다 -/
theorem held_low (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W')
    {a k : Nat} {x0 : Act} (hx : actAt (dataReg a) e = some x0) (hk : k ∈ range x0)
    (hi : ord? x0 ≠ some .INIT) {q : Rat} {v : Nat} (hold : Held rs W t a k q v) :
    ¬ writing x0 ∧ q < 1 := by
  rcases h.acc a x0 k hx hk hi with ⟨qt, vt, hqt, hw⟩ | ⟨ι, y, c, hreg, -, hya, hex⟩ | hfr
  · have : 0 < qt ∧ 0 < q ∧ qt + q ≤ 1 := by
      rcases hold with ⟨u, hu, hq⟩ | ⟨ι, hq⟩
      · exact cellPair (compat2_hh hs.compat (Ne.symm hu)) hqt hq
      · exact cellPair (compat2_hi hs.compat _ ι) hqt hq
    constructor
    · intro hw'; have := hw hw'; grind
    · grind
  · exfalso
    have hin := range_mem_inY hex.2 hk
    obtain ⟨h1, h2⟩ := hs.excl ι y c hreg k hin
    subst hya
    rcases hold with ⟨u, _, hq⟩ | ⟨ι', hq⟩
    · rw [h1 u] at hq; cases hq
    · rw [h2 ι'] at hq; cases hq
  · exfalso
    have hm : MemIs acts n a k v := by
      rcases hold with ⟨u, _, hq⟩ | ⟨ι, hq⟩
      · exact hs.agree u a k q v hq
      · exact hs.agreeI ι a k q v hq
    obtain ⟨j, -, -, ⟨hjn, ⟨eW, heW, xW, hxW, -, hkW⟩, -⟩, -⟩ := hm
    exact hfr j eW xW hjn heW hxW hkW

theorem ev_eq (h : StepW WS acts n t rs W yy e cre r' W') {e' : Relaxed.Event}
    (he : trace (upd acts n (some yy)) n = some e') : e' = e := by
  rw [h.he] at he; exact (Option.some.inj he).symm

/-- 남이 쥔 칸의 값은 새 스텝을 지나도 남는다 -/
theorem held_mem (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W')
    {a k : Nat} {q : Rat} {v : Nat} (hold : Held rs W t a k q v) (hm : MemIs acts n a k v) :
    MemIs (upd acts n (some yy)) (n + 1) a k v := by
  apply memIs_keep hm
  rintro ⟨e', he', x', hx', hw, hk⟩
  cases ev_eq h he'
  by_cases hi : ord? x' = some .INIT
  · obtain ⟨j, eW, xW, ⟨hjn, ⟨eW', heW', xW', hxW', hwW', hkW'⟩, _⟩, _⟩ := hm
    exact h.fresh (dataReg a) x' hx' hi j eW' xW' hjn heW' hxW' ⟨k, hkW', hk⟩
  · exact (held_low hs h hx' hk hi hold).1 hw

/-- 불변식 위치에 닿는 새 접근은 정확히 그 위치의 순차 일관 접근이다 -/
theorem inv_exact (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W')
    {ι c k : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c)) {x0 : Act}
    (hx : actAt (dataReg y.a) e = some x0) (hk : k ∈ range x0) (hin : inY y k)
    (hi : ord? x0 ≠ some .INIT) : ExactSC y x0 := by
  rcases h.acc y.a x0 k hx hk hi with ⟨qt, vt, hqt, -⟩ | ⟨ι', y', c', hreg', -, hya, hex⟩ | hfr
  · rw [(hs.excl ι y c hreg k hin).1] at hqt; cases hqt
  · have := hs.disj ι ι' y y' c c' hreg hreg' hya.symm ⟨k, hin, range_mem_inY hex.2 hk⟩
    subst this; exact hex
  · obtain ⟨j, hj, eW, heW, xW, hxW, -, hkW⟩ := hs.inited ι y c hreg k hin
    exact absurd hkW (hfr j eW xW hj heW hxW)

/-- 연 불변식의 정확한 읽기 -/
theorem opens_hR (h : StepW WS acts n t rs W yy e cre r' W') {ι : Nat}
    (hop : Opens rs W t e ι) {y : ILoc} {c : Nat} (hreg : W.reg ι = some (y, c)) :
    ∀ e', trace (upd acts n (some yy)) n = some e' →
      ∃ b, actAt (dataReg y.a) e' = some b ∧ reading b ∧ ExactSC y b := by
  intro e' he'
  cases ev_eq h he'
  obtain ⟨y', c', b, hreg', -, hb, hrb, hex⟩ := hop
  rw [hreg] at hreg'; cases hreg'
  exact ⟨b, hb, hrb, hex⟩

/-- 이미 쓰인 바이트에는 새 초기화 쓰기가 닿지 않는다 -/
theorem fresh_no (h : StepW WS acts n t rs W yy e cre r' W') {a k j : Nat} (hj : j < n)
    (hw : WritesAt acts (dataReg a) k j) {x0 : Act} (hx : actAt (dataReg a) e = some x0)
    (hk : k ∈ range x0) : ord? x0 ≠ some .INIT := by
  intro hi
  obtain ⟨eW, heW, xW, hxW, -, hkW⟩ := hw
  exact h.fresh (dataReg a) x0 hx hi j eW xW hj heW hxW ⟨k, hkW, hk⟩

theorem reach_of_hbTo (h : StepW WS acts n t rs W yy e cre r' W') {j : Nat}
    (hj : j = n ∨ HbTo (upd acts n (some yy)) (n + 1) j n) :
    Reach (upd acts n (some yy)) (n + 1) j (some t) :=
  ⟨n, ⟨by omega, ⟨yy, by simp [upd], h.ho⟩, fun _ h1 h2 => by omega⟩, hj⟩

/-- 앎의 출처에서: 등록되어 있고, `t`에 이르며, 새 스텝에 이른다 -/
theorem ksrc_ok (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {ι : Nat}
    {p : ILoc × Nat} (hk : KSrc acts yy rs W t n e cre ι p) :
    W'.reg ι = some p ∧ (p.2 = n ∨ HbTo (upd acts n (some yy)) (n + 1) p.2 n) := by
  rcases hk with hk | ⟨ι2, hop, hki⟩ | ⟨y0, hc, rfl⟩ | ⟨hr, hlt, ⟨x, hx, hev⟩, hh, hyy⟩
  · obtain ⟨hr, hre⟩ := hs.know _ ι p hk
    exact ⟨h.reg ι p hr, .inr (hbTo_step h.ho hre)⟩
  · obtain ⟨y2, c2, b, hreg2, hkn2, -⟩ := id hop
    obtain ⟨hr, w, hanc, hpw⟩ := (hs.atom ι2 y2 c2 hreg2).2.2 ι p hki
    exact ⟨h.reg ι p hr, .inr (hbTo_open h.ho (hs.know _ ι2 _ hkn2).2 hanc hpw (opens_hR h hop hreg2))⟩
  · exact ⟨h.creReg ι y0 hc, .inl rfl⟩
  · refine ⟨h.reg ι p hr, .inr fun acts' hag _ => ?_⟩
    refine .single (.ext (x := x) (h := hh) (y := yy.2) hlt ?_ ?_ hev)
    · rw [hag _ (by omega)]; simp [upd, show p.2 ≠ n by omega, hx]
    · rw [hag n (by omega)]; simp only [upd, ite_true]; rw [← hyy]

/-- 새로 쓰인 불변식의 새 닻은 새 스텝이다 -/
theorem tch_anchor (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {ι c : Nat}
    {y : ILoc} (hreg : W'.reg ι = some (y, c)) (ht : WritesY (upd acts n (some yy)) y n ∨ W.reg ι = none) :
    Anchor (upd acts n (some yy)) (n + 1) y c n := by
  cases hW : W.reg ι with
  | none =>
    rcases h.regNew ι _ hreg with hr | ⟨y0, -, hp⟩
    · rw [hW] at hr; cases hr
    · cases hp; exact .inl ⟨rfl, fun j h1 h2 => by omega⟩
  | some p =>
    have := h.reg ι p hW
    rw [hreg] at this; cases this
    rcases ht with hwy | hn
    · obtain ⟨e', x', k, he', hx', hw, hk, hin⟩ := hwy
      cases ev_eq h he'
      obtain ⟨j, hj, hwj⟩ := hs.inited ι y c hW k hin
      have hi := fresh_no h hj hwj hx' hk
      exact anchor_write (hs.atom ι y c hW).1.1 ⟨e, x', he', hx', hw, inv_exact hs h hW hx' hk hin hi⟩
    · rw [hW] at hn; cases hn

/-- 위치 규율이 남거나(옛 불변식) 새로 선다(만든 불변식) -/
theorem atomLoc_new (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {ι c : Nat}
    {y : ILoc} (hreg : W'.reg ι = some (y, c)) : AtomLoc (upd acts n (some yy)) (n + 1) y c := by
  rcases h.regNew ι _ hreg with hW | ⟨y0, hc, hp⟩
  · obtain ⟨hcn, hloc⟩ := (hs.atom ι y c hW).1
    refine ⟨by omega, fun j eJ x0 hj hJ hx hov => ?_⟩
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [trace_upd_lt hjn] at hJ
      rcases hloc j eJ x0 hjn hJ hx hov with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl (hbTo_keep h1)))
      · exact .inr (.inr (.inr h1))
    · have : j = n := by omega
      subst this
      cases ev_eq h hJ
      by_cases hi : ord? x0 = some .INIT
      · exact .inr (.inr (.inr hi))
      · obtain ⟨k, hk, hin⟩ := hov
        exact .inl ⟨hcn, inv_exact hs h hW hx hk hin hi⟩
  · cases hp
    refine ⟨by omega, fun j eJ x0 hj hJ hx hov => ?_⟩
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [trace_upd_lt hjn] at hJ
      by_cases hi : ord? x0 = some .INIT
      · exact .inr (.inr (.inr hi))
      · obtain ⟨k, hk, hin⟩ := hov
        obtain ⟨v, hv⟩ := h.creFull ι y hc k hin
        exact .inr (.inr (.inl (hbTo_step h.ho (hs.own t y.a k 1 v hv j eJ x0 hjn hJ hx hk hi (.inr rfl)))))
    · exact .inr (.inl (by omega))

/-- 불변식 내용의 앎이 닻에 이른다 -/
theorem inv_ki (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {ι c : Nat}
    {y : ILoc} (hreg : W'.reg ι = some (y, c)) :
    ∀ ι' p, W'.ki ι ι' = some p → W'.reg ι' = some p ∧
      ∃ w, Anchor (upd acts n (some yy)) (n + 1) y c w ∧
        (p.2 = w ∨ HbTo (upd acts n (some yy)) (n + 1) p.2 w) := by
  by_cases ht : Tch (upd acts n (some yy)) n W W' ι
  · obtain ⟨y', c', hreg', ht'⟩ := ht
    rw [hreg] at hreg'; cases hreg'
    have hanc := tch_anchor hs h hreg ht'
    intro ι' p hp
    obtain ⟨hr, hpn⟩ := ksrc_ok hs h (h.isrc ι ⟨y, c, hreg, ht'⟩ ι' p hp)
    exact ⟨hr, n, hanc, hpn⟩
  · have hW : W.reg ι = some (y, c) := by
      cases hW : W.reg ι with
      | none => exact absurd ⟨y, c, hreg, .inr hW⟩ ht
      | some p => have := h.reg ι p hW; rw [hreg] at this; rw [this]
    have hnw : ¬ WritesY (upd acts n (some yy)) y n := fun hw => ht ⟨y, c, hreg, .inl hw⟩
    obtain ⟨-, hkshr⟩ := h.keep ι ht
    obtain ⟨-, -, hki⟩ := hs.atom ι y c hW
    intro ι' p hp
    obtain ⟨hr, w, hanc, hpw⟩ := hki ι' p (hkshr ι' p hp)
    refine ⟨h.reg ι' p hr, w, anchor_keep hanc hnw, ?_⟩
    rcases hpw with h1 | h1
    · exact .inl h1
    · exact .inr (hbTo_keep h1)

/-! ### 몫 덮기 -/

theorem frS_le_one {rs : Option Nat → OwnR G} {W : World G} (hc : Compat2 rs W) {L : List (Option Nat)}
    {M : List Nat} (hL : L.Nodup) (hM : M.Nodup) (a k : Nat) : frS rs W L M a k ≤ 1 :=
  fsum_two_le L M (fun u => (rs u).heap) W.ri (hc L M hL hM).1 (a, k)

theorem frS_cons {rs : Option Nat → OwnR G} {W : World G} (u : Option Nat) (L : List (Option Nat))
    (M : List Nat) (a k : Nat) : frS rs W (u :: L) M a k = fr ((rs u).heap (a, k)) + frS rs W L M a k := by
  simp only [frS, fsum_cons]; grind

theorem fr_not_own {c : CellR Nat} (h : ∀ q v, c ≠ .own q v) : fr c = 0 := by
  cases c with
  | own q v => exact absurd rfl (h q v)
  | _ => rfl

theorem frS_zero {rs : Option Nat → OwnR G} {W : World G} {L : List (Option Nat)} {M : List Nat} {a k : Nat}
    (hL : ∀ u q v, (rs u).heap (a, k) ≠ .own q v) (hM : ∀ ι q v, W.ri ι (a, k) ≠ .own q v) :
    frS rs W L M a k = 0 := by
  simp only [frS]
  rw [fsum_zero (fun u _ => fr_not_own (hL u)), fsum_zero (fun ι _ => fr_not_own (hM ι))]
  grind

/-- 몫 덮기에서 소유권-hb 불변식이 나온다 -/
theorem own_of_cov {acts : Nat → Option (Actor × WAct)} {n : Nat} {rs : Option Nat → OwnR G} {W : World G}
    (hcov : Cov acts n rs W) (hc : Compat2 rs W) : Own acts n fun u => (rs u).heap := by
  intro t a k q v hq j e x hj he hx hk hi hwq
  apply Classical.byContradiction
  intro hn
  have h1 := hcov j e x a k hj he hx hk hi [some t] [] (by simp) (by simp) (by simpa using hn) (by simp)
  have hq01 : 0 < q ∧ q ≤ 1 := cellOne (compat2_h hc (some t)) hq
  simp only [frS, fsum_cons, fsum_nil, hq, fr] at h1
  rcases hwq with hw | h2
  · have := h1.2 hw; grind
  · grind

/-- 몫 덮기에서 불변식 내용의 소유권-hb 불변식이 나온다 -/
theorem ownInv_of_cov {acts : Nat → Option (Actor × WAct)} {n : Nat} {rs : Option Nat → OwnR G}
    {W : World G} (hcov : Cov acts n rs W) (hc : Compat2 rs W) {ι c : Nat} {y : ILoc}
    (hreg : W.reg ι = some (y, c)) (hpl : ∀ w, W.anc ι = some w → W.reg ι = none) : OwnInv acts n y c (W.ri ι) := by
  intro a k q v hq j e x hj he hx hk hi hwq
  apply Classical.byContradiction
  intro hn
  have hnr : ¬ RchI acts n W j ι := by
    rintro (⟨y', c', hr', w, hanc, hjw⟩ | ⟨w, hw, -⟩)
    · rw [hreg] at hr'; cases hr'
      exact hn ⟨w, hanc, hjw⟩
    · rw [hpl w hw] at hreg; cases hreg
  have h1 := hcov j e x a k hj he hx hk hi [] [ι] (by simp) (by simp) (by simp) (by simpa using hnr)
  have hq01 : 0 < q ∧ q ≤ 1 := cellOne (compat2_i hc ι) hq
  simp only [frS, fsum_cons, fsum_nil, hq, fr] at h1
  rcases hwq with hw | h2
  · have := h1.2 hw; grind
  · grind

theorem rchI_keep (h : StepW WS acts n t rs W yy e cre r' W') {j ι : Nat}
    (ht : ¬ Tch (upd acts n (some yy)) n W W' ι) (hr : RchI acts n W j ι) :
    RchI (upd acts n (some yy)) (n + 1) W' j ι := by
  obtain ⟨y, c, hreg, w, hanc, hjw⟩ | ⟨w, hw, hjw⟩ := hr
  case inr => exact .inr ⟨w, by rw [h.anc.1]; exact hw, hjw.imp id hbTo_keep⟩
  have hreg' := h.reg ι _ hreg
  have hnw : ¬ WritesY (upd acts n (some yy)) y n := fun hw => ht ⟨y, c, hreg', .inl hw⟩
  refine .inl ⟨y, c, hreg', w, anchor_keep hanc hnw, ?_⟩
  rcases hjw with h1 | h1
  · exact .inl h1
  · exact .inr (hbTo_keep h1)

theorem rchI_tch (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {j ι : Nat}
    (ht : Tch (upd acts n (some yy)) n W W' ι) (hj : j = n ∨ HbTo (upd acts n (some yy)) (n + 1) j n) :
    RchI (upd acts n (some yy)) (n + 1) W' j ι := by
  obtain ⟨y, c, hreg, ht'⟩ := ht
  exact .inl ⟨y, c, hreg, n, tch_anchor hs h hreg ht', hj⟩

theorem rchI_open (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {j ι : Nat}
    (hop : Opens rs W t e ι) (hr : RchI acts n W j ι) : HbTo (upd acts n (some yy)) (n + 1) j n := by
  obtain ⟨y', c', b, hreg', hkn, -⟩ := id hop
  obtain ⟨y, c, hreg, w, hanc, hjw⟩ | ⟨w, hw, -⟩ := hr
  case inr => rw [hs.pool ι w hw] at hreg'; cases hreg'
  rw [hreg] at hreg'; cases hreg'
  exact hbTo_open h.ho (hs.know _ ι _ hkn).2 hanc hjw (opens_hR h hop hreg)

/-- `t` 아닌 주인의 몫은 그대로다 -/
theorem fsumL_eq {L : List (Option Nat)} (hL : ∀ u ∈ L, u ≠ some t) (a k : Nat) :
    fsum L (fun u => fr ((setR rs (some t) r' u).heap (a, k))) = fsum L (fun u => fr ((rs u).heap (a, k))) :=
  fsum_congr fun u hu => by simp [setR, hL u hu]

/-- 건드리지 않은 불변식의 몫은 줄기만 한다 -/
theorem fsumM_le (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') {M : List Nat}
    (hM : ∀ ι ∈ M, ¬ Tch (upd acts n (some yy)) n W W' ι) (a k : Nat) :
    fsum M (fun ι => fr (W'.ri ι (a, k))) ≤ fsum M (fun ι => fr (W.ri ι (a, k))) := by
  apply fsum_le
  intro ι hι
  have h0 := (fr_nonneg (compat2_i hs.compat ι (a, k))).1
  cases hc : W'.ri ι (a, k) with
  | own q v =>
    obtain ⟨q0, hq0, hle⟩ := (h.keep ι (hM ι hι)).1 a k q v hc
    rw [hq0]; exact hle
  | none => exact h0
  | bad => exact h0

/-- **몫 덮기의 보존** -/
theorem cov_new (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') :
    Cov (upd acts n (some yy)) (n + 1) (setR rs (some t) r') W' := by
  intro j eJ x a k hj hJ hx hk hi L M hL hM hLr hMr
  have hvr : RA.valid r'.heap := by have := compat2_h h.comp (some t); simpa [setR] using this
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [trace_upd_lt hjn] at hJ
    by_cases hA : HbTo (upd acts n (some yy)) (n + 1) j n
    · have hLt : ∀ u ∈ L, u ≠ some t := by
        intro u hu heq; subst heq; exact hLr _ hu (reach_of_hbTo h (.inr hA))
      have hMt : ∀ ι ∈ M, ¬ Tch (upd acts n (some yy)) n W W' ι :=
        fun ι hι ht => hMr ι hι (rchI_tch hs h ht (.inr hA))
      have e1 := fsumL_eq (rs := rs) (r' := r') hLt a k
      have e2 := fsumM_le hs h hMt a k
      have hc := hs.cov j eJ x a k hjn hJ hx hk hi L M hL hM
        (fun u hu hr => hLr u hu (reach_other hr (by rw [h.ho]; exact Ne.symm (hLt u hu))))
        (fun ι hι hr => hMr ι hι (rchI_keep h (hMt ι hι) hr))
      simp only [frS] at hc ⊢
      exact ⟨by grind, fun hw => by have := hc.2 hw; grind⟩
    · have htn : ¬ Reach acts n j (some t) := fun hr => hA (hbTo_step h.ho hr)
      classical
      let P : Nat → Bool := fun ι => decide (Opens rs W t e ι ∨ Tch (upd acts n (some yy)) n W W' ι)
      have hPM : ∀ ι ∈ M.filter P, Opens rs W t e ι ∨ Tch (upd acts n (some yy)) n W W' ι := by
        intro ι hι; have := (List.mem_filter.1 hι).2; simpa [P] using this
      have hRu : ∀ ι ∈ M.filter (fun ι => !P ι),
          ¬ (Opens rs W t e ι ∨ Tch (upd acts n (some yy)) n W W' ι) := by
        intro ι hι; have := (List.mem_filter.1 hι).2; simpa [P] using this
      have hRM : ∀ ι ∈ M.filter (fun ι => !P ι), ι ∈ M := fun ι hι => (List.mem_filter.1 hι).1
      obtain ⟨Op, hOp, hOpo, hcons⟩ := (h.cons a k (M.filter P) (nodup_filter _ hM) hPM).resolve_left
        fun hv => hv j eJ x hjn hJ hx hk
      have hL't : ∀ u ∈ L.erase (some t), u ≠ some t := by
        intro u hu heq; subst heq; exact hL.not_mem_erase hu
      have hLo : (some t :: L.erase (some t)).Nodup :=
        List.nodup_cons.2 ⟨hL.not_mem_erase, hL.erase _⟩
      have hMo : (Op ++ M.filter (fun ι => !P ι)).Nodup := by
        refine List.nodup_append.2 ⟨hOp, nodup_filter _ hM, fun a ha b hb hab => ?_⟩
        subst hab; exact hRu a hb (.inl (hOpo a ha))
      have hc := hs.cov j eJ x a k hjn hJ hx hk hi _ _ hLo hMo ?_ ?_
      · have e2 := fsum_filter M P (fun ι => fr (W'.ri ι (a, k)))
        have e3 := fsumM_le hs h (M := M.filter (fun ι => !P ι)) (fun ι hι ht => hRu ι hι (.inr ht)) a k
        have e4 : fsum L (fun u => fr ((setR rs (some t) r' u).heap (a, k))) ≤
            fr (r'.heap (a, k)) + fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) := by
          rw [← fsumL_eq (rs := rs) (r' := r') hL't a k]
          by_cases htL : some t ∈ L
          · rw [fsum_erase htL]; simp [setR]
          · rw [List.erase_of_not_mem htL]; have := (fr_nonneg (hvr (a, k))).1; grind
        have e5 := fsum_append Op (M.filter (fun ι => !P ι)) (fun ι => fr (W.ri ι (a, k)))
        simp only [frS, fsum_cons] at hc ⊢
        exact ⟨by grind, fun hw => by have := hc.2 hw; grind⟩
      · intro u hu hr
        cases hu with
        | head => exact htn hr
        | tail _ hu' =>
          exact hLr u (List.mem_of_mem_erase hu') (reach_other hr (by rw [h.ho]; exact Ne.symm (hL't u hu')))
      · intro ι hι hr
        rcases List.mem_append.1 hι with h1 | h1
        · exact hA (rchI_open hs h (hOpo ι h1) hr)
        · exact hMr ι (hRM ι h1) (rchI_keep h (fun ht => hRu ι h1 (.inr ht)) hr)
  · have hjn' : j = n := by omega
    subst j
    cases ev_eq h hJ
    have hLt : ∀ u ∈ L, u ≠ some t := by
      intro u hu heq; subst heq; exact hLr _ hu (reach_of_hbTo h (.inl rfl))
    have hMt : ∀ ι ∈ M, ¬ Tch (upd acts n (some yy)) n W W' ι :=
      fun ι hι ht => hMr ι hι (rchI_tch hs h ht (.inl rfl))
    have e1 := fsumL_eq (rs := rs) (r' := r') hLt a k
    have e2 := fsumM_le hs h hMt a k
    have hle : frS (setR rs (some t) r') W' L M a k ≤ frS rs W L M a k := by
      simp only [frS]; grind
    rcases h.acc a x k hx hk hi with ⟨q, v, hq, hqw⟩ | ⟨ι, y, c, hreg, -, hya, hex⟩ | hfr
    · have hb := frS_le_one hs.compat (L := some t :: L) (M := M)
        (List.nodup_cons.2 ⟨fun hm => hLt _ hm rfl, hL⟩) hM a k
      rw [frS_cons, hq] at hb
      have hq01 := heap_cell hs hq
      simp only [fr] at hb
      exact ⟨by grind, fun hw => by have := hqw hw; grind⟩
    · have hin := range_mem_inY hex.2 hk
      obtain ⟨h1, h2⟩ := hs.excl ι y c hreg k hin
      subst hya
      have h0 : frS rs W L M y.a k = 0 :=
        frS_zero (fun u q v hq => by rw [h1 u] at hq; cases hq) (fun ι q v hq => by rw [h2 ι] at hq; cases hq)
      exact ⟨by grind, fun _ => by grind⟩
    · have nown : ∀ (v : Nat), MemIs acts n a k v → False := by
        intro v hm
        obtain ⟨j', -, -, ⟨hj', ⟨eW, heW, xW, hxW, -, hkW⟩, -⟩, -⟩ := hm
        exact hfr j' eW xW hj' heW hxW hkW
      have h0 : frS rs W L M a k = 0 :=
        frS_zero (fun u q v hq => nown v (hs.agree u a k q v hq))
          (fun ι q v hq => nown v (hs.agreeI ι a k q v hq))
      exact ⟨by grind, fun _ => by grind⟩

theorem noRace_hb {n : Nat} {y : Actor × WAct} (hnone : ∀ i, n ≤ i → acts i = none)
    (H : ∀ r j eJ eN a b, j < n → trace acts j = some eJ → trace (upd acts n (some y)) n = some eN →
      actAt r eJ = some a → actAt r eN = some b → overlap a b → (writing a ∨ writing b) →
      ¬ sync a b → ¬ LenRd r a → ¬ LenRd r b → hbMin (upd acts n (some y)) j n ∨ ord? a = some .INIT) :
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
  rcases H r j eJ eN a b hjn hJ hN ha hb hov hw hs hla hlb with hh | hinit
  · exact h1 hh
  · apply h1
    refine .single (.init (r := r) hjn ?_ hinit ?_ hov)
    · rw [trace_upd_lt hjn, hJ]; exact ha
    · rw [hN]; exact hb

/-- 온전한 권한 옆의 칸은 비어 있다 -/
theorem none_of_full (hs : SIw WS acts n rs W) {u : Option Nat} (hu : u ≠ some t) {a k : Nat} {v : Nat}
    (hv : (rs (some t)).heap (a, k) = .own 1 v) : (rs u).heap (a, k) = .none := by
  cases hc : (rs u).heap (a, k) with
  | none => rfl
  | own q v' =>
    have := cellPair (compat2_hh hs.compat (Ne.symm hu)) hv hc
    grind
  | bad =>
    have := compat2_h hs.compat u (a, k)
    rw [hc] at this; exact this.elim

/-- 접근 규율을 지킨 스텝은 레이스가 없다 -/
theorem siw_race (hs : SIw WS acts n rs W) (h : StepA acts n t rs W yy e) :
    NoRaceAt (upd acts n (some yy)) n := by
  have hlen' : ∀ j y, j ≤ n → upd acts n (some yy) j = some y → ∀ z ∈ y.2.mem, LenOk z := by
    intro j y hj hy
    by_cases hjn : j = n
    · subst hjn; simp [upd] at hy; subst hy; exact h.len
    · exact hs.lenOk j y (by omega) (by simpa [upd, hjn] using hy)
  have hag : ∀ i, i < n → upd acts n (some yy) i = acts i := fun i hi => by
    simp [upd, show i ≠ n by omega]
  apply noRace_hb hs.none
  intro r j eJ eN a b hjn hJ hN ha hb hov hw hsy hla hlb
  rw [h.he] at hN; cases hN
  by_cases hbi : ord? b = some .INIT
  · exact absurd hov (h.fresh r b hb hbi j eJ a hjn hJ ha)
  by_cases hai : ord? a = some .INIT
  · exact .inr hai
  left
  cases hfld : r.fld with
  | DATA =>
    have hr : r = dataReg r.addr := by cases r; simp_all [dataReg]
    obtain ⟨k, hka, hkb⟩ := hov
    rw [hr] at ha hb
    rcases h.acc r.addr b k hb hkb hbi with ⟨q, v, hq, hqw⟩ | ⟨ι, y, c, hreg, hkn, hya, hex⟩ | hfr
    · refine hbMin_of_reach (hs.own t r.addr k q v hq j eJ a hjn hJ ha hka hai ?_) hag (by simp [upd]) h.ho
      rcases hw with h1 | h1
      · exact .inl h1
      · exact .inr (hqw h1)
    · rw [← hya] at ha hb
      exact atom_ok h.ho (hs.know _ ι _ hkn).2 (hs.atom ι y c hreg).1 hjn hJ h.he ha hb hex
        ⟨k, hka, hkb⟩ hsy
    · exact absurd hka (hfr j eJ a hjn hJ ha)
  | LEN =>
    exfalso
    have hA := lenShape_of hlen' j eJ r a (by omega) (by rw [trace_upd_lt hjn]; exact hJ) hfld ha
    have hB := lenShape_of hlen' n e r b (Nat.le_refl n) h.he hfld hb
    rcases hA with h1 | ⟨l, v, nt, rfl⟩ | ⟨hA1, hA2⟩
    · exact hai h1
    · exact hla ⟨hfld, l, v, nt, rfl⟩
    rcases hB with h1 | ⟨l, v, nt, rfl⟩ | ⟨hB1, hB2⟩
    · exact hbi h1
    · exact hlb ⟨hfld, l, v, nt, rfl⟩
    exact hsy ⟨by unfold same; rw [hA2, hB2], hA1, hB1⟩

/-- **일반 스텝 정리**: 의무를 진 스텝은 레이스가 없고 불변식을 포함한 상태 해석을 다시 세운다 -/
theorem siw_step (hs : SIw WS acts n rs W) (h : StepW WS acts n t rs W yy e cre r' W') :
    NoRaceAt (upd acts n (some yy)) n ∧
      SIw WS (upd acts n (some yy)) (n + 1) (setR rs (some t) r') W' := by
  have hlen' : ∀ j y, j ≤ n → upd acts n (some yy) j = some y → ∀ z ∈ y.2.mem, LenOk z := by
    intro j y hj hy
    by_cases hjn : j = n
    · subst hjn; simp [upd] at hy; subst hy; exact h.len
    · exact hs.lenOk j y (by omega) (by simpa [upd, hjn] using hy)
  have hag : ∀ i, i < n → upd acts n (some yy) i = acts i := fun i hi => by
    simp [upd, show i ≠ n by omega]
  have hpl : ∀ ι w, W'.anc ι = some w → W'.reg ι = none := fun ι w hw => by
    rw [h.anc.1] at hw
    cases hr : W'.reg ι with
    | none => rfl
    | some p =>
      rcases h.regNew ι p hr with h1 | ⟨y0, h1, -⟩
      · rw [hs.pool ι w hw] at h1; cases h1
      · rw [h.anc.2 ι y0 h1] at hw; cases hw
  refine ⟨siw_race hs ⟨h.ho, h.he, h.acc, h.fresh, h.len⟩, ?_⟩
  refine ⟨fun i hi => by simp [upd, show i ≠ n by omega, hs.none i (by omega)],
    fun j y hj hy => hlen' j y (by omega) hy, h.comp, own_of_cov (cov_new hs h) h.comp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, cov_new hs h, h.ws, hpl⟩
  · -- know
    intro u ι p hk
    by_cases hu : u = some t
    · simp only [setR, hu, ↓reduceIte] at hk
      obtain ⟨hr, hpn⟩ := ksrc_ok hs h (h.ksrc ι p hk)
      subst hu
      exact ⟨hr, reach_of_hbTo h hpn⟩
    · simp only [setR, hu, ↓reduceIte] at hk
      obtain ⟨hr, hre⟩ := hs.know u ι p hk
      exact ⟨h.reg ι p hr, reach_other hre (by rw [h.ho]; exact Ne.symm hu)⟩
  · -- atom
    intro ι y c hreg
    exact ⟨atomLoc_new hs h hreg, ownInv_of_cov (cov_new hs h) h.comp hreg (hpl ι), inv_ki hs h hreg⟩
  · -- excl
    intro ι y c hreg k hin
    refine ⟨fun u => ?_, (h.excl ι y c hreg k hin).2⟩
    by_cases hu : u = some t
    · simp only [setR, hu, ↓reduceIte]; exact (h.excl ι y c hreg k hin).1
    · simp only [setR, hu, ↓reduceIte]
      rcases h.regNew ι _ hreg with hW | ⟨y0, hc, hp⟩
      · exact (hs.excl ι y c hW k hin).1 u
      · cases hp
        obtain ⟨v, hv⟩ := h.creFull ι y hc k hin
        exact none_of_full hs hu hv
  · -- disj
    intro ι ι' y y' c c' hr hr' hya ⟨k, hk, hk'⟩
    rcases h.regNew ι _ hr with hW | ⟨y0, hc, hp⟩ <;> rcases h.regNew ι' _ hr' with hW' | ⟨y0', hc', hp'⟩
    · exact hs.disj ι ι' y y' c c' hW hW' hya ⟨k, hk, hk'⟩
    · cases hp'
      obtain ⟨v, hv⟩ := h.creFull ι' y' hc' k hk'
      have := (hs.excl ι y c hW k hk).1 (some t)
      rw [hya, hv] at this; cases this
    · cases hp
      obtain ⟨v, hv⟩ := h.creFull ι y hc k hk
      have := (hs.excl ι' y' c' hW' k hk').1 (some t)
      rw [← hya, hv] at this; cases this
    · rw [hc] at hc'
      cases hc'; cases hp; cases hp'; rfl
  · -- inited
    intro ι y c hreg k hin
    rcases h.regNew ι _ hreg with hW | ⟨y0, hc, hp⟩
    · obtain ⟨j, hj, hw⟩ := hs.inited ι y c hW k hin
      exact ⟨j, by omega, (writesAt_upd_lt hj).mpr hw⟩
    · cases hp
      obtain ⟨v, hv⟩ := h.creFull ι y hc k hin
      obtain ⟨j, -, -, ⟨hj, hw, -⟩, -⟩ := hs.agree (some t) y.a k 1 v hv
      exact ⟨j, by omega, (writesAt_upd_lt hj).mpr hw⟩
  · -- agree
    intro u a k q v hq
    by_cases hu : u = some t
    · simp only [setR, hu, ↓reduceIte] at hq; exact h.val a k q v hq
    · simp only [setR, hu, ↓reduceIte] at hq
      exact held_mem hs h (.inl ⟨u, hu, hq⟩) (hs.agree u a k q v hq)
  · -- agreeI
    intro ι a k q v hq
    by_cases ht : Tch (upd acts n (some yy)) n W W' ι
    · exact h.valI ι ht a k q v hq
    · obtain ⟨q0, hq0, -⟩ := (h.keep ι ht).1 a k q v hq
      exact held_mem hs h (.inr ⟨ι, hq0⟩) (hs.agreeI ι a k q0 v hq0)

end proof

end Jeongbon.Logic.Conc
