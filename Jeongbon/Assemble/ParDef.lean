import Jeongbon.Logic.Open

/-!
# 여러 스레드 조립: 상태 해석 (무신뢰, design.md 8.6)

- `ConcMod`: 모듈이 낼 것. 시작 함수의 증명(공유 메모리 전부를 갖고 시작해 불변식들을 세운다), export마다의 스레드 증명.
- `PS`: 실행 전체의 상태 해석. 저장소·가상 저장소·불변식·선형화 기록(`LinRun`)이 맞물린다.
- `create_all`: 시작 함수가 끝난 순간 불변식들을 한꺼번에 만든다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

/-! ## 선형화 기록 -/

section lin
variable {S : ConcSpec}

theorem linRun_pending {h : List Ev} {a st} (hl : LinRun S h a st) : ∀ t, pending h t = none ↔ st t = .idle := by
  induction hl with
  | nil => intro t; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | instantiate _ ih | instantiated _ ih | terminate _ ih => intro t; rw [pending_snoc]; exact ih t
  | @call _ _ _ u _ _ _ _ _ ih =>
    intro t; rw [pending_snoc]; simp only [pendStep, upd]
    split
    · simp
    · exact ih t
  | @lin _ _ _ u _ _ _ _ h1 _ ih =>
    intro t; simp only [upd]
    split
    · subst t; rw [ih u, h1]; simp
    · exact ih t
  | @ret _ _ _ u _ _ _ ih | @trap _ _ _ u _ _ _ _ _ _ ih =>
    intro t; rw [pending_snoc]; simp only [pendStep, upd]
    split
    · simp
    · exact ih t

theorem concOk_prefix {h : List Ev} {a st} (hl : LinRun S h a st) : ∀ t, t <+: h → ConcOk S t := by
  induction hl with
  | nil => intro t ht; rw [List.prefix_nil.1 ht]; exact ⟨_, _, .nil⟩
  | lin _ _ _ ih => exact ih
  | instantiate h ih => exact fun t ht => (List.prefix_concat_iff.1 ht).elim (fun e => e ▸ ⟨_, _, .instantiate h⟩) (ih t)
  | instantiated h ih => exact fun t ht => (List.prefix_concat_iff.1 ht).elim (fun e => e ▸ ⟨_, _, .instantiated h⟩) (ih t)
  | terminate h ih => exact fun t ht => (List.prefix_concat_iff.1 ht).elim (fun e => e ▸ ⟨_, _, .terminate h⟩) (ih t)
  | call h h1 ih => exact fun t ht => (List.prefix_concat_iff.1 ht).elim (fun e => e ▸ ⟨_, _, .call h h1⟩) (ih t)
  | ret h h1 ih => exact fun t ht => (List.prefix_concat_iff.1 ht).elim (fun e => e ▸ ⟨_, _, .ret h h1⟩) (ih t)
  | trap h h1 h2 ih => exact fun t ht => (List.prefix_concat_iff.1 ht).elim (fun e => e ▸ ⟨_, _, .trap h h1 h2⟩) (ih t)

end lin

/-! ## 불변식 한꺼번에 만들기 -/

section create
variable {A U : Type} [RA U]

/-- 시작이 끝난 자원을 불변식들의 처음 내용으로 나눈다. 남는 것은 버린다. -/
def Splits (K : Nat → Meaning (GG A U)) (busy : Nat → (Nat → Nat) → Prop) : List (Nat × ILoc) → SHeap → GG A U → Prop
  | [], _, _ => True
  | (ι, y) :: L, h, g => ∃ (f : Nat → Nat) (h' ri : SHeap) (g' gi : GG A U),
      (∀ k, inY y k → h (y.a, k) = .own 1 (f k)) ∧ Upd h (h' ⊙ ri) ∧ Upd g (g' ⊙ gi) ∧ FromH h h' ∧ FromH h ri ∧
      (∀ k, inY y k → h' (y.a, k) = .none ∧ ri (y.a, k) = .none) ∧ K ι f ri gi (fun _ => none) ∧ ¬ Busy busy ι y f ∧
      (∀ b, g'.1 = .some b ∨ gi.1 = .some b → g.1 = .some b) ∧ Splits K busy L h' g'

theorem setR_setR {Res : Type} (rs : Option Nat → Res) (u : Option Nat) (r r' : Res) : setR (setR rs u r) u r' = setR rs u r' := by
  funext v; simp only [setR]; split <;> rfl

theorem valY_uniq {acts : Nat → Option (Actor × WAct)} {n : Nat} {y : ILoc} {f f' : Nat → Nat} (h : ValY acts n y f) (h' : ValY acts n y f') :
    ∀ k, inY y k → f' k = f k := fun k hk => memIs_uniq (h' k hk) (h k hk)

theorem busy_uniq {busy : Nat → (Nat → Nat) → Prop} {ι : Nat} {y : ILoc} {f f' : Nat → Nat} (h : ∀ k, inY y k → f' k = f k) (hb : Busy busy ι y f') :
    Busy busy ι y f := by
  obtain ⟨g, h1, h2⟩ := hb
  exact ⟨g, fun k hk => (h1 k hk).trans (h k hk), h2⟩

variable {K : Nat → Meaning (GG A U)} {busy : Nat → (Nat → Nat) → Prop} {acts : Nat → Option (Actor × WAct)} {n t : Nat}

theorem create_all (hL : LastOf acts (n + 1) (some t) n) : ∀ (L : List (Nat × ILoc)) {rs : Option Nat → OwnR (GG A U)} {W : World (GG A U)},
    SIw (WSof K) acts (n + 1) rs W → (L.map (·.1)).Nodup → (∀ ι ∈ L.map (·.1), W.reg ι = none ∧ W.ri ι = RA.unit ∧ W.gi ι = RA.unit) →
    Splits K busy L (rs (some t)).heap (rs (some t)).ghost →
    ∃ o' W', SIw (WSof K) acts (n + 1) (setR rs (some t) o') W' ∧
      (∀ ι p, W'.reg ι = some p ↔ W.reg ι = some p ∨ ∃ y, (ι, y) ∈ L ∧ p = (y, n)) ∧
      (∀ ι a k q v, W'.ri ι (a, k) = .own q v → W.ri ι (a, k) = .own q v ∨ ∃ q0, (rs (some t)).heap (a, k) = .own q0 v) ∧
      (∀ b, o'.ghost.1 = .some b → (rs (some t)).ghost.1 = .some b) ∧
      (∀ ι b, (W'.gi ι).1 = .some b → (W.gi ι).1 = .some b ∨ (rs (some t)).ghost.1 = .some b) ∧
      (∀ ι y f, (ι, y) ∈ L → ValY acts (n + 1) y f → ¬ Busy busy ι y f)
  | [], rs, W, hs, _, _, _ => by
    refine ⟨rs (some t), W, ?_, fun ι p => ⟨.inl, fun h => ?_⟩, fun _ _ _ _ _ h => .inl h, fun _ h => h, fun _ _ h => .inl h, fun _ _ _ h => by cases h⟩
    · rwa [show setR rs (some t) (rs (some t)) = rs from funext fun v => by simp only [setR]; split <;> simp_all]
    · rcases h with h | ⟨_, h, -⟩
      · exact h
      · cases h
  | (ι, y) :: L, rs, W, hs, hnd, hem, hsp => by
    obtain ⟨f, h', ri, g', gi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsp
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨e1, e2, e3⟩ := hem ι (.head _)
    have hval : ValY acts (n + 1) y f := fun k hk => hs.agree (some t) y.a k 1 (f k) (h1 k hk)
    have hs' := siw_create hs hL (y := y) (ki := fun _ => none) e1 e2 e3 (fun k hk => ⟨f k, h1 k hk⟩) h2 h3 h4 h5
      (fun k hk => (h6 k hk).1) (fun k hk => (h6 k hk).2) (fun _ _ h => by cases h) (fun j _ _ hj hj' => by omega) (by
        intro ι' y' c' hr
        by_cases hι : ι' = ι
        · subst hι
          simp only [World.add, upd, ite_true, Option.some.injEq, Prod.mk.injEq] at hr ⊢
          obtain ⟨rfl, -⟩ := hr; exact ⟨f, hval, h7⟩
        · simp only [World.add, upd, hι, ite_false] at hr ⊢; exact hs.ws ι' y' c' hr)
    obtain ⟨o', W', a1, a2, a3, a4, a5, a6⟩ := create_all hL L hs' hnd.2 (fun ι' hι' => by
      have hne : ι' ≠ ι := fun e => hnd.1 (e ▸ hι')
      obtain ⟨b1, b2, b3⟩ := hem ι' (.tail _ hι')
      simp only [World.add, upd, hne, ite_false]; exact ⟨b1, b2, b3⟩) (by simpa only [setR, ite_true] using h10)
    rw [setR_setR] at a1
    simp only [setR, ite_true] at a3 a4 a5
    refine ⟨o', W', a1, fun ι' p => ?_, fun ι' a k q v h => ?_, fun b h => h9 b (.inl (a4 b h)), fun ι' b h => ?_, fun ι' y' f' hm hv => ?_⟩
    · rw [a2]
      by_cases hι : ι' = ι
      · subst hι
        simp only [World.add, upd, ite_true, Option.some.injEq, e1]
        constructor
        · rintro (h | ⟨y', h, rfl⟩)
          · exact .inr ⟨y, .head _, h.symm⟩
          · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hnd.1
        · rintro (h | ⟨y', h, rfl⟩)
          · cases h
          · rcases List.mem_cons.1 h with h | h
            · cases h; exact .inl rfl
            · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hnd.1
      · simp only [World.add, upd, hι, ite_false]
        refine or_congr Iff.rfl ⟨fun ⟨y', h, e⟩ => ⟨y', .tail _ h, e⟩, fun ⟨y', h, e⟩ => ⟨y', ?_, e⟩⟩
        rcases List.mem_cons.1 h with h | h
        · cases h; exact absurd rfl hι
        · exact h
    · rcases a3 ι' a k q v h with h | ⟨q0, h⟩
      · by_cases hι : ι' = ι
        · subst hι
          simp only [World.add, upd, ite_true] at h
          exact .inr (h5 a k q v h)
        · simp only [World.add, upd, hι, ite_false] at h; exact .inl h
      · exact .inr (h4 a k q0 v h)
    · rcases a5 ι' b h with h | h
      · by_cases hι : ι' = ι
        · subst hι
          simp only [World.add, upd, ite_true] at h
          exact .inr (h9 b (.inr h))
        · simp only [World.add, upd, hι, ite_false] at h; exact .inl h
      · exact .inr (h9 b (.inl h))
    · rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact fun hb => h8 (busy_uniq (valY_uniq hval hv) hb)
      · exact a6 ι' y' f' hm hv

end create

/-! ## 모듈이 낼 것 -/

/-- 정적 불변식들의 앎: 만든 스텝은 `cb` -/
def kn0 (Ys : List (Nat × ILoc)) (cb : Nat) : Know := fun ι => (Ys.find? (·.1 == ι)).map fun x => (x.2, cb)

section
variable (I : Impl) (m : module) (S : ConcSpec) (U : Type) [RA U]

/-- 스레드 호출의 시작 자원 -/
def callR (Ys : List (Nat × ILoc)) (cb : Nat) (nm : String) (args : List val) : TR S.A U :=
  ⟨fun _ => none, kn0 Ys cb, none, RA.unit, .pend nm args, []⟩

/-- 호출이 끝난 모양: 이미 일어났거나, 상태를 바꾸지 않는 호출이라 지금 일어나도 된다 -/
def CPost (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ r.hold = [] ∧ ∃ vs : List val, l = vs.map val.to_instr ∧
    (r.st = .done vs ∨ ∃ nm args, r.st = .pend nm args ∧ ∀ a, S.ok a nm args vs ∧ S.next a nm args vs = a)

structure ConcMod where
  /-- 불변식 이름마다의 뜻 -/
  K : Nat → Meaning (GG S.A U)
  /-- 누군가 빌려 간 값 -/
  busy : Nat → (Nat → Nat) → Prop
  /-- 불변식들의 이름과 위치 -/
  Ys : List (Nat × ILoc)
  Yn : (Ys.map (·.1)).Nodup
  Yd : ∀ ι ι' y y', (ι, y) ∈ Ys → (ι', y') ∈ Ys → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι
  /-- 처음 고스트 -/
  g0 : U
  g0v : RA.valid g0
  /-- 준비된 인스턴스의 저장소: 공유되지 않은 부분에만 기댄다 -/
  Base : store → Prop
  baseV : ∀ s s', Base s → Virt s s' → Base s'
  s0 : store
  f0 : frame
  is0 : List instr
  link : IInstantiate I emptyStore m [] = some (mkConfig s0 f0 is0)
  s0wf : store.wf s0
  bootD : sdepth is0 ≤ S.depth
  /-- 시작 함수: 공유 메모리 전부와 추상 상태의 열쇠를 갖고 시작해, 불변식들을 세울 자원을 남긴다 -/
  boot : TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ Base («$sof» z) ∧ r.hold = [] ∧
      Splits K busy Ys (hp r.π («$sof» z)) (tokG r.tok, r.g))
    none ⟨πall s0, fun _ => none, some S.init, g0, .idle, []⟩ (.«%;%» s0 f0) is0
  /-- export 호출 -/
  call : ∀ s nm args e fa s' f is, Base s → store.wf s → nm ∈ S.names → S.req nm args → e ∈ f0.MODULE.EXPORTS →
    e.NAME = ilName nm → e.ADDR = .FUNC fa → «$invoke» s fa args = some (mkConfig s' f is) →
    store.wf s' ∧ Virt s s' ∧ sdepth is ≤ S.depth ∧
      ∀ cb, TW S I K busy True (CPost S U) none (callR S U Ys cb nm args) (.«%;%» s' f) is

end

/-! ## 상태 해석 -/

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] (M : ConcMod I m S U)

abbrev BPost (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ l = [] ∧ M.Base («$sof» z) ∧ r.hold = [] ∧ Splits M.K M.busy M.Ys (hp r.π («$sof» z)) (tokG r.tok, r.g)

/-- 주인 하나가 지키는 것 -/
def PO (_u : Option Nat) (ws : List Activation) (p : PR S.A U) : Prop :=
  (ws = [] ∧ p.r.st = .idle ∧ p.r.hold = []) ∨
  ∃ a, ws = [a] ∧ a.wait = none ∧ a.waitx = none ∧ p.o = p.r.own p.S0 ∧ store.wf p.S0 ∧
    (∀ a k q, p.r.π (a, k) = some q → Shr p.S0 a) ∧ (sdepth a.instrs ≤ S.depth ∨ Mt S p.r p.c) ∧
    ((a.boot = some 0 ∧ p.r.st = .idle ∧ GS S I M.K M.busy False (BPost M) p (.«%;%» p.S0 a.frame) a.instrs) ∨
     (a.boot = none ∧ GS S I M.K M.busy True (CPost S U) p (.«%;%» p.S0 a.frame) a.instrs))

def EmptyW (W : World (GG S.A U)) : Prop := ∀ ι, W.reg ι = none ∧ W.ri ι = RA.unit ∧ W.gi ι = RA.unit ∧ ∀ ι', W.ki ι ι' = none

/-- 실행의 단계 -/
inductive Phz (acts : Nat → Option (Actor × WAct)) (n : Nat) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop
  | pre : c.insts = [] → c.st = emptyStore → (∀ t, c.stacks t = []) → (∀ xs, Event.instantiate xs ∉ history acts n) → EmptyW W →
      (∀ j ej, j < n → trace acts j = some ej → ej.acts = []) → (∀ u, (rs u).o.heap = RA.unit ∧ (rs u).o.ghost = RA.unit) →
      LinRun S (history acts n) S.init (fun _ => .idle) → Phz acts n c rs W
  | boot (t0 : Nat) (a : Activation) : c.stacks t0 = [a] → a.boot = some 0 → c.insts = [⟨t0, .booting, M.f0.MODULE⟩] →
      (∃ xs, Event.instantiate xs ∈ history acts n) → (∀ t, t ≠ t0 → c.stacks t = []) → EmptyW W → Phz acts n c rs W
  | ready (is : InstSt) (cb : Nat) : c.insts = [is] → is.phase = .ready → is.inst = M.f0.MODULE →
      (∃ xs, Event.instantiate xs ∈ history acts n) → (∀ t a, c.stacks t = [a] → a.boot = none) → cb < n →
      (∃ x, acts cb = some x ∧ x.2.ev.isSome) → (∀ ι p, W.reg ι = some p ↔ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, cb)) → M.Base c.st →
      Phz acts n c rs W

structure PS (acts : Nat → Option (Actor × WAct)) (n : Nat) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop where
  mdl : c.mdl = m
  hn : c.hostName = fun _ => none
  wf : store.wf c.st
  lenC : LenC acts n c.st
  datC : DatC acts n c.st
  virt : ∀ t, c.stacks t ≠ [] → Virt c.st (rs (some t)).S0
  wri : ∀ ι a k q v, W.ri ι (a, k) = .own q v → Shr c.st a ∧ v < 256
  lin : ∃ σ sts, LinRun S (history acts n) σ sts ∧ (∀ t, sts t = (rs (some t)).r.st) ∧ (∀ u b, (rs u).o.ghost.1 = .some b → b = σ) ∧
    ∀ ι b, (W.gi ι).1 = .some b → b = σ
  bsy : ∀ ι y cb f, W.reg ι = some (y, cb) → ValY acts n y f → Busy M.busy ι y f → ∃ t, c.stacks t ≠ [] ∧ ι ∈ (rs (some t)).r.hold
  fin : ∃ L : List Nat, ∀ t, c.stacks t ≠ [] → t ∈ L
  ph : Phz M acts n c rs W

def SI (acts : Nat → Option (Actor × WAct)) (cfg : Nat → Cfg) (n : Nat) (rs : Option Nat → PR S.A U) : Prop :=
  ∃ W, SIw (WSof M.K) acts n (fun u => (rs u).o) W ∧ PS M acts n (cfg n) rs W

end

/-! ## 저장소 -/

theorem commit_wf {B s' S' : store} {acts : List Act} (hV : Virt (commit B s' acts) S') (hw : store.wf S') : store.wf (commit B s' acts) := by
  have e := (virt_symm hV).pm
  have hm : ∀ mi ∈ (commit B s' acts).MEMS, meminst.wf mi := by
    intro mi hmi
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hmi
    have hS : ∀ x ∈ S'.MEMS, meminst.wf x := by cases hw; assumption
    rcases virt_get hV a with ⟨h1, -⟩ | ⟨mb, ms, h1, h2⟩
    · rw [h1] at ha; cases ha
    · rw [h1] at ha; cases ha
      obtain ⟨e1, e2, e3⟩ := hV.ty a mi ms h1 h2
      have hwm := hS ms (List.mem_of_getElem? h2)
      cases hsh : isShared mi with
      | false => rw [e3 hsh]; exact hwm
      | true =>
        rw [commit_get] at h1
        cases hs : s'.MEMS[a]? with
        | none => rw [hs] at h1; cases h1
        | some m0 =>
          rw [hs] at h1
          simp only [Option.map_some, Option.some.injEq] at h1
          have hsh0 : isShared m0 = true := by
            rw [← h1] at hsh; split at hsh
            · assumption
            · exact hsh
          rw [hsh0] at h1; simp only [ite_true] at h1
          subst h1
          cases ms with
          | mk T bs =>
            simp only at e1; subst e1
            cases hwm with
            | mk w1 w2 => exact .mk w1 fun b hb => by rw [List.eq_of_mem_replicate hb]; exact .«%» (by simp)
  rw [e]
  cases hw with
  | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .mk h0 h1 hm h3 h4 h5 h6 h7 h8 h9

theorem snap_self {B S : store} (hV : Virt B S) : withSnap B (bytesOf S) = S := by
  rw [hV.pm]
  unfold withSnap pm
  congr 1
  apply List.ext_getElem?
  intro a
  rw [mapIdx_get]
  rcases virt_get hV a with ⟨h1, h2⟩ | ⟨mb, ms, h1, h2⟩
  · show _ = S.MEMS[a]?; rw [h1, h2]; rfl
  · show _ = S.MEMS[a]?
    obtain ⟨e1, e2, e3⟩ := hV.ty a mb ms h1 h2
    rw [h1, h2]; simp only [Option.map_some, Option.some.injEq]
    split
    · have : bytesOf (pm S.MEMS B) a = ms.BYTES := by rw [← hV.pm]; exact bytes_get h2
      cases mb; cases ms; simp_all
    · exact e3 (by simp_all)

end Jeongbon.Logic.Conc
