import Jeongbon.Logic.Open
import Jeongbon.Logic.View
import Jeongbon.Logic.Queue
import Jeongbon.Logic.ReadStep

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
def Splits (K : Nat → Meaning (GG A U)) (busy : Bz) : List (Nat × ILoc) → SHeap → GG A U → Prop
  | [], _, _ => True
  | (ι, y) :: L, h, g => ∃ (f : Nat → Nat) (h' ri : SHeap) (g' gi : GG A U),
      (∀ k, inY y k → h (y.a, k) = .own 1 (f k)) ∧ Upd h (h' ⊙ ri) ∧ Upd g (g' ⊙ gi) ∧ FromH h h' ∧ FromH h ri ∧
      (∀ k, inY y k → h' (y.a, k) = .none ∧ ri (y.a, k) = .none) ∧ K ι f ri gi (fun _ => none) ∧ ¬ Busy busy ι y f ∧
      (∀ b, g'.1 = .some b ∨ gi.1 = .some b → g.1 = .some b) ∧ Splits K busy L h' g'

theorem setR_setR {Res : Type} (rs : Option Nat → Res) (u : Option Nat) (r r' : Res) : setR (setR rs u r) u r' = setR rs u r' := by
  funext v; simp only [setR]; split <;> rfl

theorem valY_uniq {acts : Nat → Option (Actor × WAct)} {n : Nat} {y : ILoc} {f f' : Nat → Nat} (h : ValY acts n y f) (h' : ValY acts n y f') :
    ∀ k, inY y k → f' k = f k := fun k hk => memIs_uniq (h' k hk) (h k hk)

theorem cont_uniq {busy : Bz} {ι : Nat} {y : ILoc} {f f' : Nat → Nat} (h : ∀ k, inY y k → f' k = f k) (hb : Cont busy ι y f') :
    Cont busy ι y f := by
  obtain ⟨g, h1, h2⟩ := hb
  exact ⟨g, fun k hk => (h1 k hk).trans (h k hk), h2⟩

theorem busy_uniq {busy : Bz} {ι : Nat} {y : ILoc} {f f' : Nat → Nat} (h : ∀ k, inY y k → f' k = f k) (hb : Busy busy ι y f') :
    Busy busy ι y f := by
  obtain ⟨g, h1, h2⟩ := hb
  exact ⟨g, fun k hk => (h1 k hk).trans (h k hk), h2⟩

variable {K : Nat → Meaning (GG A U)} {busy : Bz} {acts : Nat → Option (Actor × WAct)} {n t : Nat}

theorem create_all (hL : LastOf acts (n + 1) (some t) n) : ∀ (L : List (Nat × ILoc)) {rs : Option Nat → OwnR (GG A U)} {W : World (GG A U)},
    SIw (WSof K) acts (n + 1) rs W → (L.map (·.1)).Nodup → (∀ ι ∈ L.map (·.1), W.reg ι = none ∧ W.ri ι = RA.unit ∧ W.gi ι = RA.unit ∧ W.anc ι = none) →
    Splits K busy L (rs (some t)).heap (rs (some t)).ghost →
    ∃ o' W', SIw (WSof K) acts (n + 1) (setR rs (some t) o') W' ∧
      (∀ ι p, W'.reg ι = some p ↔ W.reg ι = some p ∨ ∃ y, (ι, y) ∈ L ∧ p = (y, n)) ∧
      (∀ ι a k q v, W'.ri ι (a, k) = .own q v → W.ri ι (a, k) = .own q v ∨ ∃ q0, (rs (some t)).heap (a, k) = .own q0 v) ∧
      (∀ b, o'.ghost.1 = .some b → (rs (some t)).ghost.1 = .some b) ∧
      (∀ ι b, (W'.gi ι).1 = .some b → (W.gi ι).1 = .some b ∨ (rs (some t)).ghost.1 = .some b) ∧
      (∀ ι y f, (ι, y) ∈ L → ValY acts (n + 1) y f → ¬ Busy busy ι y f) ∧
      W'.anc = W.anc ∧ ∀ ι, ι ∉ L.map (·.1) → W'.ri ι = W.ri ι ∧ W'.gi ι = W.gi ι
  | [], rs, W, hs, _, _, _ => by
    refine ⟨rs (some t), W, ?_, fun ι p => ⟨.inl, fun h => ?_⟩, fun _ _ _ _ _ h => .inl h, fun _ h => h, fun _ _ h => .inl h, fun _ _ _ h => (by cases h), rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · rwa [show setR rs (some t) (rs (some t)) = rs from funext fun v => by simp only [setR]; split <;> simp_all]
    · rcases h with h | ⟨_, h, -⟩
      · exact h
      · cases h
  | (ι, y) :: L, rs, W, hs, hnd, hem, hsp => by
    obtain ⟨f, h', ri, g', gi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsp
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨e1, e2, e3, e4⟩ := hem ι (.head _)
    have hval : ValY acts (n + 1) y f := fun k hk => hs.agree (some t) y.a k 1 (f k) (h1 k hk)
    have hs' := siw_create hs hL (y := y) (ki := fun _ => none) e1 e4 e2 e3 (fun k hk => ⟨f k, h1 k hk⟩) h2 h3 h4 h5
      (fun k hk => (h6 k hk).1) (fun k hk => (h6 k hk).2) (fun _ _ h => by cases h) (fun j _ _ hj hj' => by omega) (by
        intro ι' y' c' hr
        by_cases hι : ι' = ι
        · subst hι
          simp only [World.add, upd, ite_true, Option.some.injEq, Prod.mk.injEq] at hr ⊢
          obtain ⟨rfl, -⟩ := hr; exact ⟨f, hval, h7⟩
        · simp only [World.add, upd, hι, ite_false] at hr ⊢; exact hs.ws ι' y' c' hr)
    obtain ⟨o', W', a1, a2, a3, a4, a5, a6, a7, a8⟩ := create_all hL L hs' hnd.2 (fun ι' hι' => by
      have hne : ι' ≠ ι := fun e => hnd.1 (e ▸ hι')
      obtain ⟨b1, b2, b3, b4⟩ := hem ι' (.tail _ hι')
      simp only [World.add, upd, hne, ite_false]; exact ⟨b1, b2, b3, b4⟩) (by simpa only [setR, ite_true] using h10)
    rw [setR_setR] at a1
    simp only [setR, ite_true] at a3 a4 a5
    refine ⟨o', W', a1, fun ι' p => ?_, fun ι' a k q v h => ?_, fun b h => h9 b (.inl (a4 b h)), fun ι' b h => ?_, fun ι' y' f' hm hv => ?_, a7, fun ι' hι' => ?_⟩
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
    · simp only [List.map_cons, List.mem_cons, not_or] at hι'
      obtain ⟨c1, c2⟩ := a8 ι' hι'.2
      rw [c1, c2]; simp only [World.add, upd, hι'.1, ite_false, and_self]

end create

/-! ## 모듈이 낼 것 -/

/-- 정적 불변식들의 앎: 만든 스텝은 `cb` -/
def kn0 (Ys : List (Nat × ILoc)) (cb : Nat) : Know := fun ι => (Ys.find? (·.1 == ι)).map fun x => (x.2, cb)

section
variable (I : Impl) (m : module) (S : ConcSpec) (U : Type) [RA U]

/-- 스레드 호출의 시작 자원 -/
def callR (Ys : List (Nat × ILoc)) (cb : Nat) (nm : String) (args : List val) : TR S.A U :=
  ⟨fun _ => none, kn0 Ys cb, none, RA.unit, .pend nm args, [], []⟩

/-- 호출이 끝난 모양: 이미 일어났거나, 상태를 바꾸지 않는 호출이라 지금 일어나도 된다 -/
def CPost (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ r.hold = [] ∧ r.debt = [] ∧ ∃ vs : List val, l = vs.map val.to_instr ∧
    (r.st = .done vs ∨ ∃ nm args, r.st = .pend nm args ∧ ∀ a, S.ok a nm args vs ∧ S.next a nm args vs = a)

/-- 새 인스턴스는 저장소 뒤에 덧붙는다 -/
structure App (A A' : store) : Prop where
  mems : A'.MEMS = A.MEMS
  funcs : ∃ e, A'.FUNCS = A.FUNCS ++ e
  globals : ∃ e, A'.GLOBALS = A.GLOBALS ++ e
  tables : ∃ e, A'.TABLES = A.TABLES ++ e
  elems : ∃ e, A'.ELEMS = A.ELEMS ++ e
  datas : ∃ e, A'.DATAS = A.DATAS ++ e
  tags : ∃ e, A'.TAGS = A.TAGS ++ e
  structs : A'.STRUCTS = A.STRUCTS
  arrays : A'.ARRAYS = A.ARRAYS
  exns : A'.EXNS = A.EXNS

/-- `mi`의 주소가 모두 저장소 안에 있다 -/
structure InR (mi : moduleinst) (A : store) : Prop where
  funcs : ∀ a ∈ mi.FUNCS, a < A.FUNCS.length
  globals : ∀ a ∈ mi.GLOBALS, a < A.GLOBALS.length
  tables : ∀ a ∈ mi.TABLES, a < A.TABLES.length
  elems : ∀ a ∈ mi.ELEMS, a < A.ELEMS.length
  datas : ∀ a ∈ mi.DATAS, a < A.DATAS.length
  tags : ∀ a ∈ mi.TAGS, a < A.TAGS.length

/-- `mi`의 바뀌는 것이 모두 `A` 뒤에 새로 만들어졌다 -/
structure NewI (mi : moduleinst) (A : store) : Prop where
  globals : ∀ a ∈ mi.GLOBALS, A.GLOBALS.length ≤ a
  tables : ∀ a ∈ mi.TABLES, A.TABLES.length ≤ a
  elems : ∀ a ∈ mi.ELEMS, A.ELEMS.length ≤ a
  datas : ∀ a ∈ mi.DATAS, A.DATAS.length ≤ a

theorem App.refl (A : store) : App A A :=
  ⟨rfl, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, rfl, rfl, rfl⟩

theorem app_get {α : Type} {l l' : List α} (h : ∃ e, l' = l ++ e) {a : Nat} (ha : a < l.length) : l'[a]? = l[a]? := by
  obtain ⟨e, rfl⟩ := h; exact List.getElem?_append_left ha

theorem app_len {α : Type} {l l' : List α} (h : ∃ e, l' = l ++ e) : l.length ≤ l'.length := by
  obtain ⟨e, rfl⟩ := h; simp

theorem InR.app {mi : moduleinst} {A A' : store} (h : InR mi A) (ha : App A A') : InR mi A' :=
  ⟨fun a m => Nat.lt_of_lt_of_le (h.funcs a m) (app_len ha.funcs), fun a m => Nat.lt_of_lt_of_le (h.globals a m) (app_len ha.globals),
   fun a m => Nat.lt_of_lt_of_le (h.tables a m) (app_len ha.tables), fun a m => Nat.lt_of_lt_of_le (h.elems a m) (app_len ha.elems),
   fun a m => Nat.lt_of_lt_of_le (h.datas a m) (app_len ha.datas), fun a m => Nat.lt_of_lt_of_le (h.tags a m) (app_len ha.tags)⟩

theorem InR.frm {mi mi' : moduleinst} {A A' : store} (h : InR mi A) (hF : Frm mi' A A') : InR mi A' :=
  ⟨by rw [hF.funcs]; exact h.funcs, by rw [hF.globals.1]; exact h.globals, by rw [hF.tables.1]; exact h.tables, by rw [hF.elems.1]; exact h.elems,
   by rw [hF.datas.1]; exact h.datas, by rw [hF.tags]; exact h.tags⟩

theorem NewI.dj {mi mi' : moduleinst} {A : store} (h : NewI mi A) (h' : InR mi' A) : Dj mi' mi :=
  ⟨fun a h1 h2 => absurd (h.globals a h2) (Nat.not_le.2 (h'.globals a h1)), fun a h1 h2 => absurd (h.tables a h2) (Nat.not_le.2 (h'.tables a h1)),
   fun a h1 h2 => absurd (h.elems a h2) (Nat.not_le.2 (h'.elems a h1)), fun a h1 h2 => absurd (h.datas a h2) (Nat.not_le.2 (h'.datas a h1))⟩

/-- 새 인스턴스가 생겨도 시야는 그대로다 -/
theorem vs_app {mi : moduleinst} {A A' V : store} (h : Vs mi A V) (hr : InR mi A) (ha : App A A') : Vs mi A' V := by
  have hS := h.sees
  exact ⟨⟨fun a m => by rw [app_get ha.funcs (hr.funcs a m)]; exact hS.funcs a m, fun a m => by rw [app_get ha.globals (hr.globals a m)]; exact hS.globals a m,
    fun a m => by rw [app_get ha.tables (hr.tables a m)]; exact hS.tables a m, fun a m => by rw [app_get ha.elems (hr.elems a m)]; exact hS.elems a m,
    fun a m => by rw [app_get ha.datas (hr.datas a m)]; exact hS.datas a m, fun a m => by rw [app_get ha.tags (hr.tags a m)]; exact hS.tags a m, rfl,
    hS.structs.trans ha.structs.symm, hS.arrays.trans ha.arrays.symm, hS.exns.trans ha.exns.symm⟩, by rw [ha.mems]; exact h.mv, by rw [ha.mems]; exact h.sh⟩

/-- 나중에 만드는 인스턴스의 import: 처음 만든 메모리 -/
def xs1 : List HostExtern := [.addr (.MEM 0)]

/-- 나중에 만드는 인스턴스의 시작 자원 -/
def instR (Ys : List (Nat × ILoc)) (cb : Nat) : TR S.A U := ⟨fun _ => none, kn0 Ys cb, none, RA.unit, .idle, [], []⟩

/-- 여러 자원을 하나로 -/
def RA.all {A : Type} [RA A] (L : List A) : A := RA.big L

/-- 시작이 끝난 자원을 첫 인스턴스의 구역, 나중 인스턴스의 표, 불변식들의 처음 내용으로 나눈다 -/
def Parts (K : Nat → Meaning (GG S.A U)) (busy : Bz) (Ys : List (Nat × ILoc)) (tick : List U) (Rest : Perm → U → Prop) (r : TR S.A U) (V : store) : Prop :=
  ∃ π0 π1 g0 g1, Rest π0 g0 ∧ (∀ c, (π0 c = none ∧ π1 c = r.π c) ∨ (π0 c = r.π c ∧ π1 c = none)) ∧ Upd r.g ((g1 ⊙ RA.all tick) ⊙ g0) ∧
    Splits K busy Ys (hp π1 V) (tokG r.tok, g1)

/-- 자기 구역을 가진 호출의 시작 자원 -/
def callP (Ys : List (Nat × ILoc)) (cb : Nat) (nm : String) (args : List val) (π : Perm) (g : U) : TR S.A U := { callR S U Ys cb nm args with π := π, g := g }

/-- 표를 받고 만들어지는 인스턴스의 시작 자원 -/
def instP (Ys : List (Nat × ILoc)) (cb : Nat) (g : U) : TR S.A U := { instR S U Ys cb with g := g }

/-- 끝난 자원 `r`에서 쉬는 인스턴스의 몫을 떼어 낼 수 있다 -/
def Keeps (Rest : store → Perm → U → Prop) (r : TR S.A U) (V : store) : Prop :=
  ∃ π g, Rest V π g ∧ (∀ c q, π c = some q → r.π c = some q) ∧ Upd r.g g

structure ConcMod where
  /-- 불변식 이름마다의 뜻 -/
  K : Nat → Meaning (GG S.A U)
  /-- 누군가 빌려 간 값 -/
  busy : Bz
  /-- 불변식들의 이름과 위치 -/
  Ys : List (Nat × ILoc)
  Yn : (Ys.map (·.1)).Nodup
  Yd : ∀ ι ι' y y', (ι, y) ∈ Ys → (ι', y') ∈ Ys → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι
  /-- 처음 고스트 -/
  g0 : U
  g0v : RA.valid g0
  /-- 인스턴스를 스레드마다 따로 둔다. 아니면 하나를 모두가 함께 쓰고 호출은 공유되지 않은 상태를 바꾸지 않는다. -/
  sep : Prop
  /-- 쉬는 인스턴스의 저장소: 공유되지 않은 부분에만 기댄다 -/
  Base : moduleinst → store → Prop
  baseV : ∀ mi s s', Base mi s → Virt s s' → Base mi s'
  /-- 쉬는 인스턴스가 갖는 공유 메모리의 구역과 고스트 (섀도 스택, TLS 구역) -/
  Rest : moduleinst → store → Perm → U → Prop
  rest0 : ¬ sep → ∀ mi V, Rest mi V (fun _ => none) RA.unit
  /-- 만들 수 있는 인스턴스의 수 -/
  cap : Option Nat
  /-- 나중에 만드는 인스턴스가 하나씩 받는 표 (1번부터) -/
  tick : List U
  xs0 : List HostExtern
  s1 : store
  as0 : List externaddr
  alloc0 : allocExterns emptyStore (fun _ => none) (resolve m xs0) = some (s1, fun _ => none, as0)
  s0 : store
  f0 : frame
  is0 : List instr
  link : IInstantiate I s1 m as0 = some (mkConfig s0 f0 is0)
  s0wf : store.wf s0
  bootD : sdepth is0 ≤ S.depth
  /-- 시작 함수: 공유 메모리 전부와 추상 상태의 열쇠를 갖고 시작해, 첫 인스턴스의 구역과 나중 인스턴스의 표와 불변식들을 세울
  자원을 남긴다 -/
  boot : TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ Base f0.MODULE («$sof» z) ∧ r.hold = [] ∧ r.debt = [] ∧
      Parts S U K busy Ys tick (Rest f0.MODULE («$sof» z)) r («$sof» z))
    none ⟨πall s0, fun _ => none, some S.init, g0, .idle, [], []⟩ (.«%;%» s0 f0) is0
  sh0 : sep → AllSh s0.MEMS
  own0 : sep → OwnC f0.MODULE (mkConfig s0 f0 is0)
  rng0 : sep → InR f0.MODULE s0
  /-- 나중에 만드는 인스턴스: 언제 만들어도 되고, 시작 함수는 불변식들을 알고 시작한다 -/
  boot1 : sep → ∀ A, store.wf A → MV s0.MEMS A.MEMS → ∃ as A' f is, allocExterns A (fun _ => none) (resolve m xs1) = some (A, fun _ => none, as) ∧
    IInstantiate I A m as = some (mkConfig A' f is) ∧ store.wf A' ∧ App A A' ∧ NewI f.MODULE A ∧ InR f.MODULE A' ∧ OwnC f.MODULE (mkConfig A' f is) ∧
    sdepth is ≤ S.depth ∧ ∀ cb i, 0 < i → (∀ n, cap = some n → i < n) →
      TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ Base f.MODULE («$sof» z) ∧ r.hold = [] ∧ r.debt = [] ∧ Keeps S U (Rest f.MODULE) r («$sof» z))
      none (instP S U Ys cb (tick[i - 1]?.getD RA.unit)) (.«%;%» A' f) is
  /-- export 호출. `A`는 실제 저장소, `V`는 인스턴스의 시야다. -/
  call : ∀ mi A V nm args e fa s' f is, ((¬ sep ∧ A = V ∧ mi = f0.MODULE) ∨ (sep ∧ Vs mi A V ∧ OwnS mi V)) → Base mi V → store.wf A → store.wf V →
    nm ∈ S.names → S.req nm args → e ∈ mi.EXPORTS → e.NAME = ilName nm → e.ADDR = .FUNC fa → «$invoke» A fa args = some (mkConfig s' f is) →
    s' = A ∧ sdepth is ≤ S.depth ∧ (sep → OwnF mi f ∧ ownB mi is) ∧
      ∀ cb π g, Rest mi V π g → TW S I K busy (¬ sep) (fun r z l => CPost S U r z l ∧ (sep → Base mi («$sof» z) ∧ Keeps S U (Rest mi) r («$sof» z)))
        none (callP S U Ys cb nm args π g) (.«%;%» V f) is

end

/-! ## 상태 해석 -/

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] (M : ConcMod I m S U)

abbrev BPost (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ l = [] ∧ M.Base M.f0.MODULE («$sof» z) ∧ r.hold = [] ∧ r.debt = [] ∧
    Parts S U M.K M.busy M.Ys M.tick (M.Rest M.f0.MODULE («$sof» z)) r («$sof» z)

/-- 나중에 만든 인스턴스의 시작 함수가 끝난 모양 -/
abbrev IPost (mi : moduleinst) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  state.wf z ∧ l = [] ∧ M.Base mi («$sof» z) ∧ r.hold = [] ∧ r.debt = [] ∧ Keeps S U (M.Rest mi) r («$sof» z)

/-- 호출이 끝난 모양 -/
abbrev RPost (mi : moduleinst) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  CPost S U r z l ∧ (M.sep → M.Base mi («$sof» z) ∧ Keeps S U (M.Rest mi) r («$sof» z))

/-- 멈춘 자리: 위치, 제한 시간, 결과를 끼울 자리 -/
abbrev Wx := Relaxed.Loc × Int × (List instr → List instr)

/-- 멈춘 스레드: 스핀 갈래 안에서 그 이름의 위치에 잠들었고, 깨어나는 두 길이 모두 증명되어 있다 -/
def Pk (kp : Prop) (Φ : TR S.A U → state → List instr → Prop) (p : PR S.A U) (F : frame) (w : Wx) : Prop :=
  ∃ κ y cb f, p.c = some κ ∧ p.r.kn κ.ι = some (y, cb) ∧ 0 < y.len ∧ w.1 = dataLoc y.a y.off ∧ p.r.debt = [] ∧
    ((∀ i ∈ p.r.hold, i < κ.ι) ∧ ∃ g, p.T = .node g ∧
      (∀ d z' l', κ.J d z' l' → (∀ i ∈ d, i = κ.ι) ∧ ∃ a, Good S I M.K M.busy kp Φ (g a) (some κ) (p.r.owe d) z' l') ∧ Tr.Lt p.t p.T) ∧
    p.t = .node f ∧ (∀ v, sdepth (w.2.2 [.CONST .I32 v]) ≤ S.depth) ∧
    (∃ a, Good S I M.K M.busy kp Φ (f a) p.c (p.r.owe [κ.ι]) (.«%;%» p.S0 F) (w.2.2 [.CONST .I32 (mkuN 32 0)])) ∧
    (0 ≤ w.2.1 → ∃ a, Good S I M.K M.busy kp Φ (f a) p.c p.r (.«%;%» p.S0 F) (w.2.2 [.CONST .I32 (mkuN 32 2)]))

/-- 도는 스레드이거나 멈춘 스레드 -/
def GP (kp : Prop) (Φ : TR S.A U → state → List instr → Prop) (p : PR S.A U) (a : Activation) : Prop :=
  (a.waitx = none ∧ (sdepth a.instrs ≤ S.depth ∨ Mt S p.r p.c) ∧ GS S I M.K M.busy kp Φ p (.«%;%» p.S0 a.frame) a.instrs) ∨
  ∃ w, a.waitx = some w ∧ Pk M kp Φ p a.frame w

/-- 주인 하나가 지키는 것 -/
def PO (_u : Option Nat) (ws : List Activation) (p : PR S.A U) : Prop :=
  (ws = [] ∧ p.r.st = .idle ∧ p.r.hold = []) ∨
  ∃ a, ws = [a] ∧ a.wait = none ∧ p.o = p.r.own p.S0 ∧ store.wf p.S0 ∧
    (∀ a k q, p.r.π (a, k) = some q → Shr p.S0 a) ∧
    ((a.boot = some 0 ∧ p.r.st = .idle ∧ GP M False (BPost M) p a) ∨ (a.boot = none ∧ GP M (¬ M.sep) (RPost M p.w.2) p a) ∨
      (M.sep ∧ a.boot = some p.w.1 ∧ p.w.1 ≠ 0 ∧ p.r.st = .idle ∧ GP M False (IPost M p.w.2) p a))

/-- 활성 기록이 자기 것만 본다 -/
def OwnA (mi : moduleinst) (V : store) (a : Activation) : Prop :=
  OwnC mi (mkConfig V a.frame a.instrs) ∧ ∀ w, a.waitx = some w → ∀ v, ownB mi (w.2.2 [.CONST .I32 v])

/-- 스레드의 가상 저장소와 실제 저장소의 관계 -/
def Vw (p : PR S.A U) (A : store) (ws : List Activation) : Prop :=
  (¬ M.sep ∧ Virt A p.S0) ∨ (M.sep ∧ Vs p.w.2 A p.S0 ∧ ∀ a, ws = [a] → OwnA p.w.2 p.S0 a)

/-- 인스턴스 `i`의 몫을 맡겨 두는 이름: 불변식의 이름들 뒤에 있다 -/
def ConcMod.pl (i : Nat) : Nat := (M.Ys.map (·.1)).foldr max 0 + 1 + i

/-- 나중에 만들 인스턴스 `i`의 표 -/
def ConcMod.tk (i : Nat) : U := M.tick[i - 1]?.getD RA.unit

/-- `t`의 마지막 호출은 `i`번 인스턴스를 불렀다 -/
def LastCall (h : List Ev) (t i : Nat) : Prop := ∃ a nm args b, h = a ++ .call t i nm args :: b ∧ ∀ j nm' args', Event.call t j nm' args' ∉ b

/-- 쉬는 인스턴스 `i`의 몫이 맡겨져 있다 -/
def Kept (W : World (GG S.A U)) (i : Nat) (mi : moduleinst) (V : store) : Prop :=
  M.Base mi V ∧ ∃ π g, M.Rest mi V π g ∧ (∀ a k q, π (a, k) = some q → Shr V a) ∧ W.ri (M.pl i) = hp π V ∧ W.gi (M.pl i) = (.none, g) ∧
    (W.ri (M.pl i) = RA.unit ∨ ∃ e, W.anc (M.pl i) = some e)

/-- 인스턴스가 여럿일 때의 준비된 상태 -/
structure Sp (h : List Ev) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop where
  ph : ∀ (i : Nat) (is : InstSt), c.insts[i]? = some is → is.phase = .ready ∨ is.phase = .booting
  act : ∀ t a, c.stacks t = [a] → ∃ is : InstSt, c.insts[(rs (some t)).w.1]? = some is ∧ is.inst = (rs (some t)).w.2 ∧
    ((a.boot = none ∧ is.phase = .ready ∧ LastCall h t (rs (some t)).w.1) ∨
      (a.boot = some (rs (some t)).w.1 ∧ (rs (some t)).w.1 ≠ 0 ∧ is.phase = .booting))
  uni : ∀ t u, c.stacks t ≠ [] → c.stacks u ≠ [] → (rs (some t)).w.1 = (rs (some u)).w.1 → t = u
  idl : ∀ (i : Nat) (is : InstSt), c.insts[i]? = some is → is.phase = .ready → (∀ t, c.stacks t ≠ [] → (rs (some t)).w.1 ≠ i) → ¬ Crashed h i →
    ∃ V, Vs is.inst c.st V ∧ store.wf V ∧ OwnS is.inst V ∧ Kept M W i is.inst V
  /-- 도는 인스턴스의 자리는 비어 있다 -/
  emp : ∀ t, c.stacks t ≠ [] → W.ri (M.pl (rs (some t)).w.1) = RA.unit ∧ W.gi (M.pl (rs (some t)).w.1) = RA.unit
  /-- 아직 만들지 않은 인스턴스의 자리에는 표가 있다 -/
  pol : ∀ i, c.insts.length ≤ i → W.ri (M.pl i) = RA.unit ∧ W.gi (M.pl i) = (.none, M.tk i)
  dj : ∀ (i j : Nat) (is js : InstSt), i ≠ j → c.insts[i]? = some is → c.insts[j]? = some js → Dj is.inst js.inst
  rng : ∀ (i : Nat) (is : InstSt), c.insts[i]? = some is → InR is.inst c.st
  mv : MV M.s0.MEMS c.st.MEMS
  ne : c.insts ≠ []
  one : ∀ t, c.stacks t ≠ [] → ∃ a, c.stacks t = [a]

/-- 준비된 상태: 인스턴스 하나를 함께 쓰거나 여럿이다 -/
def RdyC (h : List Ev) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop :=
  (¬ M.sep ∧ (∃ is, c.insts = [is] ∧ is.phase = .ready ∧ is.inst = M.f0.MODULE) ∧ (∀ t a, c.stacks t = [a] → a.boot = none) ∧ M.Base M.f0.MODULE c.st) ∨
  (M.sep ∧ Sp M h c rs W)

def EmptyW (W : World (GG S.A U)) : Prop := ∀ ι, W.reg ι = none ∧ W.ri ι = RA.unit ∧ W.gi ι = RA.unit ∧ (∀ ι', W.ki ι ι' = none) ∧ W.anc ι = none

/-- 실행의 단계 -/
inductive Phz (acts : Nat → Option (Actor × WAct)) (n : Nat) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop
  | pre : c.insts = [] → c.st = emptyStore → (∀ t, c.stacks t = []) → (∀ xs, Event.instantiate xs ∉ history acts n) → EmptyW W →
      (∀ j ej, j < n → trace acts j = some ej → ej.acts = []) → (∀ u, (rs u).o.heap = RA.unit ∧ (rs u).o.ghost = RA.unit) →
      LinRun S (history acts n) S.init (fun _ => .idle) → Event.instantiated ∉ history acts n → Phz acts n c rs W
  | boot (t0 : Nat) (a : Activation) : c.stacks t0 = [a] → a.boot = some 0 → c.insts = [⟨t0, .booting, M.f0.MODULE⟩] →
      (∃ xs, Event.instantiate xs ∈ history acts n) → (∀ t, t ≠ t0 → c.stacks t = []) → EmptyW W → Event.instantiated ∉ history acts n →
      (rs (some t0)).w = (0, M.f0.MODULE) → (M.sep → MV M.s0.MEMS c.st.MEMS ∧ InR M.f0.MODULE c.st) → Phz acts n c rs W
  | ready (cb : Nat) : (∃ xs, Event.instantiate xs ∈ history acts n) → cb < n →
      (∃ x, acts cb = some x ∧ x.2.ev.isSome) → (∀ ι p, W.reg ι = some p ↔ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, cb)) → RdyC M (history acts n) c rs W →
      Phz acts n c rs W

/-- **잃어버린 깨움이 없다**: 잠든 스레드가 있으면 다툼 표시가 서 있거나, 깨움 빚을 진 이가 살아 있거나, 이미 보낸 깨움이 오는 중이다 -/
def Lw (acts : Nat → Option (Actor × WAct)) (n : Nat) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop :=
  ∀ t a w, c.stacks t = [a] → a.waitx = some w → ∃ κ y cb, (rs (some t)).c = some κ ∧ W.reg κ.ι = some (y, cb) ∧ 0 < y.len ∧ w.1 = dataLoc y.a y.off ∧
    ∀ f, ValY acts n y f → Cont M.busy κ.ι y f ∨ (∃ u, c.stacks u ≠ [] ∧ κ.ι ∈ (rs (some u)).r.debt) ∨ Pnd acts n (dataLoc y.a y.off)

structure PS (acts : Nat → Option (Actor × WAct)) (n : Nat) (c : Cfg) (rs : Option Nat → PR S.A U) (W : World (GG S.A U)) : Prop where
  mdl : c.mdl = m
  hn : c.hostName = fun _ => none
  wf : store.wf c.st
  lenC : LenC acts n c.st
  datC : DatC acts n c.st
  virt : ∀ t, c.stacks t ≠ [] → Vw M (rs (some t)) c.st (c.stacks t)
  wri : ∀ ι a k q v, W.ri ι (a, k) = .own q v → Shr c.st a ∧ v < 256
  lin : ∃ σ sts, LinRun S (history acts n) σ sts ∧ (∀ t, sts t = (rs (some t)).r.st) ∧ (∀ u b, (rs u).o.ghost.1 = .some b → b = σ) ∧
    ∀ ι b, (W.gi ι).1 = .some b → b = σ
  bsy : ∀ ι y cb f, W.reg ι = some (y, cb) → ValY acts n y f → Busy M.busy ι y f → ∃ t, c.stacks t ≠ [] ∧ ι ∈ (rs (some t)).r.hold
  lw : Lw M acts n c rs W
  fin : ∃ L : List Nat, ∀ t, c.stacks t ≠ [] → t ∈ L
  ph : Phz M acts n c rs W
  cnt : instCount (history acts n) = c.insts.length
  anc : ∀ ι e, W.anc ι = some e → e < n ∧ ∃ x, acts e = some x ∧ x.2.ev.isSome

def SI (acts : Nat → Option (Actor × WAct)) (cfg : Nat → Cfg) (n : Nat) (rs : Option Nat → PR S.A U) : Prop :=
  ∃ W, SIw (WSof M.K) acts n (fun u => (rs u).o) W ∧ PS M acts n (cfg n) rs W ∧ Hst acts n (cfg n)

end

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}
  {acts : Nat → Option (Actor × WAct)} {n : Nat} {c c' : Cfg} {rs : Option Nat → PR S.A U} {W W' : World (GG S.A U)}

/-- 한 스텝 뒤에도 잃어버린 깨움이 없다. 스텝을 밟은 스레드 `t`는 멈춰 있지 않았다. -/
theorem lw_step (h : Lw M acts n c rs W) (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) {yy : Actor × WAct} {t : Nat} {p' : PR S.A U}
    (hstk : ∀ u, u ≠ t → c'.stacks u = c.stacks u)
    (hnew : ∀ a w, c'.stacks t = [a] → a.waitx = some w → ∃ κ y cb, p'.c = some κ ∧ W'.reg κ.ι = some (y, cb) ∧ 0 < y.len ∧
      w.1 = dataLoc y.a y.off ∧ ∀ f, ValY (upd acts n (some yy)) (n + 1) y f → Cont M.busy κ.ι y f)
    (hreg : ∀ ι p, W.reg ι = some p → W'.reg ι = some p)
    (hD : ∀ ι y cb f0 f1, W.reg ι = some (y, cb) → 0 < y.len → ValY acts n y f0 → ValY (upd acts n (some yy)) (n + 1) y f1 →
      (∃ u a w, u ≠ t ∧ c.stacks u = [a] ∧ a.waitx = some w ∧ w.1 = dataLoc y.a y.off) →
      Cont M.busy ι y f0 ∨ (c.stacks t ≠ [] ∧ ι ∈ (rs (some t)).r.debt) →
      Cont M.busy ι y f1 ∨ (c'.stacks t ≠ [] ∧ ι ∈ p'.r.debt) ∨ Pnd (upd acts n (some yy)) (n + 1) (dataLoc y.a y.off))
    (hP : ∀ ι y cb, W.reg ι = some (y, cb) → 0 < y.len → Pnd acts n (dataLoc y.a y.off) →
      Pnd (upd acts n (some yy)) (n + 1) (dataLoc y.a y.off) ∨ (c'.stacks t ≠ [] ∧ ι ∈ p'.r.debt)) :
    Lw M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W' := by
  intro u a w hu hw
  by_cases hut : u = t
  · subst hut
    obtain ⟨κ, y, cb, h1, h2, h3, h4, h5⟩ := hnew a w hu hw
    exact ⟨κ, y, cb, by simp only [setR, ite_true]; exact h1, h2, h3, h4, fun f hf => .inl (h5 f hf)⟩
  · have hne : some u ≠ some t := fun e => hut (by injection e)
    rw [hstk u hut] at hu
    obtain ⟨κ, y, cb, h1, h2, h3, h4, h5⟩ := h u a w hu hw
    have mine : c'.stacks t ≠ [] ∧ κ.ι ∈ p'.r.debt → ∃ v, c'.stacks v ≠ [] ∧ κ.ι ∈ (setR rs (some t) p' (some v)).r.debt :=
      fun ⟨g1, g2⟩ => ⟨t, g1, by simp only [setR, ite_true]; exact g2⟩
    refine ⟨κ, y, cb, by simp only [setR, hne, ite_false]; exact h1, hreg _ _ h2, h3, h4, fun f1 hf1 => ?_⟩
    obtain ⟨f0, hf0, -⟩ := hs.ws κ.ι y cb h2
    have hD' := hD κ.ι y cb f0 f1 h2 h3 hf0 hf1 ⟨u, a, w, hut, hu, hw, h4⟩
    rcases h5 f0 hf0 with g | ⟨v, g1, g2⟩ | g
    · rcases hD' (.inl g) with g | g | g
      · exact .inl g
      · exact .inr (.inl (mine g))
      · exact .inr (.inr g)
    · by_cases hv : v = t
      · subst hv
        rcases hD' (.inr ⟨g1, g2⟩) with g | g | g
        · exact .inl g
        · exact .inr (.inl (mine g))
        · exact .inr (.inr g)
      · have hne' : some v ≠ some t := fun e => hv (by injection e)
        exact .inr (.inl ⟨v, by rw [hstk v hv]; exact g1, by simp only [setR, hne', ite_false]; exact g2⟩)
    · rcases hP κ.ι y cb h2 h3 g with g | g
      · exact .inr (.inr g)
      · exact .inr (.inl (mine g))

/-- 값도 빚도 그대로인 스텝 -/
theorem lw_keep (h : Lw M acts n c rs W) (hs : SIw (WSof M.K) acts n (fun u => (rs u).o) W) {yy : Actor × WAct} {t : Nat} {p' : PR S.A U}
    (hstk : ∀ u, u ≠ t → c'.stacks u = c.stacks u) (hnew : ∀ a w, c'.stacks t = [a] → a.waitx = some w → False)
    (hreg : ∀ ι p, W.reg ι = some p → W'.reg ι = some p)
    (hkeep : ∀ ι y cb, W.reg ι = some (y, cb) → ∀ k v, inY y k → MemIs acts n y.a k v → MemIs (upd acts n (some yy)) (n + 1) y.a k v)
    (hd : c.stacks t ≠ [] → ∀ ι ∈ (rs (some t)).r.debt, c'.stacks t ≠ [] ∧ ι ∈ p'.r.debt) (hq : ∀ l, ¬ QAt l yy.2 (.WOKEN l)) :
    Lw M (upd acts n (some yy)) (n + 1) c' (setR rs (some t) p') W' := by
  refine lw_step h hs hstk (fun a w h1 h2 => (hnew a w h1 h2).elim) hreg (fun ι y cb f0 f1 hr _ h0 h1 _ hor => ?_) (fun ι y cb _ _ hp => .inl (pnd_step hp (hq _)))
  rcases hor with h2 | ⟨h2, h3⟩
  · exact .inl (cont_uniq (valY_uniq (f := f1) (f' := f0) h1 fun k hk => hkeep ι y cb hr k _ hk (h0 k hk)) h2)
  · exact .inr (.inl (hd h2 ι h3))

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
