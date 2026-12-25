import Jeongbon.Assemble.ReactOG

/-!
# 채널 여럿을 한꺼번에 (무신뢰, design.md 8.12.1의 2)

스트림과 퓨처는 몇 개든, 어느 방향이든 섞여 있을 수 있다. 채널 하나(`Chan`)는 성분 쪽 끝 `a`, 바깥 쪽 끝 `b`와, 두 끝이 가질 수 있는 모습 `S`이다.
종류마다 «바깥이 그 두 끝으로 하는 일이 모습을 지킨다»(`Chan.Ok`)만 증명하면, 몇 개를 섞든 여기의 정리가 그대로 선다.

- `Chs`: 성분이 아는 채널 `cs`와, 성분의 손을 떠난 채널(닫았거나 아직 받지 않은 것)이 몇이든 있는 세상. 명세의 상태는 바깥 쪽 끝마다의 장부 `f`를 넣은 `sts f`이다.
- `chs_moves`: 바깥 차례 동안 `Chs`가 지켜진다.
- `chs_copy`, `chs_cancel`, `chs_drop`: 성분이 한 채널로 하는 일은 그 채널만 바꾼다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 채널 하나. `S l got x y`: 장부가 `l`이고 지금 하는 읽기가 메모리에 `got`까지 놓았을 때 두 끝은 `x`, `y`일 수 있다 -/
structure Chan (Λ : Type) where
  a : Nat
  b : Nat
  S : Option Λ → List Val → End → End → Prop
  /-- 보증하는 것: 바깥이 무엇을 하든 이 채널의 장부에 대해 늘 참인 것 -/
  kn : Option Λ → Prop := fun _ => True
  /-- 기대는 것: 다른 채널의 장부에 대한 사실. 그 채널이 보증해야 한다 (`Lk`) -/
  nd : List (Nat × (Option Λ → Prop)) := []
  ks : ∀ l g x y, S l g x y → kn l := by intros; trivial

/-- `c`가 `c'`로 바뀌어도 이어진 채널들이 괜찮다: 보증은 줄지 않고 기대는 것은 늘지 않는다 -/
structure Cb {Λ : Type} (c c' : Chan Λ) : Prop where
  b : c'.b = c.b
  nd : ∀ p ∈ c'.nd, p ∈ c.nd
  kn : ∀ l, c'.kn l → c.kn l

theorem Cb.id {Λ : Type} {c c' : Chan Λ} (hb : c'.b = c.b := by rfl) (hn : c'.nd = c.nd := by rfl) (hk : c'.kn = c.kn := by rfl) : Cb c c' :=
  ⟨hb, fun _ h => hn ▸ h, fun _ h => hk ▸ h⟩
theorem Cb.trans {Λ : Type} {c c' c'' : Chan Λ} (h1 : Cb c c') (h2 : Cb c' c'') : Cb c c'' :=
  ⟨h2.b.trans h1.b, fun p h => h1.nd p (h2.nd p h), fun l h => h1.kn l (h2.kn l h)⟩

/-- 기대는 것이 장부 `f`에서 참이다 -/
def Chan.Nd {Λ : Type} (c : Chan Λ) (f : Nat → Option Λ) : Prop := ∀ p ∈ c.nd, p.2 (f p.1)

section
variable {Λ : Type}

/-- 바탕에서 스트림이 아닌 것은 그대로다 -/
def Frm (A B : Nat → Option Obj) : Prop := ∀ u, B u = A u ∨ ((A u = none ∨ ∃ x, A u = some (.send x)) ∧ ∃ y, B u = some (.send y))

def ends (cs : List (Chan Λ)) : List Nat := cs.flatMap fun c => [c.a, c.b]
def Dj (cs : List (Chan Λ)) : Prop := (ends cs).Nodup

def Chan.At (c : Chan Λ) (f : Nat → Option Λ) (ob : Nat → Option Obj) (g : List Val) : Prop :=
  ∃ x y, ob c.a = some (.send x) ∧ ob c.b = some (.send y) ∧ c.S (f c.b) g x y

/-- 기대는 것마다 그것을 보증하는 채널이 있다 -/
def Lk (cs : List (Chan Λ)) : Prop := ∀ c ∈ cs, ∀ p ∈ c.nd, ∃ d ∈ cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l

/-- 장부는 채널의 바깥 쪽 끝에만 있고, 채널들은 이어져 있다 -/
def Nl (f : Nat → Option Λ) (cs : List (Chan Λ)) : Prop := (∀ u, (∀ c ∈ cs, u ≠ c.b) → f u = none) ∧ Lk cs

theorem Nl.set {f : Nat → Option Λ} {cs : List (Chan Λ)} (h : Nl f cs) {c : Chan Λ} (hc : c ∈ cs) {l : Option Λ} : Nl (upd f c.b l) cs := by
  refine ⟨fun u hu => ?_, h.2⟩
  simp only [upd, if_neg (hu c hc)]; exact h.1 u hu

theorem Nl.perm {f : Nat → Option Λ} {cs cs' : List (Chan Λ)} (h : Nl f cs) (hp : cs.Perm cs') : Nl f cs' :=
  ⟨fun u hu => h.1 u fun c hc => hu c (hp.mem_iff.mp hc), fun c hc p hp' => by
    obtain ⟨d, h1, h2⟩ := h.2 c (hp.mem_iff.mpr hc) p hp'; exact ⟨d, hp.mem_iff.mp h1, h2⟩⟩

theorem Lk.add {cs : List (Chan Λ)} (h : Lk cs) {c : Chan Λ} (hc : ∀ p ∈ c.nd, ∃ d ∈ cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l) : Lk (c :: cs) := by
  intro d hd p hp
  obtain ⟨e, h1, h2⟩ : ∃ e ∈ cs, e.b = p.1 ∧ ∀ l, e.kn l → p.2 l := (List.mem_cons.mp hd).elim (fun h => hc p (h ▸ hp)) fun h' => h d h' p hp
  exact ⟨e, List.mem_cons_of_mem _ h1, h2⟩
theorem Nl.add {f : Nat → Option Λ} {cs : List (Chan Λ)} (h : Nl f cs) {c : Chan Λ} (hc : ∀ p ∈ c.nd, ∃ d ∈ cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l) : Nl f (c :: cs) :=
  ⟨fun u hu => h.1 u fun d hd => hu d (List.mem_cons_of_mem _ hd), h.2.add hc⟩

/-- 맨 앞 채널을 바꾼다. 새로 기대는 것은 다른 채널이 보증한다 -/
theorem Nl.link {f : Nat → Option Λ} {c c' : Chan Λ} {cs : List (Chan Λ)} (h : Nl f (c :: cs)) (hb : c'.b = c.b) (hk : ∀ l, c'.kn l → c.kn l) (hn : ∀ p ∈ c'.nd, p ∈ c.nd ∨ ∃ d ∈ cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l) : Nl f (c' :: cs) := by
  have key : ∀ {p : Nat × (Option Λ → Prop)}, (∃ d ∈ c :: cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l) → ∃ d ∈ c' :: cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l := by
    rintro p ⟨d, hd, h1, h2⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨c', List.mem_cons_self .., hb.trans h1, fun l h => h2 l (hk l h)⟩
    · exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩
  refine ⟨fun u hu => h.1 u fun d hd => ?_, fun d hd p hp => ?_⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · rw [← hb]; exact hu c' (List.mem_cons_self ..)
    · exact hu d (List.mem_cons_of_mem _ hd)
  · rcases List.mem_cons.mp hd with rfl | hd
    · rcases hn p hp with h1 | ⟨e, h1, h2⟩
      · exact key (h.2 c (List.mem_cons_self ..) p h1)
      · exact ⟨e, List.mem_cons_of_mem _ h1, h2⟩
    · exact key (h.2 d (List.mem_cons_of_mem _ hd) p hp)
theorem Nl.swap {f : Nat → Option Λ} {c c' : Chan Λ} {cs : List (Chan Λ)} (h : Nl f (c :: cs)) (hb : Cb c c') : Nl f (c' :: cs) :=
  h.link hb.b hb.kn fun p hp => .inl (hb.nd p hp)

/-- 기대는 것은 참이다 -/
theorem Nl.nd {f : Nat → Option Λ} {cs : List (Chan Λ)} (h : Nl f cs) {ob : Nat → Option Obj} (hA : ∀ d ∈ cs, ∃ g, d.At f ob g) {c : Chan Λ} (hc : c ∈ cs) : c.Nd f := by
  intro p hp
  obtain ⟨d, h1, h2, h3⟩ := h.2 c hc p hp
  obtain ⟨g, x, y, -, -, h4⟩ := hA d h1
  rw [← h2]; exact h3 _ (d.ks _ _ _ _ h4)

theorem mem_ends {cs : List (Chan Λ)} {u : Nat} : u ∈ ends cs ↔ ∃ c ∈ cs, u = c.a ∨ u = c.b := by
  unfold ends; simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem Dj.head {c : Chan Λ} {L : List (Chan Λ)} (h : Dj (c :: L)) : c.a ≠ c.b ∧ c.a ∉ ends L ∧ c.b ∉ ends L ∧ Dj L := by
  have h : (c.a :: c.b :: ends L).Nodup := h
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons] at h
  exact ⟨fun h1 => h.1 (.inl h1), fun h1 => h.1 (.inr h1), h.2.1, h.2.2⟩

/-- 두 채널은 같거나 끝을 나누지 않는다 -/
theorem Dj.two : ∀ {L : List (Chan Λ)}, Dj L → ∀ {c d}, c ∈ L → d ∈ L → d = c ∨ (d.a ≠ c.a ∧ d.a ≠ c.b ∧ d.b ≠ c.a ∧ d.b ≠ c.b)
  | [], _, _, _, h, _ => by cases h
  | e :: L, h, c, d, hc, hd => by
    obtain ⟨-, h2, h3, h4⟩ := h.head
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · exact .inl rfl
    · exact .inr ⟨fun h => h2 (mem_ends.mpr ⟨d, hd', .inl h.symm⟩), fun h => h3 (mem_ends.mpr ⟨d, hd', .inl h.symm⟩), fun h => h2 (mem_ends.mpr ⟨d, hd', .inr h.symm⟩), fun h => h3 (mem_ends.mpr ⟨d, hd', .inr h.symm⟩)⟩
    · exact .inr ⟨fun h => h2 (mem_ends.mpr ⟨c, hc', .inl h⟩), fun h => h2 (mem_ends.mpr ⟨c, hc', .inr h⟩), fun h => h3 (mem_ends.mpr ⟨c, hc', .inl h⟩), fun h => h3 (mem_ends.mpr ⟨c, hc', .inr h⟩)⟩
    · exact h4.two hc' hd'

theorem Dj.ne {c : Chan Λ} {L : List (Chan Λ)} (h : Dj (c :: L)) {d} (hd : d ∈ L) : d.a ≠ c.a ∧ d.a ≠ c.b ∧ d.b ≠ c.a ∧ d.b ≠ c.b := by
  obtain ⟨-, h2, h3, -⟩ := h.head
  exact ⟨fun h => h2 (mem_ends.mpr ⟨d, hd, .inl h.symm⟩), fun h => h3 (mem_ends.mpr ⟨d, hd, .inl h.symm⟩), fun h => h2 (mem_ends.mpr ⟨d, hd, .inr h.symm⟩), fun h => h3 (mem_ends.mpr ⟨d, hd, .inr h.symm⟩)⟩

theorem Chan.At.set {c d : Chan Λ} {f ob g} (h : d.At f ob g) (hn : d.a ≠ c.a ∧ d.a ≠ c.b ∧ d.b ≠ c.a ∧ d.b ≠ c.b) {l x y} : d.At (upd f c.b l) (upd (upd ob c.a x) c.b y) g := by
  obtain ⟨x', y', h1, h2, h3⟩ := h
  obtain ⟨n1, n2, n3, n4⟩ := hn
  exact ⟨x', y', by simp [upd, n1, n2, h1], by simp [upd, n3, n4, h2], by simpa [upd, n4] using h3⟩

theorem Frm.set {A B : Nat → Option Obj} (h : Frm A B) {u : Nat} {x y : End} (h1 : B u = some (.send x)) : Frm A (upd B u (some (.send y))) := by
  intro j
  simp only [upd]
  split
  · subst_vars
    refine .inr ⟨?_, _, rfl⟩
    rcases h j with h | ⟨h, -⟩
    · exact .inr ⟨x, h.symm.trans h1⟩
    · exact h
  · exact h j

theorem two_eq {V : HV} {a b : Nat} {x y : End} (h1 : V.ob a = some (.send x)) (h2 : V.ob b = some (.send y)) : two V a b x y = V := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [two, upd]
  split
  · subst_vars; exact h2.symm
  · split
    · subst_vars; exact h1.symm
    · rfl
end

/-- 끝 `u`로 바깥이 하는 모든 일이 `φ`를 지킨다 -/
structure Lq (E : Env0) (K : Contracts) {G : Type} [Sy G] (φ : CW E.C G → store → Prop) (W : CW E.C G) (s : store) (u : Nat) (x : End) : Prop where
  copy : ∀ b ev, x.state = .IDLE → OutCopy W.V u x b ev → E.C.req W.w ev → OutRun E K φ (E.C.next W.w ev) (endCopy u b) W s
  cancel : x.state = .COPYING → E.C.req W.w (.cancelCopy u) → OutRun E K φ (E.C.next W.w (.cancelCopy u)) (endCancel u) W s
  drop : x.state ≠ .COPYING → x.state ≠ .CANCELLING_COPY → E.C.req W.w (.dropEnd u) → OutRun E K φ (E.C.next W.w (.dropEnd u)) (do endDrop u; modEnd u fun x => { x with dropped := true }) W s
  take : x.w.pending.isSome = true → UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied u r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake u) W.V s

/-- 바깥이 이 채널의 두 끝으로 하는 모든 일이 채널의 모습을 지킨다. `pr`: 건네는 중이라 바깥이 만지지 못하는 끝 -/
def Chan.Ok (E : Env0) (K : Contracts) (G : Type) [Sy G] {Λ : Type} (sts : (Nat → Option Λ) → E.C.W) (pr : Nat → List Nat) (M : (Nat → List Val) → store → Prop) (c : Chan Λ) : Prop :=
  c.a ≠ c.b → ∀ (φ : CW E.C G → store → Prop) (W : CW E.C G) s f got x y, W.w = sts f → W.V.pr = pr → (∀ f, W.nt < TMAX ∨ E.C.ok (sts f) .trap) → f c.a = none → c.Nd f → W.V.ob c.a = some (.send x) → W.V.ob c.b = some (.send y) →
    c.S (f c.b) (got c.b) x y → M got s →
    (∀ l' g' x' y' s', c.S l' g' x' y' → M (upd got c.b g') s' → φ { W with w := sts (upd f c.b l'), V := two W.V c.a c.b x' y' } s') →
    (x.outside = true → (∀ u, c.a ∉ pr u) → Lq E K φ W s c.a x) ∧ (y.outside = true → (∀ u, c.b ∉ pr u) → Lq E K φ W s c.b y)

/-- 성분의 손을 떠난 채널로 두어도 되는 것 -/
def OsOk (E : Env0) (K : Contracts) (G : Type) [Sy G] {Λ : Type} (sts : (Nat → Option Λ) → E.C.W) (pr : Nat → List Nat) (Os : Chan Λ → Prop) : Prop :=
  ∀ c, Os c → (∀ l g x y, c.S l g x y → g = []) ∧ ∀ N : store → Prop, c.Ok E K G sts pr fun _ => N

/-- 바깥이 새로 만드는 것: 오류 문맥은 없고, 새 채널은 `Os`에 든다 -/
def NwOk (E : Env0) {Λ : Type} (sts : (Nat → Option Λ) → E.C.W) (Os : Chan Λ → Prop) : Prop :=
  ∀ f, (∀ v u, ¬ E.C.req (sts f) (.newErrorContext v u)) ∧ ∀ st t a, f (a + 1) = none → E.C.req (sts f) (.newEnds st t a (a + 1)) →
    ∃ c l, Os c ∧ c.nd = [] ∧ c.a = a ∧ c.b = a + 1 ∧ E.C.next (sts f) (.newEnds st t a (a + 1)) = sts (upd f (a + 1) (some l)) ∧
      c.S (some l) [] { t := t, stream := st, readable := true, other := some (a + 1) } { t := t, stream := st, readable := false, other := some a }

/-- 채널 `cs`를 쥔 세상 -/
def Chs {C : RSpec} {G : Type} [Sy G] {Λ : Type} (sts : (Nat → Option Λ) → C.W) (Os : Chan Λ → Prop) (cs : List (Chan Λ)) (Wb : CW C G) (M : (Nat → List Val) → store → Prop) (W : CW C G) (s : store) : Prop :=
  ∃ f ob got os, Dj (cs ++ os) ∧ (∀ c ∈ os, Os c) ∧ Frm Wb.V.ob ob ∧ (∀ c ∈ cs, c.At f ob (got c.b)) ∧ (∀ c ∈ os, c.At f ob []) ∧
    (∀ u x, u ∉ ends (cs ++ os) → ob u = some (.send x) → x.outside = false) ∧ Nl f (cs ++ os) ∧ ((∀ u, (∀ c ∈ cs, u ≠ c.b) → got u = []) ∧ M got s) ∧ W = { Wb with w := sts f, V := { Wb.V with ob := ob } }

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {cs : List (Chan Λ)} {c c' : Chan Λ} {W Wb : CW E.C G} {s s' : store} {M M' : (Nat → List Val) → store → Prop}

/-- 순서는 상관없다 -/
theorem Chs.perm {cs' : List (Chan Λ)} (hp : cs.Perm cs') (h : Chs sts Os cs Wb M W s) : Chs sts Os cs' Wb M W s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  have he : (ends (cs ++ os)).Perm (ends (cs' ++ os)) := (hp.append_right os).flatMap_right _
  exact ⟨f, ob, got, os, he.nodup_iff.mp h1, h2, h3, fun c hc => h4 c (hp.mem_iff.mpr hc), h5, fun u x h => h6 u x fun h' => h (he.mem_iff.mp h'), hnl.perm (hp.append_right os), ⟨fun u h => h7.1 u fun c hc => h c (hp.mem_iff.mp hc), h7.2⟩, rfl⟩

theorem Chs.mono (h : Chs sts Os cs Wb M W s) (hM : ∀ got, M got s → M' got s') : Chs sts Os cs Wb M' W s' := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  exact ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, ⟨h7.1, hM _ h7.2⟩, rfl⟩

theorem ends_upd {L : List (Chan Λ)} {c : Chan Λ} (hc : c.a ∈ ends L ∧ c.b ∈ ends L) {ob : Nat → Option Obj} {x y : Option Obj} (h : ∀ u x, u ∉ ends L → ob u = some (.send x) → x.outside = false) :
    ∀ u z, u ∉ ends L → upd (upd ob c.a x) c.b y u = some (.send z) → z.outside = false := by
  intro u z hu hz
  have h1 : u ≠ c.a := fun h => hu (h ▸ hc.1)
  have h2 : u ≠ c.b := fun h => hu (h ▸ hc.2)
  simp only [upd, if_neg h1, if_neg h2] at hz
  exact h u z hu hz

theorem sub_ok (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) {ob : Nat → Option Obj} (h : Frm Wb.V.ob ob) : ∀ u x, ob u = some (.subtask x) → x.state.resolved = true := by
  intro u x hx
  rcases h u with h | ⟨-, y, h⟩
  · exact hq u x (h.symm.trans hx)
  · rw [hx] at h; cases h

theorem Nl.a {f : Nat → Option Λ} {L : List (Chan Λ)} (h : Nl f L) (hd : Dj L) {c : Chan Λ} (hc : c ∈ L) (hne : c.a ≠ c.b) : f c.a = none := by
  refine h.1 _ fun d hd' => ?_
  rcases hd.two hd' hc with rfl | h
  · exact hne
  · exact h.2.1

/-- **바깥 차례 동안 채널들이 지켜진다** -/
theorem chs_moves (hw : NwOk E sts Os) (ho : OsOk E K G sts Wb.V.pr Os) (hc : ∀ c ∈ cs, c.Ok E K G sts Wb.V.pr M) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) :
    Moves E K (Chs sts Os cs Wb M) := by
  -- 바깥이 쥔 끝은 어느 채널의 것이고, 그 채널이 지켜 준다
  have key : ∀ W s u x, Chs sts Os cs Wb M W s → W.V.ob u = some (.send x) → x.outside = true → (∀ v, u ∉ W.V.pr v) → Lq E K (Chs sts Os cs Wb M) W s u x := by
    rintro W s u x ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ hx hout hpr
    by_cases hu : u ∈ ends (cs ++ os)
    rotate_left
    · rw [h6 u x hu hx] at hout; cases hout
    obtain ⟨c, hcm, hu⟩ := mem_ends.mp hu
    have hin : c.a ∈ ends (cs ++ os) ∧ c.b ∈ ends (cs ++ os) := ⟨mem_ends.mpr ⟨c, hcm, .inl rfl⟩, mem_ends.mpr ⟨c, hcm, .inr rfl⟩⟩
    have hne : c.a ≠ c.b := by
      obtain ⟨l1, l2, h⟩ := List.append_of_mem hcm
      have : (ends (l1 ++ c :: l2)).Nodup := h ▸ h1
      unfold ends at this
      rw [List.flatMap_append, List.nodup_append, List.flatMap_cons] at this
      have := this.2.1
      intro h
      simp [h] at this
    have hat : ∀ d ∈ cs ++ os, ∃ g, d.At f ob g := fun d hd => (List.mem_append.mp hd).elim (fun h => ⟨_, h4 d h⟩) fun h => ⟨_, h5 d h⟩
    have fin : (∃ x y, ob c.a = some (.send x) ∧ ob c.b = some (.send y) ∧ ((x.outside = true → (∀ u, c.a ∉ Wb.V.pr u) → Lq E K (Chs sts Os cs Wb M) { Wb with w := sts f, V := { Wb.V with ob := ob } } s c.a x) ∧
        (y.outside = true → (∀ u, c.b ∉ Wb.V.pr u) → Lq E K (Chs sts Os cs Wb M) { Wb with w := sts f, V := { Wb.V with ob := ob } } s c.b y))) := by
      rcases List.mem_append.mp hcm with hm | hm
      · obtain ⟨x, y, a1, a2, a3⟩ := h4 c hm
        refine ⟨x, y, a1, a2, hc c hm hne _ { Wb with w := sts f, V := { Wb.V with ob := ob } } s f got x y rfl rfl hn (hnl.a h1 hcm hne) (hnl.nd hat hcm) a1 a2 a3 h7.2 fun l' g' x' y' s' b1 b2 => ?_⟩
        refine ⟨upd f c.b l', upd (upd ob c.a (some (.send x'))) c.b (some (.send y')), upd got c.b g', os, h1, h2, (h3.set a1).set (x := y) (by simp [upd, Ne.symm hne, a2]), fun d hd => ?_, fun d hd => ?_, ends_upd hin h6, hnl.set hcm, ⟨fun u h => by simp only [upd, if_neg (h c hm)]; exact h7.1 u h, b2⟩, rfl⟩
        · rcases h1.two hcm (List.mem_append_left _ hd) with rfl | hn
          · exact ⟨x', y', by simp [upd, hne], by simp [upd], by simpa [upd] using b1⟩
          · have := (h4 d hd).set hn (l := l') (x := some (.send x')) (y := some (.send y'))
            simpa [upd, hn.2.2.2] using this
        · rcases h1.two hcm (List.mem_append_right _ hd) with rfl | hn
          · refine ⟨x', y', by simp [upd, hne], by simp [upd], ?_⟩
            obtain rfl := (ho _ (h2 _ hd)).1 _ _ _ _ b1
            simpa [upd] using b1
          · exact (h5 d hd).set hn
      · obtain ⟨x, y, a1, a2, a3⟩ := h5 c hm
        refine ⟨x, y, a1, a2, (ho c (h2 c hm)).2 (M got) hne _ { Wb with w := sts f, V := { Wb.V with ob := ob } } s f (fun _ => []) x y rfl rfl hn (hnl.a h1 hcm hne) (hnl.nd hat hcm) a1 a2 a3 h7.2 fun l' g' x' y' s' b1 b2 => ?_⟩
        obtain rfl := (ho _ (h2 _ hm)).1 _ _ _ _ b1
        refine ⟨upd f c.b l', upd (upd ob c.a (some (.send x'))) c.b (some (.send y')), got, os, h1, h2, (h3.set a1).set (x := y) (by simp [upd, Ne.symm hne, a2]), fun d hd => ?_, fun d hd => ?_, ends_upd hin h6, hnl.set hcm, ⟨h7.1, b2⟩, rfl⟩
        · rcases h1.two hcm (List.mem_append_left _ hd) with rfl | hn
          · -- 두 목록에 함께 들 수는 없다
            exfalso
            unfold Dj ends at h1
            rw [List.flatMap_append, List.nodup_append] at h1
            exact h1.2.2 _ (mem_ends.mpr ⟨d, hd, .inl rfl⟩) _ (mem_ends.mpr ⟨d, hm, .inl rfl⟩) rfl
          · exact (h4 d hd).set hn
        · rcases h1.two hcm (List.mem_append_right _ hd) with rfl | hn
          · exact ⟨x', y', by simp [upd, hne], by simp [upd], by simpa [upd] using b1⟩
          · exact (h5 d hd).set hn
    obtain ⟨x1, y1, a1, a2, b1, b2⟩ := fin
    rcases hu with rfl | rfl
    · have : some (Obj.send x) = some (.send x1) := hx.symm.trans a1
      cases this; exact b1 hout hpr
    · have : some (Obj.send x) = some (.send y1) := hx.symm.trans a2
      cases this; exact b2 hout hpr
  have sub : ∀ W s, Chs sts Os cs Wb M W s → ∀ u x, W.V.ob u = some (.subtask x) → x.state.resolved = true := by
    rintro W s ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩
    exact sub_ok hq h3
  refine ⟨fun W s u x h1 h2 h3 => ?_, fun W s u x rs h1 h2 h3 => ?_, fun W s v u h1 h2 => ?_, fun W s u x h1 h2 h3 h4 => ?_, ?_⟩
  · have := sub W s h1 u x h2; rw [h3] at this; cases this
  · have := sub W s h1 u x h2; rw [h3] at this; cases this
  · obtain ⟨f, ob, got, os, -, -, -, -, -, -, -, -, rfl⟩ := h1; exact ((hw f).1 _ _ h2).elim
  · rw [sub W s h1 u x h2] at h4; cases h4
  · exact {
      new := fun W s st t a h1 h2 h8 h9 => by
        obtain ⟨f, ob, got, os, h1, h2', h3, h4, h5, h6, hnl, h7, rfl⟩ := h1
        dsimp only at h2 h8 h9 ⊢
        have hl : ∀ d ∈ cs ++ os, ∃ y, ob d.b = some (.send y) := fun d hd => by
          rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨_, y, _, b, -⟩ := h4 d hd; exact ⟨y, b⟩
          · obtain ⟨_, y, _, b, -⟩ := h5 d hd; exact ⟨y, b⟩
        obtain ⟨c, l, c1, c0, c2, c3, c4, c5⟩ := (hw f).2 st t a (hnl.1 _ fun d hd e => by obtain ⟨y, e2⟩ := hl d hd; rw [← e, h9] at e2; cases e2) h2
        have hm : ∀ d ∈ cs ++ os, d.a ≠ c.a ∧ d.a ≠ c.b ∧ d.b ≠ c.a ∧ d.b ≠ c.b := by
          intro d hd
          have : ∃ x y, ob d.a = some (.send x) ∧ ob d.b = some (.send y) := by
            rcases List.mem_append.mp hd with hd | hd
            · obtain ⟨x, y, a, b, -⟩ := h4 d hd; exact ⟨x, y, a, b⟩
            · obtain ⟨x, y, a, b, -⟩ := h5 d hd; exact ⟨x, y, a, b⟩
          obtain ⟨x, y, e1, e2⟩ := this
          rw [c2, c3]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> first | (rw [h, h8] at e1; cases e1) | (rw [h, h9] at e1; cases e1) | (rw [h, h8] at e2; cases e2) | (rw [h, h9] at e2; cases e2)
        have hf : ∀ A : Nat → Option Obj, Frm A ob → ∀ u, ob u = none → ∀ y, Frm A (upd ob u (some (.send y))) := by
          intro A h u hu y j
          simp only [upd]; split
          · subst_vars
            rcases h j with h | ⟨-, _, h⟩
            · exact .inr ⟨.inl (h.symm.trans hu), _, rfl⟩
            · rw [hu] at h; cases h
          · exact h j
        have hF : Frm Wb.V.ob (upd (upd ob a (some (.send { t := t, stream := st, readable := true, other := some (a + 1) }))) (a + 1) (some (.send { t := t, stream := st, readable := false, other := some a }))) := by
          have h10 := hf _ h3 a h8 { t := t, stream := st, readable := true, other := some (a + 1) }
          intro j
          have := h10 j
          by_cases hj : j = a + 1
          · subst hj
            simp only [upd, if_neg (show a + 1 ≠ a by omega), if_pos] at this ⊢
            rcases h3 (a + 1) with h | ⟨h, -⟩
            · exact .inr ⟨.inl (h.symm.trans h9), _, rfl⟩
            · exact .inr ⟨h, _, rfl⟩
          · simpa [upd, hj] using this
        have eS : ∀ d ∈ cs ++ os, ∀ g, d.At f ob g → d.At (upd f (a + 1) (some l)) (upd (upd ob a (some (.send { t := t, stream := st, readable := true, other := some (a + 1) }))) (a + 1) (some (.send { t := t, stream := st, readable := false, other := some a }))) g := by
          intro d hd g h
          have := h.set (hm d hd) (l := some l) (x := some (.send { t := t, stream := st, readable := true, other := some (a + 1) })) (y := some (.send { t := t, stream := st, readable := false, other := some a }))
          rw [c2, c3] at this; exact this
        have hP : (ends (c :: (cs ++ os))).Perm (ends (cs ++ c :: os)) := (List.perm_middle.symm).flatMap_right _
        refine ⟨upd f (a + 1) (some l), _, got, c :: os, hP.nodup_iff.mp ?_, ?_, hF, fun d hd => eS d (List.mem_append_left _ hd) _ (h4 d hd), ?_, ?_, ?_, h7, ?_⟩
        · show (c.a :: c.b :: ends (cs ++ os)).Nodup
          have k1 : c.a ∉ ends (cs ++ os) := fun h => by
            obtain ⟨d, hd, h⟩ := mem_ends.mp h
            exact h.elim (fun h => (hm d hd).1 h.symm) fun h => (hm d hd).2.2.1 h.symm
          have k2 : c.b ∉ ends (cs ++ os) := fun h => by
            obtain ⟨d, hd, h⟩ := mem_ends.mp h
            exact h.elim (fun h => (hm d hd).2.1 h.symm) fun h => (hm d hd).2.2.2 h.symm
          exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim (fun h => by rw [c2, c3] at h; omega) k1, List.nodup_cons.mpr ⟨k2, h1⟩⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact c1
          · exact h2' d hd
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨_, _, by rw [c2]; simp only [upd, if_neg (show a ≠ a + 1 by omega), if_pos]; rfl, by rw [c3]; simp only [upd, if_pos]; rfl, by rw [c3]; simpa [upd] using c5⟩
          · exact eS d (List.mem_append_right _ hd) _ (h5 d hd)
        · intro u x hu hx
          have hu' : u ∉ c.a :: c.b :: ends (cs ++ os) := fun h => hu (hP.mem_iff.mp h)
          simp only [List.mem_cons, not_or, c2, c3] at hu'
          simp only [upd, if_neg hu'.1, if_neg hu'.2.1] at hx
          exact h6 u x hu'.2.2 hx
        · have := ((hnl.add (by rw [c0]; intro _ h; cases h)).set (List.mem_cons_self ..) (l := some l)).perm List.perm_middle.symm
          rw [c3] at this; exact this
        · rw [c4]
      copy := fun W s e x b ev h1 h2 h3 hz h4 h5 h6 => (key W s e x h1 h2 h3 hz).copy b ev h4 h5 h6
      cancel := fun W s e x h1 h2 h3 hz h4 h5 => (key W s e x h1 h2 h3 hz).cancel h4 h5
      drop := fun W s e x h1 h2 h3 hz h4 h5 h6 => (key W s e x h1 h2 h3 hz).drop h4 h5 h6
      take := fun W s e x h1 h2 h3 hz h4 => by
        refine ⟨?_, (key W s e x h1 h2 h3 hz).take h4⟩
        obtain ⟨f, ob, got, os, -, -, -, -, -, -, -, -, rfl⟩ := h1; exact hn f }

/-- 성분이 맨 앞 채널 하나를 바꾼 뒤 -/
theorem chs_set {f : Nat → Option Λ} {ob : Nat → Option Obj} {got : Nat → List Val} {os : List (Chan Λ)} (h1 : Dj (c :: cs ++ os)) (h2 : ∀ c ∈ os, Os c) (h3 : Frm Wb.V.ob ob) (h4 : ∀ d ∈ cs, d.At f ob (got d.b)) (h5 : ∀ c ∈ os, c.At f ob [])
    (h6 : ∀ u x, u ∉ ends (c :: cs ++ os) → ob u = some (.send x) → x.outside = false) (hnl : Nl f (c :: cs ++ os)) {x0 y0 : End} (e1 : ob c.a = some (.send x0)) (e2 : ob c.b = some (.send y0)) (ha : c'.a = c.a) (hbb : Cb c c') {g' : List Val} {x y : End}
    (hS : c'.S (f c.b) g' x y) (h7 : ∀ u, (∀ d ∈ c :: cs, u ≠ d.b) → got u = []) (hM : M' (upd got c.b g') s') (V : HV) (hV : V = two { Wb.V with ob := ob } c.a c.b x y) : Chs sts Os (c' :: cs) Wb M' { Wb with w := sts f, V := V } s' := by
  have hne := h1.head.1
  have hb := hbb.b
  have hx : ∀ d ∈ cs ++ os, ∀ g, d.At f ob g → d.At f (upd (upd ob c.a (some (.send x))) c.b (some (.send y))) g := by
    intro d hd g h
    have := h.set (h1.ne hd) (l := f c.b) (x := some (.send x)) (y := some (.send y))
    rwa [upd_self rfl] at this
  have he : ends (c' :: cs ++ os) = ends (c :: cs ++ os) := by
    show c'.a :: c'.b :: ends (cs ++ os) = _; rw [ha, hb]; rfl
  refine ⟨f, upd (upd ob c.a (some (.send x))) c.b (some (.send y)), upd got c.b g', os, by unfold Dj; rw [he]; exact h1, h2, (h3.set e1).set (x := y0) (by simp [upd, Ne.symm hne, e2]), fun d hd => ?_, fun d hd => hx d (List.mem_append_right _ hd) _ (h5 d hd), by rw [he]; exact ends_upd ⟨mem_ends.mpr ⟨c, List.mem_cons_self .., .inl rfl⟩, mem_ends.mpr ⟨c, List.mem_cons_self .., .inr rfl⟩⟩ h6, hnl.swap hbb, ⟨fun u h => ?_, hM⟩, by rw [hV]; rfl⟩
  rotate_left
  · have h1' : u ≠ c.b := hb ▸ h c' (List.mem_cons_self ..)
    simp only [upd, if_neg h1']
    exact h7 u fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ h1') fun hd => h d (List.mem_cons_of_mem _ hd)
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨x, y, by rw [ha]; simp [upd, hne], by rw [hb]; simp [upd], by rw [hb]; simpa [upd] using hS⟩
  · rw [show upd got c.b g' d.b = got d.b by simp [upd, (h1.ne (List.mem_append_left _ hd)).2.2.2]]
    exact hx d (List.mem_append_left _ hd) _ (h4 d hd)
end

/-! ## 성분이 하는 일 -/

/-- 성분이 채널 `c`로 하는 앞부분 `p`: 두 끝만 바꾸어 `c'`가 된다 -/
def Chan.Go (K : Contracts) (cn : Canon) {Λ β : Type} (c c' : Chan Λ) (M M' : (Nat → List Val) → store → Prop) (hd : Nat → Option Nat) (s : store) (R : β → Prop) (hd' : Nat → Option Nat) (n' : Nat → Nat) (p : Prog β) : Prop :=
  c'.a = c.a ∧ Cb c c' ∧ ∀ (V : HV) (T : Prop) (tk : Nat → Prop) l got x y, c.a ≠ c.b → V.hd = hd → c.S l (got c.b) x y → M got s →
    UWP K cn T tk (fun u V' s' => R u ∧ ∃ x' y' g', V' = two { V with hd := hd', n := n' V.n } c.a c.b x' y' ∧ c'.S l g' x' y' ∧ M' (upd got c.b g') s') p (two V c.a c.b x y) s

/-- 성분 쪽 끝에 온 사건을 받으면 `Nx`에 적힌 답과 채널이 된다 -/
def Chan.Tk {Λ : Type} (c : Chan Λ) (Nx : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop) : Prop :=
  ∀ (_ : store) (V : HV) (T : Prop) (tk : Nat → Prop) l got x y (Q : Nat × Nat × Nat → HV → Prop), c.a ≠ c.b → c.S l got x y → x.w.pending.isSome = true →
    (∀ ev c' x' y', Nx l got ev c' → c'.a = c.a → Cb c c' → c'.S l [] x' y' → Q ev (two V c.a c.b x' y')) → TakeEv (two V c.a c.b x y) T tk c.a Q

/-- `cw`는 `c`에서 성분이 그 끝을 기다리며 자는 모습 -/
def Chan.Slp {Λ : Type} (c cw : Chan Λ) : Prop :=
  cw.a = c.a ∧ (Cb c cw ∧ Cb cw c) ∧ ∀ l g x y, (c.S l g x y → x.w.pending.isSome = false → cw.S l g { x with w := { x.w with hasSyncWaiter := true } } y) ∧ (cw.S l g x y → c.S l g { x with w := { x.w with hasSyncWaiter := false } } y)

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {cs : List (Chan Λ)} {c c1 cw : Chan Λ} {W Wb : CW E.C (WT G)} {s : store} {M M1 : (Nat → List Val) → store → Prop}
variable {r : CS} {Q : AnsP E.C G} {cn : Canon} {Nx : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop}

/-- 일이 끝난 뒤 이어 갈 것: 답 `ev`를 받고 채널은 `c'`가 된다. 이번에 놓인 값 `got`은 메모리의 사실로 남는다. -/
def ContN (Q : AnsP E.C G) (sts : (Nat → Option Λ) → E.C.W) (Os : Chan Λ → Prop) (b : Nat) (cs : List (Chan Λ)) (Nx : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop) (Wb : CW E.C (WT G)) (M : (Nat → List Val) → store → Prop) (r : CS) : Prop :=
  ∀ l got ev c' W s, Nx l got ev c' → Chs sts Os (c' :: cs) Wb (fun g s => M (upd g b got) s) W s → Q [(.i32, ev.2.2)] r W s

/-- 맨 앞 채널의 사건을 받는다 -/
theorem chs_take (hT : c.Tk Nx) (hW : Chs sts Os (c :: cs) Wb M W s) {T : Prop} {tk : Nat → Prop} {Q : Nat × Nat × Nat → HV → Prop} (hk : ∀ l got ev c' V, Nx l got ev c' → Chs sts Os (c' :: cs) Wb (fun g s => M (upd g c.b got) s) { W with V := V } s → Q ev V) :
    TakeEv W.V T tk c.a Q := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := hW
  obtain ⟨x, y, a1, a2, a3⟩ := h4 c (List.mem_cons_self ..)
  have e := two_eq (V := { Wb.V with ob := ob }) a1 a2
  by_cases hp : x.w.pending.isSome = true
  · dsimp only
    rw [← e]
    refine hT s _ _ _ _ _ _ _ _ h1.head.1 a3 hp fun ev c' x' y' b1 b2 b3 b4 => hk _ _ _ _ _ b1 ?_
    exact chs_set h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl a1 a2 b2 b3 b4 h7.1 (by
      rw [show upd (upd got c.b []) c.b (got c.b) = got by funext j; simp only [upd]; split <;> simp_all]; exact h7.2) _ rfl
  · unfold TakeEv
    dsimp only
    rw [a1]
    dsimp only
    cases hq : x.w.pending with
    | none => trivial
    | some _ => rw [hq] at hp; exact (hp rfl).elim

/-- 일을 시작한 뒤: 사건이 있으면 받고, 없으면 비동기는 `BLOCKED`, 동기는 기다린다 -/
theorem chs_fin (hT : c.Tk Nx) {as : Bool} (hW : Chs sts Os (c :: cs) Wb M W s) (hk : ContN Q sts Os c.b cs Nx Wb M r)
    (hw : if as = true then ∀ W s, Chs sts Os (c :: cs) Wb M W s → Q [(.i32, BLOCKED)] r W s
      else c.Slp cw ∧ (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, Chs sts Os (cw :: cs) { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable c.a)⟩) } M W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable c.a)⟩ → ∃ (sts' : (Nat → Option Λ) → E.C.W) (cs' : _) (Wb' : _) (M' : _), Chs sts' Os (cw :: cs') Wb' M' W s ∧ ContN Q sts' Os c.b cs' Nx { Wb' with L := upd Wb'.L r.a none } M' r) :
    EndFin E K I as c.a r W s Q := by
  have h0 := hW
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := hW
  obtain ⟨x, y, a1, a2, a3⟩ := h4 c (List.mem_cons_self ..)
  refine ⟨x, a1, ?_⟩
  by_cases hp : x.w.pending.isSome = true
  · rw [if_pos hp]
    exact chs_take hT h0 fun l got ev c' V b1 b2 => hk _ _ _ _ _ _ b1 b2
  rw [if_neg hp]
  cases as with
  | true => exact hw _ _ h0
  | false =>
    obtain ⟨⟨w1, ⟨w0, w2'⟩, w3⟩, a4, gh, a5, a6⟩ := hw
    have hne := h1.head.1
    have w2 := w0.b
    rw [if_neg (by decide)]
    refine ⟨a4, gh, a5 _ _ ?_, fun W' s' b1 b2 => ?_⟩
    · refine chs_set (c := c) (c' := cw) (Wb := { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable c.a)⟩) }) (M' := M) h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl a1 a2 w1 w0 ((w3 _ _ _ _).1 a3 (by simpa using hp)) h7.1 (by rw [upd_self rfl]; exact h7.2) _ ?_
      unfold HV.setO
      rw [← two_so hne (rd := x), two_eq (V := { Wb.V with ob := ob }) a1 a2]
    · obtain ⟨sts', cs', Wb', M', ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩, b4⟩ := a6 _ _ b1 b2
      obtain ⟨x, y, a1, a2, a3⟩ := h4 cw (List.mem_cons_self ..)
      rw [w1] at a1
      refine ⟨x, a1, fun hp' => ?_⟩
      have hne : c.a ≠ c.b := by rw [← w1, ← w2]; exact h1.head.1
      have hh := chs_set (sts := sts') (c := cw) (c' := c) (Wb := { Wb' with L := upd Wb'.L r.a none }) (M' := M') h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl (by rw [w1]; exact a1) a2 w1.symm w2' ((w3 _ _ _ _).2 a3) h7.1 (by rw [upd_self rfl]; exact h7.2)
        (({ Wb'.V with ob := ob } : HV).setO c.a (some (.send { x with w := { x.w with hasSyncWaiter := false } }))) (by
          unfold HV.setO
          rw [w1, w2]
          rw [w2] at a2
          rw [← two_so hne (rd := x), two_eq (V := { Wb'.V with ob := ob }) a1 a2])
      exact chs_take hT hh fun l got ev c' V c1 c2 => b4 _ _ _ _ _ _ c1 c2

/-- 채널 하나를 바꾸는 앞부분 -/
theorem chs_go {β : Type} {R : β → Prop} {hd' : Nat → Option Nat} {n' : Nat → Nat} {p : Prog β} (hG : c.Go K cn c1 M M1 Wb.V.hd s R hd' n' p) (hW : Chs sts Os (c :: cs) Wb M W s) {T : Prop} {tk : Nat → Prop} :
    UWP K cn T tk (fun u V' s' => R u ∧ Chs sts Os (c1 :: cs) { Wb with V := { Wb.V with hd := hd', n := n' Wb.V.n } } M1 { W with V := V' } s') p W.V s := by
  obtain ⟨g1, g2, g3⟩ := hG
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := hW
  obtain ⟨x, y, a1, a2, a3⟩ := h4 c (List.mem_cons_self ..)
  dsimp only
  rw [← two_eq (V := { Wb.V with ob := ob }) a1 a2]
  refine (g3 { Wb.V with ob := ob } T tk _ _ _ _ h1.head.1 rfl a3 h7.2).mono ?_
  rintro u _ s' ⟨b1, x', y', g', rfl, b2, b3⟩
  exact ⟨b1, chs_set (Wb := { Wb with V := { Wb.V with hd := hd', n := n' Wb.V.n } }) h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl a1 a2 g1 g2 b2 h7.1 b3 _ rfl⟩

theorem Chs.room (h : Chs sts Os cs Wb M W s) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) : W.nt < TMAX ∨ E.C.ok W.w .trap := by
  obtain ⟨f, ob, got, os, -, -, -, -, -, -, -, -, rfl⟩ := h; exact hn f

/-- **`stream.read`, `stream.write`, `future.read`, `future.write`** -/
theorem chs_copy {st rd : Bool} {t : Option ValType} {cc : Canon} {xs : List (CoreValType × Nat)} (hw : NwOk E sts Os) (ho : OsOk E K (WT G) sts Wb.V.pr Os) (hc : ∀ c ∈ c1 :: cs, c.Ok E K (WT G) sts Wb.V.pr M1)
    (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) (hG : c.Go K cn c1 M M1 Wb.V.hd s (· = c.a) Wb.V.hd id (copyP st rd t cc xs)) (hW : Chs sts Os (c :: cs) Wb M W s)
    (hT : c1.Tk Nx) (hk : ContN Q sts Os c1.b cs Nx Wb M1 r)
    (hs : if cc.cx.async_ = true then ∀ W s, Chs sts Os (c1 :: cs) Wb M1 W s → Q [(.i32, BLOCKED)] r W s
      else c1.Slp cw ∧ (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, Chs sts Os (cw :: cs) { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable c1.a)⟩) } M1 W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable c1.a)⟩ → ∃ (sts' : (Nat → Option Λ) → E.C.W) (cs' : _) (Wb' : _) (M' : _), Chs sts' Os (cw :: cs') Wb' M' W s ∧ ContN Q sts' Os c1.b cs' Nx { Wb' with L := upd Wb'.L r.a none } M' r) :
    CopyOk E K I cn st rd t cc xs r W s Q := by
  refine ⟨hW.room hn, (chs_go hG hW).mono ?_⟩
  rintro _ V' s' ⟨rfl, h⟩
  rw [← hG.1]
  exact ⟨_, chs_moves hw ho hc hn hq, h, fun W2 s2 h => chs_fin hT h hk hs⟩

/-- **`cancel-read`, `cancel-write`** -/
theorem chs_cancel {st rd as : Bool} {t : Option ValType} {xs : List (CoreValType × Nat)} (hw : NwOk E sts Os) (ho : OsOk E K (WT G) sts Wb.V.pr Os) (hc : ∀ c ∈ c1 :: cs, c.Ok E K (WT G) sts Wb.V.pr M1)
    (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) (hG : c.Go K cn c1 M M1 Wb.V.hd s (· = c.a) Wb.V.hd id (cancelP st rd t as xs)) (hW : Chs sts Os (c :: cs) Wb M W s)
    (hT : c1.Tk Nx) (hk : ContN Q sts Os c1.b cs Nx Wb M1 r)
    (hs : if as = true then ∀ W s, Chs sts Os (c1 :: cs) Wb M1 W s → Q [(.i32, BLOCKED)] r W s
      else c1.Slp cw ∧ (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, Chs sts Os (cw :: cs) { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable c1.a)⟩) } M1 W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable c1.a)⟩ → ∃ (sts' : (Nat → Option Λ) → E.C.W) (cs' : _) (Wb' : _) (M' : _), Chs sts' Os (cw :: cs') Wb' M' W s ∧ ContN Q sts' Os c1.b cs' Nx { Wb' with L := upd Wb'.L r.a none } M' r) :
    CancelOk E K I cn st rd t as xs r W s Q := by
  refine ⟨hW.room hn, (chs_go hG hW).mono ?_⟩
  rintro _ V' s' ⟨rfl, h⟩
  rw [← hG.1]
  exact ⟨_, chs_moves hw ho hc hn hq, h, fun W2 s2 h => chs_fin hT h hk hs⟩

/-- 채널이 성분의 손을 떠난다 -/
theorem Chs.leave (h1 : Os c) (h2 : ∀ l g x y, c.S l g x y → g = []) (hW : Chs sts Os (c :: cs) Wb M W s) : Chs sts Os cs Wb M W s := by
  obtain ⟨f, ob, got, os, b1, b2, b3, b4, b5, b6, hnl, b7, rfl⟩ := hW
  have hP : (ends (c :: cs ++ os)).Perm (ends (cs ++ c :: os)) := (List.perm_middle.symm).flatMap_right _
  refine ⟨f, ob, got, c :: os, hP.nodup_iff.mp b1, fun d hd => ?_, b3, fun d hd => b4 d (List.mem_cons_of_mem _ hd), fun d hd => ?_, fun u x h => b6 u x fun h' => h (hP.mem_iff.mp h'), hnl.perm List.perm_middle.symm, ⟨fun u h => ?_, b7.2⟩, rfl⟩
  rotate_left 2
  · by_cases hu : u = c.b
    · subst hu; obtain ⟨x, y, a1, a2, a3⟩ := b4 c (List.mem_cons_self ..); exact h2 _ _ _ _ a3
    · exact b7.1 u fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ hu) fun hd => h d hd
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · exact b2 d hd
  · rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨x, y, a1, a2, a3⟩ := b4 d (List.mem_cons_self ..)
      exact ⟨x, y, a1, a2, h2 _ _ _ _ a3 ▸ a3⟩
    · exact b5 d hd

/-- **`drop-readable`, `drop-writable`**: 채널은 손을 떠나고 `Os`에 든다 -/
theorem chs_drop {st rd : Bool} {t : Option ValType} {xs : List (CoreValType × Nat)} {i : Nat} (hw : NwOk E sts Os) (ho : OsOk E K (WT G) sts Wb.V.pr Os) (hc : ∀ c ∈ cs, c.Ok E K (WT G) sts Wb.V.pr M)
    (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) (h1 : Os c1) (hG : c.Go K cn c1 M M Wb.V.hd s (fun _ => True) (upd Wb.V.hd i none) (· - 1) (dropEndP st rd t xs)) (hW : Chs sts Os (c :: cs) Wb M W s)
    (hk : ∀ W s, Chs sts Os cs { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } M W s → Q [] r W s) : DropEndOk E K cn st rd t xs r W s Q := by
  refine ⟨hW.room hn, (chs_go hG hW).mono ?_⟩
  rintro _ V' s' ⟨-, h⟩
  exact ⟨_, chs_moves (Wb := { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } }) hw ho hc hn hq, h.leave h1 (ho c1 h1).1, hk⟩

/-- 바탕의 줄과 명세의 상태를 바꾼다 -/
theorem Chs.re {sts' : (Nat → Option Λ) → E.C.W} (hW : Chs sts Os cs Wb M W s) (nx : E.C.W → E.C.W) (hx : ∀ f, nx (sts f) = sts' f) (L : Nat → Option (WT G)) (nw : Nat) :
    Chs sts' Os cs { Wb with L := L, V := { Wb.V with nw := nw } } M { W with w := nx W.w, L := L, V := { W.V with nw := nw } } s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := hW
  exact ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, by dsimp only; rw [hx]⟩
end
end Jeongbon.Assemble.React
