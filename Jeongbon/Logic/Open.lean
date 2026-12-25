import Jeongbon.Logic.Thread
import Jeongbon.Logic.Quiet
import Jeongbon.Logic.DeepStep

/-!
# 스레드 증명을 펴서 보기 (무신뢰, design.md 8.6·8.7)

- `PR`: 상태 해석이 스레드마다 드는 기록: 자원, 가상 저장소, 스핀 갈래와 그 나무, 상태 해석에 든 몫.
- `GS`: 스레드의 지금 상태가 증명되어 있다. `gs_open`은 스핀에 들어가는 자리를 펴서 다음 스텝의 모양을 드러낸다.
- `mea_*`: 스텝마다 척도가 바뀌는 방식(`Mea.Step`). `Spin.lean`의 조합론이 이것만 쓴다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble

structure PR (A U : Type) where
  r : TR A U
  S0 : store
  c : Option Cls
  T : Tr (TX A U)
  t : Tr (TX A U)
  o : OwnR (GG A U)
  /-- 지금 도는 인스턴스의 번호와 주소들 -/
  w : Nat × moduleinst

def PR.mea {A U : Type} (p : PR A U) : Mea (TX A U) := ⟨p.c.map (·.ι), p.r.hold, p.T, p.t⟩

section
set_option linter.unusedSectionVars false
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz} {kp : Prop}
  {Φ : TR S.A U → state → List instr → Prop}

variable (S I K busy kp Φ) in
structure GS (p : PR S.A U) (z : state) (l : List instr) : Prop where
  good : Good S I K busy kp Φ p.t p.c p.r z l
  spin : ∀ k, p.c = some k → (∀ i ∈ p.r.hold, i < k.ι) ∧ (∀ i ∈ p.r.debt, i = k.ι) ∧ ∃ f, p.T = .node f ∧
    (∀ d z' l', k.J d z' l' → (∀ i ∈ d, i = k.ι) ∧ ∃ a, Good S I K busy kp Φ (f a) (some k) (p.r.owe d) z' l') ∧ Tr.Lt p.t p.T

/-- 스핀에 막 들어갔거나 그대로다 -/
structure Entered (p p' : PR S.A U) : Prop where
  r : p'.r = p.r
  S0 : p'.S0 = p.S0
  o : p'.o = p.o
  w : p'.w = p.w
  ent : (p'.c = p.c ∧ p'.T = p.T ∧ p'.t = p.t) ∨ (p.c = none ∧ p'.T = p.t ∧ ∃ k, p'.c = some k)

variable (S I K busy kp Φ) in
/-- 다음 스텝의 모양 -/
def Shape (p : PR S.A U) (z : state) (l : List instr) : Prop :=
  ∃ f, p.t = .node f ∧ (
    (p.c = none ∧ Φ p.r z l) ∨ (Mt S p.r p.c ∧ l = [.TRAP]) ∨
    PStep S I kp (fun z' l' => ∃ a, Good S I K busy kp Φ (f a) p.c p.r z' l') p.c p.r z l ∨
    AStep S I K busy (fun c' r' z' l' => ∃ a, Good S I K busy kp Φ (f a) c' r' z' l') p.c p.r z l ∨
    NStep S (fun r' z' l' => ∃ a, Good S I K busy kp Φ (f a) p.c r' z' l') p.c p.r z l ∨
    WtStep S busy (fun r' z' l' => ∃ a, Good S I K busy kp Φ (f a) p.c r' z' l') p.c p.r z l)

theorem gs_open {p : PR S.A U} {z : state} {l : List instr} (h : GS S I K busy kp Φ p z l) :
    ∃ p', Entered p p' ∧ GS S I K busy kp Φ p' z l ∧ Shape S I K busy kp Φ p' z l := by
  have hg := h.good
  cases ht : p.t with
  | leaf => rw [ht] at hg; exact hg.elim
  | node f =>
    rw [ht] at hg
    rcases hg with h1 | h1 | h1 | h1 | h1 | h1 | ⟨h1, k, h2, h3, h4⟩
    · exact ⟨p, ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, h, f, ht, .inl h1⟩
    · exact ⟨p, ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, h, f, ht, .inr (.inl h1)⟩
    · exact ⟨p, ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, h, f, ht, .inr (.inr (.inl h1))⟩
    · exact ⟨p, ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, h, f, ht, .inr (.inr (.inr (.inl h1)))⟩
    · exact ⟨p, ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, h, f, ht, .inr (.inr (.inr (.inr (.inl h1))))⟩
    · exact ⟨p, ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, h, f, ht, .inr (.inr (.inr (.inr (.inr h1))))⟩
    · obtain ⟨h7, a, h5⟩ := h4 _ z l h3
      replace h5 : Good S I K busy kp Φ (f a) (some k) p.r z l := h5
      let p' : PR S.A U := ⟨p.r, p.S0, some k, p.t, f a, p.o, p.w⟩
      have hG : GS S I K busy kp Φ p' z l :=
        ⟨h5, fun k' hk' => by cases hk'; exact ⟨h2, h7, f, ht, h4, .single ⟨f, a, ht, rfl⟩⟩⟩
      refine ⟨p', ⟨rfl, rfl, rfl, rfl, .inr ⟨h1, rfl, k, rfl⟩⟩, hG, ?_⟩
      cases hf : f a with
      | leaf => rw [hf] at h5; exact h5.elim
      | node g =>
        rw [hf] at h5
        rcases h5 with h6 | h6 | h6 | h6 | h6 | h6 | ⟨h6, -⟩
        · exact ⟨g, hf, .inl h6⟩
        · exact ⟨g, hf, .inr (.inl h6)⟩
        · exact ⟨g, hf, .inr (.inr (.inl h6))⟩
        · exact ⟨g, hf, .inr (.inr (.inr (.inl h6)))⟩
        · exact ⟨g, hf, .inr (.inr (.inr (.inr (.inl h6))))⟩
        · exact ⟨g, hf, .inr (.inr (.inr (.inr (.inr h6))))⟩
        · cases h6

/-! ## 척도 -/

theorem mea_child {H : Nat → Prop} {p p' q : PR S.A U} (he : Entered p p') (hc : q.c = p'.c) (hT : q.T = p'.T)
    (hh : q.r.hold = p'.r.hold) (ht : Tr.Sub q.t p'.t) : p.mea.Step H q.mea := by
  rcases he.ent with ⟨h1, h2, h3⟩ | ⟨h1, h2, k, h3⟩
  · cases hk : p.c with
    | none =>
      left
      simp only [Mea.top, PR.mea, hc, h1, hk, Option.map_none]
      rw [← h3]; exact .single ht
    | some k =>
      right
      refine ⟨by simp only [Mea.top, PR.mea, hc, h1, hk, Option.map_some, hT, h2], by simp only [PR.mea, hh, he.r], k.ι,
        by simp only [PR.mea, hc, h1, hk, Option.map_some], .inr ⟨by simp only [PR.mea, hk, Option.map_some], .inl ?_⟩⟩
      simp only [PR.mea]; rw [← h3]; exact .single ht
  · right
    exact ⟨by simp only [Mea.top, PR.mea, hc, h1, h3, Option.map_some, Option.map_none, hT, h2], by simp only [PR.mea, hh, he.r], k.ι,
      by simp only [PR.mea, hc, h3, Option.map_some], .inl (by simp only [PR.mea, h1, Option.map_none])⟩

theorem mea_leave {H : Nat → Prop} {p p' q : PR S.A U} {z l} (he : Entered p p') (hg : GS S I K busy kp Φ p' z l) (hc : q.c = none)
    (ht : Tr.Sub q.t p'.t) : p.mea.Step H q.mea := by
  left
  rcases he.ent with ⟨h1, h2, h3⟩ | ⟨h1, h2, k, h3⟩
  · cases hk : p.c with
    | none =>
      simp only [Mea.top, PR.mea, hc, hk, Option.map_none]
      rw [← h3]; exact .single ht
    | some k =>
      obtain ⟨-, -, f, -, -, h4⟩ := hg.spin k (h1.trans hk)
      simp only [Mea.top, PR.mea, hc, hk, Option.map_none, Option.map_some]
      rw [← h2]; exact .trans (.single ht) h4
  · obtain ⟨-, -, f, -, -, h4⟩ := hg.spin k h3
    simp only [Mea.top, PR.mea, hc, h1, Option.map_none]
    rw [← h2]; exact .trans (.single ht) h4

theorem mea_back {H : Nat → Prop} {p p' q : PR S.A U} (he : Entered p p') {k : Cls} (hk : p'.c = some k) (hc : q.c = p'.c) (hT : q.T = p'.T)
    (hh : q.r.hold = p'.r.hold) (hH : H k.ι) : p.mea.Step H q.mea := by
  right
  rcases he.ent with ⟨h1, h2, h3⟩ | ⟨h1, h2, k', h3⟩
  · exact ⟨by simp only [Mea.top, PR.mea, hc, hk, ← h1, Option.map_some, hT, h2], by simp only [PR.mea, hh, he.r], k.ι,
      by simp only [PR.mea, hc, hk, Option.map_some], .inr ⟨by simp only [PR.mea, ← h1, hk, Option.map_some], .inr hH⟩⟩
  · exact ⟨by simp only [Mea.top, PR.mea, hc, h1, hk, Option.map_some, Option.map_none, hT, h2], by simp only [PR.mea, hh, he.r], k.ι,
      by simp only [PR.mea, hc, hk, Option.map_some], .inl (by simp only [PR.mea, h1, Option.map_none])⟩

/-! ## 끝난 모양 -/

theorem focus_trap (F : frame) : ∃ k, focus F [.TRAP] = some (F, [], .TRAP, k) := by
  unfold focus focusAt; exact ⟨_, rfl⟩

theorem focus_exn (F : frame) (a : Nat) : ∃ k, focus F [.«REF.EXN_ADDR» a, .THROW_REF] = some (F, [.«REF.EXN_ADDR» a], .THROW_REF, k) := by
  unfold focus; rw [focusAt_val rfl]; unfold focusAt; exact ⟨_, rfl⟩

theorem valsOf_focus {l : List instr} {vs : List val} (h : valsOf l = some vs) (F : frame) : focus F l = none :=
  focusAt_allVal (valsOf_all h)

theorem gs_vals {p : PR S.A U} {z : state} {l : List instr} {vs : List val} (h : GS S I K busy kp Φ p z l) (hv : valsOf l = some vs) :
    p.c = none ∧ Φ p.r z l := by
  obtain ⟨p', he, -, f, -, h⟩ := gs_open h
  rcases h with ⟨h1, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1
  · rcases he.ent with ⟨h3, -⟩ | ⟨-, -, k, h3⟩
    · exact ⟨h3 ▸ h1, he.r ▸ h2⟩
    · rw [h1] at h3; cases h3
  · subst h1; have := valsOf_all hv .TRAP (.head _); simp [isValI] at this
  · obtain ⟨z', l', hs⟩ := h1.prog; exact (no_step_vals hv hs).elim
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, ⟨z', l', hs⟩, -⟩ := h1; exact (no_step_vals hv hs).elim
  · obtain ⟨g, us, _, x, ao, k, _, _, _, _, h2, -⟩ := h1; rw [valsOf_focus hv] at h2; cases h2
  · obtain ⟨g, us, _, nt, x, ao, k, _, _, _, _, _, _, _, h2, -⟩ := h1; rw [valsOf_focus hv] at h2; cases h2

theorem gs_trap {p : PR S.A U} {z : state} (h : GS S I K busy kp Φ p z [.TRAP]) : Mt S p.r p.c ∨ (p.c = none ∧ Φ p.r z [.TRAP]) := by
  obtain ⟨p', he, -, f, -, h⟩ := gs_open h
  have hc : p'.c = none → p.c = none := by
    intro h1
    rcases he.ent with ⟨h3, -⟩ | ⟨h, -⟩
    · exact h3 ▸ h1
    · exact h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩ | h1 | h1 | h1 | h1
  · exact .inr ⟨hc h1, he.r ▸ h2⟩
  · left; have := hc h1.1; unfold Mt at h1 ⊢; rw [he.r] at h1; exact ⟨this, h1.2⟩
  · obtain ⟨z', l', hs⟩ := h1.prog; exact (no_step_trap hs).elim
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, ⟨z', l', hs⟩, -⟩ := h1; exact (no_step_trap hs).elim
  · obtain ⟨g, us, _, x, ao, k, _, _, _, _, h2, -⟩ := h1
    obtain ⟨k', e⟩ := focus_trap («$fof» z); rw [e] at h2; cases h2
  · obtain ⟨g, us, _, nt, x, ao, k, _, _, _, _, _, _, _, h2, -⟩ := h1
    obtain ⟨k', e⟩ := focus_trap («$fof» z); rw [e] at h2; cases h2

theorem gs_exn {p : PR S.A U} {z : state} {a : Nat} (h : GS S I K busy kp Φ p z [.«REF.EXN_ADDR» a, .THROW_REF]) :
    Φ p.r z [.«REF.EXN_ADDR» a, .THROW_REF] := by
  obtain ⟨p', he, -, f, -, h⟩ := gs_open h
  rcases h with ⟨h1, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1
  · exact he.r ▸ h2
  · cases h1
  · useI I, noHost
    rcases h1.act with h2 | ⟨ws, r, -, h2⟩
    · exact (not_active_esc (vs := [.«REF.EXN_ADDR» a]) (r := []) (j := .THROW_REF) (by simp [AllVal, isValI])
        (Or.inr rfl) (by simpa using h2)).elim
    · have hm := congrArg (instr.TRAP ∈ ·) h2; simp at hm
  · obtain ⟨_, _, _, _, _, -, h2, -⟩ := h1
    exfalso
    obtain ⟨k', e⟩ := focus_exn («$fof» z) a
    cases h2 with
    | load h3 | store h3 | rmw h3 | cas h3 => rw [e] at h3; cases h3
  · obtain ⟨g, us, _, x, ao, k, _, _, _, _, h2, -⟩ := h1
    obtain ⟨k', e⟩ := focus_exn («$fof» z) a; rw [e] at h2; cases h2
  · obtain ⟨g, us, _, nt, x, ao, k, _, _, _, _, _, _, _, h2, -⟩ := h1
    obtain ⟨k', e⟩ := focus_exn («$fof» z) a; rw [e] at h2; cases h2

/-- redex가 원자 접근이 아니고 발자국이 `wild`인 명령(`wait`, `notify`)이면 깨우기나 기다림이다 -/
theorem shape_wild {p : PR S.A U} {z : state} {l : List instr} {g vs i k} (hf : focus («$fof» z) l = some (g, vs, i, k))
    (hw : ∀ ws, fpP g ws i = [.wild]) (hΦ : ∀ r z l, Φ r z l → ∃ us : List val, l = us.map val.to_instr)
    (h : Shape S I K busy kp Φ p z l) :
    ∃ f, p.t = .node f ∧ (NStep S (fun r' z' l' => ∃ a, Good S I K busy kp Φ (f a) p.c r' z' l') p.c p.r z l ∨
      WtStep S busy (fun r' z' l' => ∃ a, Good S I K busy kp Φ (f a) p.c r' z' l') p.c p.r z l) := by
  obtain ⟨V, ws, hfoc, -⟩ := foc_focus l hf []
  have hfp : fpF («$fof» z) l = [.wild] := by unfold fpF; rw [hfoc]; exact hw ws
  obtain ⟨f, ht, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1
  · obtain ⟨us, rfl⟩ := hΦ _ _ _ h2
    rw [valsOf_focus (valsOf_map us)] at hf; cases hf
  · subst h1; obtain ⟨k', e⟩ := focus_trap («$fof» z); rw [e] at hf; cases hf
    have := hw []; cases this
  · exact (h1.acc .wild (by rw [hfp]; exact .head _)).elim
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, h2, -⟩ := h1
    exact (h2 .wild (by rw [hfp]; exact .head _)).elim
  · exact ⟨f, ht, .inl h1⟩
  · exact ⟨f, ht, .inr h1⟩

end
end Jeongbon.Logic.Conc
