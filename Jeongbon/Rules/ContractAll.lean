import Jeongbon.Rules.Contract

/-!
# 계약 묶기 (무신뢰, design.md 8.12.1의 1)

계약은 보조 변수(할당자가 내준 블록의 목록 같은 것)마다 따로 증명한다. 부르는 쪽이 자기가 든 보조 변수로 결과를 받으려면
그 모두가 한 번에 서야 한다. 끝이 값뿐이면 더 나아갈 수 없으므로 모든 증명이 같은 곳에서 끝난다: `wpk_forall`.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 끝이 언제나 더 나아갈 수 없는 꼴이면, 증명마다의 끝이 모두 함께 선다. -/
theorem wpk_forall {ι : Type} (i0 : ι) {R : Foot} {Φ : ι → state → List instr → Prop} (hT : ∀ i z l, Φ i z l → ¬ Active l ∧ ¬ Trapped l)
    {z : state} {l : List instr} (h : ∀ i, WPK R (Φ i) z l) : WPK R (fun z l => ∀ i, Φ i z l) z l := by
  have h0 := h i0
  induction h0 with
  | @done z l hd =>
    refine .done fun i => ?_
    obtain ⟨h1, h2⟩ := hT _ _ _ hd
    cases h i with
    | done h => exact h
    | trap _ _ _ h => exact absurd h h2
    | step h => exact absurd h h1
  | trap h1 h2 h3 h4 => exact .trap h1 h2 h3 h4
  | @step z l ha hz hl hf hp hk hn ih =>
    by_cases ht : R.trap ∧ Trapped l
    · exact .trap ht.1 hz hl ht.2
    refine .step ha hz hl hf hp hk fun z' l' hs => ih z' l' hs fun i => ?_
    cases h i with
    | done h => exact absurd ha (hT _ _ _ h).1
    | trap h1 _ _ h2 => exact absurd ⟨h1, h2⟩ ht
    | step _ _ _ _ _ _ h => exact h z' l' hs

theorem contract_forall {ι : Type} {R : Foot} {a : addr} {k n : Nat} {Pre : ι → store → List val → Prop} {Post : ι → store → List val → store → List val → Prop}
    (hv : ∀ vs : List val, ¬ Active (vs.map val.to_instr) ∧ ¬ Trapped (vs.map val.to_instr))
    (h : ∀ i, Contract R a k n (Pre i) (Post i)) :
    Contract R a k n (fun S args => ∃ i, Pre i S args) (fun S args S' vs => ∀ i, Pre i S args → Post i S args S' vs) := by
  rintro S args hl ⟨i0, hp⟩ hS ha Φ fo W rest yy hfo hyy hW hr hk
  have key := wpk_forall (ι := { i // Pre i S args }) ⟨i0, hp⟩ (R := R) (z := .«%;%» S fo) (l := (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy])
    (Φ := fun i z l => ∃ S' vs, z = .«%;%» S' fo ∧ l = (W ++ vs).map val.to_instr ∧ Post i.1 S args S' vs ∧ store.wf S' ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n)
    (by rintro i z l ⟨S', vs, -, rfl, -⟩; exact hv _)
    (fun i => by
      have := h i.1 S args hl i.2 hS ha (fun z l => ∃ S' vs, z = .«%;%» S' fo ∧ l = (W ++ vs).map val.to_instr ∧ Post i.1 S args S' vs ∧ store.wf S' ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n)
        fo W [] yy hfo hyy hW (by intro v hv; cases hv) fun S' vs h1 h2 h3 h4 => .done ⟨S', vs, rfl, by simp, h1, h2, h3, h4⟩
      simpa using this)
  refine WPK.seq hr ?_ key
  intro z l hz
  obtain ⟨S', vs, rfl, rfl, -, h2, h3, h4⟩ := hz ⟨i0, hp⟩
  rw [List.map_append]
  refine hk S' vs (fun i hi => ?_) h2 h3 h4
  obtain ⟨S'', vs', e1, e2, h5, -⟩ := hz ⟨i, hi⟩
  cases e1
  have : vs = vs' := by
    have := List.map_inj_right (f := val.to_instr) (l := W ++ vs) (l' := W ++ vs') (fun a b h => by cases a <;> cases b <;> simp_all [val.to_instr])
    simpa using this.mp e2
  rw [this]; exact h5
end
end Jeongbon.Rules
