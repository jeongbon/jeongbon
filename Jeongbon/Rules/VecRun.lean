import Jeongbon.Rules.VecFam
import Jeongbon.Rules.Out

/-!
# SIMD 명령 규칙 (무신뢰, design.md 8.13)

명령마다 규칙 하나. 뜻(`sem`)이 정의된다는 것(`ht`)은 `VecFam`의 `_tot` 정리가 준다.
이어지는 증명은 결과 `c`와 `뜻 = some c`(또는 `c ∈ 결과들`)를 받는다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem be1 {α : Type} {o : Option α} {c : α} {d : ∀ v : α, Decidable (c = v)}
    (h : ((o >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) = some true) : o = some c := by
  cases o with
  | none => cases h
  | some a => simp [bind, Option.bind] at h; rw [h]
theorem be1' {α : Type} {o : Option α} {c : α} {d : ∀ v : α, Decidable (c = v)} (h : o = some c) :
    ((o >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) = some true := by
  subst h; simp [bind, Option.bind]
theorem be2 {α : Type} {o : Option α} {c : α} {d : ∀ v : α, Decidable (v = c)}
    (h : (o >>= fun v => some (@decide (v = c) (d v))) = some true) : o = some c := by
  cases o with
  | none => cases h
  | some a => simp [bind, Option.bind] at h; rw [h]
theorem be2' {α : Type} {o : Option α} {c : α} {d : ∀ v : α, Decidable (v = c)} (h : o = some c) :
    (o >>= fun v => some (@decide (v = c) (d v))) = some true := by
  subst h; simp [bind, Option.bind]
theorem vwf_in {l : List instr} {c : vec_ .V128} (h : WfL l) (hm : .VCONST .V128 c ∈ l) : vec_.wf .V128 c := by
  have h := h _ hm; cases h; assumption
theorem nwf_in {l : List instr} {t : numtype} {c : num_ t} (h : WfL l) (hm : .CONST t c ∈ l) : num_.wf t c := by
  have h := h _ hm; cases h; assumption
theorem vconstwf {c : vec_ .V128} (h : vec_.wf .V128 c) : WfL [.VCONST .V128 c] := by
  intro v hv; simp at hv; subst hv; exact .VCONST h
theorem wfL_snoc {l : List instr} {i : instr} (h : WfL l) (hi : instr.wf i) : WfL (l ++ [i]) := by
  intro v hv; rcases List.mem_append.mp hv with hv | hv
  · exact h _ hv
  · simp at hv; subst hv; exact hi

/-- 기본 걸음을 뒤집는다: `B`는 명령의 기본 걸음, `W`는 피연산자 꼴 -/
macro "vinv " B:term ", " W:term : tactic => `(tactic| (
  intro V2 z' l'' hb
  change $B _ _ at hb
  generalize hc : config.«%;%» _ (V2 ++ _) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                have hs := snoc_inv (show V2 ++ [_] = $W ++ [_] from e2); have hs1 := hs.1; have hs2 := hs.2; clear hs e2; subst hs1
                cases hs2 <;> refine ⟨rfl, fun he => ⟨rfl, ?_⟩⟩ <;> cases he)))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {v1 v2 v3 : vec_ .V128} {k : num_ .I32}
  (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
include hz hVa hV hrest

theorem wp_vunop {sh : shape} {op : vunop_ sh}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VUNOP sh op))
    (ht : ∃ rs, «$vunop_» sh op v1 = some rs ∧ AllP (vec_.wf .V128) rs)
    (hk : ∀ rs c, «$vunop_» sh op v1 = some rs → c ∈ rs → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VUNOP sh op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have hwo' := hwo
  obtain ⟨rs, h1, h2, h3⟩ := ht
  cases hwo'; rename_i s1 s2
  refine wp_out_e (fun r => ∃ c, c ∈ rs ∧ r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact vconstwf (h3 c hc)
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h2
    refine ⟨_, ⟨c, hc, rfl⟩, Step.pure hz (wfL_snoc hW hwo) (vconstwf (h3 c hc)) ?_⟩
    exact Step_pure.«vunop-val» w1 s1 s2 (h3 c hc) (len_intro h1 hc) (mem_intro h1 hc)
  · vinv «Base.VUNOP», [_]
    · obtain ⟨rs', e1, e2⟩ := bind_mem ‹_›
      rw [h1] at e1; cases e1; exact ⟨_, e2, rfl⟩
    · have e := bind_nil ‹_›; rw [h1] at e; cases e; exact absurd rfl h2
  · rintro r ⟨c, hc, rfl⟩; exact hk rs c h1 hc (h3 c hc)

theorem wp_vbinop {sh : shape} {op : vbinop_ sh}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VBINOP sh op))
    (ht : ∃ rs, «$vbinop_» sh op v1 v2 = some rs ∧ AllP (vec_.wf .V128) rs)
    (hk : ∀ rs c, «$vbinop_» sh op v1 v2 = some rs → c ∈ rs → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VBINOP sh op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have hwo' := hwo
  obtain ⟨rs, h1, h2, h3⟩ := ht
  cases hwo'; rename_i s1 s2
  refine wp_out_e (fun r => ∃ c, c ∈ rs ∧ r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact vconstwf (h3 c hc)
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h2
    refine ⟨_, ⟨c, hc, rfl⟩, Step.pure hz (wfL_snoc hW hwo) (vconstwf (h3 c hc)) ?_⟩
    exact Step_pure.«vbinop-val» w1 w2 s1 s2 (h3 c hc) (len_intro h1 hc) (mem_intro h1 hc)
  · vinv «Base.VBINOP», [_, _]
    · obtain ⟨rs', e1, e2⟩ := bind_mem ‹_›
      rw [h1] at e1; cases e1; exact ⟨_, e2, rfl⟩
    · have e := bind_nil ‹_›; rw [h1] at e; cases e; exact absurd rfl h2
  · rintro r ⟨c, hc, rfl⟩; exact hk rs c h1 hc (h3 c hc)

theorem wp_vternop {sh : shape} {op : vternop_ sh}
    (hops : V.drop (V.length - 3) = [.VCONST .V128 v1, .VCONST .V128 v2, .VCONST .V128 v3]) (hwo : instr.wf (.VTERNOP sh op))
    (ht : ∃ rs, «$vternop_» sh op v1 v2 v3 = some rs ∧ AllP (vec_.wf .V128) rs)
    (hk : ∀ rs c, «$vternop_» sh op v1 v2 v3 = some rs → c ∈ rs → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 3) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VTERNOP sh op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .VCONST .V128 v2, .VCONST .V128 v3] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have w3 := vwf_in (c := v3) hW (by simp)
  have hwo' := hwo
  obtain ⟨rs, h1, h2, h3⟩ := ht
  cases hwo'; rename_i s1
  refine wp_out_e (fun r => ∃ c, c ∈ rs ∧ r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact vconstwf (h3 c hc)
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h2
    refine ⟨_, ⟨c, hc, rfl⟩, Step.pure hz (wfL_snoc hW hwo) (vconstwf (h3 c hc)) ?_⟩
    exact Step_pure.«vternop-val» w1 w2 w3 s1 (h3 c hc) (len_intro h1 hc) (mem_intro h1 hc)
  · vinv «Base.VTERNOP», [_, _, _]
    · obtain ⟨rs', e1, e2⟩ := bind_mem ‹_›
      rw [h1] at e1; cases e1; exact ⟨_, e2, rfl⟩
    · have e := bind_nil ‹_›; rw [h1] at e; cases e; exact absurd rfl h2
  · rintro r ⟨c, hc, rfl⟩; exact hk rs c h1 hc (h3 c hc)

theorem wp_vrelop {sh : shape} {op : vrelop_ sh}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VRELOP sh op))
    (ht : ∃ c, «$vrelop_» sh op v1 v2 = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vrelop_» sh op v1 v2 = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VRELOP sh op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1 s2
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vrelop w1 w2 s1 s2 h2 (be1' h1)
  · vinv «Base.VRELOP», [_, _]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vshiftop {sh : ishape} {op : vshiftop_ sh}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .CONST .I32 k]) (hwo : instr.wf (.VSHIFTOP sh op))
    (ht : ∃ c, «$vshiftop_» sh op v1 k = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vshiftop_» sh op v1 k = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VSHIFTOP sh op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .CONST .I32 k] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := nwf_in (c := k) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vshiftop w1 w2 s1 h2 (be1' h1)
  · vinv «Base.VSHIFTOP», [_, _]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vbitmask {sh : ishape}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VBITMASK sh))
    (ht : ∃ c, «$vbitmaskop_» sh v1 = some c ∧ num_.wf .I32 c)
    (hk : ∀ c, «$vbitmaskop_» sh v1 = some c → num_.wf .I32 c → WPK R Φ z (V.take (V.length - 1) ++ [.CONST .I32 c] ++ rest)) :
    WPK R Φ z (V ++ [.VBITMASK sh] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1
  refine wp_out_e (fun r => r = [.CONST .I32 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact constwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (constwf h2) ?_⟩
    exact Step_pure.vbitmask w1 s1 h2 (be1' h1)
  · vinv «Base.VBITMASK», [_]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vswizzlop {sh : bshape} {op : vswizzlop_ sh}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VSWIZZLOP sh op))
    (ht : ∃ c, «$vswizzlop_» sh op v1 v2 = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vswizzlop_» sh op v1 v2 = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VSWIZZLOP sh op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vswizzlop w1 w2 s1 h2 (be1' h1)
  · vinv «Base.VSWIZZLOP», [_, _]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vextunop {sh2 : ishape} {sh1 : ishape} {op : vextunop__ sh1 sh2}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VEXTUNOP sh2 sh1 op))
    (ht : ∃ c, «$vextunop__» sh1 sh2 op v1 = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vextunop__» sh1 sh2 op v1 = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VEXTUNOP sh2 sh1 op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1 s2 s3
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vextunop w1 s1 s2 s3 h2 (be2' h1)
  · vinv «Base.VEXTUNOP», [_]
    have e := be2 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vextbinop {sh2 : ishape} {sh1 : ishape} {op : vextbinop__ sh1 sh2}
    (hops : V.drop (V.length - 2) = [.VCONST .V128 v1, .VCONST .V128 v2]) (hwo : instr.wf (.VEXTBINOP sh2 sh1 op))
    (ht : ∃ c, «$vextbinop__» sh1 sh2 op v1 v2 = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vextbinop__» sh1 sh2 op v1 v2 = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VEXTBINOP sh2 sh1 op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .VCONST .V128 v2] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1 s2 s3
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vextbinop w1 w2 s1 s2 s3 h2 (be2' h1)
  · vinv «Base.VEXTBINOP», [_, _]
    have e := be2 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vextternop {sh2 : ishape} {sh1 : ishape} {op : vextternop__ sh1 sh2}
    (hops : V.drop (V.length - 3) = [.VCONST .V128 v1, .VCONST .V128 v2, .VCONST .V128 v3]) (hwo : instr.wf (.VEXTTERNOP sh2 sh1 op))
    (ht : ∃ c, «$vextternop__» sh1 sh2 op v1 v2 v3 = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vextternop__» sh1 sh2 op v1 v2 v3 = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 3) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VEXTTERNOP sh2 sh1 op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1, .VCONST .V128 v2, .VCONST .V128 v3] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have w2 := vwf_in (c := v2) hW (by simp)
  have w3 := vwf_in (c := v3) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1 s2 s3
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vextternop w1 w2 w3 s1 s2 s3 h2 (be2' h1)
  · vinv «Base.VEXTTERNOP», [_, _, _]
    have e := be2 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

theorem wp_vcvtop {sh2 : shape} {sh1 : shape} {op : vcvtop__ sh1 sh2}
    (hops : V.drop (V.length - 1) = [.VCONST .V128 v1]) (hwo : instr.wf (.VCVTOP sh2 sh1 op))
    (ht : ∃ c, «$vcvtop__» sh1 sh2 op v1 = some c ∧ vec_.wf .V128 c)
    (hk : ∀ c, «$vcvtop__» sh1 sh2 op v1 = some c → vec_.wf .V128 c → WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VCVTOP sh2 sh1 op] ++ rest) := by
  have hW : WfL [.VCONST .V128 v1] := fun x hx => hV x (List.mem_of_mem_drop (by rw [hops]; exact hx))
  have w1 := vwf_in (c := v1) hW (by simp)
  have hwo' := hwo
  obtain ⟨c, h1, h2⟩ := ht
  cases hwo'; rename_i s1 s2 s3
  refine wp_out_e (fun r => r = [.VCONST .V128 c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r rfl; exact vconstwf h2
  · refine ⟨_, rfl, Step.pure hz (wfL_snoc hW hwo) (vconstwf h2) ?_⟩
    exact Step_pure.vcvtop w1 s1 s2 s3 h2 (be1' h1)
  · vinv «Base.VCVTOP», [_]
    have e := be1 ‹_›; rw [h1] at e; cases e; rfl
  · rintro r rfl; exact hk c h1 h2

end
end Jeongbon.Rules
