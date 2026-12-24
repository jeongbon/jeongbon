import Jeongbon.Rules.Int
import Jeongbon.Rules.Float
import Jeongbon.Rules.Indirect

/-!
# 결과가 정해지지 않은 명령의 규칙 (무신뢰, design.md 8.8)

* `wp_out_e`: 저장소를 바꾸지 않는 모든 명령의 공통 규칙. 결과로 나올 수 있는 명령 목록을 술어 `Out`으로 준다.
  새 명령 족은 이 규칙의 두 조건(한 걸음이 있다, 모든 걸음이 `Out` 안이다)만 보이면 된다.
* `_p`: 결과가 없을 수도 있는 연산 (나눗셈, 실수를 정수로 자르기)
* `_s`: 결과가 허용 집합의 원소인 연산 (실수)
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab
set_option linter.unusedSectionVars false

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr}

theorem wp_out_e {ops : List instr} {i : instr} {k : Nat} (Out : List instr → Prop)
    (hops : V.drop (V.length - k) = ops) (hk : ops.length = k)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hwi : instr.wf i)
    (hw : ∀ r, Out r → WfL r)
    (hstep : ∃ r, Out r ∧ Step (.«%;%» z (ops ++ [i])) (.«%;%» z r))
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') →
      V2.length = k ∧ (V2 = ops → z' = z ∧ Out l''))
    (hc : ∀ r, Out r → WPK R Φ z (V.take (V.length - k) ++ r ++ rest))
    (hp : plainB i = true := by rfl)
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  refine wp_ops_e hops hk hz hVa hV hrest hi hT hR hwi ?_ ?_ hp hf
  · obtain ⟨r, h1, h2⟩ := hstep; exact ⟨z, r, h2, hz, hw r h1⟩
  · intro V2 z' l'' hb
    obtain ⟨h1, h2⟩ := hinv V2 z' l'' hb
    refine ⟨h1, fun he => ?_⟩
    obtain ⟨rfl, h3⟩ := h2 he
    exact ⟨keep_refl _, hc _ h3⟩

/-! ## 이항 연산 -/
section
variable {t : numtype} {op : binop_ t} {c1 c2 : num_ t}
  (hops : V.drop (V.length - 2) = [.CONST t c1, .CONST t c2])
  (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
include hops hz hVa hV hrest
theorem wp_binop_p {p : Prop} {inst : Decidable p} {c : num_ t}
    (hr : «$binop_» t op c1 c2 = some (if p then [] else [c])) (hw : ¬ p → num_.wf t c)
    (hk : ¬ p → WPK R Φ z (V.take (V.length - 2) ++ [.CONST t c] ++ rest))
    (ht : p → WPK R Φ z (V.take (V.length - 2) ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.BINOP t op] ++ rest) := by
  refine wp_binop_e hops hz hVa hV hrest hr ?_ ?_ ?_
  · intro x hx; split at hx
    · cases hx
    · simp at hx; subst hx; exact hw (by assumption)
  · intro x hx; split at hx
    · cases hx
    · simp at hx; subst hx; exact hk (by assumption)
  · intro h; split at h
    · exact ht (by assumption)
    · cases h
theorem wp_binop_s {rs : List (num_ t)} (hr : «$binop_» t op c1 c2 = some rs) (hok : OkL t rs)
    (hk : ∀ c, c ∈ rs → num_.wf t c → WPK R Φ z (V.take (V.length - 2) ++ [.CONST t c] ++ rest)) :
    WPK R Φ z (V ++ [.BINOP t op] ++ rest) :=
  wp_binop_e hops hz hVa hV hrest hr hok.2 (fun c hc => hk c hc (hok.2 c hc)) (fun h => absurd h hok.1)
end

/-! ## 단항 연산 -/
theorem wp_unop_s {t : numtype} {op : unop_ t} {c1 : num_ t} {rs : List (num_ t)}
    (hops : V.drop (V.length - 1) = [.CONST t c1])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hwo : instr.wf (.UNOP t op))
    (hr : «$unop_» t op c1 = some rs) (hok : OkL t rs)
    (hk : ∀ c, c ∈ rs → num_.wf t c → WPK R Φ z (V.take (V.length - 1) ++ [.CONST t c] ++ rest)) :
    WPK R Φ z (V ++ [.UNOP t op] ++ rest) := by
  have hc1 : num_.wf t c1 := by
    have h : instr.wf (.CONST t c1) := hV _ (List.mem_of_mem_drop (by rw [hops]; simp))
    cases h; assumption
  have huo : unop_.wf t op := by cases hwo; assumption
  refine wp_out_e (fun r => ∃ c, c ∈ rs ∧ r = [.CONST t c]) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r ⟨c, hc, rfl⟩; exact constwf (hok.2 c hc)
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hok.1
    refine ⟨_, ⟨c, hc, rfl⟩, Step.pure hz ?_ (constwf (hok.2 c hc)) ?_⟩
    · intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact instr.wf.CONST hc1
      · exact hwo
    · cases t
      · exact Step_pure.«unop-val_I32» hc1 huo (hok.2 c hc) (len_intro hr hc) (mem_intro hr hc)
      · exact Step_pure.«unop-val_I64» hc1 huo (hok.2 c hc) (len_intro hr hc) (mem_intro hr hc)
      · exact Step_pure.«unop-val_F32» hc1 huo (hok.2 c hc) (len_intro hr hc) (mem_intro hr hc)
      · exact Step_pure.«unop-val_F64» hc1 huo (hok.2 c hc) (len_intro hr hc) (mem_intro hr hc)
  · intro V2 z' l'' hb
    obtain ⟨c1', rs', rfl, rfl, h1, h2⟩ := base_unop hb
    refine ⟨rfl, fun he => ?_⟩
    simp at he; subst he
    rw [hr] at h1; cases h1
    rcases h2 with h2 | h2
    · exact ⟨rfl, h2⟩
    · exact absurd h2 hok.1
  · rintro r ⟨c, hc, rfl⟩; exact hk c hc (hok.2 c hc)

/-! ## 형 변환 -/
theorem nil_intro {α : Type} {o : Option (List α)} {d : ∀ v : List α, Decidable (v = [])} (h : o = some []) :
    (o >>= fun v => some (@decide (v = []) (d v))) = some true := by
  subst h; simp [bind, Option.bind]

theorem wp_cvtop_l {t1 t2 : numtype} {op : cvtop__ t1 t2} {c1 : num_ t1} {rs : List (num_ t2)}
    (hops : V.drop (V.length - 1) = [.CONST t1 c1])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hwo : instr.wf (.CVTOP t2 t1 op))
    (hr : «$cvtop__» t1 t2 op c1 = some rs) (hw : ∀ c ∈ rs, num_.wf t2 c)
    (hk : ∀ c ∈ rs, WPK R Φ z (V.take (V.length - 1) ++ [.CONST t2 c] ++ rest))
    (ht : rs = [] → WPK R Φ z (V.take (V.length - 1) ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.CVTOP t2 t1 op] ++ rest) := by
  have hc : num_.wf t1 c1 := by
    have h : instr.wf (.CONST t1 c1) := hV _ (List.mem_of_mem_drop (by rw [hops]; simp))
    cases h; assumption
  have huo : cvtop__.wf t1 t2 op := by cases hwo; assumption
  have h0 : ∀ v ∈ [instr.CONST t1 c1, .CVTOP t2 t1 op], instr.wf v := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact instr.wf.CONST hc
    · exact hwo
  refine wp_out_e (fun r => (∃ c, c ∈ rs ∧ r = [.CONST t2 c]) ∨ (rs = [] ∧ r = [.TRAP]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo ?_ ?_ ?_ ?_
  · rintro r (⟨c, hc, rfl⟩ | ⟨-, rfl⟩)
    · exact constwf (hw c hc)
    · intro v hv; simp at hv; subst hv; exact instr.wf.TRAP
  · cases hrs : rs with
    | nil =>
      subst hrs
      refine ⟨_, .inr ⟨rfl, rfl⟩, Step.pure hz h0 (by intro v hv; simp at hv; subst hv; exact instr.wf.TRAP) ?_⟩
      have h := fun d => nil_intro (d := d) hr
      cases t1 <;> cases t2
      all_goals first
        | exact Step_pure.«cvtop-trap_I32_I32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I32_I64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I32_F32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I32_F64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I64_I32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I64_I64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I64_F32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_I64_F64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F32_I32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F32_I64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F32_F32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F32_F64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F64_I32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F64_I64» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F64_F32» hc huo (h _)
        | exact Step_pure.«cvtop-trap_F64_F64» hc huo (h _)
    | cons c cs =>
      have hcm : c ∈ rs := by simp [hrs]
      rw [← hrs]
      refine ⟨_, .inl ⟨c, hcm, rfl⟩, Step.pure hz h0 (constwf (hw c hcm)) ?_⟩
      have h1 := len_intro hr hcm
      have h2 := fun d => mem_intro (d := d) hr hcm
      have hw := hw c hcm
      cases t1 <;> cases t2
      all_goals first
        | exact Step_pure.«cvtop-val_I32_I32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I32_I64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I32_F32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I32_F64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I64_I32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I64_I64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I64_F32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_I64_F64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F32_I32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F32_I64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F32_F32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F32_F64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F64_I32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F64_I64» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F64_F32» hc huo hw h1 (h2 _)
        | exact Step_pure.«cvtop-val_F64_F64» hc huo hw h1 (h2 _)
  · intro V2 z' l'' hb
    obtain ⟨c1', rs', rfl, rfl, h1, h2⟩ := base_cvtop hb
    refine ⟨rfl, fun he => ?_⟩
    simp at he; subst he
    rw [hr] at h1; cases h1
    exact ⟨rfl, h2⟩
  · rintro r (⟨c, hc, rfl⟩ | ⟨h, rfl⟩)
    · exact hk c hc
    · exact ht h

section
variable {t1 t2 : numtype} {op : cvtop__ t1 t2} {c1 : num_ t1}
  (hops : V.drop (V.length - 1) = [.CONST t1 c1])
  (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hwo : instr.wf (.CVTOP t2 t1 op))
include hops hz hVa hV hrest hwo
theorem wp_cvtop_p {p : Prop} {inst : Decidable p} {c : num_ t2}
    (hr : «$cvtop__» t1 t2 op c1 = some (if p then [] else [c])) (hw : ¬ p → num_.wf t2 c)
    (hk : ¬ p → WPK R Φ z (V.take (V.length - 1) ++ [.CONST t2 c] ++ rest))
    (ht : p → WPK R Φ z (V.take (V.length - 1) ++ [.TRAP] ++ rest)) :
    WPK R Φ z (V ++ [.CVTOP t2 t1 op] ++ rest) := by
  refine wp_cvtop_l hops hz hVa hV hrest hwo hr ?_ ?_ ?_
  · intro x hx; split at hx
    · cases hx
    · simp at hx; subst hx; exact hw (by assumption)
  · intro x hx; split at hx
    · cases hx
    · simp at hx; subst hx; exact hk (by assumption)
  · intro h; split at h
    · exact ht (by assumption)
    · cases h
theorem wp_cvtop_s {rs : List (num_ t2)} (hr : «$cvtop__» t1 t2 op c1 = some rs) (hok : OkL t2 rs)
    (hk : ∀ c, c ∈ rs → num_.wf t2 c → WPK R Φ z (V.take (V.length - 1) ++ [.CONST t2 c] ++ rest)) :
    WPK R Φ z (V ++ [.CVTOP t2 t1 op] ++ rest) :=
  wp_cvtop_l hops hz hVa hV hrest hwo hr hok.2 (fun c hc => hk c hc (hok.2 c hc)) (fun h => absurd h hok.1)
end

/-! ## 전역 변수 (모든 값 타입) -/
theorem wp_global_get_w {S : store} {F : frame} {x : idx} {v : val}
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hg : sgval S F.MODULE x = some v)
    (hk : val.wf v → WPK R Φ (.«%;%» S F) (V ++ [val.to_instr v] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«GLOBAL.GET» x] ++ rest) := by
  obtain ⟨g, hg', rfl⟩ := global_of_sgval hg
  exact wp_global_get_e hz hVa hV hrest hx hg' (hk (by cases global_wf hz hg'; assumption))
theorem wp_global_set_v {S : store} {F : frame} {x : idx} {v : val}
    (hops : V.drop (V.length - 1) = [val.to_instr v])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hv : val.wf v)
    (hx : idx.wf x) (hex : (sgval S F.MODULE x).isSome)
    (hR : Keep R (.«%;%» S F) (.«%;%» (sgSet S F.MODULE x v) F))
    (hk : state.wf (.«%;%» (sgSet S F.MODULE x v) F) →
      WPK R Φ (.«%;%» (sgSet S F.MODULE x v) F) (V.take (V.length - 1) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«GLOBAL.SET» x] ++ rest) :=
  wp_global_set_e hops hz hVa hV hrest hx hv (fun g hg => by cases global_wf hz hg; assumption) (with_global_mk hex) hR hk

/-! ## 조건 갈래 -/
theorem wp_if_e {bt : blocktype} {l1 l2 : List instr} {n : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hwo : instr.wf (.«IF%%ELSE%» bt l1 l2))
    (h1 : n ≠ 0 → WPK R Φ z (V.take (V.length - 1) ++ [.BLOCK bt l1] ++ rest))
    (h2 : n = 0 → WPK R Φ z (V.take (V.length - 1) ++ [.BLOCK bt l2] ++ rest)) :
    WPK R Φ z (V ++ [.«IF%%ELSE%» bt l1 l2] ++ rest) := by
  have hc : num_.wf .I32 (uN.«%» n) := by
    have h : instr.wf (.CONST .I32 (uN.«%» n)) := hV _ (List.mem_of_mem_drop (by rw [hops]; simp))
    cases h; assumption
  have h0 : ∀ v ∈ [instr.CONST .I32 (uN.«%» n), .«IF%%ELSE%» bt l1 l2], instr.wf v := by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact instr.wf.CONST hc
    · exact hwo
  have hwo' := hwo
  cases hwo with
  | «IF%%ELSE%» w1 w2 w3 =>
  refine wp_out_e (fun r => (n ≠ 0 ∧ r = [.BLOCK bt l1]) ∨ (n = 0 ∧ r = [.BLOCK bt l2]))
    hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo' ?_ ?_ ?_ ?_
  · rintro r (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> (intro v hv; simp at hv; subst hv)
    · exact .BLOCK w1 w2
    · exact .BLOCK w1 w3
  · by_cases h : n = 0
    · exact ⟨_, .inr ⟨h, rfl⟩, Step.pure hz h0 (by intro v hv; simp at hv; subst hv; exact .BLOCK w1 w3)
        (Step_pure.«if-false» hc w1 w2 w3 (by simpa using h))⟩
    · exact ⟨_, .inl ⟨h, rfl⟩, Step.pure hz h0 (by intro v hv; simp at hv; subst hv; exact .BLOCK w1 w2)
        (Step_pure.«if-true» hc w1 w2 w3 (by simpa using h))⟩
  · intro V2 z' l'' hb
    change «Base.IF%%ELSE%» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.«IF%%ELSE%» bt l1 l2]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb <;> (injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
                  have hlast := congrArg List.getLast? e2; simp at hlast; obtain ⟨rfl, rfl, rfl⟩ := hlast
                  obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
                  refine ⟨rfl, fun he => ?_⟩
                  simp at he; subst he)
    · exact ⟨rfl, .inl ⟨of_decide_eq_true (p := n ≠ 0) (by assumption), rfl⟩⟩
    · exact ⟨rfl, .inr ⟨of_decide_eq_true (p := n = 0) (by assumption), rfl⟩⟩
  · rintro r (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact h1 h
    · exact h2 h

/-! ## 64비트 `select` -/
theorem wp_select_i64_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {a : Option (List valtype)} {p q : Nat} {n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I64 (uN.«%» p), .CONST .I64 (uN.«%» q), .CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (ha : instr.wf (.SELECT a)) (hp : p < 2^64) (hq : q < 2^64) (hn : n < 2^32)
    (hk : WPK R Φ z (V.take (V.length - 3) ++ [.CONST .I64 (uN.«%» (if n ≠ 0 then p else q))] ++ rest)) :
    WPK R Φ z (V ++ [.SELECT a] ++ rest) :=
  wp_select_e (v1 := .CONST .I64 (uN.«%» p)) (v2 := .CONST .I64 (uN.«%» q)) hops hz hVa hV hrest ha
    (val.wf.CONST (uNwf (N := 64) hp)) (val.wf.CONST (uNwf (N := 64) hq)) hn
    (fun h => by simpa [h, val.to_instr] using hk) (fun h => by simpa [h, val.to_instr] using hk)

end
end Jeongbon.Rules
