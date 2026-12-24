import Jeongbon.Logic.WP

/-!
# 뒤집기와 명령어 WP 규칙의 공통 부품 (무신뢰, design.md 8.8)

명령어 하나의 규칙은 두 조각이다.
1. 일반 규칙 `wp_instr`: 스택 `V`(값들) 뒤 명령 `i`, 그 뒤 나머지 `rest`.
   `(z; V ++ [i])`가 한 스텝 갈 수 있고 그 모든 다음 설정에서 `rest`를 붙여 `Φ`에 닿으면 된다.
2. 명령별 스텝 성질: `(z; V ++ [i])`의 다음 설정을 모두 구한다 (뒤집기).
   증명은 규칙 전체에 대한 경우 나누기이고, 맞지 않는 규칙은 아래 전술이 지운다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 가정에 든 결정 인스턴스를 그대로 쓰는 `of_decide_eq_true` (생성 코드의 고전 인스턴스용) -/
theorem ofDec {p : Prop} {i : Decidable p} (h : @decide p i = true) : p := @of_decide_eq_true p i h

theorem not_mem_allVal {V : List instr} {i : instr} (hV : AllVal V) (hi : isValI i = false)
    (h : i ∈ V) : False := by
  have := hV i h; simp_all

theorem snoc_inv {V W : List instr} {x y : instr} (h : V ++ [x] = W ++ [y]) : V = W ∧ x = y := by
  have := List.append_inj h (by simpa using congrArg List.length h)
  simpa using this

theorem snoc2_inv {W W' : List instr} {a b a' b' : instr} (h : W ++ [a, b] = W' ++ [a', b']) :
    W = W' ∧ a = a' ∧ b = b' := by
  have := List.append_inj h (by simpa using congrArg List.length h)
  simpa using this

theorem snoc3_inv {W W' : List instr} {a b c a' b' c' : instr}
    (h : W ++ [a, b, c] = W' ++ [a', b', c']) : W = W' ∧ a = a' ∧ b = b' ∧ c = c' := by
  have := List.append_inj h (by simpa using congrArg List.length h)
  simpa using this

theorem wf_to_instr {v : val} (h : val.wf v) : instr.wf v.to_instr := by
  cases h <;> constructor <;> assumption

theorem wfL_vals {vals : List val} (h : ∀ v ∈ vals, val.wf v) : WfL (vals.map val.to_instr) := by
  intro x hx; simp at hx; obtain ⟨v, hv, rfl⟩ := hx; exact wf_to_instr (h v hv)

def cfgS : config → state | .«%;%» z _ => z
def cfgL : config → List instr | .«%;%» _ l => l

theorem escape_trap {V : List instr} {i : instr} (hV : AllVal V) (hT : i ≠ .TRAP)
    (h : instr.TRAP ∈ V ++ [i]) : False := by
  simp at h; rcases h with h | h
  · exact not_mem_allVal hV rfl h
  · exact hT h.symm

theorem escape_throw {V : List instr} {i : instr} (hV : AllVal V) (hR : i ≠ .THROW_REF)
    (h : instr.THROW_REF ∈ V ++ [i]) : False := by
  simp at h; rcases h with h | h
  · exact not_mem_allVal hV rfl h
  · exact hR h.symm

/-- trap·예외 전파 규칙의 왼쪽은 `V ++ [i]`일 수 없다. -/
theorem first_escape {V L : List instr} {i : instr} (hV : AllVal V) (hT : i ≠ .TRAP)
    (hR : i ≠ .THROW_REF) (hl : V ++ [i] = L) (hm : instr.TRAP ∈ L ∨ instr.THROW_REF ∈ L) : False := by
  subst hl
  rcases hm with hm | hm
  · exact escape_trap hV hT hm
  · exact escape_throw hV hR hm

/-- 값들 뒤 명령 하나인 목록에 문맥 규칙을 쓰면, 앞 값 일부를 벗긴 것뿐이다. -/
theorem ctxt_vi {V : List instr} {i : instr} {vals : List val} {is is1 : List instr}
    (hV : AllVal V) (hi : isValI i = false)
    (hl : V ++ [i] = vals.map val.to_instr ++ (is ++ is1))
    (hs : HasNV is) (ne : vals ≠ [] ∨ is1 ≠ []) :
    is1 = [] ∧ vals ≠ [] ∧ ∃ V2, is = V2 ++ [i] ∧ V = vals.map val.to_instr ++ V2 := by
  obtain ⟨P, j, R, rfl, hP, hj⟩ := hs
  have e : V ++ i :: [] = (vals.map val.to_instr ++ P) ++ j :: (R ++ is1) := by simpa using hl
  obtain ⟨h1, rfl, h3⟩ := first_nv hV (allVal_append.mpr ⟨allVal_map _, hP⟩) hi hj e
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h3.symm
  exact ⟨rfl, by simpa using ne, P, by simp, h1⟩

/-- 규칙 왼쪽의 마지막 명령이 다르면 그 경우를 지운다. -/
syntax "inv_last " ident : tactic
macro_rules
  | `(tactic| inv_last $hl) =>
    `(tactic| (have h2 := congrArg List.getLast? $hl; simp at h2))

/-- trap·예외 전파 규칙: 왼쪽에 값이 아닌 `TRAP`/`THROW_REF`가 있으나 `V`는 모두 값이고 `i`는 다르다. -/
syntax "inv_escape " ident ident : tactic
macro_rules
  | `(tactic| inv_escape $hl $hV) =>
    `(tactic| first
      | (have hm := congrArg (instr.TRAP ∈ ·) $hl
         simp at hm; exact (not_mem_allVal $hV rfl hm).elim)
      | (have hm := congrArg (instr.THROW_REF ∈ ·) $hl
         simp at hm; exact (not_mem_allVal $hV rfl hm).elim))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 명령 하나의 일반 WP 규칙 -/
theorem wp_instr {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {i : instr}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hi : isValI i = false) (hT : i ≠ .TRAP)
    (hR : i ≠ .THROW_REF) (hwi : instr.wf i) (hrest : WfL rest)
    (hprog : ∃ z' l', Step (.«%;%» z (V ++ [i])) (.«%;%» z' l') ∧ state.wf z' ∧ WfL l')
    (hk : ∀ z' l', Step (.«%;%» z (V ++ [i])) (.«%;%» z' l') →
      Keep R z z' ∧ Deep R (V ++ [i]) l' ∧ WPK R Φ z' (l' ++ rest))
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  have hA : Active (V ++ [i]) := ⟨V, i, [], rfl, hVa, hi, hT, hR⟩
  have hwA : WfL (V ++ [i]) := wfL_append.mpr ⟨hV, by simp [WfL, hwi]⟩
  refine .step' (active_append hA) hz (wfL_append.mpr ⟨hwA, hrest⟩) (by rw [fpF_mid hVa hi]; exact hf) ?_ ?_
  · obtain ⟨z', l', hs, hz', hl'⟩ := hprog
    refine ⟨z', l' ++ rest, ?_, hz', wfL_append.mpr ⟨hl', hrest⟩⟩
    have := step_ctxt (vals := []) hz (by simp) hwA hrest hz' hl' hs
    simpa using this
  · intro z' l' hs
    obtain ⟨A', hs', rfl⟩ := step_app hs hA
    obtain ⟨h1, h2, h3⟩ := hk z' A' hs'
    exact ⟨h1, by simpa using h2.ctx [] rest, h3⟩

end

end Jeongbon.Logic
