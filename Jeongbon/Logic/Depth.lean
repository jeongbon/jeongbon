import Jeongbon.Logic.Base

/-!
# 프레임 깊이 (무신뢰, design.md 8.8)

`call_ref`와 감싸개(레이블·프레임·핸들러)가 아닌 명령의 기본 스텝은 프레임 깊이의 위 어림 `sdepth`를 늘리지 않는다.
그래서 명령별 규칙은 깊이를 따로 증명하지 않는다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 깊이를 늘리지 않는 것을 한꺼번에 증명한 명령. 나머지는 자기 규칙에서 결과 모양으로 직접 보인다(`wp_base'`). -/
def plainB : instr → Bool
  | .«MEMORY.GROW» _ | .«TABLE.GROW» _ | .«ARRAY.NEW_DATA» _ _ | .«ARRAY.INIT_DATA» _ _ | .CALL_REF _ | .«LABEL_%{%}%» _ _ _ | .«HANDLER_%{%}%» _ _ _ | .«FRAME_%{%}%» _ _ _ => false
  | _ => true

@[simp] theorem sdepth_val (v : val) (r : List instr) : sdepth (v.to_instr :: r) = sdepth r := by
  cases v <;> simp [val.to_instr, sdepth]
@[simp] theorem sdepth_ref (v : ref) (r : List instr) : sdepth (v.to_instr :: r) = sdepth r := by
  cases v <;> simp [ref.to_instr, sdepth]

theorem sdepth_flat {l : List instr} (h : ∀ i ∈ l, sdepth [i] = 0) : sdepth l = 0 := by
  induction l with
  | nil => simp
  | cons i r ih => rw [sdepth_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]; rfl

mutual
/-- 코드(부팅·함수 본문)에 관리 명령이 없다 (커널 계산: 구조 재귀) -/
def flatI : instr → Bool
  | .BLOCK _ b => flatB b
  | .LOOP _ b => flatB b
  | .«IF%%ELSE%» _ a b => flatB a && flatB b
  | .TRY_TABLE _ _ b => flatB b
  | .«LABEL_%{%}%» _ _ _ => false
  | .«HANDLER_%{%}%» _ _ _ => false
  | .«FRAME_%{%}%» _ _ _ => false
  | _ => true
termination_by structural x => x
def flatB : List instr → Bool
  | [] => true
  | i :: r => flatI i && flatB r
termination_by structural x => x
end

theorem sdepth_of_flat (l : List instr) (h : flatB l = true) : sdepth l = 0 := by
  fun_induction sdepth l <;> simp_all [flatB, flatI]

theorem cfg_out {X : Option state} {L l'' : List instr} {z' : state}
    (h : (X.bind fun v => some (config.«%;%» v L)).bind some = some (.«%;%» z' l'')) : l'' = L := by
  cases X <;> simp at h; exact h.2.symm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 0 in
theorem base_sdepth {i : instr} (hp : plainB i = true) {z z' : state} {L l'' : List instr}
    (hb : BaseOf i (.«%;%» z L) (.«%;%» z' l'')) : sdepth l'' ≤ sdepth L := by
  generalize e1 : config.«%;%» z L = c1 at hb
  generalize e2 : config.«%;%» z' l'' = c2 at hb
  cases i <;> first
    | (exact absurd (show false = true from hp) Bool.false_ne_true)
    | (exact (hb : False).elim)
    | skip
  all_goals
    simp only [BaseOf] at hb
    cases hb <;> injection e1 with e3 e4 <;> subst e4 <;>
    ( first
        | (injection e2 with e5 e6; subst e6)
        | subst e2
      first
        | (simp [sdepth, sdepth_append]; done)
        | (simp [sdepth, sdepth_append]; omega)
        | (simp [sdepth_append, List.append_eq]; refine Nat.le_trans (Nat.le_of_eq (sdepth_flat ?_)) (Nat.zero_le _)
           intro i hi; simp at hi; (try obtain ⟨_, _, rfl⟩ := hi); (try obtain ⟨_, rfl⟩ := hi); simp [sdepth]; done)
        | (have h := cfg_out (by assumption); subst h; simp [sdepth]; done)
        | (rw [show ∀ a b : List instr, a.append b = a ++ b from fun _ _ => rfl, sdepth_append, sdepth_flat (l := List.map _ _) (by simp)]; simp [sdepth]; done)
        | (rw [show ∀ a b : List instr, a.append b = a ++ b from fun _ _ => rfl, sdepth_append, sdepth_flat (l := List.replicate _ _) (by simp)]; simp [sdepth]; done)
        | (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, config.«%;%».injEq] at *
           repeat first
             | (rename Exists _ => h; obtain ⟨_, _⟩ := h)
             | (rename _ ∧ _ => h; obtain ⟨_, _⟩ := h)
           subst_vars
           first
             | (simp [sdepth, sdepth_append]; done)
             | (split <;> simp [sdepth, sdepth_append]; done)))
end

end Jeongbon.Logic
