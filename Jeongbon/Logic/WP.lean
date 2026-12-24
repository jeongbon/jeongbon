import Jeongbon.Logic.Footprint

/-!
# 최약 사전조건 (무신뢰, design.md 6절, 8.6)

`WP Φ z l`: 설정 `(z; l)`에서 시작한 모든 실행이 막히지 않고 유한한 스텝 안에 `Φ`에 닿는다.
스텝을 밟는 자리마다 명령 목록이 활성(첫 값 아닌 명령이 trap·`throw_ref`가 아님)이어야 하고,
상태와 명령이 적격해야 한다. 이 조건 덕분에 분해 정리로 순차 규칙이 선다.
trap과 예외의 전파는 따로 규칙을 둔다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 프레임 깊이의 위 어림: 아직 들어가지 않은 블록 몸체와 레이블의 이어질 명령까지 센다.
그래서 `call_ref`가 아닌 어떤 스텝도 이 값을 늘리지 않는다. 의미론의 `depth`는 이 값 이하다. -/
def sdepth : List instr → Nat
  | [] => 0
  | .«LABEL_%{%}%» _ c b :: r => max (max (sdepth c) (sdepth b)) (sdepth r)
  | .«HANDLER_%{%}%» _ _ b :: r => max (sdepth b) (sdepth r)
  | .«FRAME_%{%}%» _ _ b :: r => max (sdepth b + 1) (sdepth r)
  | .BLOCK _ b :: r => max (sdepth b) (sdepth r)
  | .LOOP _ b :: r => max (sdepth b) (sdepth r)
  | .«IF%%ELSE%» _ a b :: r => max (max (sdepth a) (sdepth b)) (sdepth r)
  | .TRY_TABLE _ _ b :: r => max (sdepth b) (sdepth r)
  | _ :: r => sdepth r

theorem sdepth_cons (i : instr) (r : List instr) : sdepth (i :: r) = max (sdepth [i]) (sdepth r) := by
  cases i <;> simp [sdepth]

@[simp] theorem sdepth_nil : sdepth [] = 0 := by simp [sdepth]

theorem sdepth_append (a b : List instr) : sdepth (a ++ b) = max (sdepth a) (sdepth b) := by
  induction a with
  | nil => simp [sdepth]
  | cons i r ih => rw [List.cons_append, sdepth_cons, ih, sdepth_cons i r]; omega

@[simp] theorem sdepth_vals (vs : List val) : sdepth (vs.map val.to_instr) = 0 := by
  induction vs with
  | nil => simp [sdepth]
  | cons v r ih => rw [List.map_cons, sdepth_cons, ih]; cases v <;> simp [val.to_instr, sdepth]

def WfL (l : List instr) : Prop := ∀ v ∈ l, instr.wf v

theorem wfL_append {a b : List instr} : WfL (a ++ b) ↔ WfL a ∧ WfL b := by
  simp [WfL, or_imp, forall_and]

theorem active_hasNV {A : List instr} (h : Active A) : HasNV A := by
  obtain ⟨vs, j, r, h1, h2, h3, -, -⟩ := h; exact ⟨vs, j, r, h1, h2, h3⟩

theorem active_append {A B : List instr} (h : Active A) : Active (A ++ B) := by
  obtain ⟨vs, j, r, rfl, hv, hj, hT, hR⟩ := h
  exact ⟨vs, j, r ++ B, by simp, hv, hj, hT, hR⟩

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 실행에 허락하는 것(발자국).
- `keep`: 스텝이 저장소를 바꾸는 방식의 허용 범위
- `trap`: 이 실행이 trap으로 끝나도 되는가
- `dep`: 프레임을 이만큼까지 쌓을 수 있다 (trap이 허락되면 제약이 없다: 스택 고갈도 trap이다)
- `acc`: 건드려도 되는 메모리 범위 (동시 실행에서 자기 것만 만지는지; 순차 증명에서는 제약 없음) -/
structure Foot where
  keep : store → store → Prop
  trap : Prop
  dep : Nat
  acc : Fp → Prop

/-- 메모리 `x`의 `ea`부터 `n`바이트를 건드려도 된다 -/
abbrev AccOk (R : Foot) (z : state) (x : memidx) (ea n : Nat) (w : Bool) : Prop :=
  R.acc (.mem (maddr («$fof» z) x) (some ea) n w)

/-- 저장소를 바꾸지 않는 실행 -/
abbrev Foot.ro (R : Foot) : Foot := { R with keep := fun _ _ => False }

/-- 프레임 안쪽의 발자국: 쌓을 수 있는 깊이가 하나 준다 -/
abbrev Foot.down (R : Foot) : Foot := { R with dep := R.dep - 1 }

/-- 제약 없음 -/
abbrev Foot.top : Foot := ⟨fun _ _ => True, True, 0, fun _ => True⟩

/-- 저장소 변화는 자유롭고, trap은 `T`일 때만 허락하고, 깊이는 `d`까지: 함수 계약의 표준 발자국 -/
abbrev Ft (T : Prop) (d : Nat) : Foot := ⟨fun _ _ => True, T, d, fun _ => True⟩

/-- 발자국 `R`은 `R'`보다 좁다 -/
structure Foot.Le (R R' : Foot) : Prop where
  keep : ∀ s s', R.keep s s' → R'.keep s s'
  trap : R.trap → R'.trap
  dep : R.dep ≤ R'.dep
  acc : ∀ x, R.acc x → R'.acc x

theorem Foot.le_refl (R : Foot) : R.Le R := ⟨fun _ _ h => h, id, Nat.le_refl _, fun _ h => h⟩

/-- 저장소를 그대로 두거나 `R`을 지킨다. -/
def Keep (R : Foot) (z z' : state) : Prop := «$sof» z' = «$sof» z ∨ R.keep («$sof» z) («$sof» z')

theorem keep_refl {R : Foot} (z : state) : Keep R z z := .inl rfl

/-- 스텝이 프레임 깊이를 허용 범위 안에 둔다 -/
def Deep (R : Foot) (l l' : List instr) : Prop := R.trap ∨ sdepth l' ≤ max (sdepth l) R.dep

theorem deep_of_le {R : Foot} {l l' : List instr} (h : sdepth l' ≤ sdepth l) : Deep R l l' :=
  .inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem Deep.ctx {R : Foot} {l l' : List instr} (h : Deep R l l') (A B : List instr) :
    Deep R (A ++ l ++ B) (A ++ l' ++ B) := by
  rcases h with h | h
  · exact .inl h
  · right; simp only [sdepth_append]; omega

/-- trap에 이른 목록: 값들 뒤 첫 명령이 trap -/
def Trapped (l : List instr) : Prop := ∃ (ws : List val) (r : List instr), (∀ v ∈ ws, val.wf v) ∧ l = ws.map val.to_instr ++ .TRAP :: r

theorem Trapped.append {l : List instr} (h : Trapped l) (B : List instr) : Trapped (l ++ B) := by
  obtain ⟨ws, r, hw, rfl⟩ := h; exact ⟨ws, r ++ B, hw, by simp⟩

/-- 모든 실행이 유한한 스텝 안에 `Φ`에 닿거나 허락된 trap에 이르고, 그 사이 모든 스텝이 발자국 `R`을 지킨다
(전체 정당성, 비결정성 전부 포함). -/
inductive WPK (R : Foot) (Φ : state → List instr → Prop) : state → List instr → Prop
  | done {z : state} {l : List instr} : Φ z l → WPK R Φ z l
  | trap {z : state} {l : List instr} : R.trap → state.wf z → WfL l → Trapped l → WPK R Φ z l
  | step {z : state} {l : List instr} :
      Active l → state.wf z → WfL l →
      (∀ x ∈ fpF («$fof» z) l, R.acc x) →
      (∃ z' l', Step (.«%;%» z l) (.«%;%» z' l') ∧ state.wf z' ∧ WfL l') →
      (∀ z' l', Step (.«%;%» z l) (.«%;%» z' l') → Keep R z z' ∧ Deep R l l') →
      (∀ z' l', Step (.«%;%» z l) (.«%;%» z' l') → WPK R Φ z' l') →
      WPK R Φ z l

/-- 한 스텝 규칙의 꼴: 발자국과 다음 WP를 함께 낸다. -/
theorem WPK.step' {R : Foot} {Φ : state → List instr → Prop} {z : state} {l : List instr}
    (ha : Active l) (hz : state.wf z) (hl : WfL l) (hf : ∀ x ∈ fpF («$fof» z) l, R.acc x)
    (hp : ∃ z' l', Step (.«%;%» z l) (.«%;%» z' l') ∧ state.wf z' ∧ WfL l')
    (hk : ∀ z' l', Step (.«%;%» z l) (.«%;%» z' l') → Keep R z z' ∧ Deep R l l' ∧ WPK R Φ z' l') : WPK R Φ z l :=
  .step ha hz hl hf hp (fun z' l' hs => ⟨(hk z' l' hs).1, (hk z' l' hs).2.1⟩) (fun z' l' hs => (hk z' l' hs).2.2)

/-- 제약 없는 WP -/
abbrev WP (Φ : state → List instr → Prop) : state → List instr → Prop := WPK Foot.top Φ

theorem WPK.mono {R : Foot} {Φ Ψ : state → List instr → Prop} (hΦ : ∀ z l, Φ z l → Ψ z l)
    {z : state} {l : List instr} (h : WPK R Φ z l) : WPK R Ψ z l := by
  induction h with
  | done h => exact .done (hΦ _ _ h)
  | trap ht hz hl h => exact .trap ht hz hl h
  | step ha hz hl hf hp hk _ ih => exact .step ha hz hl hf hp hk ih

/-- 발자국 넓히기 -/
theorem WPK.weaken {R R' : Foot} (hR : R.Le R') {Φ : state → List instr → Prop}
    {z : state} {l : List instr} (h : WPK R Φ z l) : WPK R' Φ z l := by
  induction h with
  | done h => exact .done h
  | trap ht hz hl h => exact .trap (hR.trap ht) hz hl h
  | step ha hz hl hf hp hk _ ih =>
    refine .step ha hz hl (fun x hx => hR.acc x (hf x hx)) hp (fun z' l' hs => ⟨(hk z' l' hs).1.imp id (hR.keep _ _), ?_⟩) ih
    rcases (hk z' l' hs).2 with h | h
    · exact .inl (hR.trap h)
    · exact .inr (Nat.le_trans h (by have := hR.dep; omega))

/-- 순차 규칙: 앞부분을 `Φ`까지 실행한 뒤, 거기서 이어 붙인 나머지를 실행한다. -/
theorem WPK.seq {R : Foot} {Φ Ψ : state → List instr → Prop} {B : List instr} (hB : WfL B)
    (hk : ∀ z A', Φ z A' → WPK R Ψ z (A' ++ B)) {z : state} {A : List instr} (h : WPK R Φ z A) :
    WPK R Ψ z (A ++ B) := by
  induction h with
  | done h => exact hk _ _ h
  | trap ht hz hl h => exact .trap ht hz (wfL_append.mpr ⟨hl, hB⟩) (h.append B)
  | @step z A ha hz hA hf hp hkk _ ih =>
    refine .step' (active_append ha) hz (wfL_append.mpr ⟨hA, hB⟩) (by rw [fpF_app (active_hasNV ha)]; exact hf) ?_ ?_
    · obtain ⟨z', A', hs, hz', hA'⟩ := hp
      refine ⟨z', A' ++ B, ?_, hz', wfL_append.mpr ⟨hA', hB⟩⟩
      have := step_ctxt (vals := []) hz (by simp) hA hB hz' hA' hs
      simpa using this
    · intro z' l' hs
      obtain ⟨A', hs', rfl⟩ := step_app hs ha
      exact ⟨(hkk z' A' hs').1, by simpa using (hkk z' A' hs').2.ctx [] B, ih z' A' hs'⟩

end

end Jeongbon.Logic
