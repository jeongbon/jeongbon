import Jeongbon.Trusted.Spec

/-!
# 반례 정리: 어떤 의미론에서도 성립해야 하는 것 (8.1)

신뢰 정의는 증명으로 맞는지 보일 수 없으므로, 지금까지 찾은 구멍이 막혀 있음을 정리로 확인한다.
이 폴더(`Jeongbon/Check`)는 신뢰 대상이 아니다.
-/

namespace Jeongbon.Check

open Jeongbon

/-! ## 가정이 모순이거나 실행을 모두 지우면 통과할 수 없다 -/

/-- 항상 거짓인 가정이 하나라도 있으면 `Verified`가 아니다. -/
theorem not_verified_of_false_assumption {S : Sem} {b : Bytes} {s : Spec S}
    {c : Clause (Env S → Prop)} (hc : c ∈ s.assumptions) (hf : ∀ e, ¬ c.prop e) :
    ¬ Verified S b s := by
  rintro ⟨⟨m, hm⟩, hall⟩
  obtain ⟨-, ⟨e, he, -⟩, -⟩ := hall m hm
  exact hf e (he c hc)

/-- 가정을 만족하는 모든 환경에서 모듈의 관측이 비어 있으면 `Verified`가 아니다.
(가정으로 모듈의 실행을 전부 지워 주장을 공허하게 만드는 것을 막는다.) -/
theorem not_verified_of_empty {S : Sem} {b : Bytes} {s : Spec S}
    (h : ∀ m e, (∀ a ∈ s.assumptions, a.prop e) → ∀ o, ¬ observe S m e o) :
    ¬ Verified S b s := by
  rintro ⟨⟨m, hm⟩, hall⟩
  obtain ⟨-, ⟨e, he, o, ho⟩, -⟩ := hall m hm
  exact h m e he o ho

/-! ## 외부 기록은 인과를 뒤집지 않는다 -/

section history

variable {S : Sem} (r : Run S)

theorem history_succ (i : Nat) : r.history (i + 1) = r.history i ++ (r.ext i).toList := by
  unfold Run.history
  rw [List.range_succ, List.filterMap_append]
  cases h : r.ext i <;> simp [h]

theorem history_length_mono {i j : Nat} (h : i ≤ j) :
    (r.history i).length ≤ (r.history j).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [history_succ]; simp; omega

theorem history_length_lt {i j : Nat} (h : i < j) (hs : (r.ext i).isSome) :
    (r.history i).length < (r.history j).length := by
  have h1 : (r.history (i + 1)).length = (r.history i).length + 1 := by
    rw [history_succ]
    cases he : r.ext i with
    | none => simp [he] at hs
    | some e => simp
  have h2 : (r.history (i + 1)).length ≤ (r.history j).length := history_length_mono r h
  omega

theorem pos_spec {k : Nat} (hk : ∃ q, (r.ext q).isSome ∧ (r.history q).length = k) :
    (r.ext (r.pos k)).isSome ∧ (r.history (r.pos k)).length = k := by
  unfold Run.pos
  split
  · next h => exact Classical.choose_spec h
  · contradiction

end history

/-- 기록에서 `l`번째 사건이 `k`번째 사건 뒤에 인과적으로 오면(`hb k l`), 기록에서도 뒤에 있다.
`log("A"); store(flag, 1) ∥ if load(flag) == 1 { log("B") }`에서 `[B, A]`가 나오지 않는 이유다. -/
theorem transcript_respects_hb {S : Sem} (r : Run S) {m : S.Module} {e : Env S}
    {w : S.mem.Witness} (hv : r.Valid m e w) {k l : Nat}
    (hk : ∃ q, (r.ext q).isSome ∧ (r.history q).length = k)
    (hl : ∃ q, (r.ext q).isSome ∧ (r.history q).length = l)
    (h : (r.obs w).hb k l) : k < l := by
  have hlt : r.pos k < r.pos l := hv.ordered _ _ (Relation.TransGen.single (Or.inl h))
  obtain ⟨hks, hkl⟩ := pos_spec r hk
  obtain ⟨-, hll⟩ := pos_spec r hl
  have := history_length_lt r hlt hks
  omega

end Jeongbon.Check
