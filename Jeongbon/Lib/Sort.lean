import Jeongbon.Lib.Slice

/-!
# 끼워 넣기 정렬 (무신뢰, design.md 단계 6)

`Gap M T rest j x`: 정렬된 `T`에 `x`를 끼워 넣는 도중의 목록 `M`. 앞은 순수 목록 정리, 뒤(`gap_*`)는 그것을 메모리의 배열 `wds`에 옮긴 것이다.
-/

namespace Jeongbon.Lib

def srt (l : List Nat) : List Nat := l.mergeSort (· ≤ ·)

theorem srt_perm (l : List Nat) : (srt l).Perm l := by unfold srt; exact List.mergeSort_perm ..
theorem srt_len (l : List Nat) : (srt l).length = l.length := (srt_perm l).length_eq
theorem srt_pw (l : List Nat) : (srt l).Pairwise (· ≤ ·) := by
  unfold srt
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
  simpa using this

theorem srt_uniq {l l' : List Nat} (hp : l.Perm l') (h : l.Pairwise (· ≤ ·)) : l = srt l' :=
  (hp.trans (srt_perm l').symm).eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) h (srt_pw l')

/-- 끼워 넣는 중: `j`번 자리가 비었고(거기 `x`가 들어갈 것), 그 뒤는 한 칸씩 밀렸다 -/
def Gap (M T rest : List Nat) (j x : Nat) : Prop :=
  j ≤ T.length ∧ M.set j x = T.take j ++ x :: (T.drop j ++ rest) ∧ ∀ y ∈ T.drop j, x ≤ y

theorem Gap.start {T rest : List Nat} {x : Nat} : Gap (T ++ x :: rest) T rest T.length x := by
  refine ⟨Nat.le_refl _, ?_, by simp⟩
  simp

theorem Gap.read {M T rest : List Nat} {j k x : Nat} (h : Gap M T rest j x) (hk : j = k + 1) :
    ∃ v, M[k]? = some v ∧ T[k]? = some v := by
  obtain ⟨h1, h2, -⟩ := h
  have hk' : k < T.length := by omega
  refine ⟨T[k], ?_, by simp [hk']⟩
  have := congrArg (·[k]?) h2
  simp only [List.getElem?_set_ne (show j ≠ k by omega)] at this
  rw [this, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]; simp [hk']

theorem Gap.step {M T rest : List Nat} {j k x v : Nat} (h : Gap M T rest j x) (hk : j = k + 1) (hv : M[k]? = some v) (hx : x < v) :
    Gap (M.set j v) T rest k x := by
  obtain ⟨w, hw, hT⟩ := h.read hk
  obtain rfl : v = w := by rw [hv] at hw; exact Option.some.inj hw
  obtain ⟨h1, h2, h3⟩ := h
  have hk' : k < T.length := by omega
  have hd : T.drop k = v :: T.drop j := by
    rw [List.drop_eq_getElem_cons hk', hk]
    rw [List.getElem?_eq_getElem hk'] at hT; rw [Option.some.inj hT]
  have ht : T.take j = T.take k ++ [v] := by rw [hk, List.take_add_one, hT]; rfl
  refine ⟨by omega, ?_, ?_⟩
  · have e : M.set j v = (M.set j x).set j v := by rw [List.set_set]
    have l1 : (T.take k).length = k := by simp; omega
    rw [e, h2, hd, ht, hk]
    simp [List.set_append, l1, show min k T.length = k by omega]
  · rw [hd]; intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact h3 y hy

theorem Gap.finish {M l rest : List Nat} {j x : Nat} (h : Gap M (srt l) rest j x)
    (hlast : j = 0 ∨ ∃ v, M[j - 1]? = some v ∧ v ≤ x) : M.set j x = srt (l ++ [x]) ++ rest := by
  have h' := h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h2]
  have e : (srt l).take j ++ x :: ((srt l).drop j ++ rest) = ((srt l).take j ++ x :: (srt l).drop j) ++ rest := by simp
  rw [e]; congr 1
  have pw := srt_pw l
  rw [← List.take_append_drop j (srt l), List.pairwise_append] at pw
  obtain ⟨p1, p2, p3⟩ := pw
  refine srt_uniq ?_ ?_
  · refine List.perm_middle.trans ?_
    rw [List.take_append_drop]
    exact ((srt_perm l).cons x).trans (List.perm_append_singleton x l).symm
  · have hx : ∀ a ∈ (srt l).take j, a ≤ x := by
      rcases hlast with rfl | ⟨v, hv, hvx⟩
      · simp
      · intro a ha
        by_cases hj : j = 0
        · subst hj; simp at ha
        obtain ⟨w, hw, hT⟩ := h'.read (k := j - 1) (by omega)
        obtain rfl : v = w := by rw [hv] at hw; exact Option.some.inj hw
        have ht : (srt l).take j = (srt l).take (j - 1) ++ [v] := by
          conv => lhs; rw [show j = (j - 1) + 1 by omega]
          rw [List.take_add_one, hT]; rfl
        rw [ht] at ha p1
        rcases List.mem_append.mp ha with ha | ha
        · exact Nat.le_trans ((List.pairwise_append.mp p1).2.2 a ha v (by simp)) hvx
        · simp at ha; omega
    refine List.pairwise_append.mpr ⟨p1, List.pairwise_cons.mpr ⟨h3, p2⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hx a ha
    · exact p3 a ha b hb

theorem srt_short {l : List Nat} (h : l.length ≤ 1) : srt l = l := by
  refine (srt_uniq (List.Perm.refl _) ?_).symm
  match l, h with
  | [], _ => simp
  | [_], _ => simp

/-- 바깥 루프의 처음: `i`번 원소를 빼 들면 빈자리가 생긴다 -/
theorem Gap.begin {M l : List Nat} {i x : Nat} (h : M = srt (l.take i) ++ l.drop i) (hi : i < l.length)
    (hx : M[i]? = some x) : Gap M (srt (l.take i)) (l.drop (i + 1)) i x ∧ l[i]? = some x := by
  have hl : (srt (l.take i)).length = i := by rw [srt_len]; simp; omega
  have hd : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hx' : l[i] = x := by
    rw [h, List.getElem?_append_right (by omega), hl, Nat.sub_self, hd] at hx
    simpa only [List.getElem?_cons_zero, Option.some.injEq] using hx
  refine ⟨?_, by rw [List.getElem?_eq_getElem hi, hx']⟩
  rw [h, hd, hx']
  have := Gap.start (T := srt (l.take i)) (rest := l.drop (i + 1)) (x := x)
  rwa [hl] at this

/-- 바깥 루프의 끝: 앞 `i + 1`개가 정렬된 꼴이 된다 -/
theorem Gap.done {M l : List Nat} {i j x : Nat} (h : Gap M (srt (l.take i)) (l.drop (i + 1)) j x) (hx : l[i]? = some x)
    (hlast : j = 0 ∨ ∃ v, M[j - 1]? = some v ∧ v ≤ x) : M.set j x = srt (l.take (i + 1)) ++ l.drop (i + 1) := by
  rw [h.finish hlast, List.take_add_one, hx]; rfl

theorem srt_eq (l : List Nat) : srt l = l.mergeSort (· ≤ ·) := rfl

attribute [irreducible] srt Gap

section
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {m : moduleinst} {X X0 : store} {p n i j k x ea ex : Nat} {l T R : List Nat}

theorem gap_begin (h : wds X m p n = srt (l.take i) ++ l.drop i) (hl : l.length = n) (hi : i < n) (he : ea = p + 4 * i) :
    Gap (wds X m p n) (srt (l.take i)) (l.drop (i + 1)) i (sld32 X m x0 ea) :=
  (Gap.begin h (by omega) (wds_at he hi)).1

/-- 한 칸 밀기: `ea`의 단어를 `ea + 4`로 옮기면 빈자리가 앞으로 간다 -/
theorem gap_step (h : Gap (wds X m p n) (srt (l.take i)) R j x) (hs : Small l) (hk : k + 1 = j) (hj : j < n) (he : ea + 4 = p + 4 * j) (hx : x < sld32 X m x0 ea)
    (hb : p + 4 * n ≤ mlen X m) :
    Gap (wds (smemSet X m x0 (ea + 4) (leb 4 (sld32 X m x0 ea))) m p n) (srt (l.take i)) R k x := by
  have hv : sld32 X m x0 ea < 2 ^ 32 := by
    obtain ⟨v, h1, h2⟩ := h.read hk.symm
    rw [wds_at (ea := ea) (by omega) (by omega)] at h1
    cases h1
    exact hs _ (List.mem_of_mem_take ((srt_perm _).subset (List.mem_of_getElem? h2)))
  rw [wds_set_at he hj hb hv]
  exact h.step hk.symm (wds_at (by omega) (by omega)) hx

/-- `gap_step`과 같다. 저장소에 쓴 단어가 이미 목록의 `set`으로 정리된 꼴 -/
theorem gap_step_set {a : Nat} (h : Gap (wds X m p n) (srt (l.take i)) R j x) (hk : k + 1 = j) (hj : j < n) (he : ea + 4 = p + 4 * j)
    (hx : x < sld32 X m x0 ea) (ha : a = j) : Gap ((wds X m p n).set a (sld32 X m x0 ea)) (srt (l.take i)) R k x := by
  subst ha; exact h.step hk.symm (wds_at (by omega) (by omega)) hx

theorem gap_done_zero {M : List Nat} (h : Gap M (srt (l.take i)) (l.drop (i + 1)) 0 (sld32 X0 m x0 ex))
    (h0 : wds X0 m p n = srt (l.take i) ++ l.drop i) (hl : l.length = n) (hi : i < n) (he : ex = p + 4 * i) (hk : k = 0) :
    M.set k (sld32 X0 m x0 ex) = srt (l.take (i + 1)) ++ l.drop (i + 1) := by
  subst hk; exact h.done (Gap.begin h0 (by omega) (wds_at he hi)).2 (.inl rfl)

theorem gap_done (h : Gap (wds X m p n) (srt (l.take i)) (l.drop (i + 1)) j (sld32 X0 m x0 ex))
    (h0 : wds X0 m p n = srt (l.take i) ++ l.drop i) (hl : l.length = n) (hi : i < n) (he : ex = p + 4 * i) (hjk : k = j)
    (hlast : j = 0 ∨ ∃ ea, sld32 X m x0 ea ≤ sld32 X0 m x0 ex ∧ ea + 4 = p + 4 * j ∧ 1 ≤ j ∧ j ≤ n) :
    (wds X m p n).set k (sld32 X0 m x0 ex) = srt (l.take (i + 1)) ++ l.drop (i + 1) := by
  subst hjk
  refine h.done (Gap.begin h0 (by omega) (wds_at he hi)).2 ?_
  rcases hlast with h | ⟨ea, h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr ⟨_, wds_at (by omega) (by omega), h1⟩

theorem small_bw (hb : BW X m x0) : Small (wds X m p n) := fun v h => by
  unfold wds at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  have h1 : ∀ b ∈ ((smbytes X m x0).drop (p + 4 * i)).take 4, bval b < 256 :=
    fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact Nat.lt_of_lt_of_le (ldv_lt _ h1) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem gap_last (hl : l.length = n) (hi : i + 1 = n) {M : List Nat} (h : M = srt (l.take (i + 1)) ++ l.drop (i + 1)) : M = srt l := by
  rw [h, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem gap_init (hl : 1 ≤ l.length) : l = srt (l.take 1) ++ l.drop 1 := by
  rw [srt_short (by simp; omega), List.take_append_drop]
end

/-! ## 전술: 끼워 넣기 정렬의 남은 목표 -/

/-- 끼워 넣기 정리의 부수 조건 -/
macro "gap_side" : tactic => `(tactic| first
  | with_reducible assumption
  | omega
  | (with_reducible exact small_bw (by assumption))
  | (simp; done)
  | exact .inl rfl
  | (refine .inr ⟨_, by with_reducible assumption, ?_, ?_, ?_⟩ <;> omega))

syntax "wpe_gap" : tactic
macro_rules
  | `(tactic| wpe_gap) => `(tactic| first
    | ((with_reducible apply Eq.symm); (with_reducible apply srt_short); simp; omega)
    | ((with_reducible apply gap_init); simp; omega)
    | (((with_reducible apply gap_begin) <;> gap_side); done)
    | (((with_reducible apply gap_step) <;> gap_side); done)
    | (((with_reducible apply gap_done) <;> gap_side); done)
    | (((with_reducible apply gap_step_set) <;> gap_side); done)
    | ((with_reducible apply gap_done_zero)
       case h => (with_reducible apply gap_step_set (k := 0)) <;> gap_side
       all_goals gap_side
       done)
    | ((with_reducible apply gap_done)
       case h => (with_reducible apply gap_step (k := 0)) <;> gap_side
       all_goals gap_side
       done)
    | ((with_reducible apply gap_last); (focus (with_reducible exact wds_length)); (focus with_reducible assumption); wpe_gap))

macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (wpe_gap))

end Jeongbon.Lib
