import Jeongbon.Elab.VC

/-! # 엘라보레이터 본체 예제: 실제 Rust 컴파일 결과 (`examples/loops`) -/
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules

namespace Jeongbon.Elab.Ex2

/-- 저장소를 바꾸지 않는다 (trap과 깊이는 보지 않는다) -/
abbrev R0 : Foot := ⟨fun _ _ => False, True, 0, fun _ => True⟩

def lg (k : Nat) : instr := .«LOCAL.GET» (uN.«%» k)
def gts : instr := .RELOP .I32 (relop_.inst0.GT .S)

/-- `max3`의 본문 (rustc 1.100.1 -O) -/
def max3Body : List instr :=
  [lg 0, lg 1, lg 0, lg 1, gts, .SELECT none, .«LOCAL.TEE» (uN.«%» 1),
   lg 2, lg 1, lg 2, gts, .SELECT none]

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem max3_body (S : store) (m : moduleinst) (a b c : Nat) (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32)
    (hz : state.wf (.«%;%» S ⟨[some (i32v a), some (i32v b), some (i32v c)], m⟩)) :
    WPK R0 (fun _ l => ∃ r, l = [.CONST .I32 (uN.«%» r)] ∧
        sgn32 r = max (max (sgn32 a) (sgn32 b)) (sgn32 c))
      (.«%;%» S ⟨[some (i32v a), some (i32v b), some (i32v c)], m⟩) max3Body := by
  unfold max3Body lg gts i32v at *
  wpe
  refine ⟨_, rfl, ?_⟩
  simp only [sgn32, Int.max_def]
  (repeat' split) <;> omega

/-- 1부터 k까지의 합 -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

def bt0 : blocktype := ._RESULT none
def ci (k : Nat) : instr := .CONST .I32 (uN.«%» k)

/-- `sum`의 본문 (rustc -O) -/
def sumBody : List instr :=
  [.BLOCK bt0 [.BLOCK bt0 [lg 0, .BR_IF (uN.«%» 0), ci 0, .«LOCAL.SET» (uN.«%» 1), .BR (uN.«%» 1)],
     ci 0, .«LOCAL.SET» (uN.«%» 1), ci 1, .«LOCAL.SET» (uN.«%» 2),
     .LOOP bt0 [lg 2, lg 1, .BINOP .I32 binop_.inst0.ADD, .«LOCAL.SET» (uN.«%» 1), lg 2, ci 1,
       .BINOP .I32 binop_.inst0.ADD, .«LOCAL.TEE» (uN.«%» 2), lg 0, .RELOP .I32 (relop_.inst0.LE .U),
       .BR_IF (uN.«%» 0)]],
   lg 1]

/-- 루프 머리: 지역 변수 `[n, acc, i]` -/
def sumCut (S : store) (m : moduleinst) (n : Nat) : Cut (Nat × Nat) where
  Z x := .«%;%» S ⟨[some (i32v n), some (i32v x.1), some (i32v x.2)], m⟩
  inv x := 1 ≤ x.2 ∧ x.2 ≤ n ∧ x.1 = tri (x.2 - 1) % 2^32
  μ x := n + 1 - x.2

/-- 검증 조건 1: 불변식 유지 -/
theorem sum_pres {n a i : Nat} (hn : n < 2^32 - 1) (hinv : 1 ≤ i ∧ i ≤ n ∧ a = tri (i - 1) % 2^32)
    (hc : (i + 1) % 2^32 ≤ n) :
    1 ≤ (i + 1) % 2^32 ∧ (i + 1) % 2^32 ≤ n ∧ (i + a) % 2^32 = tri ((i + 1) % 2^32 - 1) % 2^32 := by
  obtain ⟨h1, h2, rfl⟩ := hinv
  have e : (i + 1) % 2^32 - 1 = i := by omega
  refine ⟨by omega, hc, ?_⟩
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [tri, Nat.add_sub_cancel]
  omega

/-- 검증 조건 2: 루프를 나온 뒤 -/
theorem sum_exit {n a i : Nat} (hinv : 1 ≤ i ∧ i ≤ n ∧ a = tri (i - 1) % 2^32)
    (hc : ¬ (i + 1) % 2^32 ≤ n) (hn : n < 2^32 - 1) :
    [instr.CONST .I32 (uN.«%» ((i + a) % 2^32))] = [instr.CONST .I32 (uN.«%» (tri n % 2^32))] := by
  obtain ⟨h1, h2, rfl⟩ := hinv
  obtain rfl : i = n := by omega
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [tri, Nat.add_sub_cancel]
  congr 3
  omega

/-- 검증 조건 2': 합류된 출구 (루프를 거쳐 나옴 ∨ n = 0) -/
theorem sum_join {n w1 w2 : Nat} (hn : n < 2^32 - 1)
    (h : (w1 < 4294967296 ∧ w2 < 4294967296) ∧ JoinFact
      ((∃ fst snd, w1 = (snd + fst) % 2^32 ∧ w2 = (snd + 1) % 2^32 ∧ (True ∧ n ≠ 0) ∧
          (1 ≤ snd ∧ snd ≤ n ∧ fst = tri (snd - 1) % 2^32) ∧ ¬(snd + 1) % 2^32 ≤ n) ∨
        w1 = 0 ∧ w2 = 0 ∧ True ∧ n = 0)) :
    [instr.CONST .I32 (uN.«%» w1)] = [instr.CONST .I32 (uN.«%» (tri n % 2^32))] := by
  obtain ⟨-, h⟩ := h
  rcases h.elim with ⟨fst, snd, rfl, -, -, hinv, hc⟩ | ⟨rfl, -, -, rfl⟩
  · exact sum_exit hinv hc hn
  · rfl

set_option maxHeartbeats 4000000 in
theorem sum_body (S : store) (m : moduleinst) (n : Nat) (hn : n < 2^32 - 1)
    (hz : state.wf (.«%;%» S ⟨[some (i32v n), some (i32v 0), some (i32v 0)], m⟩)) :
    WPK R0 (fun _ l => l = [.CONST .I32 (uN.«%» (tri n % 2^32))])
      (.«%;%» S ⟨[some (i32v n), some (i32v 0), some (i32v 0)], m⟩) sumBody := by
  have _h : Hint 0 (sumCut S m n) := ⟨⟩
  unfold sumBody lg i32v ci bt0 at *
  wpe
  all_goals wpe_vc [tri]
end
end Jeongbon.Elab.Ex2
#print axioms Jeongbon.Elab.Ex2.sum_body
#print axioms Jeongbon.Elab.Ex2.max3_body
