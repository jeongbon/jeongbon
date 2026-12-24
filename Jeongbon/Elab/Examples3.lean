import Jeongbon.Elab.VC

/-! # 단계 3 예제: 메모리 (`examples/loops`) -/
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules

namespace Jeongbon.Elab.Ex3

/-- 저장소를 바꾸지 않는다 (trap과 깊이는 보지 않는다) -/
abbrev R0 : Foot := ⟨fun _ _ => False, True, 0, fun _ => True⟩

def lg (k : Nat) : instr := .«LOCAL.GET» (uN.«%» k)
def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)
def ma (al o : Nat) : memarg := ⟨uN.«%» al, uN.«%» o⟩

/-- 저장한 뒤 다시 읽기 -/
def swBody : List instr :=
  [lg 0, lg 1, .STORE .I32 none (uN.«%» 0) (ma 2 0), lg 0, .LOAD .I32 none (uN.«%» 0) (ma 2 0)]

def ci (k : Nat) : instr := .CONST .I32 (uN.«%» k)
def bt0 : blocktype := ._RESULT none
def ls (k : Nat) : instr := .«LOCAL.SET» (uN.«%» k)
def lt (k : Nat) : instr := .«LOCAL.TEE» (uN.«%» k)
def ld : instr := .LOAD .I32 none (uN.«%» 0) (ma 2 0)
def add : instr := .BINOP .I32 binop_.inst0.ADD

/-- `asum`의 본문 (rustc -O, `examples/loops`): 4번 펼친 루프와 나머지 루프 -/
def asumBody : List instr :=
  [.BLOCK bt0 [lg 1, .BR_IF (uN.«%» 0), ci 0, .RETURN],
   lg 1, ci 3, .BINOP .I32 binop_.inst0.AND, ls 2,
   ci 0, ls 3,
   ci 0, ls 4,
   .BLOCK bt0 [
     .BLOCK bt0 [
       lg 1, ci 4, .RELOP .I32 (relop_.inst0.LT .U), .BR_IF (uN.«%» 0),
       lg 1, ci 4294967292, .BINOP .I32 binop_.inst0.AND, ls 5,
       ci 0, ls 3,
       lg 0, ls 1,
       ci 0, ls 4,
       .LOOP bt0 [
         lg 1, ci 12, add, ld,
         lg 1, ci 8, add, ld,
         lg 1, ci 4, add, ld,
         lg 1, ld,
         lg 3, add, add, add, add, ls 3,
         lg 1, ci 16, add, ls 1,
         lg 5, lg 4, ci 4, add, lt 4, .RELOP .I32 relop_.inst0.NE, .BR_IF (uN.«%» 0)],
       lg 2, .TESTOP .I32 testop_.inst0.EQZ, .BR_IF (uN.«%» 1)],
     lg 0, lg 4, ci 2, .BINOP .I32 binop_.inst0.SHL, add, ls 1,
     .LOOP bt0 [
       lg 1, ld, lg 3, add, ls 3,
       lg 1, ci 4, add, ls 1,
       lg 2, ci 4294967295, add, lt 2, .BR_IF (uN.«%» 0)]],
   lg 3]

/-- 배열 앞 `k`개의 합 -/
def asm (S : store) (m : moduleinst) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => asm S m p k + sld32 S m (uN.«%» 0) (p + 4 * k)

def regs (p q r s i k : Nat) : List (Option val) :=
  [some (i32v p), some (i32v q), some (i32v r), some (i32v s), some (i32v i), some (i32v k)]

/-- 루프 #0 (4개씩): 지역 변수 `[p, q, n&3, s, i, n&-4]` -/
def cut0 (S : store) (m : moduleinst) (p n : Nat) : Cut (Nat × Nat × Nat) where
  Z x := .«%;%» S ⟨[some (i32v p), some (i32v x.1), some (i32v (n % 4)), some (i32v x.2.1),
    some (i32v x.2.2), some (i32v ((n &&& 4294967292) % 2^32))], m⟩
  inv x := x.1 = p + 4 * x.2.2 ∧ x.2.1 = asm S m p x.2.2 % 2^32 ∧ x.2.2 % 4 = 0 ∧ x.2.2 + 4 ≤ n / 4 * 4
  μ x := n - x.2.2

/-- 루프 #1 (나머지): 지역 변수 `[p, q, r, s, i, k]` -/
def cut1 (S : store) (m : moduleinst) (p n : Nat) : Cut (Nat × Nat × Nat × Nat × Nat) where
  Z x := .«%;%» S ⟨[some (i32v p), some (i32v x.1), some (i32v x.2.1), some (i32v x.2.2.1),
    some (i32v x.2.2.2.1), some (i32v x.2.2.2.2)], m⟩
  inv x := 1 ≤ x.2.1 ∧ x.2.1 ≤ n ∧ x.1 = p + 4 * (n - x.2.1) ∧ x.2.2.1 = asm S m p (n - x.2.1) % 2^32
  μ x := x.2.1

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem sw_body (S : store) (m : moduleinst) (p v : Nat) (hp : p < 2^32) (hv : v < 2^32)
    (hlen : p + 4 ≤ (smbytes S m (uN.«%» 0)).length)
    (hz : state.wf (.«%;%» S ⟨[some (i32v p), some (i32v v)], m⟩)) :
    WPK Foot.top (fun _ l => l = [.CONST .I32 (uN.«%» v)])
      (.«%;%» S ⟨[some (i32v p), some (i32v v)], m⟩) swBody := by
  unfold swBody lg i32v ma at *
  wpe


set_option maxHeartbeats 0 in

/-- 실제 rustc 출력 `asum` (4개씩 펼친 루프 + 나머지 루프, 마스크, 메모리 읽기) -/
theorem asum_body (S : store) (m : moduleinst) (p n : Nat) (hp : p + 4 * n < 2^32) (hn : n < 2^32)
    (hlen : p + 4 * n ≤ (smbytes S m (uN.«%» 0)).length)
    (hz : state.wf (.«%;%» S ⟨[some (i32v p), some (i32v n), some (i32v 0), some (i32v 0), some (i32v 0),
      some (i32v 0)], m⟩)) :
    WPK R0 (fun _ l => ∃ c, l.head? = some (.CONST .I32 (uN.«%» c)) ∧ c = asm S m p n % 2^32)
      (.«%;%» S ⟨[some (i32v p), some (i32v n), some (i32v 0), some (i32v 0), some (i32v 0),
      some (i32v 0)], m⟩) asumBody := by
  have _h0 : Hint 0 (cut0 S m p n) := ⟨⟩
  have _h1 : Hint 1 (cut1 S m p n) := ⟨⟩
  unfold asumBody lg i32v ci bt0 ls lt ld add ma at *
  wpe
  all_goals wpe_vc [asm]
end
#print axioms sw_body
#print axioms asum_body
end Jeongbon.Elab.Ex3
