import Jeongbon.Elab.VC

/-! # 단계 3 예제: 함수 호출 (`examples/loops`) -/
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules

namespace Jeongbon.Elab.Ex4

/-- 저장소를 바꾸지 않는다 (trap과 깊이는 보지 않는다) -/
abbrev R0 : Foot := ⟨fun _ _ => False, True, 0, fun _ => True⟩

def lg (k : Nat) : instr := .«LOCAL.GET» (uN.«%» k)
def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

/-- `sq(x) = x * x` (rustc -O, inline never) -/
def sqBody : List instr := [lg 0, lg 0, .BINOP .I32 binop_.inst0.MUL]

/-- `sumsq(a, b) = sq(a) + sq(b)`: `sq`는 모듈 함수 0번 -/
def sumsqBody : List instr :=
  [lg 0, .CALL (uN.«%» 0), lg 1, .CALL (uN.«%» 0), .BINOP .I32 binop_.inst0.ADD]

def ci (a : Nat) : instr := .CONST .I32 (uN.«%» a)
def ls (k : Nat) : instr := .«LOCAL.SET» (uN.«%» k)
def lt (k : Nat) : instr := .«LOCAL.TEE» (uN.«%» k)
def bt0 : blocktype := ._RESULT none
def add : instr := .BINOP .I32 binop_.inst0.ADD

/-- `fib(n) = if n < 2 { n } else { fib(n-1) + fib(n-2) }` (rustc -O: 한쪽 재귀를 루프로 바꿈). `fib`는 모듈 함수 6번. -/
def fibBody : List instr :=
  [ci 0, ls 1,
   .BLOCK bt0 [
     lg 0, ci 2, .RELOP .I32 (relop_.inst0.LT .U), .BR_IF (uN.«%» 0),
     ci 0, ls 1,
     .LOOP bt0 [
       lg 0, ci 4294967295, add, .CALL (uN.«%» 6),
       lg 1, add, ls 1,
       lg 0, ci 4294967294, add, lt 0,
       ci 1, .RELOP .I32 (relop_.inst0.GT .U), .BR_IF (uN.«%» 0)]],
   lg 0, lg 1, add]

def fibN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fibN (k + 1) + fibN k

/-- 루프 #0: 지역 변수 `[n, acc]`, 불변식 `acc + fib n ≡ fib v` -/
def fibCut (S : store) (m : moduleinst) (v : Nat) : Cut (Nat × Nat) where
  Z x := .«%;%» S ⟨[some (i32v x.1), some (i32v x.2)], m⟩
  inv x := 2 ≤ x.1 ∧ x.1 ≤ v ∧ (x.2 + fibN x.1) % 2^32 = fibN v % 2^32
  μ x := x.1

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- `sq`의 계약 (인자 값 `v`로 색인): 저장소를 바꾸지 않고 `v * v mod 2^32`를 낸다 -/
def sqPre (a : addr) (fi : funcinst) (v : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v v] ∧ S.FUNCS[a]? = some fi ∧ v < 2^32
def sqPost (v : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (v * v % 2^32)]

theorem sq_contract {a : addr} {fi : funcinst} {x : idx} {t1 t2 : List valtype}
    (hF : FnFacts fi x [] sqBody t1 t2 []) (h1 : t1.length = 1) (h2 : t2.length = 1) (v : Nat) :
    Contract R0 a 1 1 (sqPre a fi v) (sqPost v) := by
  refine contract_of_body hF h1 h2 (.inr trivial) (fun S args h => h.2.1) ?_
  rintro S args - ⟨rfl, -, hv⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fi [i32v v] [])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw; subst hw; exact val.wf.CONST (Jeongbon.Rules.u32wf v hv))
    (by simp))
  unfold callFrame sqBody lg sqPost i32v at *
  wpe

/-- `sumsq`: `sq`를 두 번 부른다 -/
theorem sumsq_body {aSq : addr} {fiSq : funcinst} (S : store) (m : moduleinst) (p q : Nat)
    (hp : p < 2^32) (hq : q < 2^32)
    (hm : m.FUNCS[0]? = some aSq) (hfi : S.FUNCS[aSq]? = some fiSq)
    (hC : ∀ v, Contract R0 aSq 1 1 (sqPre aSq fiSq v) (sqPost v))
    (hz : state.wf (.«%;%» S ⟨[some (i32v p), some (i32v q)], m⟩)) :
    WPK R0 (fun _ l => l = [.CONST .I32 (uN.«%» ((p * p % 2^32 + q * q % 2^32) % 2^32))])
      (.«%;%» S ⟨[some (i32v p), some (i32v q)], m⟩) sumsqBody := by
  unfold sumsqBody lg sqPre sqPost i32v at *
  wpe

def fibPre (a : addr) (fi : funcinst) (v : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v v] ∧ S.FUNCS[a]? = some fi ∧ v < 2^32
def fibPost (v : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (fibN v % 2^32)]

set_option maxHeartbeats 0 in
/-- 재귀: 더 작은 인자에 대한 계약을 귀납 가정으로 쓴다 -/
theorem fib_contract {a : addr} {fi : funcinst} {x : idx} {ts t1 t2 : List valtype}
    (hF : FnFacts fi x ts fibBody t1 t2 [some (i32v 0)]) (h1 : t1.length = 1) (h2 : t2.length = 1)
    (hm : fi.MODULE.FUNCS[6]? = some a) (v : Nat) :
    Contract R0 a 1 1 (fibPre a fi v) (fibPost v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
  refine contract_of_body hF h1 h2 (.inr trivial) (fun S args h => h.2.1) ?_
  rintro S args - ⟨rfl, hfa, hv⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fi [i32v v] [some (i32v 0)])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw; subst hw; exact val.wf.CONST (Jeongbon.Rules.u32wf v hv))
    (by intro o ho w hw; simp at ho; subst ho; cases hw; exact val.wf.CONST (Jeongbon.Rules.u32wf 0 (by decide))))
  have _h : Hint 0 (fibCut S fi.MODULE v) := ⟨⟩
  unfold callFrame fibBody lg ci ls lt bt0 add fibPre fibPost i32v at *
  wpe
  all_goals wpe_vc [fibN]
end
#print axioms fib_contract
#print axioms sq_contract
#print axioms sumsq_body
end Jeongbon.Elab.Ex4
