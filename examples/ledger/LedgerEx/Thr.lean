import LedgerEx.Spec
import Jeongbon.Elab.Par

/-! # ledger의 락 둘: 자는 뮤텍스(0번)가 합계와 추상 상태를, 스핀 락(1번)이 부른 횟수를 지킨다 -/

namespace LedgerEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Lib Jeongbon.Elab

theorem i32_lt {n : Nat} (hn : val.wf (.CONST .I32 (uN.«%» n))) : n < 2 ^ 32 := by
  cases hn with
  | CONST h => exact num_wf_i32.1 h

/-- 뮤텍스의 위치와 지키는 영역(합계) -/
abbrev y0 : ILoc := ⟨0, 65536, 4⟩
abbrev D0 : Nat × Nat → Bool := rng 0 65548 65552
/-- 스핀 락의 위치와 지키는 영역(부른 횟수) -/
abbrev y1 : ILoc := ⟨0, 65540, 4⟩
abbrev D1 : Nat × Nat → Bool := rng 0 65544 65548

/-- 뮤텍스의 불변식: 메모리의 합계가 추상 상태다 -/
abbrev Inv0 (m : moduleinst) (a : Nat) (S : store) : Prop := sld32 S m x0 65548 = a

/-- 값이 2이면 자는 스레드가 있을 수 있다 -/
abbrev Cf (v : Nat) : Prop := v = 2

abbrev Lock0 (K : Nat → Meaning (GG Nat Unit)) (busy : Bz) (m : moduleinst) : Prop := LockAt K busy 0 y0 D0 (Inv0 m) Cf
abbrev Lock1 (K : Nat → Meaning (GG Nat Unit)) (busy : Bz) : Prop := LockAt K busy 1 y1 D1 (fun _ _ => True) (fun _ => False) false

/-- 환경 -/
abbrev Env (m : moduleinst) (Fs : List funcinst) : store → Prop := Ev m 0 131072 Fs

/-- `note`의 계약: 스핀 락과 그 영역만 건드린다 -/
def noteC (m : moduleinst) (Fs : List funcinst) (cb : Nat) : TCon ledger Unit := fun args c r S0 k =>
  args = [] ∧ c = none ∧ Rdy r y1 D1 1 cb false ∧ Env m Fs S0 ∧ ∀ S', Env m Fs S' → SameOut D1 y1 S0 S' → k none r S' []

end LedgerEx
