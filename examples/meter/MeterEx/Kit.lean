import MeterEx.Spec
import Jeongbon.Tool.Co

/-! # meter의 불변식 -/

namespace MeterEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib

abbrev Gh := Unit
abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []

/-- `LAST`에 지난번 답 `n`이 있다 -/
def Mem (m : moduleinst) (n : Nat) (s : store) : Prop := n < 2 ^ 32 ∧ mlen s m = 1114112 ∧ sld32 s m x0 1048576 = n

/-- 쉬는 동안의 세상 -/
def rest (n : Nat) : CW prog (WT Gh) := { w := { last := n, ph := .idle } }
def Inv (m : moduleinst) (W : CW prog (WT Gh)) (s : store) : Prop := ∃ n, W = rest n ∧ Mem m n s

theorem closed : Closed prog := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
theorem quiet0 : Quiet ({} : HV) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

end MeterEx
