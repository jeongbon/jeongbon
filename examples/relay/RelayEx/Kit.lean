import RelayEx.Spec
import Jeongbon.Tool.Co

/-! # relay의 불변식 -/

namespace RelayEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

abbrev Gh := Unit
abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []
abbrev World := CW prog (WT Gh)

def Mem (m : moduleinst) (s : store) : Prop := MemOk s m x0 ∧ mlen s m = 1114112
/-- `SET`과 `SUB` -/
def Saved (m : moduleinst) (i j : Nat) (s : store) : Prop := sld32 s m x0 1048580 = j ∧ sld32 s m x0 1048584 = i

def out : Iter := [(.i32, 1048576)]
/-- `ask`의 하위 호출: 핸들 `i`, 묶음 `ws`. `st`: 바깥이 시작했는가 -/
def sub (x i ws : Nat) (st : Bool) : SubtaskObj :=
  { subNew "ask" askT lowered (if st then out else (.i32, x) :: out) with
    state := if st then .STARTED else .STARTING, progress := some i, w := { wset := some ws } }
/-- 답이 온 하위 호출 (콜백이 사건을 받은 뒤) -/
def subDone (i ws : Nat) : SubtaskObj := { sub 0 i ws true with state := .RETURNED, lenders := none }

/-- 핸들 그림: `i`는 하위 호출 `o`, `j`는 묶음 `ws` -/
def pic (o i ws j n : Nat) (x : SubtaskObj) : HV where
  hd := upd (upd (fun _ => none) i (some o)) j (some ws)
  n := 2
  ob := upd (upd (fun _ => none) o (some (.subtask x))) ws (some (.wset [o] n))

/-- 번호들이 바르다 -/
def Num (o i ws j : Nat) : Prop := o ≠ ws ∧ i ≠ j ∧ 0 < i ∧ i < 2 ^ 28 ∧ 0 < j ∧ j < 2 ^ 28

/-- `run(x)`가 돌고 있다 (태스크 `t`) -/
def busy (t : Nat) (w : Ph) (V : HV) : World := { w := w, V := V, nt := 1, ex := some (t + 2) }
/-- 기다리는 `run(x)` -/
def cs (t x : Nat) : CS := { task := t, ex := run, sto := (x, 0) }
def ph (t x o : Nat) (st : Bool) : Ph := if st then .asked (t + 1) x o else .called (t + 1) x
def base (t x o i ws j : Nat) (st : Bool) : World :=
  { w := ph t x o st, V := pic o i ws j 1 (sub x i ws st), nt := 1, L := upd (fun _ => none) (t + 2) (some ⟨(), cs t x, .set ws⟩) }

def Inv (m : moduleinst) (W : World) (s : store) : Prop :=
  (W = { w := .idle } ∧ Mem m s) ∨
  ∃ t x o i ws j st s0, Num o i ws j ∧ x < 2 ^ 32 ∧ Mem m s0 ∧ Saved m i j s0 ∧ Flight prog m (base t x o i ws j st) o (sub x i ws st) [.int x] out s0 W s

theorem closed : Closed prog := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
theorem quiet0 : Quiet ({} : HV) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

end RelayEx
