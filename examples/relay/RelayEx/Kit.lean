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

/-- `ask`를 부른 바로 뒤 -/
def fresh (x i : Nat) (st : Bool) : SubtaskObj := { sub x i 0 st with w := {} }
def pic1 (o i : Nat) (x : SubtaskObj) : HV := { hd := upd (fun _ => none) i (some o), n := 1, ob := upd (fun _ => none) o (some (.subtask x)) }

/-- 하위 호출을 버린 뒤 -/
def pic2 (ws j : Nat) : HV := { hd := upd (fun _ => none) j (some ws), n := 1, ob := upd (fun _ => none) ws (some (.wset [] 0)) }

/-- 번호들이 바르다 -/
def Num (o i ws j : Nat) : Prop := o ≠ ws ∧ i ≠ j ∧ 0 < i ∧ i < 2 ^ 28 ∧ 0 < j ∧ j < 2 ^ 28

/-- `run(x)`가 돌고 있다 (태스크 `t`) -/
def busy (t : Nat) (w : Ph) (V : HV) : World := { w := w, V := V, nt := 1, ex := some (t + 2) }
/-- 기다리는 `run(x)` -/
def cs (t x : Nat) : CS := { task := t, ex := run, sto := (x, 0) }
def ph (t x o : Nat) (st : Bool) : Ph := if st then .asked (t + 1) x o else .called (t + 1) x
/-- 콜백을 기다리는 세상 -/
def wait (t x ws : Nat) (w : Ph) (V : HV) : World := { w := w, V := V, nt := 1, L := upd (fun _ => none) (t + 2) (some ⟨(), cs t x, .set ws⟩) }
/-- 하위 호출 `o`를 뺀 그림 -/
def picB (o i ws j : Nat) : HV := { hd := upd (upd (fun _ => none) i (some o)) j (some ws), n := 2, ob := upd (fun _ => none) ws (some (.wset [o] 1)) }
def base (t x o i ws j : Nat) (st : Bool) : World := wait t x ws (ph t x o st) (picB o i ws j)
/-- 사건이 와 있는 하위 호출 -/
def rang (x : SubtaskObj) (i : Nat) (st : SubtaskState) : SubtaskObj := { x with state := st, w := { x.w with pending := some (.subtask i) } }

def Inv (m : moduleinst) (W : World) (s : store) : Prop :=
  (W = { w := .idle } ∧ Mem m s) ∨
  ∃ t x o i ws j st s0, Num o i ws j ∧ x < 2 ^ 32 ∧ Mem m s0 ∧ Saved m i j s0 ∧ Flight prog m (base t x o i ws j st) o (sub x i ws st) [.int x] out s0 W s

theorem closed : Closed prog := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
theorem quiet0 : Quiet ({} : HV) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem pic_eq {o i ws j : Nat} (h : o ≠ ws) (x : SubtaskObj) : (picB o i ws j).setO o (some (.subtask x)) = pic o i ws j 1 x := by
  unfold HV.setO
  hv_same [pic, picB]

theorem wait_inv {m : moduleinst} {t x o i ws j : Nat} {st : Bool} {s : store} (hn : Num o i ws j) (hx : x < 2 ^ 32) (hm : Mem m s) (hs : Saved m i j s) :
    Inv m (wait t x ws (ph t x o st) (pic o i ws j 1 (sub x i ws st))) s := by
  refine .inr ⟨t, x, o, i, ws, j, st, s, hn, hx, hm, hs, ?_⟩
  have h : Flight prog m (base t x o i ws j st) o (sub x i ws st) [.int x] out s _ s := .same
  unfold base wait at h ⊢
  dsimp only at h
  rw [pic_eq hn.1] at h
  exact h

/-- 기다리는 동안 일어날 수 있는 일은 셋뿐이다 -/
theorem flight_cases (I : Impl) {m : moduleinst} {t x o i ws j : Nat} {st : Bool} {s0 s : store} {W : World} (hn : Num o i ws j) (hm : Mem m s0) (hs : Saved m i j s0)
    (h : Flight prog m (base t x o i ws j st) o (sub x i ws st) [.int x] out s0 W s) :
    (W = wait t x ws (ph t x o st) (pic o i ws j 1 (sub x i ws st)) ∧ s = s0) ∨
    (W = wait t x ws (.asked (t + 1) x o) (pic o i ws j 1 (rang (sub x i ws true) i .STARTED)) ∧ s = s0) ∨
    ∃ y, y < 2 ^ 32 ∧ W = wait t x ws (.got (t + 1) x y) (pic o i ws j 1 (rang (sub 0 i ws true) i .RETURNED)) ∧ Mem m s ∧ Saved m i j s ∧ sld32 s m x0 1048576 = y := by
  useI I, noHost
  cases h with
  | same => exact .inl ⟨by unfold base wait; dsimp only; rw [pic_eq hn.1], rfl⟩
  | started h =>
    obtain rfl : st = false := by cases st <;> first | rfl | cases h
    refine .inr (.inl ⟨?_, rfl⟩)
    unfold base wait; dsimp only; rw [pic_eq hn.1]; rfl
  | @returned rs _ hf hw hr =>
    obtain ⟨y, rfl⟩ : ∃ y, rs = [.int y] := by
      have hf : FitsL AnyH [.u32] rs := by cases st <;> exact hf
      match rs, hf with
      | [v], h => cases v <;> simp [Fits, FitsL] at h; exact ⟨_, rfl⟩
    have hf : FitsL AnyH [.u32] [.int y] := by cases st <;> exact hf
    have hw : WroteL m [.u32] out [.int y] s0 s := by cases st <;> exact hw
    obtain ⟨he, hl, -, hv⟩ := hw 1048576 rfl
    simp only [FitsL, Fits, and_true] at hf
    dsimp only [AtOne, szOne] at hv he
    refine .inr (.inr ⟨y.toNat, by omega, ?_, ⟨he.mem, hl.trans hm.2⟩, ⟨?_, ?_⟩, hv⟩)
    · unfold base wait; dsimp only; rw [pic_eq hn.1]; cases st <;> rfl
    · exact (he.ld 1048580 (by rw [hm.2]; decide) fun j _ => .inr (by omega)).trans hs.1
    · exact (he.ld 1048584 (by rw [hm.2]; decide) fun j _ => .inr (by omega)).trans hs.2

end RelayEx
