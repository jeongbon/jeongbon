import Jeongbon.Trusted.Abi.Protocol

/-!
# Canonical ABI 값 층 실행기와 왕복 시험 (신뢰 밖)

`Prog`를 고정 크기 메모리와 쌓기 할당기로 돌린다. 내리고(lower) 다시 들어올리면(lift)
같은 값이 나와야 한다. Python 참조와의 차등 시험(design.md 8.5)의 실행 쪽 바탕이다.
-/

namespace Jeongbon.Abi.Sim

structure St where
  mem : Array Nat
  heap : Nat := 0
  hs : HState := {}

def init (n : Nat := 4096) : St := { mem := Array.replicate n 0 }

/-- 연료 안에서 프로그램을 돌린다. `none`: 연료가 다했거나 시험기가 다루지 않는 동작.
`some (none, _)`: trap. -/
def run {α : Type} : Nat → St → Prog α → Option (Option α × St)
  | 0, _, _ => none
  | _ + 1, s, .ret a => some (some a, s)
  | _ + 1, s, .trap => some (none, s)
  | f + 1, s, .read _ p n k =>
    if p + n ≤ s.mem.size then run f s (k ((List.range n).map fun i => s.mem[p + i]!)) else none
  | f + 1, s, .write _ p bs k =>
    if p + bs.length ≤ s.mem.size then
      run f { s with mem := (List.range bs.length).foldl (fun m i => m.set! (p + i) bs[i]!) s.mem } k
    else none
  | f + 1, s, .size _ k => run f s (k s.mem.size)
  | f + 1, s, .realloc op os al ns k =>
    -- `run_tests.py`의 `Heap.realloc`과 같다
    if op ≠ 0 ∧ ns < os then run f s (k (alignTo op al)) else
    let p := alignTo s.heap al
    if p + ns > s.mem.size then some (none, s) else
    let mem := (List.range os).foldl (fun m i => m.setIfInBounds (p + i) (s.mem[op + i]?.getD 0)) s.mem
    run f { s with heap := p + ns, mem := mem } (k p)
  | f + 1, s, .get k => run f s (k s.hs)
  | f + 1, s, .put h k => run f { s with hs := h } k
  | _, _, _ => none

def cxL : Opts := { direction := .lower, deterministic := true }
def cxR : Opts := { direction := .lift, deterministic := true }

/-- 값 목록을 내리고(필요하면 메모리로 넘침) 다시 들어올린다 -/
def roundTrip (ts : List ValType) (vs : List Val) (cx : Opts := {direction := .lower}) : Option (List Val) :=
  let lo := { cx with direction := .lower, deterministic := true }
  let li := { cx with direction := .lift, deterministic := true }
  match run 100000 (init) (lowerFlatValues lo MAX_FLAT_PARAMS vs ts) with
  | some (some flat, s) =>
    match run 100000 s ((liftFlatValues li MAX_FLAT_PARAMS ts) ((flattenTypes li ts).zip flat)) with
    | some (some (r, _), _) => some r
    | _ => none
  | _ => none

/-- 메모리에 저장하고 다시 적재한다 -/
def storeLoad (t : ValType) (v : Val) (cx : Opts := {direction := .lower}) : Option Val :=
  let lo := { cx with direction := .lower, deterministic := true }
  let li := { cx with direction := .lift, deterministic := true }
  match run 100000 (init) (store lo 64 t v) with
  | some (some (), s) =>
    match run 100000 s (load li 64 t) with
    | some (some r, _) => some r
    | _ => none
  | _ => none

/-- 차등 시험: 내린 평탄 값, 할당 끝, 그 앞까지의 메모리. `some none`은 trap -/
def lowerDump (m64 : Bool) (enc : Encoding) (n : Nat) (ts : List ValType) (vs : List Val) :
    Option (Option (List Nat × Nat × List Nat)) :=
  let cx : Opts := { direction := .lower, deterministic := true, stringEncoding := enc, mem64 := m64 }
  match run 1000000 (init n) (lowerFlatValues cx MAX_FLAT_PARAMS vs ts) with
  | some (some flat, s) => some (some (flat, s.heap, (s.mem.toList.take s.heap)))
  | some (none, _) => some none
  | none => none

/-- 차등 시험: 주어진 메모리와 평탄 값에서 들어올린 값. `some none`은 trap -/
def liftDump (m64 : Bool) (enc : Encoding) (n : Nat) (mem : List Nat) (ts : List ValType) (flat : List Nat) :
    Option (Option (List Val)) :=
  let cx : Opts := { direction := .lift, deterministic := true, stringEncoding := enc, mem64 := m64 }
  let s : St := { mem := (mem ++ List.replicate (n - mem.length) 0).toArray }
  match run 1000000 s ((liftFlatValues cx MAX_FLAT_PARAMS ts) ((flattenTypes cx ts).zip flat)) with
  | some (some (r, _), _) => some (some r)
  | some (none, _) => some none
  | none => none

def u8s (s : String) : Val := .string s .UTF8 (utf8Encode s).length

deriving instance Repr for StringHint, Val

instance : BEq Val := ⟨fun a b => toString (repr a) == toString (repr b)⟩

/-! ## 시험 -/

#guard roundTrip [.u32, .s8] [.int 7, .int (-3)] == some [.int 7, .int (-3)]
#guard roundTrip [.bool, .char] [.bool true, .char 'Z'] == some [.bool true, .char 'Z']
#guard roundTrip [.string] [u8s "héllo"] == some [u8s "héllo"]
#guard roundTrip [.list .u16 none] [.list [.int 1, .int 2, .int 65535]] ==
  some [.list [.int 1, .int 2, .int 65535]]
#guard roundTrip [.f32, .f64] [.float 0x3f800000, .float 0x7ff8000000000000] ==
  some [.float 0x3f800000, .float 0x7ff8000000000000]
#guard roundTrip [.option .u64] [.variant "some" (some (.int 5))] == some [.variant "some" (some (.int 5))]
#guard roundTrip [.result (some .string) (some .u8)] [.variant "error" (some (.int 9))] ==
  some [.variant "error" (some (.int 9))]
#guard roundTrip [.record [("a", .u8), ("b", .string)]] [.record [("a", .int 1), ("b", u8s "x")]] ==
  some [.record [("a", .int 1), ("b", u8s "x")]]
#guard roundTrip [.flags ["a", "b", "c"]] [.flags [("a", true), ("b", false), ("c", true)]] ==
  some [.flags [("a", true), ("b", false), ("c", true)]]
#guard roundTrip [.own 3] [.handle 42] == some [.handle 42]
-- 평탄 인자 17개: 메모리로 넘친다
#guard roundTrip (List.replicate 17 .u32) ((List.range 17).map fun (i : Nat) => Val.int i) ==
  some ((List.range 17).map fun (i : Nat) => Val.int i)
#guard storeLoad (.tuple [.u8, .u64, .string]) (.record [("0", .int 1), ("1", .int 2), ("2", u8s "ab")]) ==
  some (.record [("0", .int 1), ("1", .int 2), ("2", u8s "ab")])
#guard storeLoad (.list (.variant [("x", none), ("y", some .f32)]) none)
    (.list [.variant "x" none, .variant "y" (some (.float 0x40000000))]) ==
  some (.list [.variant "x" none, .variant "y" (some (.float 0x40000000))])
-- 잘못된 핸들은 trap
#guard (run 1000 (init) (liftFlatValues cxR 16 [.own 0] [(.i32, 5)])).map (·.1.isNone) == some true

end Jeongbon.Abi.Sim

/-! ## ABI 기계: 성분 export 호출 하나가 코어 기록 `call`·`ret`으로 읽힌다 -/

namespace Jeongbon.Abi
open Jeongbon.Wasm

theorem Reads.silent {I m m' es cs} (h : MStep I m none none m') (r : Reads I m' es cs) : Reads I m es cs :=
  Reads.step (oe := none) (oc := none) h r
theorem Reads.core {I m m' e es cs} (h : MStep I m (some e) none m') (r : Reads I m' es cs) : Reads I m (e :: es) cs :=
  Reads.step (oe := some e) (oc := none) h r
theorem Reads.comp {I m m' c es cs} (h : MStep I m none (some c) m') (r : Reads I m' es cs) : Reads I m es (c :: cs) :=
  Reads.step (oe := none) (oc := some c) h r

def incE : Export := ⟨"inc", ⟨[.u32], [.u32], false⟩, ⟨{direction := .lift}, none, none, none⟩⟩
def incI : Iface where
  exports := fun n => if n = "inc" then some incE else none
  imports := fun _ => none

def i32v (n : Nat) : val := .CONST .I32 (.«%» n)

/-- 고를 것이 없는 조용한 걸음 하나 -/
syntax "msilent" : tactic
macro_rules
  | `(tactic| msilent) => `(tactic| (apply Reads.silent; first
      | (apply MStep.get <;> rfl) | (apply MStep.put <;> rfl) | (apply MStep.self <;> rfl)
      | (apply MStep.resume <;> rfl) | (apply MStep.block <;> rfl) | (apply MStep.goto <;> rfl)
      | (apply MStep.waitDone <;> rfl) | (apply MStep.turnDone <;> rfl) | (apply MStep.done <;> rfl)))

theorem freeTid_of {m : Mach} {n : Nat} (h : ∀ (o : Nat) (t : ThreadObj), m.hs.objs[o]? = some (Obj.thread t) → t.tid ≠ n) : m.FreeTid n := by
  intro o t ht
  simp only [HState.thread?, HState.obj] at ht
  split at ht
  · rename_i hh; cases ht; exact h o _ hh
  · cases ht

/-- 동기 export 하나: 바깥 호출 → 코어 `call` → 코어 `ret` → 바깥 반환 -/
example : Reads incI {} [.call 1 0 "inc" [i32v 5], .ret 1 [i32v 6]]
    [.call 1 "inc" [.int 5], .ret 1 [.int 6]] := by
  apply Reads.comp (MStep.start (m := {}) (ex := incE) (n := 0) (ch := []) rfl rfl rfl ⟨⟨rfl, by
    intro i h1 h2; cases i with
    | zero => exact Typed.int 5 rfl (by decide) (by decide)
    | succ i => simp [incE] at h1⟩, by simp [Val.endsList, Val.ends], by simp [Val.endsList, Val.ends]⟩ (show Mach.FreeTid {} 0 from freeTid_of (by intro o t h; cases h)))
  repeat msilent
  apply Reads.silent; apply MStep.spawn (n := 1) rfl rfl rfl rfl rfl
  · apply freeTid_of; intro o t h
    rcases o with _ | _ | _ | o <;> cases h <;> decide
  repeat msilent
  apply Reads.core; apply MStep.call (a := 2) rfl rfl rfl
  · refine ⟨rfl, ?_⟩
    show ∀ p ∈ [((CoreValType.i32, 5), i32v 5)], Carries p.1 p.2
    intro p hp; simp at hp; subst hp
    exact ⟨.CONST (uN.wf.«%» (by decide)), rfl⟩
  apply Reads.core; apply MStep.coreRet (a := 2) rfl rfl rfl rfl rfl
  repeat msilent
  apply Reads.comp; apply MStep.emit <;> rfl
  repeat msilent
  exact Reads.nil

end Jeongbon.Abi
