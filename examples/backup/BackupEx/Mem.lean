import BackupEx.Spec
import Jeongbon.Lib.Txt
import Jeongbon.Lib.WasiSys
import Jeongbon.Tool.Fn

/-! # 모듈이 늘 지키는 것: 스택 꼭대기, 메모리 길이, 두 이름. 버퍼는 1048592부터 1024바이트다. -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Rules Jeongbon.Lib Jeongbon.Elab

def Mem (m : moduleinst) (S : store) : Prop :=
  sgval S m x0 = some (i32c 1048576) ∧ mlen S m = 1114112 ∧ txt S m 1048576 8 = ascii "note.txt" ∧ txt S m 1048584 8 = ascii "note.bak"

/-- 바로 앞의 부름이 실패했다 -/
def Bad (w : Wasi.World) : Prop := w.sys.getLast?.any Sys.bad = true

theorem bad_after {w : Wasi.World} {c : Sys} (h : c.bad = true) : Bad (w.after c) := by
  unfold Bad; rw [Jeongbon.Lib.Wasi.after_sys]; simpa using h

theorem bad_err {op : Op} {e : Nat} (h : e ≠ 0) : Sys.bad ⟨op, e, .unit⟩ = true := by
  cases op <;> simp [Sys.bad, h]

/-- `w`에서 `fd`에 `d`를 쓰기만 했다 -/
structure Wrote (fd : Nat) (d : List Nat) (w w' : Wasi.World) : Prop where
  sys : ∃ l, w'.sys = w.sys ++ l
  times : w'.times = w.times
  fds : w'.fds = w.fds
  opened : ∀ g, w'.opened g = w.opened g
  got : ∀ g, w'.got g = w.got g
  ended : ∀ g, w'.ended g = w.ended g
  put : w'.put fd = w.put fd ++ d

theorem Wrote.refl {fd : Nat} {w : Wasi.World} : Wrote fd [] w w := ⟨⟨[], by simp⟩, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, by simp⟩

theorem Wrote.step {fd c : Nat} {d x : List Nat} {w w' : Wasi.World} (h : Wrote fd d w w') : Wrote fd (d ++ x.take c) w (w'.after ⟨.write fd x, 0, .num c⟩) := by
  obtain ⟨⟨l, h1⟩, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨l ++ [_], by rw [Jeongbon.Lib.Wasi.after_sys, h1, List.append_assoc]⟩, ?_, ?_, fun g => ?_, fun g => ?_, fun g => ?_, ?_⟩
  · wasi_log; exact h2
  · rw [← h3]; simp only [World.after]; repeat' split
    all_goals rfl
  · wasi_log; exact h4 g
  · wasi_log; exact h5 g
  · wasi_log; exact h6 g
  · wasi_log; rw [h7, List.append_assoc]

/-- `w0`에서 시작해 `a`로 `note.txt`를, `b`로 `note.bak`을 열었고, 지금까지 읽은 것을 다 썼다 -/
structure Run (a b t0 : Nat) (w0 w : Wasi.World) : Prop where
  sys : ∃ l, w.sys = w0.sys ++ l ∧ ⟨openFrom, 0, .fd a⟩ ∈ l ∧ ⟨openTo, 0, .fd b⟩ ∈ l
  ne : a ≠ b
  from_ : w.opened a = some openFrom
  to_ : w.opened b = some openTo
  copy : w.put b = w.got a
  times : w.times = (1, t0) :: w0.times

theorem Run.start {a b t0 : Nat} {w : Wasi.World} (h : b ∉ ((w.after ⟨.clockTime 1 0, 0, .num t0⟩).after ⟨openFrom, 0, .fd a⟩).fds) :
    Run a b t0 w (((w.after ⟨.clockTime 1 0, 0, .num t0⟩).after ⟨openFrom, 0, .fd a⟩).after ⟨openTo, 0, .fd b⟩) := by
  have hab : a ≠ b := by
    rintro rfl
    exact h (by unfold openFrom; rw [Jeongbon.Lib.Wasi.after_fds_open]; exact List.mem_cons_self ..)
  refine ⟨⟨[⟨.clockTime 1 0, 0, .num t0⟩, ⟨openFrom, 0, .fd a⟩, ⟨openTo, 0, .fd b⟩], ?_, by simp, by simp⟩, hab, ?_, ?_, ?_, ?_⟩
  · simp only [Jeongbon.Lib.Wasi.after_sys, List.append_assoc, List.cons_append, List.nil_append]
  all_goals
    unfold openFrom openTo
    wasi_log
    try simp [hab.symm]

/-- 읽거나 다른 번호를 닫아도 연 번호는 그대로다 -/
theorem opened_read {w : Wasi.World} {a b n : Nat} {d : List Nat} {o : Op} (h : w.opened b = some o) : (w.after ⟨.read a n, 0, .bytes d⟩).opened b = some o := by
  wasi_log; exact h

theorem opened_close {w : Wasi.World} {a b : Nat} {o : Op} (h : w.opened b = some o) (hab : a ≠ b) : ((w.after ⟨.close a, 0, .unit⟩).opened b).isSome = true := by
  wasi_log; rw [if_neg hab, h]; rfl

/-- 읽었으면 세상은 그대로가 아니다 -/
theorem Wrote.moved {fd : Nat} {d : List Nat} {c : Sys} {w w' : Wasi.World} (h : Wrote fd d (w.after c) w') : w' ≠ w := by
  rintro rfl
  obtain ⟨l, hl⟩ := h.sys
  rw [Jeongbon.Lib.Wasi.after_sys] at hl
  have := congrArg List.length hl
  simp at this

theorem Run.copied {a b t0 n : Nat} {d : List Nat} {w0 w w' : Wasi.World} (h : Run a b t0 w0 w)
    (h' : Wrote b d (w.after ⟨.read a n, 0, .bytes d⟩) w') : Run a b t0 w0 w' := by
  obtain ⟨⟨l, h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨⟨l', g1⟩, g2, g3, g4, g5, g6, g7⟩ := h'
  refine ⟨⟨l ++ (⟨.read a n, 0, .bytes d⟩ :: l'), ?_, by simp [h2], by simp [h3]⟩, h4, ?_, ?_, ?_, ?_⟩
  · rw [g1, Jeongbon.Lib.Wasi.after_sys, h1]; simp
  · rw [g4]; wasi_log; exact h5
  · rw [g4]; wasi_log; exact h6
  · rw [g7, g5]; wasi_log; rw [h7]
  · rw [g2]; wasi_log; exact h8

theorem Run.last {a b t0 t1 n : Nat} {w0 w w' : Wasi.World} (h : Run a b t0 w0 w) (hn : n ≠ 0)
    (ht : ∀ q ∈ (((w.after ⟨.read a n, 0, .bytes []⟩).after ⟨.close a, 0, .unit⟩).after ⟨.close b, 0, .unit⟩).times, q.1 = 1 → q.2 ≤ t1)
    (h' : w' = (((w.after ⟨.read a n, 0, .bytes []⟩).after ⟨.close a, 0, .unit⟩).after ⟨.close b, 0, .unit⟩).after ⟨.clockTime 1 0, 0, .num t1⟩) :
    ∃ l, w'.sys = w0.sys ++ l ∧ ⟨openFrom, 0, .fd a⟩ ∈ l ∧ ⟨openTo, 0, .fd b⟩ ∈ l ∧ a ≠ b ∧ w'.ended a = true ∧ w'.put b = w'.got a ∧
      w'.times = (1, t1) :: (1, t0) :: w0.times ∧ t0 ≤ t1 := by
  obtain ⟨⟨l, h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := h
  subst h'
  refine ⟨l ++ [⟨.read a n, 0, .bytes []⟩, ⟨.close a, 0, .unit⟩, ⟨.close b, 0, .unit⟩, ⟨.clockTime 1 0, 0, .num t1⟩], ?_, List.mem_append_left _ h2, List.mem_append_left _ h3, h4, ?_, ?_, ?_, ?_⟩
  · simp only [Jeongbon.Lib.Wasi.after_sys, h1, List.append_assoc, List.cons_append, List.nil_append]
  · wasi_log; simp [hn]
  · wasi_log; simpa using h7
  · wasi_log; rw [h8]
  · refine ht (1, t0) ?_ rfl
    wasi_log; rw [h8]; exact List.mem_cons_self ..

end BackupEx
