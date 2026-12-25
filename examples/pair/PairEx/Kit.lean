import PairEx.Spec
import Jeongbon.Tool.Co

/-! # pair의 불변식 -/

namespace PairEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

/-- 멈춘 스레드마다의 메모: 일꾼이 받은 수 -/
abbrev Gh := Nat
abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := (Contracts.of []).sync
abbrev World := CW prog (WT Gh)

/-- 메모리와 함수 표: 1번 칸이 일꾼(4번 함수)이다 -/
def Mem (m : moduleinst) (s : store) : Prop := (MemOk s m x0 ∧ mlen s m = 1114112) ∧ Tbl s 0 [none, some 4]
/-- 바깥에서 받은 것이 없고, 스레드는 `n`개이다 -/
def Bare (W : World) (n : Nat) : Prop := W.V = {} ∧ W.nt = n ∧ W.ex = none

/-- 기다리는 스레드와 일꾼 -/
def boss (t : Nat) : CS := { task := t, ex := run, solo := false }
def kid (t o : Nat) : CS := (boss t).kid o

/-- 태스크 `t` 말고는 모두 결과를 돌려주었다 -/
def Past (W : World) (t : Nat) : Prop := ∀ u b c, u ≠ t → W.sh u = some (b, c) → b = true

def Inv (m : moduleinst) (W : World) (s : store) : Prop :=
  Mem m s ∧
  ((W.w = .idle ∧ Bare W 0 ∧ (W.L = fun _ => none) ∧ ∀ u b c, W.sh u = some (b, c) → b = true) ∨
   -- 일꾼 `o`를 만들어 깨워 두고 멈춰 섰다. 일꾼이 깨워 줄 때까지 돌지 않는다.
   (∃ t x i o g, x < 2 ^ 32 ∧ W.w = .called (t + 1) x ∧ Bare W 2 ∧ W.sh t = some (false, false) ∧ Past W t ∧ o ≠ t + 2 ∧
      sld32 s m x0 1048580 = i ∧ W.tb i = some (t + 2) ∧ W.pk (t + 2) = some true ∧ W.pk o = some false ∧
      W.L = upd (upd (fun _ => none) (t + 2) (some ⟨g, boss t, .core⟩)) o (some ⟨x, kid t o, .thr⟩)) ∨
   -- 일꾼이 답을 두고 깨웠다
   (∃ t x g, x < 2 ^ 32 ∧ W.w = .called (t + 1) x ∧ Bare W 1 ∧ W.sh t = some (false, false) ∧ Past W t ∧ sld32 s m x0 1048576 = x * x % 2 ^ 32 ∧
      W.pk (t + 2) = some false ∧ W.L = upd (fun _ => none) (t + 2) (some ⟨g, boss t, .core⟩)))

theorem closed : Closed prog := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
theorem quiet0 : Quiet ({} : HV) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem upd_one {α : Type} {n k : Nat} {a b : α} (h : upd (fun _ => none) n (some a) k = some b) : k = n ∧ a = b := by
  by_cases e : k = n <;> simp [upd, e] at h; exact ⟨e, h⟩
theorem upd_two {α : Type} {n o k : Nat} {a b c : α} (h : upd (upd (fun _ => none) n (some a)) o (some b) k = some c) : (k = o ∧ b = c) ∨ (k = n ∧ a = c) := by
  by_cases e : k = o
  · simp [upd, e] at h; exact .inl ⟨e, h⟩
  · refine .inr (upd_one ?_); simpa [upd, e] using h

/-- 일꾼 함수의 약속 -/
def Worker (E : Env0) (K : Contracts) (I : CW E.C (WT Nat) → store → Prop) : Prop :=
  FnTy E 4 [.I32] [] ∧ ∀ t o x, x < 2 ^ 32 → ThrOk E K I 4 (.i32, x) x (kid t o)

end PairEx
