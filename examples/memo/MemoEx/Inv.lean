import MemoEx.Spec
import Jeongbon.Elab.Par
import Jeongbon.Assemble.ParMod

/-!
# 공유하는 것과 인스턴스의 것

- 공유 단어 0: 65536의 네 바이트. 값이 곧 추상 상태(지금까지 부른 `tick`의 수)이다.
- 공유 단어 1: 65540의 네 바이트. 첫 인스턴스가 데이터를 채우고 세운 깃발이고 늘 2이다.
- `Base`: 쉬는 인스턴스의 전역 변수. 기억해 둔 답은 옳다.
-/

namespace MemoEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble

abbrev y0 : ILoc := ⟨0, 65536, 4⟩
abbrev y1 : ILoc := ⟨0, 65540, 4⟩
abbrev Ys : List (Nat × ILoc) := [(0, y0), (1, y1)]

def R0 (g : Option Nat) (v : Nat) : Prop := g = some v
def R1 (g : Option Nat) (v : Nat) : Prop := g = none ∧ v = 2

def K : Nat → Meaning (GG memo.A Unit)
  | 0 => wordK y0 R0
  | _ => wordK y1 R1

def busy : Bz := { b := fun _ _ => False }

theorem cell0 : WordAt (A := memo.A) (U := Unit) K busy 0 y0 R0 := ⟨rfl, fun _ h => h⟩
theorem cell1 : WordAt (A := memo.A) (U := Unit) K busy 1 y1 R1 := ⟨rfl, fun _ h => h⟩

/-- 인스턴스의 전역 변수: 스택 포인터, TLS의 자리, 마지막에 물은 수, 그 답 -/
def Glob (mi : moduleinst) (s : store) : Prop :=
  ∃ sp n, n < 2 ^ 32 ∧ sgval s mi (.«%» 0) = some (i32v sp) ∧ sgval s mi (.«%» 2) = some (i32v n) ∧ sgval s mi (.«%» 3) = some (i32v (n ^ 3 % 2 ^ 32))

def Base (mi : moduleinst) (s : store) : Prop := Shr s 0 ∧ (smbytes s mi x0).length = 131072 ∧ Glob mi s

theorem Glob.virt {mi : moduleinst} {s s' : store} (h : Glob mi s) (hV : Virt s s') : Glob mi s' := by
  obtain ⟨sp, n, h⟩ := h; exact ⟨sp, n, by simpa only [virt_sgval hV] using h⟩

theorem Base.virt {mi : moduleinst} {s s' : store} (h : Base mi s) (hm : mi.MEMS[0]? = some 0) (hV : Virt s s') : Base mi s' :=
  have h1 := virt_facts hm hV h.1; ⟨h1.1, h1.2.trans h.2.1, h.2.2.virt hV⟩

end MemoEx
