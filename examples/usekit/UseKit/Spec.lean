import Jeongbon.Trusted.Wasm.Seq

/-!
# usekit의 명세 (신뢰 대상): 증명된 라이브러리 `mathkit`을 해시로 고정해 쓴다

- `gcd3(a, b, c)`: 세 수의 최대공약수.
- `lcm_gcd(a, b)`: 최소공배수와 최대공약수의 곱을 2^32로 나눈 나머지 (= a·b의 나머지).
- `tally(k, a, b)`: `k mod 16`번 칸에 두 수의 평균(버림)을 더하고 새 값을 낸다. 칸은 처음에 모두 0이고 2^32에서 돌아간다.
  힙을 쓰므로 메모리가 모자라면 trap해도 된다.
-/

namespace UseKit
open Jeongbon Jeongbon.Wasm

def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)

/-- 칸의 새 값 -/
def add (l : List Nat) (k a b : Nat) : Nat := (l.getD (k % 16) 0 + (a + b) / 2) % 2^32

/-- 맞는 결과 -/
def ok (l : List Nat) (nm : String) (args vs : List val) : Prop :=
  match nm, args with
  | "gcd3", [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c] => vs = [i32v (Nat.gcd (Nat.gcd a.1 b.1) c.1)]
  | "lcm_gcd", [.CONST .I32 a, .CONST .I32 b] => vs = [i32v (a.1 * b.1 % 2^32)]
  | "tally", [.CONST .I32 k, .CONST .I32 a, .CONST .I32 b] => vs = [i32v (add l k.1 a.1 b.1)]
  | _, _ => False

/-- 부른 뒤의 칸들 -/
def next (l : List Nat) (nm : String) (args : List val) : List Nat :=
  match nm, args with
  | "tally", [.CONST .I32 k, .CONST .I32 a, .CONST .I32 b] => l.set (k.1 % 16) (add l k.1 a.1 b.1)
  | _, _ => l

def seq : SeqSpec where
  names := ["gcd3", "lcm_gcd", "tally"]
  A := List Nat
  init := List.replicate 16 0
  ok := ok
  next l nm args _ := next l nm args
  mayTrap _ nm _ := nm = "tally"

def spec := seqSpec seq { lang := .rust "1.100.1", files := ["src/lib.rs", "Cargo.toml", "Cargo.lock"], deps := [
  { name := "mathkit", version := "0.1.0", hash := "1967ebd574060e821ad1413cb4630991e39c647dfac6fa60a3536d3dcafc3371" }] }

end UseKit
