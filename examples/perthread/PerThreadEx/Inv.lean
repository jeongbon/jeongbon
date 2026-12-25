import PerThreadEx.Spec
import Jeongbon.Elab.Par
import Jeongbon.Assemble.ParMod

/-!
# 공유하는 것, 인스턴스의 구역, 시작 함수들의 계약

- 단어 0 (65552): 다음 인스턴스의 번호 `v`. 아직 주지 않은 자리(번호 `v`부터 3까지)의 칸과 지금까지 받은 표 `v-1`장을 갖는다.
  표는 모두 석 장이므로 표를 가진 인스턴스가 받는 번호는 3을 넘지 않는다.
- 단어 1 (68688): 값이 곧 추상 상태(지금까지 부른 `tick`의 수)이다.
- 단어 2 (68692): 첫 인스턴스가 데이터를 채우고 세운 깃발이고 늘 2이다.
- `Rest`: 쉬는 인스턴스가 갖는 구역. 섀도 스택과 그 위의 TLS 구역이고, TLS에 기억해 둔 답은 옳다.
-/

namespace PerThreadEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble

/-- 인스턴스마다의 표: 첫 인스턴스 말고 셋 -/
abbrev T3 := Cnt 3

abbrev y0 : ILoc := ⟨0, 65552, 4⟩
abbrev y1 : ILoc := ⟨0, 68688, 4⟩
abbrev y2 : ILoc := ⟨0, 68692, 4⟩
abbrev Ys : List (Nat × ILoc) := [(0, y0), (1, y1), (2, y2)]

/-- 번호 `v`부터 끝까지의 자리 -/
def Pl (v : Nat) : Nat × Nat → Bool := rng 0 (64528 + 1040 * max 1 v) 68688
def Ok (v : Nat) : Prop := 1 ≤ v ∧ v ≤ 4
def Tk (v : Nat) : T3 := ⟨v - 1⟩

def R1 (g : Option Nat) (v : Nat) : Prop := g = some v
def R2 (g : Option Nat) (v : Nat) : Prop := g = none ∧ v = 2

def K : Nat → Meaning (GG perthread.A T3)
  | 0 => roomK y0 Ok Pl Tk
  | 1 => wordK y1 R1
  | _ => wordK y2 R2

def busy : Bz := { b := fun _ _ => False }

theorem cell0 : RoomAt (A := perthread.A) (U := T3) K busy 0 y0 Ok Pl Tk where
  hK := rfl
  hB _ h := h
  off v k h := by
    cases e : Pl v (0, k) with
    | false => rfl
    | true => have := rng_iff.1 e; simp only [inY] at h this; omega
  mem v c h := (rng_iff.1 h).1
theorem cell1 : WordAt (A := perthread.A) (U := T3) K busy 1 y1 R1 := ⟨rfl, fun _ h => h⟩
theorem cell2 : WordAt (A := perthread.A) (U := T3) K busy 2 y2 R2 := ⟨rfl, fun _ h => h⟩

def Base (mi : moduleinst) (s : store) : Prop := Shr s 0 ∧ (smbytes s mi x0).length = 131072

/-- 구역 `[lo, tb+8)`의 칸 -/
def own (lo tb : Nat) : Perm := πD (rng 0 lo (tb + 8))

theorem own_in {lo tb k : Nat} (h1 : lo ≤ k) (h2 : k < tb + 8) : own lo tb (0, k) = some 1 := if_pos (rng_iff.2 ⟨rfl, h1, h2⟩)
theorem own_out {lo tb : Nat} {c : Nat × Nat} (h : ¬ (c.1 = 0 ∧ lo ≤ c.2 ∧ c.2 < tb + 8)) : own lo tb c = none := if_neg fun h' => h (rng_iff.1 h')
theorem own_iff {lo tb : Nat} {c : Nat × Nat} {q} (h : own lo tb c = some q) : c.1 = 0 ∧ lo ≤ c.2 ∧ c.2 < tb + 8 := by
  unfold own πD at h; split at h
  · exact rng_iff.1 ‹_›
  · cases h

/-- 스택 `[lo, tb)`, TLS `[tb, tb+8)`. 전역 변수 둘(스택 포인터, TLS의 자리)이 모두 `tb`이다. -/
structure Zone (mi : moduleinst) (s : store) (lo tb n : Nat) : Prop where
  room : lo + 32 ≤ tb
  sep : tb + 8 ≤ 65552 ∨ (65568 ≤ lo ∧ tb + 8 ≤ 68688)
  hn : n < 2 ^ 32
  sp : sgval s mi (.«%» 0) = some (i32v tb)
  tls : sgval s mi (.«%» 1) = some (i32v tb)
  w0 : sld32 s mi x0 tb = n
  w1 : sld32 s mi x0 (tb + 4) = n ^ 3 % 2 ^ 32

def Rest (mi : moduleinst) (s : store) (π : Perm) (g : T3) : Prop := g = RA.unit ∧ ∃ lo tb n, Zone mi s lo tb n ∧ π = own lo tb

/-- `.tdata`: 처음 값 (2, 8) -/
def seg : List byte := [.«%» 2, .«%» 0, .«%» 0, .«%» 0, .«%» 8, .«%» 0, .«%» 0, .«%» 0]

/-- 시작 함수들이 기대는 사실 -/
structure Env (m : moduleinst) (Fs : List funcinst) (S : store) : Prop where
  ev : Ev m 0 131072 Fs S
  seg : sdbytes S m (.«%» 0) = seg
  g1 : ∃ v, sgval S m (.«%» 1) = some (i32v v)
  g0 : ∃ v, sgval S m (.«%» 0) = some (i32v v)
  nd : m.GLOBALS.Nodup

theorem Env.virt {m : moduleinst} {Fs} {S S' : store} (h : Env m Fs S) (hV : Virt S S') (hw : store.wf S') : Env m Fs S' :=
  ⟨h.ev.virt hV hw, (sdbytes_datas (by rw [hV.pm])).trans h.seg, by rw [virt_sgval hV]; exact h.g1, by rw [virt_sgval hV]; exact h.g0, h.nd⟩

theorem Env.set {m : moduleinst} {Fs} {S : store} {ea : Nat} {bs : List byte} (h : Env m Fs S) (hw : store.wf (smemSet S m x0 ea bs)) : Env m Fs (smemSet S m x0 ea bs) :=
  h.virt (virt_smemSet h.ev.mem h.ev.sh) hw

theorem Env.glob0 {m : moduleinst} {Fs} {S S' : store} (h : Env m Fs S) (hw : store.wf S') (e1 : S'.MEMS = S.MEMS) (e2 : S'.FUNCS = S.FUNCS) (e3 : S'.DATAS = S.DATAS)
    (g1 : ∃ v, sgval S' m (.«%» 1) = some (i32v v)) (g0 : ∃ v, sgval S' m (.«%» 0) = some (i32v v)) : Env m Fs S' :=
  ⟨⟨hw, h.ev.mem, by have := h.ev.sh; unfold Shr at this ⊢; rwa [e1], by have := h.ev.len; unfold smbytes at this ⊢; rwa [e1], e2.trans h.ev.fs⟩, (sdbytes_datas e3).trans h.seg, g1, g0, h.nd⟩

abbrev Own (r : TR perthread.A T3) : Prop := ∀ k, r.π (0, k) = some 1

/-- 나중 인스턴스가 시작할 때의 자원 -/
structure New (r : TR perthread.A T3) (cb : Nat) : Prop where
  k0 : r.kn 0 = some (y0, cb)
  k2 : r.kn 2 = some (y2, cb)
  π : ∀ c, r.π c = none
  g : r.g = ⟨1⟩

abbrev Con := TCon perthread T3

/-- `__wasm_init_memory`, 첫 인스턴스 -/
def initC1 (m : moduleinst) (Fs : List funcinst) : Con := fun args c r S k => args = [] ∧ c = none ∧ Own r ∧ Env m Fs S ∧ sld32 S m x0 68692 = 0 ∧
  ∀ S', Env m Fs S' → sgval S' m (.«%» 0) = sgval S m (.«%» 0) → sgval S' m (.«%» 1) = some (i32v 65536) → sld32 S' m x0 65536 = 2 → sld32 S' m x0 65540 = 8 →
    sld32 S' m x0 65552 = 0 → sld32 S' m x0 68688 = 0 → sld32 S' m x0 68692 = 2 → k none r S' []
/-- 나중 인스턴스 -/
def initC2 (m : moduleinst) (Fs : List funcinst) (cb : Nat) : Con := fun args c r S k => args = [] ∧ c = none ∧ New r cb ∧ Env m Fs S ∧
  ∀ S', Env m Fs S' → Virt S S' → k none r S' []

/-- `thread_area`: 첫 인스턴스는 0, 나중 인스턴스는 자기 TLS의 자리 -/
def areaC1 (m : moduleinst) (Fs : List funcinst) : Con := fun args c r S k => args = [] ∧ c = none ∧ Own r ∧ Env m Fs S ∧ sld32 S m x0 65552 = 0 ∧
  (Env m Fs (smemSet S m x0 65552 (leb 4 1)) → k none r (smemSet S m x0 65552 (leb 4 1)) [i32v 0])
def areaC2 (m : moduleinst) (Fs : List funcinst) (cb : Nat) : Con := fun args c r S k => args = [] ∧ c = none ∧ New r cb ∧ Env m Fs S ∧
  ∀ S' w, 1 ≤ w → w ≤ 3 → Env m Fs S' → k none (r.room Pl w (w + 1) RA.unit) S' [i32v (65552 + 1040 * w)]

/-- `__wasm_init_tls`: 자기 자리에 처음 값을 채운다 -/
def tlsC (m : moduleinst) (Fs : List funcinst) : Con := fun args c r S k => ∃ t, args = [i32v t] ∧ c = none ∧ t + 8 ≤ 131072 ∧
  (∀ k, t ≤ k → k < t + 8 → r.π (0, k) = some 1) ∧ Env m Fs S ∧
  ∀ S', Env m Fs S' → sgval S' m (.«%» 0) = sgval S m (.«%» 0) → sgval S' m (.«%» 1) = some (i32v t) → sld32 S' m x0 t = 2 → sld32 S' m x0 (t + 4) = 8 → k none r S' []

def startC1 (m : moduleinst) (Fs : List funcinst) : Con := fun args c r S k => args = [] ∧ c = none ∧ Own r ∧ Env m Fs S ∧ sld32 S m x0 65552 = 0 ∧
  (Env m Fs (smemSet S m x0 65552 (leb 4 1)) → k none r (smemSet S m x0 65552 (leb 4 1)) [])
def startC2 (m : moduleinst) (Fs : List funcinst) (cb : Nat) : Con := fun args c r S k => args = [] ∧ c = none ∧ New r cb ∧ Env m Fs S ∧
  ∀ S' w, 1 ≤ w → w ≤ 3 → Env m Fs S' → Zone m S' (64528 + 1040 * w) (65552 + 1040 * w) 2 → k none (r.room Pl w (w + 1) RA.unit) S' []

end PerThreadEx
