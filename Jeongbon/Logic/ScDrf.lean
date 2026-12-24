import Jeongbon.Trusted.Wasm.Sem

/-!
# SC-DRF 정리의 문장 (신뢰 밖, design.md 8.6)

분리 논리는 순차 일관(SC) 실행만 다룬다. 이 파일은 그 근거가 될 정리의 문장을 정한다.

- **SC 실행**: 모든 읽기의 바이트 하나하나가 나열 순서에서 그 바이트의 마지막 쓰기 값이다.
- **최소 hb** (`hbMin`): 같은 스레드의 앞뒤, 순차 일관 쓰기 → 그것을 읽은 같은 범위의 순차 일관 읽기,
  초기화 → 겹치는 모든 사건, 같은 대기 큐 사건들의 나열 순서, 외부 사건 → 뒤의 호스트 스텝.
  이것들의 전이 닫힘이다. 마지막 스텝으로 들어오는 동기 간선은 넣지 않는다(그 스텝의 레이스는 자기 동기 전에 잰다).
  SC 실행에서 공식 공리가 요구하는 hb 간선은 모두 여기 들어 있다.
- **레이스**: 서로 다른 두 스텝이 같은 영역에서 겹치고, 하나 이상이 쓰며, 둘 다 같은 범위의 순차 일관
  접근은 아니고, 어느 쪽도 경계 검사의 길이 읽기(`LenRd`)가 아니며, `hbMin`으로 어느 쪽으로도 이어지지 않는다.
- **길이 읽기**: 모든 메모리 접근은 길이를 비원자로 읽으므로, 다른 스레드의 `memory.grow`(순차 일관
  읽기-수정-쓰기)와 늘 겹친다. 길이는 늘기만 하므로 이것은 레이스로 세지 않고, SC에서도 마지막 쓰기 대신
  "`hbMin`으로 다른 쓰기에 덮이지 않은 앞선 쓰기"를 읽으면 된다. 논리는 길이의 하한만 알고 접근한다.
- **SC 앞부분**: 시작 상태에서 의미론의 스텝으로 n번 가고, 호스트 사건은 바깥이 허락하고,
  마지막 스텝을 뺀 모든 스텝이 SC이며, 대기 큐가 공식 규칙을 통과하는 목록의 앞부분인 유한 실행.
  마지막 스텝의 읽기 값은 묻지 않는다: 논리는 다음 스텝이 무엇을 읽든 그 접근 범위를 미리 소유한다. 완전한 올바른 실행(공정성, 끝맺음, 바깥의 진행 약속)을
  요구하지 않는다. 레이스가 있는 SC 앞부분이 완전한 SC 실행으로 이어지지 않을 수도 있기 때문이다.
  논리의 불변식은 모든 앞부분에서 성립하므로 이 가정은 논리가 낸다.
- **문장** (`ScDrf`): 모든 SC 앞부분에 레이스가 없으면, 모든 올바른 실행에 대해 관측(결말, hb, 비용)이 같은
  올바른 SC 실행이 있다.
-/

namespace Jeongbon.Wasm.ScDrf

open Relaxed

variable (acts : Nat → Option (Actor × WAct))

/-- 스텝 `i`가 영역 `r`의 바이트 `k`를 쓴다 -/
def WritesAt (r : Reg) (k i : Nat) : Prop :=
  ∃ e, trace acts i = some e ∧ lift r (fun a => writing a ∧ k ∈ range a) e

/-- 스텝 `j`가 스텝 `i` 앞에서 영역 `r`의 바이트 `k`를 마지막으로 쓴 스텝이다 -/
def LastWriter (r : Reg) (k i j : Nat) : Prop :=
  j < i ∧ WritesAt acts r k j ∧ ∀ j', j < j' → j' < i → ¬ WritesAt acts r k j'

/-- `hbMin`의 기본 간선 (스텝 번호 위) -/
inductive HbEdge : Nat → Nat → Prop
  /-- 같은 스레드의 앞뒤 -/
  | po {i j x y} : i < j → acts i = some x → acts j = some y → Linked x y → HbEdge i j
  /-- 순차 일관 쓰기 → 그것을 마지막 쓰기로 읽은 같은 범위의 순차 일관 읽기.
  읽기가 마지막 스텝이면 넣지 않는다: 다음 스텝의 레이스는 그 스텝 자신의 동기 전에 잰다. -/
  | sw {i j r a b} : i < j → (acts (j + 1)).isSome → actAt r ((trace acts i).getD ⟨[], 0, 0⟩) = some a →
      actAt r ((trace acts j).getD ⟨[], 0, 0⟩) = some b → writing a → reading b → sync a b →
      (∀ k ∈ range b, LastWriter acts r k j i) → HbEdge i j
  /-- 초기화 → 겹치는 사건 -/
  | init {i j r a b} : i < j → actAt r ((trace acts i).getD ⟨[], 0, 0⟩) = some a →
      ord? a = some .INIT → actAt r ((trace acts j).getD ⟨[], 0, 0⟩) = some b → overlap a b → HbEdge i j
  /-- 같은 대기 큐의 사건들은 나열 순서대로 -/
  | queue {i j r a b} : i < j → suspAt r ((trace acts i).getD ⟨[], 0, 0⟩) = some a →
      suspAt r ((trace acts j).getD ⟨[], 0, 0⟩) = some b → loc? a = loc? b → HbEdge i j
  /-- 외부 사건 → 뒤의 호스트 스텝 (외부 인과) -/
  | ext {i j x h y} : i < j → acts i = some x → acts j = some (.host h, y) → x.2.ev.isSome → HbEdge i j

/-- 최소 happens-before -/
def hbMin (i j : Nat) : Prop := Relation.TransGen (HbEdge acts) i j

/-- 경계 검사의 길이 읽기: 길이 필드(`LEN`)를 비원자로 읽는다. 길이는 늘기만 하므로,
이 읽기는 레이스에서 빼고 "hb로 덮이지 않은 쓰기를 읽는다"만 요구한다(design.md 8.6). -/
def LenRd (r : Reg) (a : Act) : Prop := r.fld = .LEN ∧ ∃ l v nt, a = .RD .UNORD l v nt

/-- 스텝 `i`의 읽기 `a`가 바이트 `k`를 스텝 `j`에서 읽어도 된다: 길이 읽기면 앞선 쓰기 가운데
`hbMin`으로 다른 쓰기에 덮이지 않은 것, 아니면 나열 순서의 마지막 쓰기 -/
def ReadsOk (r : Reg) (a : Act) (k i j : Nat) : Prop :=
  (LenRd r a → j < i ∧ WritesAt acts r k j ∧
    ∀ j', WritesAt acts r k j' → hbMin acts j j' → ¬ hbMin acts j' i) ∧
  (¬ LenRd r a → LastWriter acts r k i j)

/-- 스텝 `i`의 읽기는 바이트마다 값이 나열 순서의 마지막 쓰기에서 온다 (길이 읽기는 `ReadsOk`) -/
def ScAt (i : Nat) : Prop :=
  ∀ eR r a, trace acts i = some eR → actAt r eR = some a → reading a →
    ∀ p, p < (read a).length →
      ∃ j eW, ReadsOk acts r a (offset a + p) i j ∧ trace acts j = some eW ∧
        valueconsistent r p (offset a + p) eR eW

/-- SC: 모든 읽기가 그렇다 -/
def SC : Prop := ∀ i, ScAt acts i

/-- 스텝 `i`와 `j`가 영역 `r`에서 레이스한다 -/
def Race (r : Reg) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ eI eJ a b, trace acts i = some eI ∧ trace acts j = some eJ ∧
    actAt r eI = some a ∧ actAt r eJ = some b ∧ overlap a b ∧ (writing a ∨ writing b) ∧
    ¬ sync a b ∧ ¬ LenRd r a ∧ ¬ LenRd r b ∧ ¬ hbMin acts i j ∧ ¬ hbMin acts j i

def RaceFree : Prop := ∀ r i j, ¬ Race acts r i j

/-- 길이 `n`의 SC 앞부분 -/
structure ScPrefix (I : Impl) (m : module) (e : Env (sem I)) (cfg : Nat → Cfg) (n : Nat) : Prop where
  start : cfg 0 = Cfg.init m
  steps : ∀ i, i < n → ∃ a x, acts i = some (a, x) ∧ WStep I e.engine (cfg i) a x (cfg (i + 1))
  stop : ∀ i, n ≤ i → acts i = none
  host : ∀ i h x, acts i = some (.host h, x) →
    ∃ ev, x.ev = some ev ∧ e.world.allows ((List.range i).filterMap fun j => (acts j).bind (·.2.ev)) ev
  /-- 마지막 스텝을 뺀 모든 스텝이 SC다 (마지막 스텝은 무엇을 읽든 된다) -/
  sc : ∀ i, i + 1 < n → ScAt acts i
  /-- 대기 큐 사건들이 공식 규칙을 통과하는 목록의 앞부분이다 -/
  queues : ∀ r k, ∃ rest, suspensionsconsistentwith r k (suspensions (trace acts) r k n ++ rest) []

/-- SC-DRF 정리의 문장 -/
def ScDrf (I : Impl) (m : module) (e : Env (sem I)) : Prop :=
  (∀ acts cfg n, ScPrefix acts I m e cfg n → RaceFree acts) →
  ∀ (r : Run (sem I)) (w : Relaxed.HB), r.Valid m e w →
    ∃ (r' : Run (sem I)) (w' : Relaxed.HB), r'.Valid m e w' ∧ SC r'.act ∧ r'.obs w' = r.obs w

end Jeongbon.Wasm.ScDrf
