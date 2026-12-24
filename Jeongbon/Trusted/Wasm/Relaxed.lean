/-!
# WASM threads의 relaxed 메모리 모델 (신뢰 대상, 8.3)

원천: `tools/threads/document/core/exec/relaxed.rst` (Relaxed Memory Model)와
`exec/runtime.rst`의 Time Stamps, Events 절.
공식 정의 하나를 Lean 정의 하나로, 같은 이름으로 옮긴다.

옮기면서 정한 것 (공식 문서와 다른 표기만):
- 트레이스는 `Nat → Option Event`다. 위치 순서가 전순서 `≺tot`다(공식: 리덕션 순서).
  무한 실행도 같은 모양이다 (`MemModel`의 그래프와 같다).
- 시간 표지 `time`은 `Nat`이다. 공식 문서는 모양을 정하지 않는다.
- 저장 값 `storeval`의 원소 목록 `elems`: 바이트열은 바이트들, 일반 값 하나는 원소 하나다
  (길이 필드 `LEN`의 위치 하나를 차지한다).
- `ε`(없음)는 `Option`의 `none` 또는 빈 목록이다.
- 공식 문서의 오타 세 곳은 뜻대로 옮긴다.
  - `overlap`의 `∪`는 `∩`다 (합집합이면 모든 접근이 겹친다).
  - `sclastvisible`의 결론 `evt_W^*`는 `evt_W`다 (전제가 단수 `evt_W`를 쓴다).
  - Traces 규칙의 `time(evt') ≺tot time(evt)`는 방향이 반대다. 앞선 사건이 먼저다.
- 접미 `?`가 붙은 함수 이름(`loc?`, `ord?`)은 `ε`가 될 수 있는 것이다.
-/

namespace Jeongbon.Wasm.Relaxed

/-! ## 구문 (runtime.rst: Time Stamps, Events) -/

abbrev Time := Nat

inductive Ord where
  | UNORD | SEQCST | INIT
  deriving DecidableEq, Repr

inductive Fld where
  | LEN | DATA
  deriving DecidableEq, Repr

/-- `reg ::= addr.fld` -/
structure Reg where
  addr : Nat
  fld : Fld
  deriving DecidableEq, Repr

/-- `loc ::= reg[u32]` -/
structure Loc where
  reg : Reg
  off : Nat
  deriving DecidableEq, Repr

/-- `storeval ::= val | byte*` -/
inductive StoreVal where
  | val (v : Nat)
  | bytes (bs : List Nat)
  deriving DecidableEq, Repr

def StoreVal.elems : StoreVal → List Nat
  | .val v => [v]
  | .bytes bs => bs

inductive Act where
  | RD (o : Ord) (l : Loc) (v : StoreVal) (notears : Bool)
  | WR (o : Ord) (l : Loc) (v : StoreVal) (notears : Bool)
  | RMW (l : Loc) (v1 v2 : StoreVal)
  | WAIT (l : Loc) (timeout : Int)
  | WOKEN (l : Loc)
  | TIMEOUT (l : Loc)
  | NOTIFY (l : Loc) (n k : Nat)
  | FENCE
  | SPAWN
  | HOST (h : Nat)
  deriving DecidableEq, Repr

/-- `evt ::= act* at time time` -/
structure Event where
  acts : List Act
  tp : Time
  t : Time
  deriving DecidableEq, Repr

/-! ## Preliminary Definitions -/

def time (e : Event) : Time := e.t
def time_p (e : Event) : Time := e.tp

def loc? : Act → Option Loc
  | .RD _ l _ _ | .WR _ l _ _ | .RMW l _ _ | .WAIT l _ | .WOKEN l | .TIMEOUT l
  | .NOTIFY l _ _ => some l
  | _ => none

def ord? : Act → Option Ord
  | .RD o _ _ _ | .WR o _ _ _ => some o
  | .RMW _ _ _ => some .SEQCST
  | _ => none

def read : Act → List Nat
  | .RD _ _ v _ => v.elems
  | .RMW _ v1 _ => v1.elems
  | _ => []

def write : Act → List Nat
  | .WR _ _ v _ => v.elems
  | .RMW _ _ v2 => v2.elems
  | _ => []

def reading (a : Act) : Prop := read a ≠ []
def writing (a : Act) : Prop := write a ≠ []

/-- `suspension(u32, act)`: 위치 `reg[u32]`의 대기 큐를 바꾸는 동작이면 그 동작 -/
def suspension (i : Nat) : Act → Option Act
  | a@(.WAIT l _) | a@(.WOKEN l) | a@(.TIMEOUT l) | a@(.NOTIFY l _ _) =>
    if l.off = i then some a else none
  | _ => none

def offset (a : Act) : Nat := match loc? a with
  | some l => l.off
  | none => 0

/-- `range(act) = [u32 … u32+n-1]`, `n = max(|read|, |write|)` -/
def range (a : Act) : List Nat := match loc? a with
  | some l => List.range' l.off (max (read a).length (write a).length)
  | none => []

def overlap (a1 a2 : Act) : Prop := ∃ k, k ∈ range a1 ∧ k ∈ range a2
def same (a1 a2 : Act) : Prop := range a1 = range a2

def sync (a1 a2 : Act) : Prop :=
  same a1 a2 ∧ ord? a1 = some .SEQCST ∧ ord? a2 = some .SEQCST

/-- `NOTEARS`가 없고 순서가 `UNORD`나 `INIT`인 읽기·쓰기만 찢어질 수 있다 -/
def tearfree : Act → Prop
  | .RD o _ _ nt | .WR o _ _ nt => nt = true ∨ o = .SEQCST
  | _ => True

/-! ### 사건으로 올리기 (`func_reg`)

공식 문서는 한 사건에 영역마다 동작이 하나라고 전제한다. 그런데 공식 `memory.atomic.wait` 규칙은
한 스텝에서 같은 영역에 읽기(`RD_SEQCST a.DATA[ea]`)와 대기(`WAIT a.DATA[ea]`)를 함께 낸다.
그래서 동작을 두 갈래로 나눠 찾는다: 메모리 접근(읽기·쓰기·읽기-수정-쓰기)은 `actAt`,
대기 큐 동작(`WAIT`, `WOKEN`, `TIMEOUT`, `NOTIFY`)은 `suspAt`. 공식 규칙이 내는 사건에서는
갈래마다 영역당 동작이 하나다. -/

def isQueue : Act → Bool
  | .WAIT .. | .WOKEN .. | .TIMEOUT .. | .NOTIFY .. => true
  | _ => false

/-- 사건 `evt`의 메모리 접근 가운데 위치가 영역 `reg`에 있는 것 -/
def actAt (r : Reg) (e : Event) : Option Act :=
  e.acts.find? (fun a => !isQueue a && (loc? a).map (·.reg) == some r)

/-- 사건 `evt`의 대기 큐 동작 가운데 위치가 영역 `reg`에 있는 것 -/
def suspAt (r : Reg) (e : Event) : Option Act :=
  e.acts.find? (fun a => isQueue a && (loc? a).map (·.reg) == some r)

/-- `func_reg(evt)`: 영역 `reg`의 동작이 있을 때만 정의된다 -/
def lift (r : Reg) (P : Act → Prop) (e : Event) : Prop :=
  ∃ a, actAt r e = some a ∧ P a

def lift2 (r : Reg) (P : Act → Act → Prop) (e1 e2 : Event) : Prop :=
  ∃ a1 a2, actAt r e1 = some a1 ∧ actAt r e2 = some a2 ∧ P a1 a2

/-! ## Traces -/

/-- 트레이스. `tr n`은 `n`번째 사건이다 -/
abbrev Trace := Nat → Option Event

def Trace.mem (tr : Trace) (e : Event) : Prop := ∃ n, tr n = some e

/-- `evt₁ ≺tot evt₂`: 트레이스에서 앞에 있다 -/
def prectot (tr : Trace) (e1 e2 : Event) : Prop :=
  ∃ i j, i < j ∧ tr i = some e1 ∧ tr j = some e2

/-- 앞의 `n`개 사건 -/
def Trace.prefix (tr : Trace) (n : Nat) : List Event := (List.range n).filterMap tr

/-- 시간 표지 위의 happens-before 부분 순서 (공리가 존재 양화한다) -/
structure HB where
  rel : Time → Time → Prop
  irrefl : ∀ t, ¬ rel t t
  trans : ∀ a b c, rel a b → rel b c → rel a c

/-- `evt₁ ≺hb evt₂` -/
def prechb (hb : HB) (e1 e2 : Event) : Prop := hb.rel (time e1) (time e2)

/-! ## Consistency -/

section
variable (hb : HB) (tr : Trace) (r : Reg)

/-- `writingact_reg(trace)`의 원소 -/
def writingIn (e : Event) : Prop := tr.mem e ∧ lift r writing e

/-- `readingact_reg(trace)`의 원소 -/
def readingIn (e : Event) : Prop := tr.mem e ∧ lift r reading e

/-- `trace ⊢ᵢₖ evt_R valueconsistent evt_W` -/
def valueconsistent (i k : Nat) (eR eW : Event) : Prop :=
  ∃ aR aW, actAt r eR = some aR ∧ actAt r eW = some aW ∧
    ∃ j v, (read aR)[i]? = some v ∧ (write aW)[j]? = some v ∧
      k = offset aR + i ∧ k = offset aW + j

/-- `trace ⊢ₖ evt_R hbconsistent evt_W` -/
def hbconsistent (k : Nat) (eR eW : Event) : Prop :=
  ¬ prechb hb eR eW ∧
  (lift2 r sync eW eR → prechb hb eW eR) ∧
  (∀ eW', writingIn tr r eW' → prechb hb eW eW' → prechb hb eW' eR →
    ¬ lift r (fun a => k ∈ range a) eW')

/-- `trace ⊢ evt_R sclastvisible evt_W` -/
def sclastvisible (eR eW : Event) : Prop :=
  ∀ eW', writingIn tr r eW' → prechb hb eW eR →
    (prectot tr eW eW' → prectot tr eW' eR → lift2 r sync eW eR → ¬ lift2 r sync eW' eR) ∧
    (prechb hb eW eW' → prectot tr eW' eR → ¬ lift2 r sync eW' eR) ∧
    (prectot tr eW eW' → prechb hb eW' eR → ¬ lift2 r sync eW eW')

/-- `trace ⊢ᵢ evt_R readsfrom evt_W` -/
def readsfrom (i : Nat) (eR eW : Event) : Prop :=
  eR ≠ eW ∧ writingIn tr r eW ∧
  ∃ k, valueconsistent r i k eR eW ∧ hbconsistent hb tr r k eR eW ∧
    sclastvisible hb tr r eR eW

/-- `⊢ evt_R notear evt_W*`. 집합 `{evt_W ∈ evt_W* | …}`의 크기가 1 이하 -/
def notear (eR : Event) (eWs : List Event) : Prop :=
  lift r tearfree eR →
    ∀ e1 ∈ eWs, ∀ e2 ∈ eWs,
      (lift2 r same eR e1 ∧ lift r tearfree e1) → (lift2 r same eR e2 ∧ lift r tearfree e2) →
      e1 = e2

/-- `trace ⊢ evt_R readseachfrom evt_W*` -/
def readseachfrom (eR : Event) (eWs : List Event) : Prop :=
  (∃ aR, actAt r eR = some aR ∧ eWs.length = (read aR).length) ∧
  (∀ i (h : i < eWs.length), readsfrom hb tr r i eR eWs[i]) ∧
  notear r eR eWs

/-- `⊢ᵢ trace suspensionsconsistentwith(time*)` (유한 목록 위) -/
inductive suspensionsconsistentwith (i : Nat) : List Event → List Time → Prop
  | nil (ts) : suspensionsconsistentwith i [] ts
  | wait (e : Event) (tr' : List Event) (ts : List Time) (s : Int) :
      suspAt r e = some (.WAIT ⟨r, i⟩ s) →
      suspensionsconsistentwith i tr' (time e :: ts) →
      suspensionsconsistentwith i (e :: tr') ts
  | timeout (e : Event) (tr' : List Event) (ts ts' : List Time) :
      suspAt r e = some (.TIMEOUT ⟨r, i⟩) →
      suspensionsconsistentwith i tr' (ts ++ ts') →
      suspensionsconsistentwith i (e :: tr') (ts ++ time_p e :: ts')
  | notify (eN : Event) (es tr' : List Event) (ts : List Time) (n k : Nat) :
      es.length = n →
      (∀ e ∈ es, suspAt r e = some (.WOKEN ⟨r, i⟩)) →
      suspAt r eN = some (.NOTIFY ⟨r, i⟩ n k) →
      (n < k → ts = []) →
      suspensionsconsistentwith i tr' ts →
      suspensionsconsistentwith i (eN :: es ++ tr') (ts ++ es.map time_p)

/-- `suspension*_reg(i, trace)`: 앞의 `n`개 사건 가운데 `reg[i]`의 대기 큐 사건 -/
def suspensions (i n : Nat) : List Event :=
  (tr.prefix n).filter (fun e => (suspAt r e).bind (suspension i) |>.isSome)

/-- `⊢ᵢ trace suspensionsconsistent`.
무한 트레이스에서는 규칙의 끝없는 유도가 있어야 한다. 규칙이 결정적이므로
"끝없이 많은 앞부분이 규칙을 끝까지 통과한다"와 같다. -/
def suspensionsconsistent (i : Nat) : Prop :=
  (∀ n, ∃ m, n ≤ m ∧ suspensionsconsistentwith r i (suspensions tr r i m) []) ∧
  (∀ n e e', e ∈ suspensions tr r i n → e' ∈ suspensions tr r i n →
    prectot tr e e' → prechb hb e e')

/-- `⊢_reg trace consistentwith` -/
def consistentwith : Prop :=
  (∀ i, suspensionsconsistent hb tr r i) ∧
  (∀ eR, readingIn tr r eR → ∃ eWs, readseachfrom hb tr r eR eWs) ∧
  (∀ eI e, tr.mem eI → tr.mem e → lift r (fun a => ord? a = some .INIT) eI → eI ≠ e →
    lift2 r overlap eI e → prechb hb eI e)

end

/-- `⊢ trace consistent` -/
def consistent (hb : HB) (tr : Trace) : Prop := ∀ r, consistentwith hb tr r

end Jeongbon.Wasm.Relaxed
