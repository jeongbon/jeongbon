import Jeongbon.Trusted.Sem

/-!
# 실행과 관측 (신뢰 대상)

design.md 3절("실행의 모양"), 5절, 8.1.
-/

namespace Jeongbon

open Classical

/-- 바깥 세계 (호스트).
- `allows h e`: 지금까지의 외부 기록 `h` 뒤에 바깥이 사건 `e`를 낼 수 있다.
- `live b`: 바깥이 지키기로 한 진행 약속(계층 붙은 호스트 의무 등)을 결말 `b`가 만족한다. -/
structure World (E : Type) where
  allows : List E → E → Prop
  live : Behavior E → Prop

/-- 대조할 때의 환경: 엔진 보장과 바깥 세계. 명세의 가정은 이것에 대한 술어다. -/
structure Env (S : Sem) where
  engine : EngineBounds
  world : World S.Ev

/-- 실행: 스텝들의 나열 (3절).
`act i`는 `i`번째 스텝의 주체와 사건이고, `none`이면 실행이 거기서 끝났다.
`cfg i`는 `i`번째 스텝 직전의 상태다. -/
structure Run (S : Sem) where
  cfg : Nat → S.Config
  act : Nat → Option (Actor × S.Act)

/-- 사건들 사이에서 가장 긴 사슬의 길이 (`span`용).
`P`를 만족하는 사건들 중, `R`로 이어지며 `s`에서 끝나는 사슬. -/
noncomputable def chainLen (P : Nat → Prop) (R : Nat → Nat → Prop) (s : Nat) : Nat :=
  if P s then
    1 + ((List.range s).attach.map fun p =>
      if R p.1 s then chainLen P R p.1 else 0).foldr max 0
  else 0
termination_by s
decreasing_by exact List.mem_range.mp p.2

namespace Run

variable {S : Sem} (r : Run S)

/-- `i`번째 스텝의 외부 사건 -/
def ext (i : Nat) : Option S.Ev :=
  (r.act i).bind fun x => S.event x.2

/-- `i`번째 스텝 전까지의 외부 기록 -/
def history (i : Nat) : List S.Ev :=
  (List.range i).filterMap r.ext

/-- `i`번째 스텝이 명령 하나의 시작이면 그 명령의 부동소수점 연산 수 -/
def tick (i : Nat) : Option Nat :=
  (r.act i).bind fun x => S.cost x.2

/-- 실행이 유한하다 -/
def Ends : Prop :=
  ∃ n, r.act n = none

/-- 엔진의 스케줄 공정성 (3절). 무한 실행에만 요구한다. -/
def Fair (eb : EngineBounds) : Prop :=
  match eb.fairness with
  | .none => True
  | .weak =>
    -- 어느 시점부터 계속 실행 가능한 스레드는 결국 스텝을 밟는다
    ∀ t i, (∀ j, i ≤ j → S.enabled eb (r.cfg j) t) →
      ∃ j x, i ≤ j ∧ r.act j = some (.thread t, x)
  | .strong =>
    -- 무한히 자주 실행 가능한 스레드는 무한히 자주 스텝을 밟는다
    ∀ t, (∀ k, ∃ j, k ≤ j ∧ S.enabled eb (r.cfg j) t) →
      ∀ i, ∃ j x, i ≤ j ∧ r.act j = some (.thread t, x)

/-- 나열이 `(hb ∪ sc)⁺`를 따른다 (3절).
선행자가 모두 앞쪽에 있으므로 메모리 공정성(선행자 유한)도 여기서 따라 나온다. -/
def Ordered (w : S.mem.Witness) : Prop :=
  ∀ i j, Relation.TransGen (fun a b => S.mem.hb r.act w a b ∨ S.mem.sc r.act w a b) i j → i < j

/-- 기록의 `k`번째 외부 사건이 있는 스텝 번호. 없으면 0 (쓰이지 않는 값). -/
noncomputable def pos (k : Nat) : Nat :=
  if h : ∃ q, (r.ext q).isSome ∧ (r.history q).length = k then choose h else 0

/-- 관측된 결말 (5절) -/
noncomputable def behavior : Behavior S.Ev :=
  if h : r.Ends then
    .finite (r.history (choose h))
  else if h' : ∃ N, ∀ i, N ≤ i → r.ext i = none then
    .silent (r.history (choose h'))
  else
    .reacts fun k => (r.ext (r.pos k)).getD default

/-- 올바른 실행. 3절과 5절의 조건을 빠짐없이 담는다. -/
structure Valid (m : S.Module) (e : Env S) (w : S.mem.Witness) : Prop where
  /-- 시작 상태 -/
  start : r.cfg 0 = S.init m
  /-- 한 번 끝나면 계속 끝 -/
  closed : ∀ i, r.act i = none → r.act (i + 1) = none
  /-- 모든 스텝은 의미론의 스텝 -/
  steps : ∀ i a x, r.act i = some (a, x) → S.step e.engine (r.cfg i) a x (r.cfg (i + 1))
  /-- 호스트의 스텝은 바깥 세계가 허락한 외부 사건 -/
  host : ∀ i h x, r.act i = some (.host h, x) →
    ∃ ev, S.event x = some ev ∧ e.world.allows (r.history i) ev
  /-- 그래프가 메모리 모델의 공리를 만족한다 -/
  consistent : S.mem.consistent r.act w
  /-- 나열이 `(hb ∪ sc)⁺`를 따른다 -/
  ordered : r.Ordered w
  /-- 종료 사건 뒤에는 아무것도 없다 -/
  terminated : ∀ i x, r.act i = some x → S.event x.2 = some .terminate → r.act (i + 1) = none
  /-- 끝나는 곳: 실행할 스텝이 없거나(모든 스레드가 끝났거나 막힘), 바로 앞이 종료 사건 -/
  finish : ∀ n, r.act n = none → (∀ k, k < n → r.act k ≠ none) →
    (∀ t, ¬ S.enabled e.engine (r.cfg n) t) ∨
    (∃ x, 0 < n ∧ r.act (n - 1) = some x ∧ S.event x.2 = some .terminate)
  /-- 무한 실행은 공정하다 -/
  fair : ¬ r.Ends → r.Fair e.engine
  /-- 바깥 세계는 자기 진행 약속을 지킨다 -/
  live : e.world.live r.behavior

/-! ## 비용 (5절): hb 구간에서 잰다 -/

/-- 스텝 `s`가 명령 하나의 시작이고, hb로 `a` 뒤, `b` 앞에 있다 -/
def Inside (w : S.mem.Witness) (a b s : Nat) : Prop :=
  (r.tick s).isSome ∧ S.mem.hb r.act w a s ∧ S.mem.hb r.act w s b

/-- 일 -/
noncomputable def work (w : S.mem.Witness) (a b : Nat) : Nat :=
  (List.range b).countP fun s => decide (r.Inside w a b s)

/-- 부동소수점 연산 수 -/
noncomputable def flops (w : S.mem.Witness) (a b : Nat) : Nat :=
  ((List.range b).map fun s => if r.Inside w a b s then (r.tick s).getD 0 else 0).foldr (· + ·) 0

/-- 경로 -/
noncomputable def span (w : S.mem.Witness) (a b : Nat) : Nat :=
  ((List.range b).map (chainLen (r.Inside w a b) (S.mem.hb r.act w))).foldr max 0

/-- 선형 메모리 페이지 수가 실행 내내 `n` 이하 -/
def PagesLE (n : Nat) : Prop :=
  ∀ i x, r.act i = some x → ∀ p, S.pages x.2 = some p → p ≤ n

/-- 실행과 증인에서 뽑은 관측. 기록의 사건 번호를 스텝 번호로 바꿔 잰다. -/
noncomputable def obs (w : S.mem.Witness) : Obs S.Ev where
  beh := r.behavior
  hb k l := S.mem.hb r.act w (r.pos k) (r.pos l)
  work k l := r.work w (r.pos k) (r.pos l)
  span k l := r.span w (r.pos k) (r.pos l)
  flops k l := r.flops w (r.pos k) (r.pos l)
  pagesLE n := r.PagesLE n

end Run

/-- 관측: 가능한 관측들의 집합 (5절) -/
abbrev Observable (S : Sem) := Obs S.Ev → Prop

/-- 모듈 `m`을 환경 `e`에서 실행할 때 가능한 관측들 -/
def observe (S : Sem) (m : S.Module) (e : Env S) : Observable S :=
  fun o => ∃ (r : Run S) (w : S.mem.Witness), r.Valid m e w ∧ r.obs w = o

end Jeongbon
