import Jeongbon.Check.Relaxed

/-!
# 리트머스 테스트 (8.3, 신뢰 대상 아님)

공식 threads 문서와 "Weakening WebAssembly"(OOPSLA 2019)의 예상 결과와 같은지 본다.
결과는 신뢰 정의 `consistent`에 대한 것이다 (`check_sound`, `check_complete`).
스레드의 모든 끼워 넣기를 시험하므로 "금지"는 어떤 실행 순서로도 관측되지 않는다는 뜻이다.
-/

namespace Jeongbon.Wasm.Relaxed.Litmus

/-- 두 스레드의 모든 끼워 넣기 (`f`는 걸음 수, 커널이 바로 계산하도록 구조 재귀) -/
def mergeF : Nat → List Event → List Event → List (List Event)
  | _, [], ys => [ys]
  | _, xs, [] => [xs]
  | 0, _, _ => []
  | f + 1, x :: xs, y :: ys =>
    (mergeF f xs (y :: ys)).map (x :: ·) ++ (mergeF f (x :: xs) ys).map (y :: ·)

def merge (xs ys : List Event) : List (List Event) := mergeF (xs.length + ys.length) xs ys

def merges : List (List Event) → List (List Event)
  | [] => [[]]
  | t :: ts => (merges ts).flatMap (merge t)

/-- 결과가 관측 가능하다: 어떤 끼워 넣기에서 허용된다 -/
def Observable (init : List Event) (ths : List (List Event)) : Prop :=
  ∃ l ∈ merges ths, Allowed (init ++ l)

def checkAll (init : List Event) (ths : List (List Event)) : Option Bool :=
  let rs := (merges ths).map (fun l => check (init ++ l))
  if rs.all Option.isSome then some (rs.any (· == some true)) else none

theorem checkAll_sound {init ths} (h : checkAll init ths = some true) : Observable init ths := by
  simp only [checkAll] at h
  split at h
  · simp only [Option.some.injEq, List.any_eq_true, List.mem_map, beq_iff_eq] at h
    obtain ⟨_, ⟨l, hl, rfl⟩, hc⟩ := h
    exact ⟨l, hl, check_sound _ hc⟩
  · cases h

theorem checkAll_complete {init ths} (h : checkAll init ths = some false) :
    ¬ Observable init ths := by
  simp only [checkAll] at h
  split at h
  · next hall =>
    simp only [Option.some.injEq, List.any_eq_false, List.mem_map, beq_iff_eq,
      forall_exists_index, and_imp] at h
    rintro ⟨l, hl, ha⟩
    have hs := List.all_eq_true.1 hall _ (List.mem_map.2 ⟨l, hl, rfl⟩)
    cases hc : check (init ++ l) with
    | none => rw [hc] at hs; cases hs
    | some b => cases b with
      | true => exact h _ l hl rfl hc
      | false => exact check_complete _ hc ha
  · cases h

/-! ## 사건 만들기 -/

def mem0 : Reg := ⟨0, .DATA⟩
def x : Loc := ⟨mem0, 0⟩
def y : Loc := ⟨mem0, 1⟩

def ev (a : Act) (tp t : Time) : Event := ⟨[a], tp, t⟩
/-- 1바이트 쓰기·읽기. 정렬된 1바이트 접근은 `NOTEARS`다 -/
def W (o : Ord) (l : Loc) (v : Nat) : Act := .WR o l (.bytes [v]) true
def R (o : Ord) (l : Loc) (v : Nat) : Act := .RD o l (.bytes [v]) true

/-- 메모리 생성: 두 바이트를 0으로 초기화 -/
def init : List Event := [ev (.WR .INIT x (.bytes [0, 0]) false) 0 1]

/-! ## Store Buffering: `x=1; r1=y ∥ y=1; r2=x`, 결과 `r1=r2=0` -/

def sb (o : Ord) : List (List Event) :=
  [[ev (W o x 1) 10 11, ev (R o y 0) 11 12],
   [ev (W o y 1) 20 21, ev (R o x 0) 21 22]]

/-- 비원자 SB: 관측된다 (모델이 너무 강하지 않음) -/
theorem sb_unord : Observable init (sb .UNORD) := checkAll_sound (by decide +kernel)

/-- 순차 일관 SB: 관측되지 않는다 -/
theorem sb_seqcst : ¬ Observable init (sb .SEQCST) := checkAll_complete (by decide +kernel)

/-! ## Load Buffering: `r1=x; y=1 ∥ r2=y; x=1`, 결과 `r1=r2=1` -/

def lb (o : Ord) : List (List Event) :=
  [[ev (R o x 1) 10 11, ev (W o y 1) 11 12],
   [ev (R o y 1) 20 21, ev (W o x 1) 21 22]]

theorem lb_unord : Observable init (lb .UNORD) := checkAll_sound (by decide +kernel)
theorem lb_seqcst : ¬ Observable init (lb .SEQCST) := checkAll_complete (by decide +kernel)

/-! ## Message Passing: `d=1; f=1 ∥ r1=f; r2=d`, 결과 `r1=1, r2=0` -/

def mp (o : Ord) : List (List Event) :=
  [[ev (W .UNORD x 1) 10 11, ev (W o y 1) 11 12],
   [ev (R o y 1) 20 21, ev (R .UNORD x 0) 21 22]]

/-- 깃발이 비원자면 관측된다 -/
theorem mp_unord : Observable init (mp .UNORD) := checkAll_sound (by decide +kernel)
/-- 깃발이 원자면 관측되지 않는다 -/
theorem mp_seqcst : ¬ Observable init (mp .SEQCST) := checkAll_complete (by decide +kernel)

/-! ## wait / notify -/

def q : Loc := ⟨mem0, 0⟩

/-- 기다리던 스레드를 깨운다: `wait ; woken ∥ notify(1 깨움, 최대 1)` -/
def wakeOne : List (List Event) :=
  [[ev (.WAIT q (-1)) 10 11, ev (.WOKEN q) 11 12],
   [ev (.NOTIFY q 1 1) 20 21]]

theorem wake_one : Observable [] wakeOne := checkAll_sound (by decide +kernel)

/-- 기다리는 스레드 없이 하나를 깨웠다고 할 수는 없다 -/
def wakeNone : List (List Event) :=
  [[ev (.WOKEN q) 10 12], [ev (.NOTIFY q 1 1) 20 21]]

theorem wake_none : ¬ Observable [] wakeNone := checkAll_complete (by decide +kernel)

end Jeongbon.Wasm.Relaxed.Litmus
