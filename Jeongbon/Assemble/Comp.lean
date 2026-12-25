import Jeongbon.Assemble.Verify
import Jeongbon.Trusted.Abi.Comp

/-!
# 컴포넌트의 조립 (무신뢰, design.md 8.12의 3)

컴포넌트의 명세(`compSpec`)를 코어의 순차 조립(`ModProof`)으로 증명한다. 다리는 순차 명세 `coreSpec`이다:
추상 상태는 "지금까지의 기록을 ABI 기계로 읽어 이를 수 있는 상태들의 집합"이다.

모듈이 낼 것은 셋이다.
- `Contracts`: 코어 export마다의 계약(앞, 뒤). 함수 증명에서 나온다.
- `MW x s`: 읽기 상태 `x`와 저장소 `s`에서 ABI 기계를 끝까지 돌려도 명세를 어기지 않는다(코어 호출은 계약으로 넘는다).
- `Begins`: 쉬는 상태에서 허락된 성분 호출을 시작하면 `MW`가 선다. 값 변환의 규칙(`Lib/Abi.lean`)으로 증명한다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode

/-! ## 스레드 표 -/

/-- 쓰는 칸이 `used`이고 나머지 칸은 모두 빈 목록에 있다 -/
structure TOk (t : Table) (used : List (Nat × Nat)) : Prop where
  len : t.arr.length = 1 + t.free.length + used.length
  free : ∀ i ∈ t.free, t.arr[i]? = some none
  busy : ∀ p ∈ used, t.arr[p.1]? = some (some p.2)
  nodF : t.free.Nodup
  nodU : (used.map (·.1)).Nodup

theorem TOk.init : TOk {} [] := ⟨rfl, by simp, by simp, by simp, by simp⟩

theorem TOk.add {t : Table} {used : List (Nat × Nat)} (h : TOk t used) (hu : used.length < 1000) (e : Nat) :
    ∃ i t', t.add e = some (i, t') ∧ TOk t' ((i, e) :: used) := by
  unfold Table.add
  cases hf : t.free.getLast? with
  | none =>
    have h0 : t.free = [] := by simpa using hf
    have hl := h.len
    rw [h0] at hl; simp at hl
    refine ⟨_, _, by rw [if_neg (by unfold TABLE_MAX_LENGTH; omega)], ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [h0]; omega
    · simp [h0]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · have := h.busy p hp
        rw [List.getElem?_append_left]; · exact this
        exact (List.getElem?_eq_some_iff.mp this).1
    · simp [h0]
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h.nodU⟩
      obtain ⟨p, hp, e1⟩ := List.mem_map.mp hm
      have := (List.getElem?_eq_some_iff.mp (h.busy p hp)).1
      omega
  | some i =>
    have hne : t.free ≠ [] := by intro h0; simp [h0] at hf
    have hi : i = t.free.getLast hne := by rw [List.getLast?_eq_some_getLast hne] at hf; cases hf; rfl
    have hs : t.free = t.free.dropLast ++ [i] := by rw [hi]; exact (List.dropLast_concat_getLast hne).symm
    have hm : i ∈ t.free := by rw [hi]; exact List.getLast_mem hne
    have hil := (List.getElem?_eq_some_iff.mp (h.free i hm)).1
    have hnd := h.nodF
    rw [hs, List.nodup_append] at hnd
    have hd : ∀ j ∈ t.free.dropLast, j ≠ i := fun j hj => hnd.2.2 j hj i (by simp)
    refine ⟨_, _, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · have := h.len; rw [hs] at this; simp at this ⊢; omega
    · intro j hj
      rw [List.getElem?_set_ne (Ne.symm (hd j hj))]
      exact h.free j (by rw [hs]; exact List.mem_append_left _ hj)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [hil]
      · have h1 := h.busy p hp
        rw [List.getElem?_set_ne]; · exact h1
        intro e1; rw [← e1, h.free i hm] at h1; cases h1
    · exact hnd.1
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm' => ?_, h.nodU⟩
      obtain ⟨p, hp, e1⟩ := List.mem_map.mp hm'
      have h1 := h.busy p hp
      rw [e1, h.free i hm] at h1; cases h1

theorem TOk.remove {t : Table} {used : List (Nat × Nat)} {i e : Nat} (h : TOk t ((i, e) :: used)) :
    ∃ t', t.remove i = some (e, t') ∧ TOk t' used := by
  have h1 := h.busy (i, e) (by simp)
  have hil := (List.getElem?_eq_some_iff.mp h1).1
  have hnu := h.nodU
  simp only [List.map_cons, List.nodup_cons] at hnu
  refine ⟨_, by unfold Table.remove Table.get; rw [h1]; rfl, ⟨?_, ?_, ?_, ?_, hnu.2⟩⟩
  · have := h.len; simp at this ⊢; omega
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · by_cases e1 : i = j
      · subst e1; simp [hil]
      · rw [List.getElem?_set_ne e1]; exact h.free j hj
    · obtain rfl := List.mem_singleton.mp hj; simp [hil]
  · intro p hp
    rw [List.getElem?_set_ne]; · exact h.busy p (by simp [hp])
    intro e1; exact hnu.1 (List.mem_map.mpr ⟨p, hp, e1.symm⟩)
  · rw [List.nodup_append]
    refine ⟨h.nodF, by simp, fun a ha b hb e1 => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    subst e1; rw [h.free a ha] at h1; cases h1

/-- 코어 export의 계약. `pre`의 `Prop` 인자는 trap이 허락되는가이다. -/
structure Contracts where
  names : List String
  pre : String → Prop → store → List val → Prop
  post : String → store → List val → store → List val → Prop
  num : ∀ {nm s args s' vs}, post nm s args s' vs → (coreResults vs).isSome
  /-- 동기 export도 자기 스레드를 기다린다. 이때는 아무도 돌 수 없는 때의 의무(`Stuck`)를 함께 진다. -/
  syn : Prop := False

section
variable (C : CompSpec) (K : Contracts)

def trapOk : Ph C.A → Prop
  | .busy _ nm args a => C.mayTrap a nm args
  | _ => False

/-- 기다리는 스레드도, 스트림이나 import의 흔적도 없다 -/
def Calm (hs : HState) : Prop := ∀ o x, hs.obj o = some x →
  match x with
  | .task _ => True
  | .thread t => t.ready = none
  | _ => False

structure Idle (m : Mach) : Prop where
  dead : m.dead = false
  active : m.active = none
  calm : Calm m.hs
  tab : TOk m.hs.threads []
  fr : ∀ o, m.hs.objs.length ≤ o → m.slot o = {}

/-- 코어 호출의 응답을 기다린다 -/
def Waiting (m : Mach) : Prop :=
  m.dead = false ∧ ∃ a fr rest, m.active = some a ∧ (m.slot a).prog = none ∧ (m.slot a).stack = fr :: rest

/-- 곧 trap한다 -/
def Failing (m : Mach) : Prop := m.dead = false ∧ ∃ a c, m.active = some a ∧ (m.slot a).prog = some (.trap, c)

/-- 읽기의 WP: 쉬는 상태(`J0`)에 이를 때까지 명세를 어기지 않는다 -/
inductive MW (J0 : C.A → store → Prop) : C.Rd → store → Prop
  | idle {m : Mach} {a : C.A} {s : store} : Idle m → J0 a s → MW J0 ⟨.idle a, m⟩ s
  /-- 허락된 trap으로 끝났다 -/
  | over {m : Mach} {s : store} : m.dead = true → MW J0 ⟨.over, m⟩ s
  | go {x : C.Rd} {s : store} : x.m.dead = false → x.m.active ≠ none → x.q ≠ .bad → x.q ≠ .fresh → x.q ≠ .boot →
      (∀ y, C.CStep x none y → MW J0 y s) →
      (∀ e y, C.CStep x (some e) y → e = .terminate ∨ e = .instantiated ∨ (∃ k, e = .instantiateFailed k) ∨ (∃ t acc, e = .access t acc) ∨ ∃ t i nm args, e = .call t i nm args) →
      (∀ t acc y s', C.CStep x (some (.access t acc)) y → HostAccess s acc s' → MW J0 y s') →
      (∀ t i nm args y, C.CStep x (some (.call t i nm args)) y → nm ∈ K.names ∧ K.pre nm (trapOk C x.q) s args ∧ Waiting y.m) →
      (∀ t i nm args y t' k z, C.CStep x (some (.call t i nm args)) y → C.CStep y (some (.trap t' k)) z → Failing z.m) →
      (∀ t i nm args y t' vs z s', C.CStep x (some (.call t i nm args)) y → K.post nm s args s' vs → C.CStep y (some (.ret t' vs)) z → MW J0 z s') →
      MW J0 x s

/-- 쉬는 상태에서 성분 호출을 시작할 수 있다 -/
def Begins (J0 : C.A → store → Prop) : Prop :=
  ∀ a m s y, Idle m → J0 a s → (∃ c nm args, y.q = .busy c nm args a) → C.CStep ⟨.idle a, m⟩ none y → MW C K J0 y s

/-- 다리: 읽기의 집합을 상태로 하는 코어 명세 -/
def coreSpec : SeqSpec where
  names := K.names
  A := C.Rd → Prop
  init := fun x => C.Run C.start [.instantiate [], .instantiated] x
  req a nm args := ∃ r x t i y, a r ∧ C.Run r [] x ∧ C.CStep x (some (.call t i nm args)) y
  ok _ _ _ vs := (coreResults vs).isSome
  next a nm args vs := fun z => ∃ x t i t', a x ∧ C.Run x [.call t i nm args, .ret t' vs] z
  mayTrap a nm args := ∀ r x t i y, a r → C.Run r [] x → C.CStep x (some (.call t i nm args)) y →
    trapOk C x.q ∧ ∀ t' k z, C.CStep y (some (.trap t' k)) z → Failing z.m
  depth := C.depth
  reqAcc a x := ∃ r r' t y, a r ∧ C.Run r [] r' ∧ C.CStep r' (some (.access t x)) y
  nextAcc a x := fun z => ∃ r t, a r ∧ C.Run r [.access t x] z

end

section
variable {C : CompSpec} {K : Contracts} {J0 : C.A → store → Prop}

/-! ## 읽기 -/

theorem run_append {x y z : C.Rd} {h g : List Ev} (h1 : C.Run x h y) (h2 : C.Run y g z) : C.Run x (h ++ g) z := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ hs ih => rw [← List.append_assoc]; exact .snoc ih hs

theorem run_one {x y : C.Rd} {oe : Option Ev} (h : C.CStep x oe y) : C.Run x oe.toList y := by
  simpa using CompSpec.Run.snoc (.nil x) h

/-- 마지막 사건을 떼어 낸다 -/
theorem run_snoc_inv {x z : C.Rd} {h : List Ev} {e : Ev} (hr : C.Run x (h ++ [e]) z) :
    ∃ y w, C.Run x h y ∧ C.CStep y (some e) w ∧ C.Run w [] z := by
  generalize hg : h ++ [e] = g at hr
  induction hr with
  | nil => simp at hg
  | @snoc y z g oe h1 hs ih =>
    cases oe with
    | none =>
      obtain ⟨y', w, h2, h3, h4⟩ := ih (by simpa using hg)
      exact ⟨y', w, h2, h3, by simpa using CompSpec.Run.snoc h4 hs⟩
    | some e' =>
      simp only [Option.toList] at hg
      obtain ⟨rfl, e1⟩ := List.append_inj' hg rfl
      cases e1
      exact ⟨y, z, h1, hs, .nil _⟩

theorem run_cons_inv {x z : C.Rd} {h : List Ev} {e : Ev} (hr : C.Run x (e :: h) z) :
    ∃ y w, C.Run x [] y ∧ C.CStep y (some e) w ∧ C.Run w h z := by
  generalize hg : e :: h = g at hr
  induction hr generalizing h with
  | nil => simp at hg
  | @snoc y z g oe h1 hs ih =>
    cases oe with
    | none =>
      obtain ⟨y', w, h2, h3, h4⟩ := ih (h := h) (by simpa using hg)
      exact ⟨y', w, h2, h3, by simpa using CompSpec.Run.snoc h4 hs⟩
    | some e' =>
      simp only [Option.toList] at hg
      cases g with
      | nil => simp at hg; obtain ⟨rfl, rfl⟩ := hg; exact ⟨y, z, h1, hs, .nil _⟩
      | cons e2 g =>
        simp only [List.cons_append, List.cons.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        obtain ⟨y', w, h2, h3, h4⟩ := ih rfl
        exact ⟨y', w, h2, h3, .snoc h4 hs⟩

theorem sil_ind {P : C.Rd → Prop} (hP : ∀ x y, P x → C.CStep x none y → P y) {x y : C.Rd} (hr : C.Run x [] y) (hx : P x) : P y := by
  generalize hg : ([] : List Ev) = g at hr
  induction hr with
  | nil => exact hx
  | @snoc y z g oe h1 hs ih =>
    cases oe with
    | none => exact hP _ _ (ih (by simpa using hg)) hs
    | some e => simp at hg

/-! ## 기계의 걸음 -/

theorem step_ne_fresh {q : Ph C.A} (h : q ≠ .fresh) (e : CEvent) : C.step q e ≠ .fresh := by
  cases q <;> cases e <;> simp_all [CompSpec.step] <;> split <;> simp

theorem cstep_ne_fresh {x y : C.Rd} {oe : Option Ev} (hs : C.CStep x oe y) (h : x.q ≠ .fresh) : y.q ≠ .fresh := by
  obtain ⟨oc, -, -, hq⟩ := hs
  rw [hq]; cases oc with
  | none => exact h
  | some e => exact step_ne_fresh h e

theorem calm_ready {hs : HState} (h : Calm hs) (th : Nat) : hs.threadReady th = false := by
  unfold HState.threadReady HState.thread?
  cases ho : hs.obj th with
  | none => rfl
  | some x =>
    have := h th x ho
    cases x <;> simp_all

/-- 사건이 있어도 상태가 그대로인 걸음 -/
def Same (x y : C.Rd) (e : Ev) : Prop := y = x ∧ (e = .terminate ∨ (e = .instantiated ∧ x.q ≠ .boot))

theorem idle_step {x y : C.Rd} {oe : Option Ev} (hi : Idle x.m) (hs : C.CStep x oe y) :
    (oe = none ∧ ∃ a c nm args, x.q = .idle a ∧ y.q = .busy c nm args a) ∨
    (∃ e, oe = some e ∧ Same x y e) ∨
    (oe = some (.instantiate []) ∧ x.q = .fresh ∧ y = ⟨.boot, x.m⟩) ∨
    (oe = some .instantiated ∧ x.q = .boot ∧ y = ⟨.idle C.init, x.m⟩) ∨
    (∃ k, oe = some (.instantiateFailed k)) := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq⟩ := hs
  obtain ⟨h1, h2, h3, -, -⟩ := hi
  have hr := calm_ready h3
  generalize hmx : x.m = m at *
  generalize hmy : y.m = m' at *
  cases hm
  all_goals first
    | (simp only [h2] at *; simp at *; done)
    | exact ha.elim
    | skip
  case tick => simp_all
  case importStart hh _ _ => have := h3 _ _ hh; simp at this
  case outsideEvent hh _ _ _ _ => have := h3 _ _ hh; simp at this
  case start =>
    left
    refine ⟨rfl, ?_⟩
    obtain ⟨-, ha⟩ := ha
    cases hx : x.q <;> simp only [hx] at ha hq
    exact ⟨_, _, _, _, rfl, hq⟩
  case instantiate xs =>
    obtain rfl := hxs xs rfl
    right; right; left
    cases hx : x.q <;> simp only [hx] at ha hq
    exact ⟨rfl, rfl, by cases y; simp_all [CompSpec.step]⟩
  case instantiated =>
    cases hx : x.q <;> simp only [hx] at hq
    case boot => right; right; right; left; exact ⟨rfl, rfl, by cases y; simp_all [CompSpec.step]⟩
    all_goals right; left; refine ⟨_, rfl, ?_, .inr ⟨rfl, by simp [hx]⟩⟩; cases x; cases y; simp_all [CompSpec.step]
  case outsideCopy hh _ _ _ _ _ => have := h3 _ _ hh; simp at this
  case terminate => right; left; refine ⟨_, rfl, ?_, .inl rfl⟩; cases x; cases y; simp_all [CompSpec.step]

/-- 응답을 기다리는 동안 읽히는 사건 -/
theorem wait_step {x y : C.Rd} {oe : Option Ev} (hw : Waiting x.m) (hf : x.q ≠ .fresh) (hb : x.q ≠ .boot) (hs : C.CStep x oe y) :
    (∃ e, oe = some e ∧ Same x y e) ∨ (∃ t vs, oe = some (.ret t vs)) ∨ (∃ t k, oe = some (.trap t k)) ∨
    (∃ t a b, oe = some (.exn t a b)) ∨ (∃ t a b, oe = some (.importCall t a b)) ∨ (∃ k, oe = some (.instantiateFailed k)) := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq⟩ := hs
  obtain ⟨h1, a, fr, rest, h2, h3, h4⟩ := hw
  have ho : x.m.outside = none := by simp [Mach.outside, h2, h3]
  generalize hmx : x.m = m at *
  generalize hmy : y.m = m' at *
  cases hm
  all_goals first
    | exact ha.elim
    | (exfalso; have e := ‹m.outside = some _›; rw [ho] at e; cases e)
    | (exfalso; have e := ‹m.active = some _›; rw [h2] at e; cases e; simp only [h3] at *; simp at *; done)
    | (exfalso; simp only [h2] at *; simp at *; done)
    | skip
  case coreFail hh => rcases hh with ⟨k, rfl⟩ | ⟨a, b, rfl⟩ <;> simp
  case instantiate xs =>
    cases hx : x.q <;> simp only [hx] at ha hf; exact absurd rfl hf
  case instantiated =>
    left; refine ⟨_, rfl, ?_, .inr ⟨rfl, hb⟩⟩
    cases x; cases y; rename_i q _ _ _; cases q <;> simp_all [CompSpec.step]
  case terminate => left; refine ⟨_, rfl, ?_, .inl rfl⟩; cases x; cases y; simp_all [CompSpec.step]
  all_goals simp

/-- 지금 도는 코어 스레드가 `t`이다 -/
def RunsAt (m : Mach) (t : Nat) : Prop := ∃ a, m.active = some a ∧ m.tid a = t

/-- 응답 사건은 언제나 읽힌다 -/
theorem wait_ret {x : C.Rd} (hw : Waiting x.m) {t : Nat} (ht : RunsAt x.m t) {vs : List val} (hv : (coreResults vs).isSome) :
    ∃ y, C.CStep x (some (.ret t vs)) y := by
  obtain ⟨h1, a, fr, rest, h2, h3, h4⟩ := hw
  obtain ⟨a', h5, rfl⟩ := ht
  rw [h2] at h5; cases h5
  obtain ⟨rs, hr⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨⟨x.q, _⟩, none, MStep.coreRet h1 h2 h3 h4 hr, ⟨by simp, trivial⟩, rfl⟩

theorem wait_trap {x : C.Rd} (hw : Waiting x.m) {t : Nat} (ht : RunsAt x.m t) (k : Unit) :
    ∃ y, C.CStep x (some (.trap t k)) y := by
  obtain ⟨h1, a, fr, rest, h2, h3, h4⟩ := hw
  obtain ⟨a', h5, rfl⟩ := ht
  rw [h2] at h5; cases h5
  exact ⟨⟨x.q, _⟩, none, MStep.coreFail h1 h2 h3 h4 (.inl ⟨k, rfl⟩), ⟨by simp, trivial⟩, rfl⟩

theorem ret_tid {x y : C.Rd} {t t' : Nat} {vs : List val} (ht : RunsAt x.m t) (hs : C.CStep x (some (.ret t' vs)) y) :
    t' = t ∧ y.q = x.q := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some (Event.ret t' vs) = oe at hm
  obtain ⟨a', h5, rfl⟩ := ht
  cases hm <;> first | (cases he; done) | skip
  case coreRet h _ _ _ => cases he; rw [h5] at h; cases h; exact ⟨rfl, hq⟩
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem trap_tid {x y : C.Rd} {t t' : Nat} {k : Unit} (ht : RunsAt x.m t) (hs : C.CStep x (some (.trap t' k)) y) :
    t' = t ∧ y.q = x.q := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some (Event.trap t' k) = oe at hm
  obtain ⟨a', h5, rfl⟩ := ht
  cases hm <;> first | (cases he; done) | skip
  case coreFail h _ _ hh =>
    rw [h5] at h; cases h
    rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> subst h <;> cases he
    exact ⟨rfl, hq⟩

theorem term_same {x y : C.Rd} (hs : C.CStep x (some .terminate) y) : y = x := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some Event.terminate = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  case terminate => cases x; cases y; simp_all [CompSpec.step]

theorem inst_same {x y : C.Rd} (hs : C.CStep x (some .instantiated) y) (hb : x.q ≠ .boot) : y = x := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some Event.instantiated = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  case instantiated => cases x; cases y; rename_i q _ _ _; cases q <;> simp_all [CompSpec.step]

/-- 언제나 읽히는 사건 -/
theorem read_inst (x : C.Rd) : ∃ y, C.CStep x (some .instantiated) y :=
  ⟨⟨C.step x.q .instantiated, x.m⟩, _, MStep.instantiated, ⟨by simp, trivial⟩, rfl⟩

/-- 코어 호출을 읽은 뒤 -/
theorem call_out {x y : C.Rd} {t i : Nat} {nm : String} {args : List val} (hs : C.CStep x (some (.call t i nm args)) y) :
    y.q = x.q ∧ Waiting y.m ∧ RunsAt y.m t := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some (Event.call t i nm args) = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case call h1 h2 h3 h4 =>
    cases he
    refine ⟨hq, ?_, ?_⟩
    · exact ⟨h1, _, _, _, h2, by simp [Mach.setSlot], by simp [Mach.setSlot]; exact ⟨rfl, rfl⟩⟩
    · exact ⟨_, h2, rfl⟩
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- ABI 기계가 읽는 접근: 읽기만 하거나 비공유 메모리 쓰기 -/
theorem acc_kind {x y : C.Rd} {t : Nat} {acc : Access} (hs : C.CStep x (some (.access t acc)) y) :
    (∃ a i bs, acc = .memWrite a i bs false) ∨ ∀ s s', HostAccess s acc s' → s' = s := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some (Event.access t acc) = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case write => cases he; exact .inl ⟨_, _, _, rfl⟩
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  all_goals (cases he; exact .inr fun s s' h => h.1)

theorem sil_same {x y : C.Rd} (hw : Waiting x.m) (hf : x.q ≠ .fresh) (hb : x.q ≠ .boot) (h : C.Run x [] y) : y = x := by
  refine sil_ind (P := fun z => z = x) ?_ h rfl
  rintro u v rfl hs
  rcases wait_step hw hf hb hs with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

/-! ## WP의 보존 -/

theorem over_step {x y : C.Rd} {oe : Option Ev} (hd : x.m.dead = true) (hf : x.q ≠ .fresh) (hs : C.CStep x oe y) :
    oe = some .terminate ∨ oe = some .instantiated ∨ ∃ k, oe = some (.instantiateFailed k) := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq⟩ := hs
  generalize hmy : y.m = m' at *
  cases hm
  all_goals first
    | (exfalso; have e := ‹x.m.dead = false›; rw [hd] at e; cases e; done)
    | skip
  case instantiate => exfalso; revert ha hf; cases x.q <;> simp
  all_goals simp

theorem MW.q {x : C.Rd} {s : store} (h : MW C K J0 x s) : x.q ≠ .bad ∧ x.q ≠ .fresh ∧ x.q ≠ .boot := by
  cases h with
  | idle => simp
  | over => simp
  | go _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem MW.sil1 (hB : Begins C K J0) {x y : C.Rd} {s : store} (h : MW C K J0 x s) (hs : C.CStep x none y) : MW C K J0 y s := by
  cases h with
  | go _ _ _ _ _ h1 => exact h1 _ hs
  | @idle m a s hi hj =>
    rcases idle_step hi hs with ⟨-, a', c, nm, args, e1, e2⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · cases e1; exact hB _ _ _ _ hi hj ⟨c, nm, args, e2⟩ hs
    all_goals cases h
  | over hd => rcases over_step hd (by simp) hs with h | h | ⟨_, h⟩ <;> cases h

theorem MW.sil (hB : Begins C K J0) {x y : C.Rd} {s : store} (h : MW C K J0 x s) (hs : C.Run x [] y) : MW C K J0 y s :=
  sil_ind (P := fun z => MW C K J0 z s) (fun _ _ h hs => h.sil1 hB hs) hs h

/-- 사건이 있는 걸음은 도는 중에만 있다 -/
theorem MW.go' {x y : C.Rd} {s : store} (h : MW C K J0 x s) {e : Ev} (hs : C.CStep x (some e) y) :
    e = .terminate ∨ e = .instantiated ∨ (∃ k, e = .instantiateFailed k) ∨ (∃ t acc, e = .access t acc) ∨ ∃ t i nm args, e = .call t i nm args := by
  cases h with
  | go _ _ _ _ _ _ h1 => exact h1 _ _ hs
  | @idle m a s hi hj =>
    rcases idle_step hi hs with ⟨h, _⟩ | ⟨_, h, -, h1⟩ | ⟨h, h1, _⟩ | ⟨h, h1, _⟩ | ⟨k, h⟩
    · cases h
    · cases h; rcases h1 with h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1.1)
    · cases h1
    · cases h1
    · cases h; exact .inr (.inr (.inl ⟨_, rfl⟩))
  | over hd => rcases over_step hd (by simp) hs with h | h | ⟨_, h⟩ <;> cases h <;> simp

theorem MW.access {x y : C.Rd} {s s' : store} (h : MW C K J0 x s) {t : Nat} {acc : Access} (hs : C.CStep x (some (.access t acc)) y)
    (ha : HostAccess s acc s') : MW C K J0 y s' := by
  cases h with
  | go _ _ _ _ _ _ _ h1 => exact h1 _ _ _ _ hs ha
  | @idle m a s hi hj =>
    rcases idle_step hi hs with ⟨h, _⟩ | ⟨_, h, -, h1⟩ | ⟨h, h1, _⟩ | ⟨h, h1, _⟩ | ⟨k, h⟩ <;> cases h
    simp at h1
  | over hd => rcases over_step hd (by simp) hs with h | h | ⟨_, h⟩ <;> cases h

theorem MW.call {x y : C.Rd} {s : store} (h : MW C K J0 x s) {t i : Nat} {nm : String} {args : List val} (hs : C.CStep x (some (.call t i nm args)) y) :
    nm ∈ K.names ∧ K.pre nm (trapOk C x.q) s args ∧ Waiting y.m ∧ (∀ t' k z, C.CStep y (some (.trap t' k)) z → Failing z.m) ∧
      ∀ t' vs z s', K.post nm s args s' vs → C.CStep y (some (.ret t' vs)) z → MW C K J0 z s' := by
  cases h with
  | go _ _ _ _ _ _ _ _ h1 h2 h3 =>
    obtain ⟨g1, g2, g3⟩ := h1 _ _ _ _ _ hs
    exact ⟨g1, g2, g3, fun t' k z hz => h2 _ _ _ _ _ _ _ _ hs hz, fun t' vs z s' hp hz => h3 _ _ _ _ _ _ _ _ _ hs hp hz⟩
  | @idle m a s hi hj =>
    rcases idle_step hi hs with ⟨h, _⟩ | ⟨_, h, -, h1⟩ | ⟨h, h1, _⟩ | ⟨h, h1, _⟩ | ⟨k, h⟩ <;> cases h
    simp at h1
  | over hd => rcases over_step hd (by simp) hs with h | h | ⟨_, h⟩ <;> cases h

/-! ## 다리의 불변식 -/

def coreJ (C : CompSpec) (K : Contracts) (J0 : C.A → store → Prop) (a : (coreSpec C K).A) (s : store) : Prop := ∀ x, a x → MW C K J0 x s

theorem init_boot (d : Bool) : Idle (initMach d) :=
  ⟨rfl, rfl, fun o x h => by simp [initMach, HState.obj] at h, .init, fun _ _ => rfl⟩

theorem fresh_sil {x : C.Rd} (h : C.Run C.start [] x) : x = C.start := by
  refine sil_ind (P := fun z => z = C.start) ?_ h rfl
  rintro u v rfl hs
  rcases idle_step (init_boot _) hs with ⟨-, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

theorem boot_sil {x : C.Rd} (h : C.Run ⟨.boot, initMach C.deterministic⟩ [] x) : x = ⟨.boot, initMach C.deterministic⟩ := by
  refine sil_ind (P := fun z => z = ⟨.boot, initMach C.deterministic⟩) ?_ h rfl
  rintro u v rfl hs
  rcases idle_step (init_boot _) hs with ⟨-, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

theorem coreJ_init (hB : Begins C K J0) {s : store} (hJ : J0 C.init s) : coreJ C K J0 (coreSpec C K).init s := by
  intro x hx
  obtain ⟨y, w, h1, h2, h3⟩ := run_cons_inv hx
  obtain rfl := fresh_sil h1
  obtain ⟨y', w', h4, h5, h6⟩ := run_cons_inv h3
  rcases idle_step (init_boot _) h2 with ⟨h, _⟩ | ⟨_, h, -, h'⟩ | ⟨-, -, rfl⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · cases h
  · cases h; simp at h'
  · obtain rfl := boot_sil h4
    rcases idle_step (init_boot _) h5 with ⟨h, _⟩ | ⟨_, h, -, h'⟩ | ⟨h, _⟩ | ⟨-, -, rfl⟩ | ⟨_, h⟩
    · cases h
    · cases h; rcases h' with h' | ⟨-, h'⟩
      · cases h'
      · exact absurd rfl h'
    · cases h
    · exact (MW.idle (init_boot _) hJ).sil hB h6
    · cases h
  · cases h
  · cases h

theorem coreJ_next (hB : Begins C K J0) {a : (coreSpec C K).A} {s s' : store} (hJ : coreJ C K J0 a s) {nm : String} {args vs : List val}
    (hp : K.post nm s args s' vs) : coreJ C K J0 ((coreSpec C K).next a nm args vs) s' := by
  rintro z ⟨x, t, i, t', hx, hr⟩
  obtain ⟨x1, y, h1, h2, h3⟩ := run_cons_inv hr
  obtain ⟨y1, z1, h4, h5, h6⟩ := run_cons_inv h3
  have hw := (hJ x hx).sil hB h1
  obtain ⟨-, -, g1, -, g2⟩ := hw.call h2
  have hq := (call_out h2).1
  obtain rfl := sil_same g1 (by rw [hq]; exact hw.q.2.1) (by rw [hq]; exact hw.q.2.2) h4
  exact (g2 _ _ _ _ hp h5).sil hB h6

theorem coreJ_acc (hB : Begins C K J0) {a : (coreSpec C K).A} {s s' : store} (hJ : coreJ C K J0 a s) {acc : Access}
    (hp : HostAccess s acc s') : coreJ C K J0 ((coreSpec C K).nextAcc a acc) s' := by
  rintro z ⟨x, t, hx, hr⟩
  obtain ⟨x1, y, h1, h2, h3⟩ := run_cons_inv hr
  exact (((hJ x hx).sil hB h1).access h2 hp).sil hB h3

/-! ## trap 뒤 -/

/-- 허락된 trap으로 끝나 가거나 끝났다 -/
def Dying (x : C.Rd) : Prop := (Failing x.m ∧ trapOk C x.q) ∨ (x.m.dead = true ∧ x.q = .over)

theorem trapOk_busy {q : Ph C.A} (h : trapOk C q) : ∃ c nm args a, q = .busy c nm args a ∧ C.mayTrap a nm args := by
  cases q <;> first | exact h.elim | exact ⟨_, _, _, _, rfl, h⟩

theorem Dying.q {x : C.Rd} (h : Dying x) : x.q ≠ .bad ∧ x.q ≠ .fresh ∧ x.q ≠ .boot := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, _, _, _, h, -⟩ := trapOk_busy h; rw [h]; simp
  · rw [h]; simp

theorem Dying.step {x y : C.Rd} {oe : Option Ev} (hd : Dying x) (hs : C.CStep x oe y)
    (hf : ∀ k, oe ≠ some (.instantiateFailed k)) : Dying y ∧ (oe = none ∨ oe = some .terminate ∨ oe = some .instantiated) := by
  have hq0 := hd.q
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq⟩ := hs
  rcases hd with ⟨⟨h1, a, c, h2, h3⟩, ht⟩ | ⟨h1, h2⟩
  · have ho : x.m.outside = none := by simp [Mach.outside, h2, h3]
    obtain ⟨c0, nm, args, a0, e1, ht'⟩ := trapOk_busy ht
    generalize hmx : x.m = m at *
    generalize hmy : y.m = m' at *
    cases hm
    all_goals first
      | exact ha.elim
      | (exfalso; have e := ‹m.outside = some _›; rw [ho] at e; cases e)
      | (exfalso; have e := ‹m.active = some _›; rw [h2] at e; cases e; have e := ‹(m.slot a).prog = _›; rw [h3] at e; cases e; done)
      | (exfalso; have e := ‹m.active = none›; rw [h2] at e; cases e; done)
      | skip
    case trap => exact ⟨.inr ⟨by rw [hmy], by rw [hq, e1]; simp [CompSpec.step, ht']⟩, .inl rfl⟩
    case instantiate => rw [e1] at ha; exact ha.elim
    case instantiated => exact ⟨.inl ⟨⟨by rw [hmy]; exact h1, a, c, by rw [hmy]; exact h2, by rw [hmy]; exact h3⟩, by rw [hq, e1]; exact ht'⟩, by simp⟩
    case terminate => exact ⟨.inl ⟨⟨by rw [hmy]; exact h1, a, c, by rw [hmy]; exact h2, by rw [hmy]; exact h3⟩, by rw [hq, e1]; exact ht'⟩, by simp⟩
    case instantiateFailed => exact (hf _ rfl).elim
  · generalize hmx : x.m = m at *
    generalize hmy : y.m = m' at *
    cases hm
    all_goals first
      | (exfalso; have e := ‹m.dead = false›; rw [h1] at e; cases e; done)
      | skip
    case instantiate => rw [h2] at ha; exact ha.elim
    case instantiateFailed => exact (hf _ rfl).elim
    all_goals exact ⟨.inr ⟨by rw [hmy]; exact h1, by rw [hq, h2]; rfl⟩, by simp⟩

theorem Dying.sil {x y : C.Rd} (hd : Dying x) (hs : C.Run x [] y) : Dying y :=
  sil_ind (P := Dying) (fun _ _ h hs => (h.step hs (by simp)).1) hs hd

/-! ## 기록과 읽기 -/

/-- 기록 `h`를 읽어 이른 곳 -/
inductive Rel (C : CompSpec) (K : Contracts) (h : List Ev) (x : C.Rd) : Prop
  | fresh : (∀ xs, Event.instantiate xs ∉ h) → (∀ u, pending h u = none) → Clean h → (coreSpec C K).after h = (coreSpec C K).init → x = C.start → Rel C K h x
  | boot : Event.instantiated ∉ h → (∀ u, pending h u = none) → Clean h → (coreSpec C K).after h = (coreSpec C K).init →
      x = ⟨.boot, initMach C.deterministic⟩ → Rel C K h x
  | ready {r : C.Rd} : Event.instantiated ∈ h → (∀ u, pending h u = none) → Clean h → (coreSpec C K).after h r → C.Run r [] x → Rel C K h x
  | wait {r y : C.Rd} {t i : Nat} {nm : String} {args : List val} : Event.instantiated ∈ h → pending h t = some (nm, args) →
      (∀ u, u ≠ t → pending h u = none) → Clean h → (coreSpec C K).after h r → C.Run r [] y → C.CStep y (some (.call t i nm args)) x →
      x.q ≠ .bad ∧ x.q ≠ .fresh ∧ x.q ≠ .boot → Rel C K h x
  | dying : (∀ u, pending h u = none) → Dying x → Rel C K h x

variable {I : Impl} {m : module} (M : SeqMod I m (coreSpec C K))

/-- 쉬는 동안 저장소는 모든 읽기를 나타낸다 -/
theorem good_rest (hM : ∀ mi a s, M.Inv mi a s → coreJ C K J0 a s) {c : Cfg} {h : List Ev} (hg : Good M c h)
    (h1 : Event.instantiated ∈ h) (h2 : ∀ u, pending h u = none) (h3 : Clean h) : coreJ C K J0 ((coreSpec C K).after h) c.st := by
  obtain ⟨-, -, -, -, hi, hs, -, -⟩ := hg
  rcases hi with ⟨-, -, -, -, h, -⟩ | ⟨is, e1, -, -, h4, h5⟩
  · exact (h h1).elim
  · refine hM _ _ _ (h5 (h4 h1) (fun u => ?_) h3)
    rcases hs u with ⟨h, -⟩ | ⟨a, -, -, -, ⟨-, -, -, is', e2, h6, -⟩ | ⟨-, _, _, _, h6, -⟩⟩
    · exact h
    · rw [e1] at e2; cases e2; rw [h4 h1] at h6; cases h6
    · rw [h2 u] at h6; cases h6

theorem clean_snoc {h : List Ev} {e : Ev} (hc : Clean h) (h1 : ∀ t k, e ≠ .trap t k) (h2 : ∀ t a x, e ≠ .exn t a x) : Clean (h ++ [e]) :=
  ⟨fun t k hm => hc.1 t k (mem_snoc (h1 t k) hm), fun t a x hm => hc.2 t a x (mem_snoc (h2 t a x) hm)⟩

theorem last_get (h : List Ev) (e : Ev) : (h ++ [e])[h.length]? = some e := by simp

/-- 기록이 `Q`를 지킨다: 읽기마다 이른 곳이 맞고, 명세를 어기지 않으며, 코어의 사건은 읽힌다 -/
def Good' (C : CompSpec) (K : Contracts) (h : List Ev) : Prop :=
  (∀ x, C.Run C.start h x → Rel C K h x ∧ x.q ≠ .bad) ∧
  ∀ h' ev, h = h' ++ [ev] → CompSpec.fromCore ev → ∀ x, C.Run C.start h' x → ∃ y, C.CStep x (some ev) y

theorem Good'.ok {h : List Ev} (hg : Good' C K h) : C.CompOk h := ⟨fun x hx => (hg.1 x hx).2, hg.2⟩

/-- 사건 하나를 더 읽는다 -/
theorem rel_step (hB : Begins C K J0) (hM : ∀ mi a s, M.Inv mi a s → coreJ C K J0 a s) {c c' : Cfg} {h : List Ev} {ev : Ev}
    (hg : Good M c h) (hg' : Good M c' (h ++ [ev])) (hni : ∀ t n a, ev ≠ .importCall t n a) {y w z : C.Rd}
    (hr : Rel C K h y) (hs : C.CStep y (some ev) w) (hz : C.Run w [] z) : Rel C K (h ++ [ev]) z ∧ z.q ≠ .bad := by
  have hok := hg'.2.2.2.2.2.2.2
  have hnf : ∀ k, some ev ≠ some (.instantiateFailed k) := fun k e => by cases e; exact hok.2.2.2.2 k (by simp)
  have hne : ∀ t a x, ev ≠ .exn t a x := fun t a x e => by cases e; exact hok.2.2.2.1 t a x (by simp)
  cases hr with
  | fresh h1 h2 hc h3 h4 =>
    subst h4
    rcases idle_step (init_boot _) hs with ⟨h, _⟩ | ⟨_, h, rfl, h'⟩ | ⟨h, -, rfl⟩ | ⟨h, h', _⟩ | ⟨_, h⟩
    · cases h
    · cases h; rcases h' with rfl | ⟨rfl, -⟩
      · obtain rfl := fresh_sil hz
        exact ⟨.fresh (fun xs hm => h1 xs (mem_snoc (by simp) hm)) (by simpa [pending_snoc, pendStep] using h2) (clean_snoc hc (by simp) (by simp)) (by rw [after_same _ (by simp) (by simp)]; exact h3) rfl, by simp [CompSpec.start]⟩
      · exfalso
        rcases hg'.2.2.2.2.1 with ⟨-, -, -, -, h, -⟩ | ⟨is, -, -, ⟨xs, h⟩, -⟩
        · exact h (by simp)
        · exact h1 xs (mem_snoc (by simp) h)
    · cases h
      obtain rfl := boot_sil hz
      have hni : Event.instantiated ∉ h := by
        rcases hg.2.2.2.2.1 with ⟨-, -, -, -, h', -⟩ | ⟨is, -, -, ⟨xs, h⟩, -⟩
        · exact h'
        · exact (h1 xs h).elim
      exact ⟨.boot (fun hm => hni (mem_snoc (by simp) hm)) (by simpa [pending_snoc, pendStep] using h2) (clean_snoc hc (by simp) (by simp))
        (by rw [after_same _ (by simp) (by simp)]; exact h3) rfl, by simp⟩
    · cases h'
    · exact (hnf _ h).elim
  | boot h1 h2 hc h3 h4 =>
    subst h4
    rcases idle_step (init_boot _) hs with ⟨h, _⟩ | ⟨_, h, rfl, h'⟩ | ⟨h, h', _⟩ | ⟨h, -, rfl⟩ | ⟨_, h⟩
    · cases h
    · cases h; rcases h' with rfl | ⟨-, h⟩
      · obtain rfl := boot_sil hz
        exact ⟨.boot (fun hm => h1 (mem_snoc (by simp) hm)) (by simpa [pending_snoc, pendStep] using h2) (clean_snoc hc (by simp) (by simp))
          (by rw [after_same _ (by simp) (by simp)]; exact h3) rfl, by simp⟩
      · exact (h rfl).elim
    · cases h'
    · cases h
      have ha : (coreSpec C K).after (h ++ [.instantiated]) z := by
        rw [after_same _ (by simp) (by simp), h3]
        have e1 : C.CStep C.start (some (.instantiate [])) ⟨.boot, initMach C.deterministic⟩ :=
          ⟨some .instantiate, MStep.instantiate, ⟨by simp, trivial⟩, rfl⟩
        exact run_append (g := []) (run_append (run_one e1) (run_one hs)) hz
      have hp : ∀ u, pending (h ++ [.instantiated]) u = none := by simpa [pending_snoc, pendStep] using h2
      have hc' : Clean (h ++ [.instantiated]) := clean_snoc hc (by simp) (by simp)
      have := good_rest M hM hg' (by simp) hp hc' z ha
      exact ⟨.ready (by simp) hp hc' ha (.nil _), this.q.1⟩
    · exact (hnf _ h).elim
  | @ready r h1 h2 hc h3 h4 =>
    have hw := (good_rest M hM hg h1 h2 hc r h3).sil hB h4
    have hi' : Event.instantiated ∈ h ++ [ev] := by simp [h1]
    rcases hw.go' hs with rfl | rfl | ⟨k, rfl⟩ | ⟨t, acc, rfl⟩ | ⟨t, i, nm, args, rfl⟩
    · obtain rfl := term_same hs
      exact ⟨.ready hi' (by simpa [pending_snoc, pendStep] using h2) (clean_snoc hc (by simp) (by simp)) (by rw [after_same _ (by simp) (by simp)]; exact h3) (run_append h4 hz), (hw.sil hB hz).q.1⟩
    · obtain rfl := inst_same hs hw.q.2.2
      exact ⟨.ready hi' (by simpa [pending_snoc, pendStep] using h2) (clean_snoc hc (by simp) (by simp)) (by rw [after_same _ (by simp) (by simp)]; exact h3) (run_append h4 hz), (hw.sil hB hz).q.1⟩
    · exact (hnf _ rfl).elim
    · have hp : ∀ u, pending (h ++ [.access t acc]) u = none := by simpa [pending_snoc, pendStep] using h2
      have hc' : Clean (h ++ [.access t acc]) := clean_snoc hc (by simp) (by simp)
      have ha : (coreSpec C K).after (h ++ [.access t acc]) z := by
        rw [after_snoc]; exact ⟨r, t, h3, run_append (g := []) (run_append h4 (run_one hs)) hz⟩
      exact ⟨.ready hi' hp hc' ha (.nil _), (good_rest M hM hg' hi' hp hc' z ha).q.1⟩
    · obtain ⟨e1, hw1, hw2⟩ := call_out hs
      have hq := hw.q; rw [← e1] at hq
      obtain rfl := sil_same hw1 hq.2.1 hq.2.2 hz
      refine ⟨.wait (t := t) hi' (by simp [pending_snoc, pendStep, upd]) (fun u hu => by simp [pending_snoc, pendStep, upd, hu, h2]) (clean_snoc hc (by simp) (by simp))
        (by rw [after_same _ (by simp) (by simp)]; exact h3) h4 hs hq, hq.1⟩
  | @wait r x0 t i nm args h1 h2 h3 hc h4 h5 h6 h7 =>
    obtain ⟨e1, hw1, hw2⟩ := call_out h6
    have hi' : Event.instantiated ∈ h ++ [ev] := by simp [h1]
    have hpend : ∀ u, upd (pending h) t none u = none := by
      intro u; by_cases hu : u = t
      · simp [upd, hu]
      · simp [upd, hu, h3 u hu]
    rcases wait_step hw1 h7.2.1 h7.2.2 hs with ⟨e, he, rfl, h8⟩ | ⟨t', vs, he⟩ | ⟨t', k, he⟩ | ⟨t', a, b, he⟩ | ⟨t', a, b, he⟩ | ⟨k, he⟩
    · cases he
      obtain rfl := sil_same hw1 h7.2.1 h7.2.2 hz
      refine ⟨?_, h7.1⟩
      rcases h8 with rfl | ⟨rfl, -⟩ <;>
      exact .wait (t := t) hi' (by simpa [pending_snoc, pendStep] using h2) (by simpa [pending_snoc, pendStep] using h3) (clean_snoc hc (by simp) (by simp))
        (by rw [after_same _ (by simp) (by simp)]; exact h4) h5 h6 h7
    · cases he
      obtain ⟨rfl, -⟩ := ret_tid hw2 hs
      have hp : ∀ u, pending (h ++ [.ret t' vs]) u = none := by rw [pending_snoc]; exact hpend
      have hc' : Clean (h ++ [.ret t' vs]) := clean_snoc hc (by simp) (by simp)
      have ha : (coreSpec C K).after (h ++ [.ret t' vs]) z := by
        rw [after_snoc]; simp only [SeqSpec.step, h2]
        exact ⟨r, t', i, t', h4, run_append (g := []) (run_append (g := [.ret t' vs]) (run_append h5 (run_one h6)) (run_one hs)) hz⟩
      exact ⟨.ready hi' hp hc' ha (.nil _), (good_rest M hM hg' hi' hp hc' z ha).q.1⟩
    · cases he
      obtain ⟨rfl, e2⟩ := trap_tid hw2 hs
      obtain ⟨nm', args', h8, h9⟩ := hok.2.2.1 h.length t' k (last_get _ _)
      rw [List.take_left] at h8 h9
      rw [h2] at h8; cases h8
      obtain ⟨g1, g2⟩ := h9 r x0 t' i y h4 h5 h6
      have hd : Dying w := .inl ⟨g2 _ _ _ hs, by rw [e2, e1]; exact g1⟩
      exact ⟨.dying (by rw [pending_snoc]; exact hpend) (hd.sil hz), (hd.sil hz).q.1⟩
    · cases he; exact (hne _ _ _ rfl).elim
    · cases he; exact (hni _ _ _ rfl).elim
    · exact (hnf _ he).elim
  | dying h1 h2 =>
    obtain ⟨h3, h4⟩ := h2.step hs hnf
    refine ⟨.dying ?_ (h3.sil hz), (h3.sil hz).q.1⟩
    rcases h4 with h4 | h4 | h4 <;> cases h4 <;> simpa [pending_snoc, pendStep] using h1

/-- 코어가 낸 사건은 언제나 읽힌다 -/
theorem rel_read {c' : Cfg} {h : List Ev} {ev : Ev} (hg' : Good M c' (h ++ [ev])) (hni : ∀ t n a, ev ≠ .importCall t n a) (hf : CompSpec.fromCore ev)
    {y : C.Rd} (hr : Rel C K h y) : ∃ w, C.CStep y (some ev) w := by
  have hok := hg'.2.2.2.2.2.2.2
  cases ev <;> try exact hf.elim
  case instantiated => exact read_inst y
  case instantiateFailed k => exact (hok.2.2.2.2 k (by simp)).elim
  case exn t a x => exact (hok.2.2.2.1 t a x (by simp)).elim
  case importCall => exact (hni _ _ _ rfl).elim
  case ret t vs =>
    obtain ⟨nm, args, h1, h2⟩ := hok.1 h.length t vs (last_get _ _)
    rw [List.take_left] at h1
    cases hr with
    | @wait _ _ t0 _ _ _ _ g1 g2 _ _ _ g3 =>
      by_cases e : t = t0
      · subst e
        obtain ⟨-, w1, w2⟩ := call_out g3
        exact wait_ret w1 w2 h2
      · rw [g2 _ e] at h1; cases h1
    | fresh _ g => rw [g] at h1; cases h1
    | boot _ g => rw [g] at h1; cases h1
    | ready _ g => rw [g] at h1; cases h1
    | dying g => rw [g] at h1; cases h1
  case trap t k =>
    obtain ⟨nm, args, h1, h2⟩ := hok.2.2.1 h.length t k (last_get _ _)
    rw [List.take_left] at h1
    cases hr with
    | @wait _ _ t0 _ _ _ _ g1 g2 _ _ _ g3 =>
      by_cases e : t = t0
      · subst e
        obtain ⟨-, w1, w2⟩ := call_out g3
        exact wait_trap w1 w2 k
      · rw [g2 _ e] at h1; cases h1
    | fresh _ g => rw [g] at h1; cases h1
    | boot _ g => rw [g] at h1; cases h1
    | ready _ g => rw [g] at h1; cases h1
    | dying g => rw [g] at h1; cases h1

theorem along_comp (hB : Begins C K J0) (hM : ∀ mi a s, M.Inv mi a s → coreJ C K J0 a s) : Along M (Good' C K) where
  init := by
    refine ⟨fun x hx => ?_, fun h' ev h => by simp at h⟩
    obtain rfl := fresh_sil hx
    exact ⟨.fresh (by simp) (fun _ => rfl) ⟨by simp, by simp⟩ rfl rfl, by simp [CompSpec.start]⟩
  step := by
    intro c c' h ev hg hq hg' hni
    refine ⟨fun z hz => ?_, fun h' ev' e hf x hx => ?_⟩
    · obtain ⟨y, w, h1, h2, h3⟩ := run_snoc_inv hz
      exact rel_step M hB hM hg hg' hni (hq.1 y h1).1 h2 h3
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      cases e'
      exact rel_read M hg' hni hf (hq.1 x hx).1

/-- 성분의 바깥은 코어의 바깥이다 -/
theorem compHost_good (hB : Begins C K J0) (hM : ∀ mi a s, M.Inv mi a s → coreJ C K J0 a s) {w : World Ev} (hw : C.CompHost w) :
    GoodHost M (Good' C K) w := by
  intro c h ev hg hq hal hev
  obtain ⟨z, hz⟩ := hw h ev hal
  obtain ⟨y, x, h1, h2, h3⟩ := run_snoc_inv hz
  have hr := (hq.1 y h1).1
  cases hr with
  | fresh g1 g2 gc g3 g4 =>
    subst g4
    rcases idle_step (init_boot _) h2 with ⟨h, _⟩ | ⟨_, h, rfl, h'⟩ | ⟨h, -, rfl⟩ | ⟨h, h', _⟩ | ⟨_, h⟩ <;> cases h
    · rcases h' with rfl | ⟨rfl, -⟩
      · exact .inr (.inr (.inr rfl))
      · exact hev.elim
    · exact .inl ⟨rfl, g1⟩
    · cases h'
    · exact hev.elim
  | boot g1 g2 gc g3 g4 =>
    subst g4
    rcases idle_step (init_boot _) h2 with ⟨h, _⟩ | ⟨_, h, rfl, h'⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨_, h⟩ <;> cases h
    · rcases h' with rfl | ⟨rfl, -⟩
      · exact .inr (.inr (.inr rfl))
      · exact hev.elim
    · cases h'
    · exact hev.elim
    · exact hev.elim
  | @ready r g1 g2 gc g3 g4 =>
    have hw := (good_rest M hM hg g1 g2 gc r g3).sil hB g4
    rcases hw.go' h2 with rfl | rfl | ⟨k, rfl⟩ | ⟨t, acc, rfl⟩ | ⟨t, i, nm, args, rfl⟩
    · exact .inr (.inr (.inr rfl))
    · exact hev.elim
    · exact hev.elim
    · exact .inr (.inr (.inl ⟨t, acc, rfl, g1, g2, gc, r, y, t, x, g3, g4, h2⟩))
    · exact .inr (.inl ⟨t, i, nm, args, rfl, (hw.call h2).1, g2, gc, r, y, t, i, x, g3, g4, h2⟩)
  | wait g1 g2 g3 gc g4 g5 g6 g7 =>
    obtain ⟨-, hw1, -⟩ := call_out g6
    rcases wait_step hw1 g7.2.1 g7.2.2 h2 with ⟨e, he, rfl, h8⟩ | ⟨t', vs, he⟩ | ⟨t', k, he⟩ | ⟨t', a, b, he⟩ | ⟨t', a, b, he⟩ | ⟨k, he⟩ <;> cases he
    · rcases h8 with rfl | ⟨rfl, -⟩
      · exact .inr (.inr (.inr rfl))
      · exact hev.elim
    all_goals exact hev.elim
  | dying g1 g2 =>
    by_cases hf : ∃ k, ev = .instantiateFailed k
    · obtain ⟨k, rfl⟩ := hf; exact hev.elim
    obtain ⟨-, h4⟩ := g2.step h2 (fun k e => hf ⟨k, by cases e; rfl⟩)
    rcases h4 with h4 | h4 | h4 <;> cases h4
    · exact .inr (.inr (.inr rfl))
    · exact hev.elim

end
end Jeongbon.Assemble
