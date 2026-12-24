import Jeongbon.Assemble.HW
import Jeongbon.Logic.FuncsKeep
import Jeongbon.Assemble.Verify
import Jeongbon.Trusted.Abi.React

/-!
# 바깥과 주고받는 컴포넌트의 조립 (무신뢰, design.md 8.12.1의 2)

`GW x s st`: 읽기가 `x`, 저장소가 `s`, 코어 스택이 `st`일 때 앞으로 무슨 일이 있어도 명세를 어기지 않는다.
가장 큰 불변식으로 정의한다. 코어가 도는 구간은 유한히 끝나는 WP(`WPA`)이고, 그 사이의 일은 읽기의 걸음(`CStep`)마다 따진다.
ABI 기계의 모양은 여기서 가정하지 않으므로 import, 비동기, 취소, 스트림이 모두 이 한 정리로 덮인다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode

/-! ## 코어가 멈춘 모양 -/

/-- 코어 구간의 끝: 값들이거나 바깥 함수를 부르는 자리 -/
def Stop (z : state) (l : List instr) : Prop :=
  state.wf z ∧ ((∃ vs : List val, l = vs.map val.to_instr) ∨ ∃ s F fa fi t1 t2 args K, z = .«%;%» s F ∧ store.wf s ∧ AtHost F l fa fi t1 t2 args K ∧ s.FUNCS[fa]? = some fi)

section
variable {I : Impl} {R : Foot} {Φ : state → List instr → Prop}

theorem Stop.nostep {s : store} {f : frame} {l : List instr} (h : Stop (.«%;%» s f) l) {s' f' l'} : ¬ IStep I noHost (mkConfig s f l) (mkConfig s' f' l') := by
  intro hs
  obtain ⟨-, h | ⟨s0, F, fa, fi, t1, t2, args, K, e, h1, A, h2⟩⟩ := h
  · exact no_step_end (.inl h) hs
  · cases e; exact A.nostep I h1 h2 hs

theorem stop_step (hΦ : ∀ z l, Φ z l → Stop z l) {s s' : store} {f f' : frame} {l l' : List instr} (h : WPA I R Φ (.«%;%» s f) l)
    (hs : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) : Deep R l l' ∧ WPA I R Φ (.«%;%» s' f') l' := by
  cases h with
  | done h => exact ((hΦ _ _ h).nostep hs).elim
  | trap ht hz hl h =>
    useI I, noHost
    obtain ⟨e, h', -, -⟩ := step_trap hs h
    exact ⟨.inl ht, .trap ht (e ▸ hz) (step_trap_wf hs h) h'⟩
  | step _ _ _ _ _ hk hw => exact ⟨(hk _ _ hs).2, hw _ _ hs⟩

theorem stop_wf (hΦ : ∀ z l, Φ z l → Stop z l) {z l} (h : WPA I R Φ z l) : state.wf z := wpa_wf (fun _ _ h => (hΦ _ _ h).1) h

theorem stop_vals {z l} {vs : List val} (h : WPA I R Φ z l) (hv : valsOf l = some vs) : Φ z l := by
  cases h with
  | done h => exact h
  | trap _ _ _ h =>
    obtain ⟨ws, r, -, rfl⟩ := h
    have := valsOf_all hv .TRAP (by simp); simp [isValI] at this
  | step ha _ _ _ _ _ _ =>
    obtain ⟨ws, j, r, rfl, -, hj, -⟩ := ha
    have := valsOf_all hv j (by simp); simp_all

theorem stop_act (I : Impl) {z l} (h : Stop z l) (hn : ¬ Active l) : ∃ vs : List val, l = vs.map val.to_instr := by
  obtain ⟨-, h | ⟨s, F, fa, fi, t1, t2, args, K, rfl, h1, A, h2⟩⟩ := h
  · exact h
  · exact (hn (A.act I h1 h2)).elim

theorem stop_trap (hΦ : ∀ z l, Φ z l → Stop z l) {z} (h : WPA I R Φ z [.TRAP]) : R.trap := by
  have hna : ¬ Active [instr.TRAP] := fun ha => by
    useI I, noHost
    exact not_active_esc (vs := []) (r := []) (j := .TRAP) (by simp [AllVal]) (Or.inl rfl) (by simpa using ha)
  cases h with
  | done h =>
    obtain ⟨vs, hv⟩ := stop_act I (hΦ _ _ h) hna
    have := valsOf_all (hv ▸ valsOf_map vs) .TRAP (by simp); simp [isValI] at this
  | trap ht _ _ _ => exact ht
  | step ha _ _ _ _ _ _ => exact (hna ha).elim

theorem stop_not_exn (hΦ : ∀ z l, Φ z l → Stop z l) {z} {a : Nat} (h : WPA I R Φ z [.«REF.EXN_ADDR» a, .THROW_REF]) : False := by
  have hna : ¬ Active [instr.«REF.EXN_ADDR» a, .THROW_REF] := fun ha => by
    useI I, noHost
    exact not_active_esc (vs := [.«REF.EXN_ADDR» a]) (r := []) (j := .THROW_REF) (by simp [AllVal, isValI]) (Or.inr rfl) (by simpa using ha)
  cases h with
  | done h =>
    obtain ⟨vs, hv⟩ := stop_act I (hΦ _ _ h) hna
    have := valsOf_all (hv ▸ valsOf_map vs) .THROW_REF (by simp); simp [isValI] at this
  | trap _ _ _ h =>
    obtain ⟨ws, r, -, h⟩ := h
    have hm := congrArg (instr.TRAP ∈ ·) h; simp at hm
  | step ha _ _ _ _ _ _ => exact hna ha

/-- 바깥 함수를 부르는 자리에 섰다면 그 자리에서 멈춘 것이다 -/
theorem stop_calling {s : store} {f : frame} {l : List instr} {fa : Nat} {args : List val} (h : WPA I R Φ (.«%;%» s f) l)
    (hc : CallingHost I s f l fa args) : Φ (.«%;%» s f) l := by
  obtain ⟨hno, s', r, c', hst⟩ := hc
  cases c' with | «%;%» z' l' => cases z' with | «%;%» s1 f1 =>
  cases h with
  | done h => exact h
  | trap _ hz hl h =>
    exfalso
    obtain ⟨ws, r1, hws, rfl⟩ := h
    by_cases e : ws = [] ∧ r1 = []
    · obtain ⟨rfl, rfl⟩ := e; exact no_step_trap hst
    · useI I, noHost
      exact hno ⟨_, trap_step_exists hz hws (fun v hv => (wfL_append.mp hl).2 v (.tail _ hv)) e⟩
  | step _ _ _ _ hp _ _ =>
    obtain ⟨z', l', h1, -⟩ := hp; exact (hno ⟨_, h1⟩).elim

end

/-! ## 게스트 코드가 도는 읽기 -/

/-- 칸 `a`의 게스트 코드가 돌고 있다 -/
def Guest (m : Mach) (t : Nat) : Prop :=
  m.dead = false ∧ ∃ a fr rest, m.active = some a ∧ m.tid a = t ∧ (m.slot a).prog = none ∧ (m.slot a).stack = fr :: rest

/-- import에 응답한 바로 뒤: 프로그램의 끝(`ret`) 하나만 남았다 -/
def Pre (m m' : Mach) : Prop :=
  m.dead = false ∧ ∃ a c fr rest, m.active = some a ∧ (m.slot a).prog = some (.ret (), c) ∧ (m.slot a).stack = fr :: rest ∧ m' = m.setProg a none

section
variable (C : RSpec)

/-- 읽기 `x`에서 게스트 코드가 스레드 `t`에서 돌고 있고, 조용한 걸음을 다 밟으면 `x'`이다 -/
def At (x x' : C.Rd) (t : Nat) : Prop := Guest x'.m t ∧ x'.q = x.q ∧ (x = x' ∨ Pre x.m x'.m)

def Up (q : RSpec.Ph C.W) : Prop := q ≠ .bad ∧ q ≠ .fresh ∧ q ≠ .boot

end

section
variable {C : RSpec}

theorem run_append {x y z : C.Rd} {h g : List Ev} (h1 : C.Run x h y) (h2 : C.Run y g z) : C.Run x (h ++ g) z := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ hs ih => rw [← List.append_assoc]; exact .snoc ih hs

theorem run_one {x y : C.Rd} {oe : Option Ev} (h : C.CStep x oe y) : C.Run x oe.toList y := by
  simpa using RSpec.Run.snoc (.nil x) h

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
      exact ⟨y', w, h2, h3, by simpa using RSpec.Run.snoc h4 hs⟩
    | some e' =>
      simp only [Option.toList] at hg
      obtain ⟨rfl, e1⟩ := List.append_inj' hg rfl
      cases e1
      exact ⟨y, z, h1, hs, .nil _⟩

theorem sil_ind {P : C.Rd → Prop} (hP : ∀ x y, P x → C.CStep x none y → P y) {x y : C.Rd} (hr : C.Run x [] y) (hx : P x) : P y := by
  generalize hg : ([] : List Ev) = g at hr
  induction hr with
  | nil => exact hx
  | @snoc y z g oe h1 hs ih =>
    cases oe with
    | none => exact hP _ _ (ih (by simpa using hg)) hs
    | some e => simp at hg

/-- 늘 읽히는 두 사건은 단계만 본다 -/
theorem guest_step {x y : C.Rd} {t : Nat} {oe : Option Ev} (hw : Guest x.m t) (hq : Up C x.q) (hs : C.CStep x oe y) :
    (∃ e, oe = some e ∧ y = x ∧ (e = .terminate ∨ e = .instantiated)) ∨ (∃ vs, oe = some (.ret t vs)) ∨ (∃ k, oe = some (.trap t k)) ∨
    (∃ a b, oe = some (.exn t a b)) ∨ (∃ a b, oe = some (.importCall t a b)) ∨ (∃ k, oe = some (.instantiateFailed k)) := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq'⟩ := hs
  obtain ⟨h1, a, fr, rest, h2, h0, h3, h4⟩ := hw
  have ho : x.m.outside = none := by simp [Mach.outside, h2, h3]
  generalize hmx : x.m = m at *
  generalize hmy : y.m = m' at *
  cases hm
  all_goals first
    | (exfalso; have e := ‹m.outside = some _›; rw [ho] at e; cases e)
    | (exfalso; have e := ‹m.active = some _›; rw [h2] at e; cases e; simp only [h3] at *; simp at *; done)
    | (exfalso; simp only [h2] at *; simp at *; done)
    | skip
  case coreFail h5 h6 h7 hh => rw [h2] at h5; cases h5; rw [h0] at hh; rcases hh with ⟨k, rfl⟩ | ⟨a, b, rfl⟩ <;> simp
  case instantiate xs => have := ha.1 rfl; exfalso; cases hx : x.q <;> simp [hx] at this; exact hq.2.1 hx
  case instantiated =>
    left; refine ⟨_, rfl, ?_, .inr rfl⟩
    cases x; cases y; rename_i q _ _ _; cases q <;> simp_all [RSpec.step, Up]
  case terminate => left; refine ⟨_, rfl, ?_, .inl rfl⟩; cases x; cases y; simp_all [RSpec.step]
  case importCall h5 _ _ _ _ => rw [h2] at h5; cases h5; rw [h0]; simp
  case coreRet h5 _ _ _ => rw [h2] at h5; cases h5; rw [h0]; simp
  all_goals simp

theorem pre_step {x y : C.Rd} {m' : Mach} {oe : Option Ev} (hw : Pre x.m m') (hq : Up C x.q) (hs : C.CStep x oe y) :
    (oe = none ∧ y = ⟨x.q, m'⟩) ∨ (∃ e, oe = some e ∧ y = x ∧ (e = .terminate ∨ e = .instantiated)) ∨ (∃ k, oe = some (.instantiateFailed k)) := by
  obtain ⟨oc, hm, ⟨hxs, ha⟩, hq'⟩ := hs
  obtain ⟨h1, a, c, fr, rest, h2, h3, h4, rfl⟩ := hw
  have ho : x.m.outside = none := by simp [Mach.outside, h2, h3]
  generalize hmx : x.m = m at *
  generalize hmy : y.m = m' at *
  cases hm
  all_goals first
    | (exfalso; have e := ‹m.outside = some _›; rw [ho] at e; cases e)
    | (exfalso; have e := ‹m.active = some _›; rw [h2] at e; cases e; simp only [h3] at *; simp at *; done)
    | (exfalso; simp only [h2] at *; simp at *; done)
    | skip
  case done h5 h6 =>
    left; rw [h2] at h5; cases h5
    refine ⟨rfl, ?_⟩
    cases y; simp only at hq' hmy; rw [hq', hmy, h4]; simp
  case instantiate xs => have := ha.1 rfl; exfalso; cases hx : x.q <;> simp [hx] at this; exact hq.2.1 hx
  case instantiated =>
    right; left; refine ⟨_, rfl, ?_, .inr rfl⟩
    cases x; cases y; rename_i q _ _ _; cases q <;> simp_all [RSpec.step, Up]
  case terminate => right; left; refine ⟨_, rfl, ?_, .inl rfl⟩; cases x; cases y; simp_all [RSpec.step]
  all_goals simp

/-- 게스트가 도는 읽기의 걸음 -/
theorem At.step {x x' y : C.Rd} {t : Nat} {oe : Option Ev} (h : At C x x' t) (hq : Up C x.q) (hs : C.CStep x oe y) :
    (At C y x' t ∧ y.q = x.q ∧ (oe = none ∨ oe = some .terminate ∨ oe = some .instantiated)) ∨
    (x = x' ∧ ((∃ vs, oe = some (.ret t vs)) ∨ (∃ k, oe = some (.trap t k)) ∨ (∃ a b, oe = some (.exn t a b)) ∨ (∃ a b, oe = some (.importCall t a b)))) ∨
    (∃ k, oe = some (.instantiateFailed k)) := by
  obtain ⟨hg, e, h1⟩ := h
  rcases h1 with rfl | h1
  · rcases guest_step hg hq hs with ⟨e, rfl, rfl, h2⟩ | h2 | h2 | h2 | h2 | h2
    · refine .inl ⟨⟨hg, rfl, .inl rfl⟩, rfl, ?_⟩; rcases h2 with rfl | rfl <;> simp
    · exact .inr (.inl ⟨rfl, .inl h2⟩)
    · exact .inr (.inl ⟨rfl, .inr (.inl h2)⟩)
    · exact .inr (.inl ⟨rfl, .inr (.inr (.inl h2))⟩)
    · exact .inr (.inl ⟨rfl, .inr (.inr (.inr h2))⟩)
    · exact .inr (.inr h2)
  · rcases pre_step h1 hq hs with ⟨rfl, rfl⟩ | ⟨e', rfl, rfl, h2⟩ | h2
    · have : (⟨x.q, x'.m⟩ : C.Rd) = x' := by cases x'; simp only at e; rw [← e]
      rw [this]; exact .inl ⟨⟨hg, rfl, .inl rfl⟩, e, .inl rfl⟩
    · refine .inl ⟨⟨hg, e, .inr h1⟩, rfl, ?_⟩; rcases h2 with rfl | rfl <;> simp
    · exact .inr (.inr h2)

theorem At.sil {x x' : C.Rd} {t : Nat} (h : At C x x' t) : C.Run x [] x' := by
  obtain ⟨hg, e, rfl | ⟨h1, a, c, fr, rest, h2, h3, h4, h5⟩⟩ := h
  · exact .nil _
  · have hs : C.CStep x none x' := by
      refine ⟨none, ?_, ⟨by simp, trivial⟩, e⟩
      have := MStep.done (I := C.iface) h1 h2 h3
      rw [if_neg (by rw [h4]; simp)] at this
      rw [h5]; exact this
    exact run_one hs

theorem At.uniq {x x' : C.Rd} {t : Nat} (h : At C x x' t) (hq : Up C x.q) {y : C.Rd} (hr : C.Run x [] y) : At C y x' t ∧ y.q = x.q := by
  refine sil_ind (P := fun y => At C y x' t ∧ y.q = x.q) ?_ hr ⟨h, rfl⟩
  rintro u v ⟨h1, h2⟩ hs
  rcases h1.step (h2 ▸ hq) hs with ⟨h3, h4, -⟩ | ⟨-, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ | ⟨_, h⟩
  · exact ⟨h3, h4.trans h2⟩
  all_goals cases h

/-- 게스트가 내는 사건은 읽힌다 -/
theorem guest_ret {x : C.Rd} {t : Nat} (hw : Guest x.m t) {vs : List val} (hv : (coreResults vs).isSome) : ∃ y, C.CStep x (some (.ret t vs)) y := by
  obtain ⟨h1, a, fr, rest, h2, rfl, h3, h4⟩ := hw
  obtain ⟨rs, hr⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨⟨x.q, _⟩, none, MStep.coreRet h1 h2 h3 h4 hr, ⟨by simp, trivial⟩, rfl⟩

theorem guest_trap {x : C.Rd} {t : Nat} (hw : Guest x.m t) (k : Unit) : ∃ y, C.CStep x (some (.trap t k)) y := by
  obtain ⟨h1, a, fr, rest, h2, rfl, h3, h4⟩ := hw
  exact ⟨⟨x.q, _⟩, none, MStep.coreFail h1 h2 h3 h4 (.inl ⟨k, rfl⟩), ⟨by simp, trivial⟩, rfl⟩

theorem guest_call {x : C.Rd} {t : Nat} (hw : Guest x.m t) {nm : String} {vs : List val} {xs} {im : Import} (hv : vs.mapM valNat = some xs)
    (hi : C.iface.imports nm = some im) : ∃ y, C.CStep x (some (.importCall t nm vs)) y := by
  obtain ⟨h1, a, fr, rest, h2, rfl, h3, h4⟩ := hw
  exact ⟨⟨x.q, _⟩, none, MStep.importCall h1 h2 h3 h4 hv hi, ⟨by simp, trivial⟩, rfl⟩

theorem read_inst (x : C.Rd) : ∃ y, C.CStep x (some .instantiated) y :=
  ⟨⟨C.step x.q .instantiated, x.m⟩, _, MStep.instantiated, ⟨by simp, by simp [CEvent.outer]⟩, rfl⟩

theorem term_same {x y : C.Rd} (hs : C.CStep x (some .terminate) y) : y = x := by
  obtain ⟨oc, hm, -, hq⟩ := hs
  generalize hmy : y.m = m' at hm
  generalize he : some Event.terminate = oe at hm
  cases hm <;> first | (cases he; done) | skip
  case coreFail hh => cases he; rcases hh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  case terminate => cases x; cases y; simp_all [RSpec.step]

end

/-! ## 가장 큰 불변식 -/

/-- 모든 스레드의 맨 위 코어 기록이 바깥을 기다린다 -/
def Resting (st : Nat → List Activation) : Prop := ∀ t a, (st t).head? = some a → a.wait.isSome

/-- export 호출의 처음 모양 -/
def entry (args : List val) (fa : Nat) (fi : funcinst) : Activation :=
  ⟨none, ⟨[], emptyInst⟩, args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF fi.TYPE.to_typeuse], none, none⟩

/-- 고정된 것: 구현, 명세, 함수 표와 그 타입, 바깥 함수의 이름, 인스턴스 -/
structure Env0 where
  I : Impl
  C : RSpec
  F : List funcinst
  tys : List (List valtype × List valtype)
  names : Nat → Option String
  mi : moduleinst

section
variable (E : Env0) (X : E.C.Rd → store → (Nat → List Activation) → Prop)

/-- 코어 구간 하나: 스레드 `t`의 맨 위 기록 `a`가 돌고 그 아래가 `l`이다. `x`는 게스트가 도는 읽기이다. -/
def CoreRun (x : E.C.Rd) (t : Nat) (a : Activation) (l : List Activation) (st : Nat → List Activation) (s : store) : Prop :=
  ∃ (T : Prop) (D : Nat), D + l.length ≤ E.C.depth ∧ (T ∨ sdepth a.instrs ≤ D) ∧
    (T → ∀ s', store.wf s' → NoShared s' → s'.FUNCS = E.F → ∀ k x', E.C.CStep x (some (.trap t k)) x' → X x' s' (upd st t l)) ∧
    WPA E.I (Ft T D) (fun z is => ∃ s' f', z = .«%;%» s' f' ∧ state.wf z ∧ s'.FUNCS = E.F ∧
      ((∃ vs : List val, is = vs.map val.to_instr ∧ (coreResults vs).isSome ∧ ∀ x', E.C.CStep x (some (.ret t vs)) x' → X x' s' (upd st t l)) ∨
       (∃ fa fi t1 t2 args K nm im xs, AtHost f' is fa fi t1 t2 args K ∧ E.F[fa]? = some fi ∧ E.names fa = some nm ∧ E.C.iface.imports nm = some im ∧
          args.mapM valNat = some xs ∧
          ∀ x', E.C.CStep x (some (.importCall t nm args)) x' → X x' s' (upd st t (⟨none, f', is, some (fa, args), none⟩ :: l)))))
      (.«%;%» s a.frame) a.instrs

def GWF (x : E.C.Rd) (s : store) (st : Nat → List Activation) : Prop :=
  store.wf s ∧ NoShared s ∧ s.FUNCS = E.F ∧ Up E.C x.q ∧ (∀ t, ∀ a ∈ st t, a.waitx = none ∧ a.boot = none) ∧
  ((Resting st ∧
    (∀ y, E.C.CStep x none y → X y s st) ∧
    (∀ t acc y s', E.C.CStep x (some (.access t acc)) y → HostAccess s acc s' → X y s' st) ∧
    (∀ t i nm args y, E.C.CStep x (some (.call t i nm args)) y → ∃ fa fi t1 t2, expB E.mi.EXPORTS nm fa = true ∧ E.F[fa]? = some fi ∧ E.tys[fa]? = some (t1, t2) ∧
      (ArgsOk s args t1 → X y s (upd st t (entry args fa fi :: st t)))) ∧
    (∀ t fa args y, E.C.CStep x (some (.callRef t fa args)) y → ∃ fi t1 t2, E.F[fa]? = some fi ∧ E.tys[fa]? = some (t1, t2) ∧
      (ArgsOk s args t1 → X y s (upd st t (entry args fa fi :: st t)))) ∧
    (∀ t vs y a l, E.C.CStep x (some (.importRet t vs)) y → st t = a :: l → ∃ fa fi t1 t2 args K, a.wait = some (fa, args) ∧
      AtHost a.frame a.instrs fa fi t1 t2 args K ∧ E.F[fa]? = some fi ∧
      (WellTyped s vs t2 → X y s (upd st t (⟨none, a.frame, K (vs.map val.to_instr), none, none⟩ :: l))))) ∨
   (∃ t a l x', st t = a :: l ∧ a.wait = none ∧ (∀ u b, u ≠ t → (st u).head? = some b → b.wait.isSome) ∧ At E.C x x' t ∧ CoreRun E X x' t a l st s))

def GW (x : E.C.Rd) (s : store) (st : Nat → List Activation) : Prop :=
  ∃ X : E.C.Rd → store → (Nat → List Activation) → Prop, X x s st ∧ ∀ x s st, X x s st → GWF E X x s st

end

section
variable {E : Env0} {X Y : E.C.Rd → store → (Nat → List Activation) → Prop}

theorem CoreRun.mono (h : ∀ x s st, X x s st → Y x s st) {x t a l st s} (h1 : CoreRun E X x t a l st s) : CoreRun E Y x t a l st s := by
  obtain ⟨T, D, h2, h3, h4, h5⟩ := h1
  refine ⟨T, D, h2, h3, fun ht s' h6 h7 h8 k x' hs => h _ _ _ (h4 ht s' h6 h7 h8 k x' hs), wpa_mono ?_ h5⟩
  rintro z is ⟨s', f', e, hz, hf, ⟨vs, g1, g2, g3⟩ | ⟨fa, fi, t1, t2, args, K, nm, im, xs, g1, g2, g3, g4, g5, g6⟩⟩
  · exact ⟨s', f', e, hz, hf, .inl ⟨vs, g1, g2, fun x' hs => h _ _ _ (g3 x' hs)⟩⟩
  · exact ⟨s', f', e, hz, hf, .inr ⟨fa, fi, t1, t2, args, K, nm, im, xs, g1, g2, g3, g4, g5, fun x' hs => h _ _ _ (g6 x' hs)⟩⟩

theorem GWF.mono (h : ∀ x s st, X x s st → Y x s st) {x s st} (h1 : GWF E X x s st) : GWF E Y x s st := by
  obtain ⟨g1, g2, g3, g4, g5, ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨t, a, l, x', h1, h2, h3, h4, h5⟩⟩ := h1
  · refine ⟨g1, g2, g3, g4, g5, .inl ⟨h1, fun y hs => h _ _ _ (h2 y hs), fun t acc y s' hs ha => h _ _ _ (h3 t acc y s' hs ha), ?_, ?_, ?_⟩⟩
    · intro t i nm args y hs
      obtain ⟨fa, fi, t1, t2, k1, k2, k3, k4⟩ := h4 t i nm args y hs
      exact ⟨fa, fi, t1, t2, k1, k2, k3, fun ha => h _ _ _ (k4 ha)⟩
    · intro t fa args y hs
      obtain ⟨fi, t1, t2, k2, k3, k4⟩ := h5 t fa args y hs
      exact ⟨fi, t1, t2, k2, k3, fun ha => h _ _ _ (k4 ha)⟩
    · intro t vs y a l hs he
      obtain ⟨fa, fi, t1, t2, args, K, k1, k2, k3, k4⟩ := h6 t vs y a l hs he
      exact ⟨fa, fi, t1, t2, args, K, k1, k2, k3, fun ha => h _ _ _ (k4 ha)⟩
  · exact ⟨g1, g2, g3, g4, g5, .inr ⟨t, a, l, x', h1, h2, h3, h4, h5.mono h⟩⟩

theorem GW.unfold {x s st} (h : GW E x s st) : GWF E (GW E) x s st := by
  obtain ⟨X, h1, h2⟩ := h
  exact (h2 _ _ _ h1).mono fun x s st h3 => ⟨X, h3, h2⟩

/-- 여귀납 -/
theorem GW.coind (X : E.C.Rd → store → (Nat → List Activation) → Prop)
    (h : ∀ x s st, X x s st → GWF E (fun x s st => X x s st ∨ GW E x s st) x s st) {x s st} (h1 : X x s st) : GW E x s st :=
  ⟨fun x s st => X x s st ∨ GW E x s st, .inl h1, fun x s st h2 => h2.elim (h x s st) fun h3 => h3.unfold.mono fun _ _ _ h4 => .inr h4⟩

theorem GW.fold {x s st} (h : GWF E (GW E) x s st) : GW E x s st :=
  GW.coind (fun x s st => GWF E (GW E) x s st) (fun _ _ _ h => h.mono fun _ _ _ h1 => .inr h1) h

theorem GW.up {x s st} (h : GW E x s st) : Up E.C x.q := h.unfold.2.2.2.1

theorem GW.sil1 {x y : E.C.Rd} {s st} (h : GW E x s st) (hs : E.C.CStep x none y) : GW E y s st := by
  obtain ⟨g1, g2, g3, g4, g5, ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨t, a, l, x', h1, h2, h3, h4, h5⟩⟩ := h.unfold
  · exact h2 y hs
  · rcases h4.step g4 hs with ⟨k1, k2, -⟩ | ⟨-, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ | ⟨_, h⟩
    · exact .fold ⟨g1, g2, g3, k2 ▸ g4, g5, .inr ⟨t, a, l, x', h1, h2, h3, k1, h5⟩⟩
    all_goals cases h

theorem GW.sil {x y : E.C.Rd} {s st} (h : GW E x s st) (hs : E.C.Run x [] y) : GW E y s st :=
  sil_ind (P := fun z => GW E z s st) (fun _ _ h hs => h.sil1 hs) hs h

theorem coreRun_stop {x : E.C.Rd} {t : Nat} {l : List Activation} {st : Nat → List Activation} : ∀ z is, (∃ s' f', z = .«%;%» s' f' ∧ state.wf z ∧ s'.FUNCS = E.F ∧
      ((∃ vs : List val, is = vs.map val.to_instr ∧ (coreResults vs).isSome ∧ ∀ x', E.C.CStep x (some (.ret t vs)) x' → X x' s' (upd st t l)) ∨
       (∃ fa fi t1 t2 args K nm im xs, AtHost f' is fa fi t1 t2 args K ∧ E.F[fa]? = some fi ∧ E.names fa = some nm ∧ E.C.iface.imports nm = some im ∧
          args.mapM valNat = some xs ∧
          ∀ x', E.C.CStep x (some (.importCall t nm args)) x' → X x' s' (upd st t (⟨none, f', is, some (fa, args), none⟩ :: l))))) → Stop z is := by
  rintro z is ⟨s', f', rfl, hz, hf, ⟨vs, g1, -⟩ | ⟨fa, fi, t1, t2, args, K, nm, im, xs, g1, g2, -⟩⟩
  · exact ⟨hz, .inl ⟨vs, g1⟩⟩
  · exact ⟨hz, .inr ⟨s', f', fa, fi, t1, t2, args, K, rfl, store_wf_of hz, g1, by rw [hf]; exact g2⟩⟩

end

end Jeongbon.Assemble.React
