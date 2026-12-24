import Jeongbon.Assemble.Seq
import Jeongbon.Logic.Host
import Jeongbon.Trusted.Wasm.Imp

/-!
# 바깥 함수를 부르는 코드의 WP (무신뢰, design.md 8.12의 2)

`HW Φ w z l`: 세상이 `w`일 때 `(z; l)`에서 시작하면, 순차 구간은 유한히 끝나 `Φ w`에 닿거나 바깥 함수를 부르는 자리에
닿고, 바깥이 약속(`HostFn`)대로 접근하고 돌려주면 그 뒤가 다시 `HW`이다. 가장 큰 불변식으로 정의해서, 바깥과
영원히 주고받는 코드도 담는다.
-/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules

/-- 바깥 함수 `f`가 불린 동안: 불변식 `J`가 모든 허락된 접근에서 지켜지고, 돌아온 때 `Post`이다 -/
def HC {W : Type} (f : HostFn W) (p : f.P) (s : store) (Post : W → store → List val → Prop) : Prop :=
  ∃ J : f.P → store → Prop, J p s ∧ ∀ p s, J p s → store.wf s → NoShared s →
    (∀ x s', f.reqAcc p x → HostAccess s x s' → store.wf s' ∧ NoShared s' ∧ f.okAcc p x ∧ J (f.nextAcc p x) s') ∧
    (∀ vs, f.reqRet p vs → WellTyped s vs f.results → Post (f.done p vs) s vs)

theorem HC.mono {W : Type} {f : HostFn W} {p : f.P} {s : store} {Q Q' : W → store → List val → Prop} (h : HC f p s Q)
    (hq : ∀ w s vs, Q w s vs → Q' w s vs) : HC f p s Q' := by
  obtain ⟨J, h1, h2⟩ := h
  exact ⟨J, h1, fun p s hj hw hn => ⟨(h2 p s hj hw hn).1, fun vs h3 h4 => hq _ _ _ ((h2 p s hj hw hn).2 vs h3 h4)⟩⟩

theorem HC.acc {W : Type} {f : HostFn W} {p : f.P} {s : store} {Q : W → store → List val → Prop} (h : HC f p s Q) (hw : store.wf s) (hn : NoShared s)
    {x : Access} {s' : store} (hr : f.reqAcc p x) (ha : HostAccess s x s') : store.wf s' ∧ NoShared s' ∧ f.okAcc p x ∧ HC f (f.nextAcc p x) s' Q := by
  obtain ⟨J, h1, h2⟩ := h
  obtain ⟨h3, h4, h5, h6⟩ := (h2 p s h1 hw hn).1 x s' hr ha
  exact ⟨h3, h4, h5, J, h6, h2⟩

theorem HC.ret {W : Type} {f : HostFn W} {p : f.P} {s : store} {Q : W → store → List val → Prop} (h : HC f p s Q) (hw : store.wf s) (hn : NoShared s)
    {vs : List val} (hr : f.reqRet p vs) (ht : WellTyped s vs f.results) : Q (f.done p vs) s vs := by
  obtain ⟨J, h1, h2⟩ := h
  exact (h2 p s h1 hw hn).2 vs hr ht

/-- 바깥 접근은 함수들을 바꾸지 않는다 -/
theorem hostAccess_funcs {s s' : store} {x : Access} (h : HostAccess s x s') : s'.FUNCS = s.FUNCS := by
  cases x <;> simp only [HostAccess] at h
  case memGrow => obtain ⟨mi, -, -, h⟩ := h; split at h <;> first | (obtain ⟨_, -, rfl⟩ := h; rfl) | (subst h; rfl)
  case tableGrow => obtain ⟨_, _, _, _, -, -, -, h⟩ := h; split at h <;> first | (obtain ⟨_, -, rfl⟩ := h; rfl) | (subst h; rfl)
  case memWrite => obtain ⟨_, -, -, -, -, rfl⟩ := h; rfl
  case globalSet => obtain ⟨_, _, -, -, -, rfl⟩ := h; rfl
  case tableSet => obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := h; rfl
  all_goals (rw [h.1])

universe u

/-- 바깥 함수들의 뜻: 세상의 타입 `W`와, 이름·타입·인자로 불렀을 때 돌아온 뒤의 세상, 저장소, 결과가 만족할 조건을
호출 전의 조건으로 바꾸는 `run`. 바깥이 `HostFn`이든 성분의 import(ABI 프로그램)이든 이 꼴이면 아래의 규칙을 모두 쓴다. -/
structure HostT where
  W : Type u
  run : String → List valtype → List valtype → List val → W → store → (W → store → List val → Prop) → Prop
  mono : ∀ {nm t1 t2 args w s Q Q'}, (∀ w s vs, Q w s vs → Q' w s vs) → run nm t1 t2 args w s Q → run nm t1 t2 args w s Q'

/-- `ImpSpec`이 약속한 바깥 함수들 -/
abbrev _root_.Jeongbon.Wasm.ImpSpec.host (S : ImpSpec) : HostT.{0} where
  W := S.W
  run nm t1 t2 args w s Q := ∃ f, S.find nm = some f ∧ f.params = t1 ∧ f.results = t2 ∧ f.okCall w args ∧ HC f (f.start w args) s Q
  mono := fun h ⟨f, h1, h2, h3, h4, h5⟩ => ⟨f, h1, h2, h3, h4, h5.mono h⟩

instance : Coe ImpSpec HostT.{0} := ⟨ImpSpec.host⟩

section
variable (I : Impl) (S : HostT.{u}) (names : Nat → Option String) (R : Foot) (Φ : S.W → state → List instr → Prop)

/-- 바깥 함수를 부르는 자리. 돌아온 뒤는 `X`이다. -/
def HostAt (X : S.W → state → List instr → Prop) (w : S.W) (z : state) (l : List instr) : Prop :=
  ∃ s F fa fi nm t1 t2 args K, z = .«%;%» s F ∧ AtHost F l fa fi t1 t2 args K ∧ store.wf s ∧ s.FUNCS[fa]? = some fi ∧
    names fa = some nm ∧ S.run nm t1 t2 args w s (fun w' s' vs => X w' (.«%;%» s' F) (K (vs.map val.to_instr)))

def HWF (X : S.W → state → List instr → Prop) (w : S.W) (z : state) (l : List instr) : Prop :=
  WPA I R (fun z l => Φ w z l ∨ HostAt S names X w z l) z l

def HW (w : S.W) (z : state) (l : List instr) : Prop :=
  ∃ X : S.W → state → List instr → Prop, X w z l ∧ ∀ w z l, X w z l → HWF I S names R Φ X w z l
end

section
variable {I : Impl} {S : HostT.{u}} {names : Nat → Option String} {R : Foot} {Φ : S.W → state → List instr → Prop}

theorem HostAt.mono {X Y : S.W → state → List instr → Prop} (h : ∀ w z l, X w z l → Y w z l) {w z l} (h1 : HostAt S names X w z l) :
    HostAt S names Y w z l := by
  obtain ⟨s, F, fa, fi, nm, t1, t2, args, K, e, a1, a2, a3, a4, a7⟩ := h1
  exact ⟨s, F, fa, fi, nm, t1, t2, args, K, e, a1, a2, a3, a4, S.mono (fun _ _ _ h2 => h _ _ _ h2) a7⟩

theorem wpa_mono {Φ Ψ : state → List instr → Prop} (h : ∀ z l, Φ z l → Ψ z l) {z l} (h1 : WPA I R Φ z l) : WPA I R Ψ z l := by
  useI I, noHost; exact WPK.mono h h1

theorem wpa_bind {Φ Ψ : state → List instr → Prop} (h : ∀ z l, Φ z l → WPA I R Ψ z l) {z l} (h1 : WPA I R Φ z l) : WPA I R Ψ z l := by
  unfold WPA at *
  useI I, noHost
  induction h1 with
  | done h2 => exact h _ _ h2
  | trap a b c d => exact .trap a b c d
  | step a b c d e f _ ih => exact .step a b c d e f ih

theorem HWF.mono {X Y : S.W → state → List instr → Prop} (h : ∀ w z l, X w z l → Y w z l) {w z l} (h1 : HWF I S names R Φ X w z l) :
    HWF I S names R Φ Y w z l := wpa_mono (fun _ _ h2 => h2.imp id (HostAt.mono h)) h1

theorem HW.unfold {w z l} (h : HW I S names R Φ w z l) : HWF I S names R Φ (HW I S names R Φ) w z l := by
  obtain ⟨X, h1, h2⟩ := h
  exact (h2 _ _ _ h1).mono fun w z l h3 => ⟨X, h3, h2⟩

/-- 여귀납: `X`인 자리마다 한 번 이상 바깥을 거쳐 다시 `X`이거나 이미 증명된 자리로 간다 -/
theorem HW.coind (X : S.W → state → List instr → Prop)
    (h : ∀ w z l, X w z l → HWF I S names R Φ (fun w z l => X w z l ∨ HW I S names R Φ w z l) w z l) {w z l} (h1 : X w z l) :
    HW I S names R Φ w z l :=
  ⟨fun w z l => X w z l ∨ HW I S names R Φ w z l, .inl h1, fun w z l h2 => h2.elim (h w z l) fun h3 => h3.unfold.mono fun _ _ _ h4 => .inr h4⟩

theorem HW.fold {w z l} (h : HWF I S names R Φ (HW I S names R Φ) w z l) : HW I S names R Φ w z l :=
  HW.coind (fun w z l => HWF I S names R Φ (HW I S names R Φ) w z l) (fun _ _ _ h => h.mono fun _ _ _ h1 => .inr h1) h

/-- 순차 구간 하나를 돌고 이어 간다 -/
theorem hw_run {w z l} (h : WPA I R (HW I S names R Φ w) z l) : HW I S names R Φ w z l :=
  .fold (wpa_bind (fun _ _ h1 => h1.unfold) h)

theorem hw_done {w z l} (h : Φ w z l) : HW I S names R Φ w z l := .fold (wpa_done (.inl h))

theorem hw_host {w z l} (h : HostAt S names (HW I S names R Φ) w z l) : HW I S names R Φ w z l := .fold (wpa_done (.inr h))

/-! ## 끝과 스텝 -/

variable {X : S.W → state → List instr → Prop}

abbrev Vals (Φ : state → List instr → Prop) : Prop := ∀ z l, Φ z l → state.wf z ∧ ∃ vs : List val, l = vs.map val.to_instr

theorem HostAt.wf {w z l} (h : HostAt S names X w z l) : state.wf z := by
  obtain ⟨s, F, fa, fi, nm, t1, t2, args, K, rfl, a1, a2, -⟩ := h; exact .«%;%» a2 a1.wfF

theorem HostAt.act (I : Impl) {w z l} (h : HostAt S names X w z l) : Active l := by
  obtain ⟨s, F, fa, fi, nm, t1, t2, args, K, rfl, a1, a2, a3, -⟩ := h; exact a1.act I a2 a3

theorem HostAt.stop (I : Impl) {w z l} (h : HostAt S names X w z l) {c'} : ¬ IStep I noHost (.«%;%» z l) c' := by
  obtain ⟨s, F, fa, fi, nm, t1, t2, args, K, rfl, a1, a2, a3, -⟩ := h; exact a1.nostep I a2 a3

theorem hwf_wf {w z l} (hΦ : Vals (Φ w)) (h : HWF I S names R Φ X w z l) : state.wf z :=
  wpa_wf (fun _ _ h => h.elim (fun h => (hΦ _ _ h).1) (·.wf)) h

theorem hwf_step {w} {s s' : store} {f f' : frame} {l l' : List instr} (hΦ : Vals (Φ w)) (h : HWF I S names R Φ X w (.«%;%» s f) l)
    (hs : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) : Deep R l l' ∧ HWF I S names R Φ X w (.«%;%» s' f') l' := by
  cases h with
  | done h =>
    rcases h with h | h
    · exact (no_step_end (.inl (hΦ _ _ h).2) hs).elim
    · exact (h.stop I hs).elim
  | trap ht hz hl h =>
    useI I, noHost
    obtain ⟨e, h', -, -⟩ := step_trap hs h
    exact ⟨.inl ht, .trap ht (e ▸ hz) (step_trap_wf hs h) h'⟩
  | step _ _ _ _ _ hk hw => exact ⟨(hk _ _ hs).2, hw _ _ hs⟩

theorem active_vals {vs : List val} : ¬ Active (vs.map val.to_instr) := by
  rintro ⟨ws, j, r, h, -, hj, -⟩
  have := valsOf_all (h ▸ valsOf_map vs) j (by simp); simp_all

theorem hwf_vals {w z l} {vs : List val} (h : HWF I S names R Φ X w z l) (hv : valsOf l = some vs) : Φ w z l := by
  have hna : ¬ Active l := by
    rintro ⟨ws, j, r, rfl, -, hj, -⟩
    have := valsOf_all hv j (by simp); simp_all
  cases h with
  | done h => exact h.resolve_right fun h => hna (h.act I)
  | trap _ _ _ h =>
    obtain ⟨ws, r, -, rfl⟩ := h
    have := valsOf_all hv .TRAP (by simp); simp [isValI] at this
  | step ha _ _ _ _ _ _ => exact (hna ha).elim

theorem hwf_trap {w z} (hΦ : Vals (Φ w)) (h : HWF I S names R Φ X w z [.TRAP]) : R.trap := by
  have hna : ¬ Active [instr.TRAP] := fun ha => by
    useI I, noHost
    exact not_active_esc (vs := []) (r := []) (j := .TRAP) (by simp [AllVal]) (Or.inl rfl) (by simpa using ha)
  cases h with
  | done h =>
    rcases h with h | h
    · obtain ⟨-, vs, hv⟩ := hΦ _ _ h
      have := valsOf_all (hv ▸ valsOf_map vs) .TRAP (by simp); simp [isValI] at this
    · exact (hna (h.act I)).elim
  | trap ht _ _ _ => exact ht
  | step ha _ _ _ _ _ _ => exact (hna ha).elim

theorem hwf_not_exn {w z} {a : Nat} (hΦ : Vals (Φ w)) (h : HWF I S names R Φ X w z [.«REF.EXN_ADDR» a, .THROW_REF]) : False := by
  have hna : ¬ Active [instr.«REF.EXN_ADDR» a, .THROW_REF] := fun ha => by
    useI I, noHost
    exact not_active_esc (vs := [.«REF.EXN_ADDR» a]) (r := []) (j := .THROW_REF) (by simp [AllVal, isValI]) (Or.inr rfl) (by simpa using ha)
  cases h with
  | done h =>
    rcases h with h | h
    · obtain ⟨-, vs, hv⟩ := hΦ _ _ h
      have := valsOf_all (hv ▸ valsOf_map vs) .THROW_REF (by simp); simp [isValI] at this
    · exact hna (h.act I)
  | trap _ _ _ h =>
    obtain ⟨ws, r, -, h⟩ := h
    have hm := congrArg (instr.TRAP ∈ ·) h; simp at hm
  | step ha _ _ _ _ _ _ => exact hna ha

/-- 호스트를 부르는 자리에 섰다면 그 자리는 `HostAt`이다 -/
theorem hwf_calling {w} {s : store} {f : frame} {l : List instr} {fa : Nat} {args : List val} (hΦ : Vals (Φ w)) (h : HWF I S names R Φ X w (.«%;%» s f) l)
    (hc : CallingHost I s f l fa args) : HostAt S names X w (.«%;%» s f) l := by
  obtain ⟨hno, s', r, c', hst⟩ := hc
  cases c' with | «%;%» z' l' => cases z' with | «%;%» s1 f1 =>
  cases h with
  | done h => exact h.resolve_left fun h => no_step_end (.inl (hΦ _ _ h).2) hst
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

end Jeongbon.Assemble
