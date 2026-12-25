import Jeongbon.Assemble.UWP

/-!
# 성분 프로그램 WP 위의 공통 규칙 1: 값 변환과 안쪽 호출 (무신뢰, design.md 8.12.1의 2)

- `Own`: 태스크 `task`와 스레드 `me`를 돌리는 동안의 호스트 상태. 기준 상태 `b`에서 이 둘만 바뀌었다.
- `t_tk`, `t_th`, `t_val`, …: `TWP`를 한 걸음씩 나아가는 규칙. 새 호스트 상태는 `Own`으로만 안다.
- `inner_run`: 호스트가 게스트 함수를 부르는 일(`realloc`, 소멸자). `uwp_twp`: `UWP`에서 `TWP`로.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

/-- 계약 `K`가 맞다: 이름마다 그 함수가 있고, 코어 호출이 계약대로 돈다 -/
def KOk (E : Env0) (K : Contracts) : Prop :=
  ∀ nm P s vs, StOk E s → nm ∈ K.names → K.pre nm P s vs → ∃ fa fi t1 t2, expB E.mi.EXPORTS nm fa = true ∧ E.F[fa]? = some fi ∧ E.tys[fa]? = some (t1, t2) ∧
    (ArgsOk s vs t1 → ∀ (H : HostT.{u}) (w : H.W), HW E.I H E.names (Ft P E.C.depth)
      (fun w' z l => w' = w ∧ state.wf z ∧ ∃ s' f vs', z = .«%;%» s' f ∧ l = vs'.map val.to_instr ∧ (coreResults vs').isSome ∧ (StOk E s' → K.post nm s vs s' vs'))
      w (.«%;%» s ⟨[], emptyInst⟩) (vs.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF fi.TYPE.to_typeuse]))

structure Own (b : HState) (V : HV) (task me : Nat) (tk : TaskObj) (th : ThreadObj) (g : Nat → Option Nat) (n : Nat) (ml : Bool) (e : Option Nat) (hs : HState) : Prop where
  rel : Rel V { hs with mayLeave := true }
  ml : hs.mayLeave = ml
  ex : hs.exclusive = e
  sk : SK0 (fun o => o = task ∨ o = me) b hs
  tsk : hs.task? task = some tk
  thr : hs.thread? me = some th
  tab : TabOk hs.threads g n

section
variable {b : HState} {V : HV} {task me : Nat} {tk : TaskObj} {th : ThreadObj} {g : Nat → Option Nat} {n : Nat} {ml : Bool} {e : Option Nat} {hs : HState}

theorem Own.ne (h : Own b V task me tk th g n ml e hs) : task ≠ me := by
  rintro rfl
  have h1 := tsk_obj.mp h.tsk; rw [thr_obj.mp h.thr] at h1; cases h1

theorem Own.nb (h : Own b V task me tk th g n ml e hs) : tk.numBorrows = V.nb task := h.rel.nb _ _ h.tsk

theorem sk0_tsk {x : Nat → Prop} {o : Nat} {t t' : TaskObj} (h : hs.task? o = some t) (hx : x o) : SK0 x hs (hs.setObj o (.task t')) := by
  have hl := obj_lt (tsk_obj.mp h)
  refine ⟨by simp [HState.setObj], fun u y h0 h1 => ?_, fun u y h0 h1 => .inl ?_, fun u y h0 h1 => ⟨y.numBorrows, ?_⟩, rfl⟩
  all_goals have hne : u ≠ o := fun e => h0 (e ▸ hx)
  · rw [thr_obj, obj_set _ _ _ _ hl, if_neg hne]; exact thr_obj.mp h1
  · rw [thr_obj, obj_set _ _ _ _ hl, if_neg hne] at h1; exact thr_obj.mpr h1
  · rw [tsk_obj, obj_set _ _ _ _ hl, if_neg hne]; exact tsk_obj.mp h1

theorem sk0_thr {x : Nat → Prop} {o : Nat} {t t' : ThreadObj} (h : hs.thread? o = some t) (hx : x o) : SK0 x hs (hs.setObj o (.thread t')) := by
  have hl := obj_lt (thr_obj.mp h)
  refine ⟨by simp [HState.setObj], fun u y h0 h1 => ?_, fun u y h0 h1 => .inl ?_, fun u y h0 h1 => ⟨y.numBorrows, ?_⟩, rfl⟩
  all_goals have hne : u ≠ o := fun e => h0 (e ▸ hx)
  · rw [thr_obj, obj_set _ _ _ _ hl, if_neg hne]; exact thr_obj.mp h1
  · rw [thr_obj, obj_set _ _ _ _ hl, if_neg hne] at h1; exact thr_obj.mpr h1
  · rw [tsk_obj, obj_set _ _ _ _ hl, if_neg hne]; exact tsk_obj.mp h1

theorem sk0_same {x : Nat → Prop} {hs' : HState} (h : hs'.objs = hs.objs) (h1 : hs'.deterministic = hs.deterministic) : SK0 x hs hs' := by
  have e : ∀ o, hs'.obj o = hs.obj o := fun o => by unfold HState.obj; rw [h]
  exact ⟨by rw [h]; exact Nat.le_refl _, fun o t _ h2 => thr_obj.mpr ((e o).trans (thr_obj.mp h2)), fun o t _ h2 => .inl (thr_obj.mpr ((e o).symm.trans (thr_obj.mp h2))),
    fun o t _ h2 => ⟨t.numBorrows, tsk_obj.mpr ((e o).trans (tsk_obj.mp h2))⟩, h1⟩

theorem Own.setTk (h : Own b V task me tk th g n ml e hs) (t' : TaskObj) (hb : t'.numBorrows = tk.numBorrows) (hc : StGo tk.state t'.state := by exact .inl rfl) (ha : t'.args = tk.args ∨ V.pr task = [] := by exact .inl rfl) : Own b V task me t' th g n ml e (hs.setObj task (.task t')) := by
  have hl := obj_lt (tsk_obj.mp h.tsk)
  refine ⟨h.rel.tsk' (o := task) (t := tk) h.tsk hb hc ha, h.ml, h.ex, h.sk.trans (sk0_tsk h.tsk (.inl rfl)), ?_, ?_, h.tab⟩
  · rw [tsk_obj, obj_set _ _ _ _ hl, if_pos rfl]
  · rw [thr_obj, obj_set _ _ _ _ hl, if_neg h.ne.symm]; exact thr_obj.mp h.thr

theorem Own.setTh (h : Own b V task me tk th g n ml e hs) (t' : ThreadObj) : Own b V task me tk t' g n ml e (hs.setObj me (.thread t')) := by
  have hl := obj_lt (thr_obj.mp h.thr)
  refine ⟨h.rel.thr (o := me) (t := th) h.thr t', h.ml, h.ex, h.sk.trans (sk0_thr h.thr (.inr rfl)), ?_, ?_, h.tab⟩
  · rw [tsk_obj, obj_set _ _ _ _ hl, if_neg h.ne]; exact tsk_obj.mp h.tsk
  · rw [thr_obj, obj_set _ _ _ _ hl, if_pos rfl]

theorem Own.setMl (h : Own b V task me tk th g n ml e hs) (m : Bool) : Own b V task me tk th g n m e { hs with mayLeave := m } :=
  ⟨h.rel, rfl, h.ex, h.sk.trans (sk0_same rfl rfl), h.tsk, h.thr, h.tab⟩

theorem Own.setEx (h : Own b V task me tk th g n ml e hs) (e' : Option Nat) : Own b V task me tk th g n ml e' { hs with exclusive := e' } :=
  ⟨h.rel.same rfl rfl rfl h.rel.bp h.rel.nw, h.ml, rfl, h.sk.trans (sk0_same rfl rfl), h.tsk, h.thr, h.tab⟩

theorem Own.setTab (h : Own b V task me tk th g n ml e hs) {t : Table} {g' : Nat → Option Nat} {n' : Nat} (ht : TabOk t g' n') : Own b V task me tk th g' n' ml e { hs with threads := t } :=
  ⟨h.rel.same rfl rfl rfl h.rel.bp h.rel.nw, h.ml, h.ex, h.sk.trans (sk0_same rfl rfl), h.tsk, h.thr, ht⟩

/-- 값 층의 일이 끝난 뒤 -/
theorem Own.val (h : Own b V task me tk th g n true e hs) {V' : HV} {hs' : HState} (h1 : Rel V' hs') (h2 : SK hs hs') : ∃ k, Own b V' task me { tk with numBorrows := k } th g n true e hs' := by
  obtain ⟨k, h3⟩ := h2.tsk _ _ id h.tsk
  exact ⟨k, h1.same rfl rfl rfl h1.bp h1.nw, h1.ml, h2.ex.trans h.ex, h.sk.trans (h2.toSK0.wk fun _ h => h.elim), h3, h2.thr _ _ id h.thr, h2.tab _ _ h.tab⟩

theorem Own.rel' (h : Own b V task me tk th g n true e hs) : Rel V hs := h.rel.same rfl rfl h.ml h.rel.bp h.rel.nw

end

/-- 메모가 있는 스레드는 있는 스레드다 -/
def LOk {Λ : Type u} (L : Nat → Option Λ) (hs : HState) : Prop := ∀ i, L i ≠ none → ∃ t, hs.thread? i = some t

theorem LOk.fresh {Λ : Type u} {L : Nat → Option Λ} {hs : HState} (h : LOk L hs) {i : Nat} (hi : hs.objs.length ≤ i) : L i = none := by
  cases h1 : L i with
  | none => rfl
  | some l => obtain ⟨t, h2⟩ := h i (by rw [h1]; simp); have := thr_lt h2; omega

theorem LOk.sk {Λ : Type u} {L : Nat → Option Λ} {hs hs' : HState} (h : LOk L hs) (h1 : SK hs hs') : LOk L hs' :=
  fun i hi => by obtain ⟨t, h2⟩ := h i hi; exact ⟨t, h1.thr _ _ id h2⟩

theorem updL_id {Λ : Type u} {L : Nat → Option Λ} {i : Nat} (h : L i = none) (x : Option Λ) : updL (updL L i x) i none = L := by
  funext j; unfold updL; split
  · rename_i e; rw [e, h]
  · rfl

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ} {X : Sem E.C Λ} {An : List (CoreValType × Nat) → SP E.C Λ} {Go : Body → SP E.C Λ} {cn : Canon} {a : Nat} {α β : Type}
variable {b : HState} {V : HV} {task : Nat} {tk : TaskObj} {th : ThreadObj} {g : Nat → Option Nat} {n : Nat} {ml : Bool} {e : Option Nat} {hs : HState}
variable {q : RSpec.Ph E.C.W} {L : Nat → Option Λ} {d : Bool} {s : store} {Q : β → SP E.C Λ}

theorem t_get {f : HState → Prog β} (h : TWP E S X An Go cn a (f hs) Q ⟨q, hs, L, d, none⟩ s) : TWP E S X An Go cn a (getState.bind f) Q ⟨q, hs, L, d, none⟩ s := h
theorem t_self {f : Nat → Prog β} (h : TWP E S X An Go cn a (f a) Q ⟨q, hs, L, d, none⟩ s) : TWP E S X An Go cn a (currentThread.bind f) Q ⟨q, hs, L, d, none⟩ s := h
theorem t_pure {x : α} {f : α → Prog β} (h : TWP E S X An Go cn a (f x) Q ⟨q, hs, L, d, none⟩ s) : TWP E S X An Go cn a ((Prog.ret x).bind f) Q ⟨q, hs, L, d, none⟩ s := h

theorem t_getTask (h : hs.task? task = some tk) {f : TaskObj → Prog β} (h1 : TWP E S X An Go cn a (f tk) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E S X An Go cn a ((getTask task).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  show TWP E S X An Go cn a ((need (hs.task? task)).bind f) Q _ s
  rw [h]; exact h1
theorem t_getThread {o : Nat} (h : hs.thread? o = some th) {f : ThreadObj → Prog β} (h1 : TWP E S X An Go cn a (f th) Q ⟨q, hs, L, d, none⟩ s) :
    TWP E S X An Go cn a ((getThread o).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  show TWP E S X An Go cn a ((need (hs.thread? o)).bind f) Q _ s
  rw [h]; exact h1

theorem keep_tk {live} (h : hs.task? task = some tk) (t' : TaskObj) (hr : t'.resolver = tk.resolver := by rfl) : Keep a live hs (hs.setObj task (.task t')) := by
  have h1 := sk0_tsk (x := fun o => o = task) (t' := t') h rfl
  have hne : ∀ o t, hs.thread? o = some t → o ≠ task := by rintro o t h2 rfl; rw [thr_obj, tsk_obj.mp h] at h2; cases h2
  refine ⟨h1.len, fun o t h2 => ⟨t, h1.thr o t (hne o t h2) h2, rfl, rfl, .inl⟩, fun o t h2 => ?_, fun o t h2 h3 => h3.back h2 (h1.thr o t (hne o t h2) h2) rfl fun k h4 => by
    by_cases e : t.task = task
    · rw [e] at h4 ⊢; rw [h] at h4; cases h4
      exact ⟨t', by rw [tsk_obj, obj_set _ _ _ _ (obj_lt (tsk_obj.mp h)), if_pos rfl], hr⟩
    · obtain ⟨n, h5⟩ := h1.tsk _ _ e h4; exact ⟨_, h5, rfl⟩⟩
  have : o ≠ task := by rintro rfl; rw [thr_obj, obj_set _ _ _ _ (obj_lt (tsk_obj.mp h)), if_pos rfl] at h2; cases h2
  rcases h1.thn o t this h2 with h3 | h3
  · exact .inl ⟨t, h3⟩
  · exact .inr ⟨h3.1, h3.2.1⟩

theorem keep_th {live} (h : hs.thread? a = some th) {t' : ThreadObj} (h1 : t'.tid = th.tid) (h2 : t'.status = th.status) (hk : t'.task = th.task := by rfl) : Keep a live hs (hs.setObj a (.thread t')) := by
  have e := thr_set h t'
  refine ⟨by simp [HState.setObj], fun o t h3 => ?_, fun o t h3 => ?_, fun o t h3 h4 => by
    have ts : ∀ tk, hs.task? t.task = some tk → ∃ tk', (hs.setObj a (.thread t')).task? t.task = some tk' ∧ tk'.resolver = tk.resolver := fun tk h => ⟨tk, TS.set ‹hs.thread? a = some th› _ _ _ h, rfl⟩
    by_cases h5 : o = a
    · subst h5; rw [h] at h3; cases h3; exact h4.back h (by rw [e, if_pos rfl]) hk ts
    · exact h4.back h3 (by rw [e, if_neg h5]; exact h3) rfl ts⟩
  · by_cases h4 : o = a
    · subst h4; rw [h] at h3; cases h3; exact ⟨t', by rw [e, if_pos rfl], h1, h2, fun _ => .inr (.inr rfl)⟩
    · exact ⟨t, by rw [e, if_neg h4]; exact h3, rfl, rfl, .inl⟩
  · rw [e] at h3; split at h3
    · rename_i h4; subst h4; exact .inl ⟨_, h⟩
    · exact .inl ⟨_, h3⟩

theorem keep_same {live} {hs' : HState} (h : hs'.objs = hs.objs) : Keep a live hs hs' := by
  have e : ∀ u, hs'.thread? u = hs.thread? u := fun u => by unfold HState.thread? HState.obj; rw [h]
  exact ⟨by rw [h]; exact Nat.le_refl _, fun u t h => ⟨t, by rw [e]; exact h, rfl, rfl, .inl⟩, fun u t h => .inl ⟨t, by rw [e] at h; exact h⟩, fun u t h1 h2 => h2.back h1 (by rw [e]; exact h1) rfl fun tk h3 => ⟨tk, by unfold HState.task? HState.obj at *; rw [h]; exact h3, rfl⟩⟩

theorem t_tk (h : Own b V task a tk th g n ml e hs) {f : TaskObj → TaskObj} {k : Unit → Prog β} (hb : (f tk).numBorrows = tk.numBorrows)
    (h1 : ∀ hs', Own b V task a (f tk) th g n ml e hs' → TWP E S X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) (hc : StGo tk.state (f tk).state := by exact .inl rfl) (ha : (f tk).args = tk.args ∨ V.pr task = [] := by exact .inl rfl) (hr : (f tk).resolver = tk.resolver := by rfl) :
    TWP E S X An Go cn a ((Abi.modTask task f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  have e : hs.modTask task f = hs.setObj task (.task (f tk)) := by unfold HState.modTask; rw [tsk_obj.mp h.tsk]
  show _ ∧ _ ∧ _
  refine ⟨rfl, ?_, ?_⟩
  · show Keep a _ hs (hs.modTask task f); rw [e]; exact keep_tk h.tsk _ hr
  · show TWP E S X An Go cn a (k ()) Q ⟨q, hs.modTask task f, L, d, none⟩ s; rw [e]; exact h1 _ (h.setTk _ hb hc ha)

theorem t_th (h : Own b V task a tk th g n ml e hs) {f : ThreadObj → ThreadObj} {k : Unit → Prog β} (hb : (f th).tid = th.tid) (hc : (f th).status = th.status)
    (h1 : ∀ hs', Own b V task a tk (f th) g n ml e hs' → TWP E S X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) (hk : (f th).task = th.task := by rfl) :
    TWP E S X An Go cn a ((Abi.modThread a f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  show TWP E S X An Go cn a (((getThread a).bind fun t => setObj a (.thread (f t))).bind k) Q _ s
  rw [prog_assoc]
  refine t_getThread h.thr ⟨rfl, keep_th h.thr hb hc hk, h1 _ (h.setTh _)⟩

theorem t_modify {f : HState → HState} {k : Unit → Prog β} (hk : ∀ live, Keep a live hs (f hs)) (h1 : TWP E S X An Go cn a (k ()) Q ⟨q, f hs, L, d, none⟩ s) :
    TWP E S X An Go cn a ((Abi.modify f).bind k) Q ⟨q, hs, L, d, none⟩ s := ⟨rfl, hk _, h1⟩

/-- `enter_implicit_thread`의 끝: 배타 자리와 스레드 표 -/
def goEnter (t : TaskObj) (me : Nat) : Prog Bool := do
  if t.ft.async_ && HState.needsExclusive t then modify fun s => { s with exclusive := some me }
  let i ← (do
    let s ← getState
    let (i, h) ← need (s.threads.add me)
    putState { s with threads := h }
    pure i)
  modThread me fun th => { th with index := some i }
  pure true

theorem t_go (h2 : Own b V task a tk th g n ml e hs) (hn : n < TMAX ∨ TrapOk E.C q) {k : Bool → Prog β} {t : TaskObj} (ht : t.ft = tk.ft) (ht' : t.canon = tk.canon)
    (h1 : ∀ i hs', 0 < i → g i = none → Own b V task a tk { th with index := some i } (upd g i (some a)) (n + 1) ml
      (if tk.ft.async_ && HState.needsExclusive tk then some a else e) hs' → TWP E S X An Go cn a (k true) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E S X An Go cn a ((goEnter t a).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  refine twp_bind _ ?_
  have step : ∀ e' hs2, Own b V task a tk th g n ml e' hs2 → (∀ i hs', 0 < i → g i = none → Own b V task a tk { th with index := some i } (upd g i (some a)) (n + 1) ml e' hs' →
      TWP E S X An Go cn a (k true) Q ⟨q, hs', L, d, none⟩ s) → TWP E S X (fun _ _ _ => False) Go cn a (do
    let i ← (do
      let s ← getState
      let (i, h) ← need (s.threads.add a)
      putState { s with threads := h }
      pure i)
    Abi.modThread a fun th => { th with index := some i }
    pure true) (fun r w s => TWP E S X An Go cn a (k r) Q w s) ⟨q, hs2, L, d, none⟩ s := by
    intro e' hs2 h3 h4
    refine twp_bind _ (t_get ?_)
    by_cases hn' : n < TMAX
    · obtain ⟨i, t, h5, h6, h7, h8, h9⟩ := h3.tab.add hn' a
      rw [h5]
      refine ⟨rfl, keep_same rfl, ?_⟩
      exact t_th (h3.setTab h9) rfl rfl fun hs4 h10 => h4 i hs4 h6 h8 h10
    · cases h5 : hs2.threads.add a with
      | none => exact hn.resolve_left hn'
      | some x =>
        exfalso
        rcases add_cases' h3.tab (a := a) with h6 | h6
        · exact hn' h6
        · rw [h6] at h5; cases h5
  have hc0 : (t.ft.async_ && HState.needsExclusive t) = (tk.ft.async_ && HState.needsExclusive tk) := by unfold HState.needsExclusive; rw [ht, ht']
  unfold goEnter
  rw [hc0]
  split
  · rename_i hc
    refine t_modify (fun _ => keep_same rfl) (step _ _ (h2.setEx (some a)) fun i hs' a1 a2 a3 => h1 i hs' a1 a2 ?_)
    rw [if_pos hc]; exact a3
  · rename_i hc
    refine t_pure (step _ _ h2 fun i hs' a1 a2 a3 => h1 i hs' a1 a2 ?_)
    rw [if_neg hc]; exact a3

/-- `enter_implicit_thread` (기다리지 않을 때) -/
theorem t_enter (h : Own b V task a tk th g n ml e hs) (hw : tk.ft.async_ = false ∨ (V.bp ≤ 0 ∧ (HState.needsExclusive tk = true → e = none) ∧ V.nw = 0)) (hn : n < TMAX ∨ TrapOk E.C q) {k : Bool → Prog β}
    (h1 : ∀ i hs', 0 < i → g i = none → Own b V task a { tk with thread := some a } { th with index := some i } (upd g i (some a)) (n + 1) ml
      (if tk.ft.async_ && HState.needsExclusive tk then some a else e) hs' → TWP E S X An Go cn a (k true) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E S X An Go cn a ((enterImplicitThread task).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  unfold enterImplicitThread
  refine twp_bind _ ?_
  refine t_self (t_tk h rfl fun hs1 h2 => t_getTask h2.tsk ?_)
  have go : TWP E S X (fun _ _ _ => False) Go cn a (goEnter { tk with thread := some a } a) (fun r w s => TWP E S X An Go cn a (k r) Q w s) ⟨q, hs1, L, d, none⟩ s := by
    rw [← bind_ret (goEnter _ _)]
    exact t_go h2 hn rfl rfl fun i hs' a1 a2 a3 => h1 i hs' a1 a2 a3
  dsimp only
  split
  · rename_i ha
    refine t_get ?_
    obtain ⟨hb1, hx1, hn1⟩ := hw.resolve_left (by simpa using ha)
    rw [if_neg]
    · exact go
    · have hx := h2.ex; have hb := h2.rel.bp; have hc := h2.rel.nw
      dsimp only at hb hc
      have hx1 : HState.needsExclusive { tk with thread := some a } = true → e = none := hx1
      simp only [HState.hasBackpressure, h2.tsk, hb, hc, hn1, hx]
      simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or]
      refine ⟨by omega, fun h => ?_⟩
      rw [hx1 h.1] at h; simp at h
  · exact go

/-- `exit_implicit_thread` -/
theorem t_exit {i : Nat} (h : Own b V task a tk th g n ml e hs) (h0 : tk.thread = some a) (h2 : th.index = some i) (h3 : g i = some a) {k : Unit → Prog β}
    (h1 : ∀ hs', Own b V task a tk th (upd g i none) (n - 1) ml (if tk.ft.async_ && HState.needsExclusive tk then none else e) hs' → TWP E S X An Go cn a (k ()) Q ⟨q, hs', L, d, none⟩ s) :
    TWP E S X An Go cn a ((exitImplicitThread task).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  unfold exitImplicitThread
  refine twp_bind _ (t_getTask h.tsk ?_)
  rw [h0]
  refine t_getThread (o := a) h.thr ?_
  rw [h2]
  refine t_get ?_
  obtain ⟨t, h5, h6⟩ := h.tab.remove h3
  show TWP E S X _ Go cn a ((need (hs.threads.remove i)).bind _) _ _ s
  rw [h5]
  refine ⟨rfl, keep_same rfl, ?_⟩
  have h7 := h.setTab h6
  show TWP E S X _ Go cn a (if _ then _ else _) _ _ s
  split
  · rename_i hc
    refine t_modify (fun _ => keep_same rfl) (h1 _ ?_)
    rw [if_pos hc]; exact h7.setEx none
  · rename_i hc
    refine h1 _ ?_
    rw [if_neg hc]; exact h7

end
end Jeongbon.Assemble.React
