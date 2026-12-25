import Jeongbon.Assemble.SchedGo

/-!
# 호스트 상태에서 살아 있는 것만 보는 그림 (무신뢰, design.md 8.12.1의 2)

`HV`: 핸들 표를 함수로, 객체는 아직 뜻이 있는 것만 담는다. 스레드와 태스크, 객체의 개수처럼 증명하는 사람이 볼 일이 없는 것은
빠져 있고 `SK`가 따로 지킨다. `Rel V hs`가 실제 상태 `hs`와 잇는다.
핸들 동작(`HandleOp`)마다 `HV.op`가 그림에서의 뜻을 말하고 `op_sound`가 실제 동작으로 옮긴다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Abi

/-! ## 표 -/

def TMAX : Nat := 2 ^ 28 - 1

structure TabOk (t : Table) (g : Nat → Option Nat) (n : Nat) : Prop where
  get : ∀ i, t.get i = g i
  zero : t.arr[0]? = some none
  len : t.arr.length = 1 + t.free.length + n
  cnt : t.arr.countP Option.isSome = n
  lim : t.arr.length ≤ TMAX + 1
  free : ∀ i ∈ t.free, 0 < i ∧ t.arr[i]? = some none
  nod : t.free.Nodup

theorem TabOk.init : TabOk {} (fun _ => none) 0 := by
  refine ⟨fun i => ?_, rfl, rfl, rfl, by simp [TMAX], by simp, by simp⟩
  cases i <;> rfl

theorem TabOk.idx {t : Table} {g : Nat → Option Nat} {n i e : Nat} (h : TabOk t g n) (hi : g i = some e) : t.arr[i]? = some (some e) ∧ 0 < i ∧ 0 < n := by
  have h1 := h.get i
  rw [hi] at h1
  have h2 : t.arr[i]? = some (some e) := by
    unfold Table.get at h1
    cases h3 : t.arr[i]? with
    | none => rw [h3] at h1; cases h1
    | some x => rw [h3] at h1; simp at h1; rw [h1]
  refine ⟨h2, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h3
    · rw [h.zero] at h2; cases h2
    · exact h3
  · rw [← h.cnt, List.countP_pos_iff]; exact ⟨some e, List.mem_of_getElem? h2, rfl⟩

theorem TabOk.add {t : Table} {g : Nat → Option Nat} {n : Nat} (h : TabOk t g n) (hn : n < TMAX) (e : Nat) :
    ∃ i t', t.add e = some (i, t') ∧ 0 < i ∧ i < 2 ^ 28 ∧ g i = none ∧ TabOk t' (upd g i (some e)) (n + 1) := by
  have hlim := h.lim
  unfold Table.add
  cases hf : t.free.getLast? with
  | none =>
    have h0 : t.free = [] := by simpa using hf
    have hl := h.len
    rw [h0] at hl; simp at hl
    refine ⟨_, _, by rw [if_neg (by unfold TABLE_MAX_LENGTH; unfold TMAX at hn; omega)], by omega, by unfold TMAX at hn; omega, ?_, ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [← h.get]; unfold Table.get; rw [List.getElem?_eq_none (Nat.le_refl _)]; rfl
    · unfold Table.get upd
      by_cases e1 : i = t.arr.length
      · subst e1; simp
      · rw [if_neg e1, ← h.get i]; unfold Table.get
        dsimp only
        by_cases h2 : i < t.arr.length
        · rw [List.getElem?_append_left h2]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · dsimp only; rw [List.getElem?_append_left (by omega)]; exact h.zero
    · simp [h0]; omega
    · simp [List.countP_append, h.cnt]
    · simp; omega
    · simp [h0]
    · simp [h0]
  | some i =>
    have hne : t.free ≠ [] := by intro h0; simp [h0] at hf
    have hi : i = t.free.getLast hne := by rw [List.getLast?_eq_some_getLast hne] at hf; cases hf; rfl
    have hs : t.free = t.free.dropLast ++ [i] := by rw [hi]; exact (List.dropLast_concat_getLast hne).symm
    have hm : i ∈ t.free := by rw [hi]; exact List.getLast_mem hne
    obtain ⟨hi0, hia⟩ := h.free i hm
    have hil := (List.getElem?_eq_some_iff.mp hia).1
    have hnd := h.nod
    rw [hs, List.nodup_append] at hnd
    have hd : ∀ j ∈ t.free.dropLast, j ≠ i := fun j hj => hnd.2.2 j hj i (by simp)
    refine ⟨_, _, rfl, hi0, by unfold TMAX at hlim; omega, ?_, ⟨fun j => ?_, ?_, ?_, ?_, ?_, ?_, hnd.1⟩⟩
    · rw [← h.get]; unfold Table.get; rw [hia]; rfl
    · unfold Table.get upd
      dsimp only
      by_cases e1 : j = i
      · subst e1; simp [hil]
      · rw [if_neg e1, ← h.get j, List.getElem?_set_ne (fun h => e1 h.symm)]; rfl
    · dsimp only; rw [List.getElem?_set_ne (by omega)]; exact h.zero
    · have := h.len; rw [hs] at this; simp at this ⊢; omega
    · dsimp only
      rw [List.countP_set hil]
      have : t.arr[i] = none := by have := List.getElem?_eq_some_iff.mp hia; exact this.2
      rw [this, h.cnt]; simp
    · simpa using h.lim
    · intro j hj
      dsimp only
      rw [List.getElem?_set_ne (Ne.symm (hd j hj))]
      exact h.free j (by rw [hs]; exact List.mem_append_left _ hj)

theorem TabOk.remove {t : Table} {g : Nat → Option Nat} {n i e : Nat} (h : TabOk t g n) (hi : g i = some e) :
    ∃ t', t.remove i = some (e, t') ∧ TabOk t' (upd g i none) (n - 1) := by
  obtain ⟨h1, h2, h3⟩ := h.idx hi
  have hil := (List.getElem?_eq_some_iff.mp h1).1
  refine ⟨_, by unfold Table.remove; rw [h.get, hi]; rfl, ⟨fun j => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold Table.get upd
    dsimp only
    by_cases e1 : j = i
    · subst e1; simp [hil]
    · rw [if_neg e1, ← h.get j, List.getElem?_set_ne (fun h => e1 h.symm)]; rfl
  · dsimp only; rw [List.getElem?_set_ne (by omega)]; exact h.zero
  · have := h.len; simp; omega
  · dsimp only
    rw [List.countP_set hil]
    have : t.arr[i] = some e := (List.getElem?_eq_some_iff.mp h1).2
    rw [this, h.cnt]; simp
  · simpa using h.lim
  · intro j hj
    dsimp only
    rcases List.mem_append.mp hj with hj | hj
    · refine ⟨(h.free j hj).1, ?_⟩
      by_cases e1 : i = j
      · subst e1; simp [hil]
      · rw [List.getElem?_set_ne e1]; exact (h.free j hj).2
    · obtain rfl := List.mem_singleton.mp hj; exact ⟨h2, by simp [hil]⟩
  · rw [List.nodup_append]
    refine ⟨h.nod, by simp, fun a ha b hb e1 => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    subst e1; rw [(h.free a ha).2] at h1; cases h1

/-! ## 객체 -/

theorem obj_lt {hs : HState} {o : Nat} {x : Obj} (h : hs.obj o = some x) : o < hs.objs.length := (List.getElem?_eq_some_iff.mp h).1

theorem obj_set (hs : HState) (o : Nat) (y : Obj) (u : Nat) (h : o < hs.objs.length) : (hs.setObj o y).obj u = if u = o then some y else hs.obj u := by
  unfold HState.setObj HState.obj; dsimp only
  by_cases e : u = o
  · subst e; simp [h]
  · rw [if_neg e, List.getElem?_set_ne (fun h => e h.symm)]

theorem obj_new (hs : HState) (x : Obj) (u : Nat) : (hs.newObj x).2.obj u = if u = hs.objs.length then some x else hs.obj u := by
  unfold HState.newObj HState.obj; dsimp only
  by_cases e : u = hs.objs.length
  · subst e; simp
  · rw [if_neg e]
    by_cases h2 : u < hs.objs.length
    · rw [List.getElem?_append_left h2]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-! ## 그림 -/

structure HV where
  /-- 핸들 표와 든 개수 -/
  hd : Nat → Option Nat := fun _ => none
  n : Nat := 0
  /-- 아직 뜻이 있는 객체 (스레드와 태스크는 뺀다) -/
  ob : Nat → Option Obj := fun _ => none
  /-- 태스크마다 빌려 온 핸들의 수 -/
  nb : Nat → Nat := fun _ => 0
  /-- `backpressure`의 수 -/
  bp : Int := 0
  /-- 들어가려고 기다리는 호출의 수 -/
  nw : Nat := 0
  /-- 바깥이 취소를 요청한 적이 있는 태스크인가 -/
  cq : Nat → Bool := fun _ => false
  /-- 태스크마다, 바깥이 인자로 건넸고 아직 내리지 않은 스트림과 퓨처의 끝. 그동안 바깥은 그것을 만지지 못한다 -/
  pr : Nat → List Nat := fun _ => []

/-- 바깥이 `es`를 태스크 `o`의 인자로 건넸다 -/
def HV.prm (V : HV) (o : Nat) (es : List Nat) : HV := if es = [] then V else { V with pr := upd V.pr o es }
/-- 태스크 `o`의 인자 `es`를 다 내렸다 -/
def HV.clr (V : HV) (o : Nat) (es : List Nat) : HV := if es = [] then V else { V with pr := upd V.pr o [] }
@[simp] theorem HV.prm_nil (V : HV) (o : Nat) : V.prm o [] = V := rfl
@[simp] theorem HV.clr_nil (V : HV) (o : Nat) : V.clr o [] = V := rfl

/-- 스레드나 태스크인가 -/
def IsTT : Obj → Prop
  | .task _ | .thread _ => True
  | _ => False

/-- 잊어도 되는 객체: 바깥이 이것으로 할 수 있는 일이 없다 -/
def Dead : Obj → Prop
  | .subtask x => x.state.resolved = true
  | .send _ => False
  | _ => True

/-- 태스크의 상태와 취소 요청의 표시 -/
def CqOk (st : TaskState) (b : Bool) : Prop := (st = .PENDING_CANCEL → b = true) ∧ (st = .INITIAL ∨ st = .STARTED → b = false)

theorem CqOk.end {st : TaskState} {b : Bool} (h : st = .RESOLVED ∨ st = .CANCEL_DELIVERED) : CqOk st b := by
  rcases h with rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- 도는 스레드가 스스로 바꾸는 상태 -/
def StGo (st st' : TaskState) : Prop := st' = st ∨ st' = .RESOLVED ∨ st' = .CANCEL_DELIVERED ∨ (st' = .STARTED ∧ st = .INITIAL)

theorem CqOk.go {st st' : TaskState} {b : Bool} (h : CqOk st b) (h1 : StGo st st') : CqOk st' b := by
  rcases h1 with rfl | rfl | rfl | ⟨rfl, rfl⟩
  · exact h
  · exact .end (.inl rfl)
  · exact .end (.inr rfl)
  · exact ⟨by simp, fun _ => h.2 (.inl rfl)⟩

structure Rel (V : HV) (hs : HState) : Prop where
  hd : TabOk hs.handles V.hd V.n
  ob : ∀ o x, V.ob o = some x → hs.obj o = some x ∧ ¬ IsTT x
  dead : ∀ o x, hs.obj o = some x → V.ob o = some x ∨ Dead x
  nb : ∀ o t, hs.task? o = some t → t.numBorrows = V.nb o
  nbf : ∀ o, hs.objs.length ≤ o → V.nb o = 0
  ml : hs.mayLeave = true
  bp : hs.backpressure = V.bp
  nw : hs.numWaitingToEnter = V.nw
  cq : ∀ o t, hs.task? o = some t → CqOk t.state (V.cq o)
  cqf : ∀ o, hs.objs.length ≤ o → V.cq o = false
  pr : ∀ o e, e ∈ V.pr o → ∃ t, hs.task? o = some t ∧ e ∈ Val.endsList t.args

theorem Rel.init (d : Bool) : Rel {} (initMach d).hs :=
  ⟨.init, fun _ _ h => (by cases h), fun o x h => (by simp [initMach, HState.obj] at h), fun o t h => (by simp [initMach, HState.task?, HState.obj] at h), fun _ _ => rfl, rfl, rfl, rfl, fun o t h => (by simp [initMach, HState.task?, HState.obj] at h), fun _ _ => rfl, fun _ _ h => (by cases h)⟩

/-- `x`가 아닌 스레드와 태스크는 그대로다 (빌린 수만 바뀐다) -/
structure SK0 (x : Nat → Prop) (hs hs' : HState) : Prop where
  len : hs.objs.length ≤ hs'.objs.length
  thr : ∀ o t, ¬ x o → hs.thread? o = some t → hs'.thread? o = some t
  thn : ∀ o t, ¬ x o → hs'.thread? o = some t → hs.thread? o = some t ∨ (hs.objs.length ≤ o ∧ t.ready = none ∧ t.status ≠ .blocked)
  tsk : ∀ o t, ¬ x o → hs.task? o = some t → ∃ k, hs'.task? o = some { t with numBorrows := k }
  det : hs'.deterministic = hs.deterministic

theorem SK0.refl {x} (hs : HState) : SK0 x hs hs := ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ => .inl, fun _ t _ h => ⟨t.numBorrows, h⟩, rfl⟩
theorem SK0.trans {x} {a b c : HState} (h : SK0 x a b) (h' : SK0 x b c) : SK0 x a c :=
  ⟨Nat.le_trans h.len h'.len, fun o t h0 h1 => h'.thr o t h0 (h.thr o t h0 h1), fun o t h0 h1 => by
    rcases h'.thn o t h0 h1 with h2 | ⟨h2, h3⟩
    · exact h.thn o t h0 h2
    · exact .inr ⟨Nat.le_trans h.len h2, h3⟩, fun o t h0 h1 => by
    obtain ⟨k, h2⟩ := h.tsk o t h0 h1; obtain ⟨k', h3⟩ := h'.tsk o _ h0 h2; exact ⟨k', h3⟩, h'.det.trans h.det⟩
theorem SK0.wk {x y : Nat → Prop} {a b : HState} (h : SK0 x a b) (h1 : ∀ o, x o → y o) : SK0 y a b :=
  ⟨h.len, fun o t h0 => h.thr o t fun h2 => h0 (h1 o h2), fun o t h0 => h.thn o t fun h2 => h0 (h1 o h2), fun o t h0 => h.tsk o t fun h2 => h0 (h1 o h2), h.det⟩
/-- 새 객체는 빼지 않아도 된다 -/
theorem SK0.fresh {x y : Nat → Prop} {a b : HState} (h : SK0 x a b) (h1 : ∀ o, x o → y o ∨ (a.objs.length ≤ o ∧ ∀ t, b.thread? o = some t → t.ready = none ∧ t.status ≠ .blocked)) : SK0 y a b := by
  refine ⟨h.len, fun o t h0 h2 => ?_, fun o t h0 h2 => ?_, fun o t h0 h2 => ?_, h.det⟩
  · refine h.thr o t (fun h3 => ?_) h2
    rcases h1 o h3 with h4 | h4
    · exact h0 h4
    · have := thr_lt h2; omega
  · by_cases h3 : x o
    · rcases h1 o h3 with h4 | h4
      · exact (h0 h4).elim
      · exact .inr ⟨h4.1, h4.2 t h2⟩
    · exact h.thn o t h3 h2
  · refine h.tsk o t (fun h3 => ?_) h2
    rcases h1 o h3 with h4 | h4
    · exact h0 h4
    · have := obj_lt (hs := a) (o := o) (x := .task t) (by unfold HState.task? at h2; split at h2 <;> simp_all); omega

/-- 값 층의 일은 스레드와 태스크를 건드리지 않는다 (빌린 수만 바뀐다) -/
structure SK (hs hs' : HState) : Prop extends SK0 (fun _ => False) hs hs' where
  tab : ∀ g n, TabOk hs.threads g n → TabOk hs'.threads g n
  ex : hs'.exclusive = hs.exclusive

theorem SK.refl (hs : HState) : SK hs hs := ⟨.refl _, fun _ _ h => h, rfl⟩
theorem SK.trans {a b c : HState} (h : SK a b) (h' : SK b c) : SK a c :=
  ⟨h.toSK0.trans h'.toSK0, fun g n h1 => h'.tab g n (h.tab g n h1), h'.ex.trans h.ex⟩
theorem SK.keep {hs hs' : HState} (h : SK hs hs') (a : Nat) (live : Nat → Prop) : Keep a live hs hs' :=
  ⟨h.len, fun o t h1 => ⟨t, h.thr o t id h1, rfl, rfl, .inl⟩, fun o t h1 => by
    rcases h.thn o t id h1 with h2 | h2
    · exact .inl ⟨t, h2⟩
    · exact .inr ⟨h2.1, h2.2.1⟩, fun o t h1 h2 => h2.back h1 (h.thr o t id h1) rfl fun tk h3 => (h.tsk _ _ id h3).elim fun k h4 => ⟨_, h4, rfl⟩⟩
theorem SK.res {hs hs' : HState} (h : SK hs hs') {task : Nat} (h1 : Resolved hs task) : Resolved hs' task := by
  unfold Resolved at *
  cases h2 : hs.task? task with
  | none => rw [h2] at h1; cases h1
  | some t => obtain ⟨k, h3⟩ := h.tsk _ _ id h2; rw [h2] at h1; rw [h3]; exact h1

section
variable {V : HV} {hs : HState}

theorem thr_obj {hs : HState} {o : Nat} {t : ThreadObj} : hs.thread? o = some t ↔ hs.obj o = some (.thread t) := by
  unfold HState.thread?; split <;> simp_all
theorem tsk_obj {hs : HState} {o : Nat} {t : TaskObj} : hs.task? o = some t ↔ hs.obj o = some (.task t) := by
  unfold HState.task?; split <;> simp_all

theorem Rel.lt (h : Rel V hs) {o : Nat} {x : Obj} (ho : V.ob o = some x) : o < hs.objs.length := obj_lt (h.ob o x ho).1

theorem Rel.prf (h : Rel V hs) {o : Nat} (ho : hs.objs.length ≤ o) : V.pr o = [] := by
  cases hx : V.pr o with
  | nil => rfl
  | cons e l => obtain ⟨t, h1, -⟩ := h.pr o e (by rw [hx]; exact .head _); have := obj_lt (tsk_obj.mp h1); omega

/-- 넘기기로 한 끝은 바깥이 만지지 못한다 -/
theorem Rel.free (h : Rel V hs) {e : Nat} (h1 : hs.promised e = false) (o : Nat) : e ∉ V.pr o := by
  intro h2
  obtain ⟨t, h3, h4⟩ := h.pr o e h2
  have h5 := List.mem_of_getElem? (tsk_obj.mp h3)
  unfold HState.promised at h1
  rw [List.any_eq_false] at h1
  exact h1 _ h5 (by simpa using h4)

theorem Rel.prm (h : Rel V hs) {o : Nat} {t : TaskObj} (ho : hs.task? o = some t) : Rel (V.prm o (Val.endsList t.args)) hs := by
  unfold HV.prm; split
  · exact h
  · refine ⟨h.hd, h.ob, h.dead, h.nb, h.nbf, h.ml, h.bp, h.nw, h.cq, h.cqf, fun u e he => ?_⟩
    simp only [upd] at he; split at he
    · rename_i e1; exact ⟨t, e1 ▸ ho, he⟩
    · exact h.pr u e he

theorem Rel.clr (h : Rel V hs) (o : Nat) (es : List Nat) : Rel (V.clr o es) hs := by
  unfold HV.clr; split
  · exact h
  · refine ⟨h.hd, h.ob, h.dead, h.nb, h.nbf, h.ml, h.bp, h.nw, h.cq, h.cqf, fun u e he => ?_⟩
    simp only [upd] at he; split at he
    · cases he
    · exact h.pr u e he

theorem Rel.clr_pr (h : Rel V hs) {o : Nat} {t : TaskObj} (ho : hs.task? o = some t) : (V.clr o (Val.endsList t.args)).pr o = [] := by
  unfold HV.clr; split
  · rename_i e
    cases hx : V.pr o with
    | nil => rfl
    | cons x l => obtain ⟨t', h1, h2⟩ := h.pr o x (by rw [hx]; exact .head _); rw [ho] at h1; cases h1; rw [e] at h2; cases h2
  · simp [upd]

theorem Rel.fresh (h : Rel V hs) {o : Nat} (ho : hs.objs.length ≤ o) : V.ob o = none := by
  cases hx : V.ob o with
  | none => rfl
  | some x => have := h.lt hx; omega

/-- 살아 있는 객체 하나를 바꾼다 -/
theorem Rel.set (h : Rel V hs) {o : Nat} {x : Obj} (ho : V.ob o = some x) {y : Obj} (hy : ¬ IsTT y) : Rel { V with ob := upd V.ob o (some y) } (hs.setObj o y) := by
  obtain ⟨h1, h2⟩ := h.ob o x ho
  have hl := obj_lt h1
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, fun u t ht => ?_, fun u hu => h.nbf u (by simpa [HState.setObj] using hu), h.ml, h.bp, h.nw, fun u t ht => ?_, fun u hu => h.cqf u (by simpa [HState.setObj] using hu), fun u e he => ?_⟩
  rotate_right
  · obtain ⟨t, h3, h4⟩ := h.pr u e he
    refine ⟨t, ?_, h4⟩
    rw [tsk_obj, obj_set _ _ _ _ hl, if_neg]
    · exact tsk_obj.mp h3
    · rintro rfl; rw [tsk_obj.mp h3] at h1; cases h1; exact h2 trivial
  · rw [obj_set _ _ _ _ hl]; simp only [upd] at hz
    split at hz
    · rename_i e; rw [if_pos e]; cases hz; exact ⟨rfl, hy⟩
    · rename_i e; rw [if_neg e]; exact h.ob u z hz
  · rw [obj_set _ _ _ _ hl] at hz; simp only [upd]
    split at hz
    · rename_i e; rw [if_pos e]; exact .inl hz
    · rename_i e; rw [if_neg e]; exact h.dead u z hz
  · rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    split at ht
    · cases ht; exact (hy trivial).elim
    · exact h.nb u t (tsk_obj.mpr ht)
  · rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    split at ht
    · cases ht; exact (hy trivial).elim
    · exact h.cq u t (tsk_obj.mpr ht)

/-- 죽은 객체를 그림에서 지운다 -/
theorem Rel.drop (h : Rel V hs) {o : Nat} {x : Obj} (ho : V.ob o = some x) (hx : Dead x) : Rel { V with ob := upd V.ob o none } hs := by
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, h.nb, h.nbf, h.ml, h.bp, h.nw, h.cq, h.cqf, h.pr⟩
  · simp only [upd] at hz
    split at hz
    · cases hz
    · exact h.ob u z hz
  · by_cases e : u = o
    · subst e; rw [(h.ob u x ho).1] at hz; cases hz; exact .inr hx
    · simp only [upd, if_neg e]; exact h.dead u z hz

/-- 새 객체 -/
theorem Rel.new (h : Rel V hs) {x : Obj} (hx : ¬ IsTT x) : Rel { V with ob := upd V.ob hs.objs.length (some x) } (hs.newObj x).2 := by
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, fun u t ht => ?_, fun u hu => h.nbf u (by simp [HState.newObj] at hu; omega), h.ml, h.bp, h.nw, fun u t ht => ?_, fun u hu => h.cqf u (by simp [HState.newObj] at hu; omega), fun u e he => ?_⟩
  rotate_right
  · obtain ⟨t, h3, h4⟩ := h.pr u e he
    exact ⟨t, by rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt (obj_lt (tsk_obj.mp h3)))]; exact tsk_obj.mp h3, h4⟩
  · rw [obj_new]; simp only [upd] at hz
    split at hz
    · rename_i e; rw [if_pos e]; cases hz; exact ⟨rfl, hx⟩
    · rename_i e; rw [if_neg e]; exact h.ob u z hz
  · rw [obj_new] at hz; simp only [upd]
    split at hz
    · rename_i e; rw [if_pos e]; exact .inl hz
    · rename_i e; rw [if_neg e]; exact h.dead u z hz
  · rw [tsk_obj, obj_new] at ht
    split at ht
    · cases ht; exact (hx trivial).elim
    · exact h.nb u t (tsk_obj.mpr ht)
  · rw [tsk_obj, obj_new] at ht
    split at ht
    · cases ht; exact (hx trivial).elim
    · exact h.cq u t (tsk_obj.mpr ht)

/-- 그림에 없는 새 객체 (스레드, 태스크, 잊어도 되는 것) -/
theorem Rel.hid (h : Rel V hs) {x : Obj} (hx : Dead x) (hn : ∀ t, x = .task t → t.numBorrows = 0 ∧ t.state = .INITIAL) : Rel V (hs.newObj x).2 := by
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, fun u t ht => ?_, fun u hu => h.nbf u (by simp [HState.newObj] at hu; omega), h.ml, h.bp, h.nw, fun u t ht => ?_, fun u hu => h.cqf u (by simp [HState.newObj] at hu; omega), fun u e he => ?_⟩
  rotate_right
  · obtain ⟨t, h3, h4⟩ := h.pr u e he
    exact ⟨t, by rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt (obj_lt (tsk_obj.mp h3)))]; exact tsk_obj.mp h3, h4⟩
  · rw [obj_new, if_neg (Nat.ne_of_lt (h.lt hz))]; exact h.ob u z hz
  · rw [obj_new] at hz
    split at hz
    · cases hz; exact .inr hx
    · exact h.dead u z hz
  · rw [tsk_obj, obj_new] at ht
    split at ht
    · rename_i e; cases ht; rw [(hn _ rfl).1, h.nbf u (by omega)]
    · exact h.nb u t (tsk_obj.mpr ht)
  · rw [tsk_obj, obj_new] at ht
    split at ht
    · rename_i e; cases ht; rw [(hn _ rfl).2, h.cqf u (by omega)]; exact ⟨by simp, fun _ => rfl⟩
    · exact h.cq u t (tsk_obj.mpr ht)

/-- 스레드 객체를 고친다 -/
theorem Rel.thr (h : Rel V hs) {o : Nat} {t : ThreadObj} (ho : hs.thread? o = some t) (t' : ThreadObj) : Rel V (hs.setObj o (.thread t')) := by
  have hl := obj_lt (thr_obj.mp ho)
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, fun u t ht => ?_, fun u hu => h.nbf u (by simpa [HState.setObj] using hu), h.ml, h.bp, h.nw, fun u t ht => ?_, fun u hu => h.cqf u (by simpa [HState.setObj] using hu), fun u e he => ?_⟩
  rotate_right
  · obtain ⟨t, h3, h4⟩ := h.pr u e he
    refine ⟨t, ?_, h4⟩
    rw [tsk_obj, obj_set _ _ _ _ hl, if_neg]
    · exact tsk_obj.mp h3
    · rintro rfl; have := tsk_obj.mp h3; rw [thr_obj.mp ho] at this; cases this
  · obtain ⟨h1, h2⟩ := h.ob u z hz
    rw [obj_set _ _ _ _ hl, if_neg]
    · exact ⟨h1, h2⟩
    · rintro rfl; rw [thr_obj.mp ho] at h1; cases h1; exact h2 trivial
  · rw [obj_set _ _ _ _ hl] at hz
    split at hz
    · cases hz; exact .inr trivial
    · exact h.dead u z hz
  · rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    split at ht
    · cases ht
    · exact h.nb u t (tsk_obj.mpr ht)
  · rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    split at ht
    · cases ht
    · exact h.cq u t (tsk_obj.mpr ht)

/-- 태스크 객체를 고친다 -/
theorem Rel.tsk (h : Rel V hs) {o : Nat} {t : TaskObj} (ho : hs.task? o = some t) (t' : TaskObj) (hc : StGo t.state t'.state := by exact .inl rfl) (ha : t'.args = t.args ∨ V.pr o = [] := by exact .inl rfl) : Rel { V with nb := upd V.nb o t'.numBorrows } (hs.setObj o (.task t')) := by
  have hl := obj_lt (tsk_obj.mp ho)
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, fun u t ht => ?_, fun u hu => ?_, h.ml, h.bp, h.nw, fun u t ht => ?_, fun u hu => h.cqf u (by simpa [HState.setObj] using hu), fun u e he => ?_⟩
  rotate_right
  · obtain ⟨x, h3, h4⟩ := h.pr u e he
    by_cases e1 : u = o
    · subst e1; rw [ho] at h3; cases h3
      rcases ha with ha | ha
      · exact ⟨t', by rw [tsk_obj, obj_set _ _ _ _ hl, if_pos rfl], by rw [ha]; exact h4⟩
      · dsimp only at he; rw [ha] at he; cases he
    · exact ⟨x, by rw [tsk_obj, obj_set _ _ _ _ hl, if_neg e1]; exact tsk_obj.mp h3, h4⟩
  · obtain ⟨h1, h2⟩ := h.ob u z hz
    rw [obj_set _ _ _ _ hl, if_neg]
    · exact ⟨h1, h2⟩
    · rintro rfl; rw [tsk_obj.mp ho] at h1; cases h1; exact h2 trivial
  · rw [obj_set _ _ _ _ hl] at hz
    split at hz
    · cases hz; exact .inr trivial
    · exact h.dead u z hz
  · rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    simp only [upd]
    split at ht
    · rename_i e; cases ht; rw [if_pos e]
    · rename_i e; rw [if_neg e]; exact h.nb u t (tsk_obj.mpr ht)
  · have hu : hs.objs.length ≤ u := by simpa [HState.setObj] using hu
    simp only [upd]; rw [if_neg (by omega)]; exact h.nbf u hu
  · rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    split at ht
    · rename_i e; cases ht; rw [e]; exact (h.cq _ _ ho).go hc
    · exact h.cq u t (tsk_obj.mpr ht)

theorem Rel.tsk' (h : Rel V hs) {o : Nat} {t : TaskObj} (ho : hs.task? o = some t) {t' : TaskObj} (hb : t'.numBorrows = t.numBorrows) (hc : StGo t.state t'.state := by exact .inl rfl) (ha : t'.args = t.args ∨ V.pr o = [] := by exact .inl rfl) : Rel V (hs.setObj o (.task t')) := by
  have h1 := h.tsk ho t' hc ha
  have : upd V.nb o t'.numBorrows = V.nb := by
    funext u; simp only [upd]; split
    · rename_i e; subst e; rw [hb]; exact h.nb _ _ ho
    · rfl
  rw [this] at h1; exact h1

/-- 바깥이 취소를 요청한다 -/
theorem Rel.cancel (h : Rel V hs) {o : Nat} {t : TaskObj} (ho : hs.task? o = some t) :
    Rel { V with cq := upd V.cq o true } (hs.setObj o (.task { t with state := .PENDING_CANCEL })) := by
  have hl := obj_lt (tsk_obj.mp ho)
  have key : ∀ {u x}, (hs.setObj o (.task { t with state := .PENDING_CANCEL })).task? u = some x → (u = o ∧ x = { t with state := .PENDING_CANCEL }) ∨ (u ≠ o ∧ hs.task? u = some x) := by
    intro u x ht
    rw [tsk_obj, obj_set _ _ _ _ hl] at ht
    split at ht
    · rename_i e; cases ht; exact .inl ⟨e, rfl⟩
    · rename_i e; exact .inr ⟨e, tsk_obj.mpr ht⟩
  refine ⟨h.hd, fun u z hz => ?_, fun u z hz => ?_, fun u x ht => ?_, fun u hu => h.nbf u (by simpa [HState.setObj] using hu), h.ml, h.bp, h.nw, fun u x ht => ?_, fun u hu => ?_, fun u e he => ?_⟩
  rotate_right
  · obtain ⟨x, h3, h4⟩ := h.pr u e he
    by_cases e1 : u = o
    · subst e1; rw [ho] at h3; cases h3
      exact ⟨{ t with state := .PENDING_CANCEL }, by rw [tsk_obj, obj_set _ _ _ _ hl, if_pos rfl], h4⟩
    · exact ⟨x, by rw [tsk_obj, obj_set _ _ _ _ hl, if_neg e1]; exact tsk_obj.mp h3, h4⟩
  · obtain ⟨h1, h2⟩ := h.ob u z hz
    rw [obj_set _ _ _ _ hl, if_neg]
    · exact ⟨h1, h2⟩
    · rintro rfl; rw [tsk_obj.mp ho] at h1; cases h1; exact h2 trivial
  · rw [obj_set _ _ _ _ hl] at hz
    split at hz
    · cases hz; exact .inr trivial
    · exact h.dead u z hz
  · rcases key ht with ⟨rfl, rfl⟩ | ⟨-, ht⟩
    · exact h.nb u t ho
    · exact h.nb u x ht
  · simp only [upd]
    rcases key ht with ⟨rfl, rfl⟩ | ⟨e, ht⟩
    · rw [if_pos rfl]; exact ⟨fun _ => rfl, by simp⟩
    · rw [if_neg e]; exact h.cq u x ht
  · have hu : hs.objs.length ≤ u := by simpa [HState.setObj] using hu
    simp only [upd]; rw [if_neg (by omega)]; exact h.cqf u hu

theorem Rel.hadd (h : Rel V hs) (hn : V.n < TMAX) (o : Nat) : ∃ i t, hs.handles.add o = some (i, t) ∧ 0 < i ∧ i < 2 ^ 28 ∧ V.hd i = none ∧
    Rel { V with hd := upd V.hd i (some o), n := V.n + 1 } { hs with handles := t } := by
  obtain ⟨i, t, h1, h2, h3, h4, h5⟩ := h.hd.add hn o
  exact ⟨i, t, h1, h2, h3, h4, ⟨h5, h.ob, h.dead, h.nb, h.nbf, h.ml, h.bp, h.nw, h.cq, h.cqf, h.pr⟩⟩

theorem Rel.hrem (h : Rel V hs) {i o : Nat} (hi : V.hd i = some o) : ∃ t, hs.handles.remove i = some (o, t) ∧
    Rel { V with hd := upd V.hd i none, n := V.n - 1 } { hs with handles := t } := by
  obtain ⟨t, h1, h2⟩ := h.hd.remove hi
  exact ⟨t, h1, ⟨h2, h.ob, h.dead, h.nb, h.nbf, h.ml, h.bp, h.nw, h.cq, h.cqf, h.pr⟩⟩

/-- 그림이 보지 않는 칸이 바뀐다 -/
theorem Rel.same (h : Rel V hs) {hs' : HState} (h1 : hs'.objs = hs.objs) (h2 : hs'.handles = hs.handles) (h3 : hs'.mayLeave = true) (h4 : hs'.backpressure = V.bp) (h5 : hs'.numWaitingToEnter = V.nw) :
    Rel V hs' := by
  have e : ∀ o, hs'.obj o = hs.obj o := fun o => by unfold HState.obj; rw [h1]
  refine ⟨h2 ▸ h.hd, fun o x hx => by rw [e]; exact h.ob o x hx, fun o x hx => h.dead o x (e o ▸ hx), fun o t ht => h.nb o t ?_, fun o ho => h.nbf o (h1 ▸ ho), h3, h4, h5, fun o t ht => h.cq o t ?_, fun o ho => h.cqf o (h1 ▸ ho), fun o x hx => (by obtain ⟨t, h6, h7⟩ := h.pr o x hx; exact ⟨t, by rw [tsk_obj, e]; exact tsk_obj.mp h6, h7⟩)⟩ <;>
    (rw [tsk_obj, e] at ht; exact tsk_obj.mpr ht)

/-! ## 스레드는 그대로 -/

theorem sk_set {o : Nat} {x y : Obj} (h : hs.obj o = some x) (hx : ¬ IsTT x) (hy : ¬ IsTT y) : SK hs (hs.setObj o y) := by
  have e : ∀ u z, IsTT z → ((hs.setObj o y).obj u = some z ↔ hs.obj u = some z) := by
    intro u z hz; rw [obj_set _ _ _ _ (obj_lt h)]
    by_cases e : u = o
    · subst e; rw [if_pos rfl, h]
      constructor <;> (intro h; cases h; first | exact (hy hz).elim | exact (hx hz).elim)
    · rw [if_neg e]
  exact ⟨⟨by simp [HState.setObj], fun u t _ h => thr_obj.mpr ((e _ (.thread t) trivial).mpr (thr_obj.mp h)), fun u t _ h => .inl (thr_obj.mpr ((e _ (.thread t) trivial).mp (thr_obj.mp h))),
    fun u t _ h => ⟨t.numBorrows, tsk_obj.mpr ((e _ (.task t) trivial).mpr (tsk_obj.mp h))⟩, rfl⟩, fun _ _ h => h, rfl⟩

theorem sk_new (x : Obj) (hx : ∀ t, x = .thread t → t.ready = none ∧ t.status ≠ .blocked) : SK hs (hs.newObj x).2 := by
  refine ⟨⟨by simp [HState.newObj], fun u t _ h => ?_, fun u t _ h => ?_, fun u t _ h => ⟨t.numBorrows, ?_⟩, rfl⟩, fun _ _ h => h, rfl⟩
  · rw [thr_new, if_neg (Nat.ne_of_lt (thr_lt h))]; exact h
  · rw [thr_new] at h; split at h
    · rename_i e; subst e; right; refine ⟨Nat.le_refl _, ?_⟩
      cases x <;> simp at h; subst h; exact hx _ rfl
    · exact .inl h
  · rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt (obj_lt (tsk_obj.mp h)))]; exact tsk_obj.mp h

theorem sk_hd (hs : HState) (t : Table) : SK hs { hs with handles := t } :=
  ⟨⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ => .inl, fun _ t _ h => ⟨t.numBorrows, h⟩, rfl⟩, fun _ _ h => h, rfl⟩

theorem sk_nb {o : Nat} {t : TaskObj} (h : hs.task? o = some t) (k : Nat) : SK hs (hs.setObj o (.task { t with numBorrows := k })) := by
  have hl := obj_lt (tsk_obj.mp h)
  refine ⟨⟨by simp [HState.setObj], fun u x _ h1 => ?_, fun u x _ h1 => .inl ?_, fun u x _ h1 => ?_, rfl⟩, fun _ _ h => h, rfl⟩
  · rw [thr_obj, obj_set _ _ _ _ hl, if_neg]
    · exact thr_obj.mp h1
    · rintro rfl; rw [thr_obj, tsk_obj.mp h] at h1; cases h1
  · rw [thr_obj, obj_set _ _ _ _ hl] at h1
    split at h1
    · cases h1
    · exact thr_obj.mpr h1
  · by_cases e : u = o
    · subst e; rw [h] at h1; cases h1; exact ⟨k, by rw [tsk_obj, obj_set _ _ _ _ hl, if_pos rfl]⟩
    · exact ⟨x.numBorrows, by rw [tsk_obj, obj_set _ _ _ _ hl, if_neg e]; exact tsk_obj.mp h1⟩

end

/-! ## 핸들 동작 -/

/-- 빌려 준 수를 바꾼다 -/
def lendOb (ob : Nat → Option Obj) (d : Int) (o : Nat) : Nat → Option Obj :=
  match ob o with
  | some (.res rt rep own sc n) => upd ob o (some (.res rt rep own sc ((n : Int) + d).toNat))
  | _ => ob

/-- 스트림·퓨처 끝을 들어올릴 수 있다 -/
def EndOk (e : End) (stream : Bool) (t : Option ValType) : Prop :=
  (e.stream == stream && e.readable && ValType.beqOpt e.t t && e.state == .IDLE && e.w.wset.isNone) = true

/-- 그림에서 핸들 동작의 뜻: 앞 조건이 서고, 어떤 새 번호가 골라지든 `Q`가 선다. `T`: trap해도 되는가. `tk`: 지금 태스크인가 -/
def HV.op (V : HV) (T : Prop) (tk : Nat → Prop) : HandleOp → (Nat → HV → Prop) → Prop
  | .liftOwn rt i, Q => ∃ o rep sc, V.hd i = some o ∧ V.ob o = some (.res rt rep true sc 0) ∧
      Q rep { V with hd := upd V.hd i none, n := V.n - 1, ob := upd V.ob o none }
  | .liftBorrow sc rt i, Q => ∃ o rep own s' n x ls, V.hd i = some o ∧ V.ob o = some (.res rt rep own s' n) ∧ V.ob sc = some (.subtask x) ∧ x.lenders = some ls ∧
      Q rep { V with ob := upd (upd V.ob o (some (.res rt rep own s' (n + 1)))) sc (some (.subtask { x with lenders := some (ls ++ [o]) })) }
  | .addOwn rt rep, Q => (T ∨ V.n < TMAX) ∧ ∀ i o, 0 < i → i < 2 ^ 28 → V.hd i = none → V.ob o = none →
      Q i { V with hd := upd V.hd i (some o), n := V.n + 1, ob := upd V.ob o (some (.res rt rep true none 0)) }
  | .addBorrow sc rt rep, Q => tk sc ∧ (T ∨ V.n < TMAX) ∧ ∀ i o, 0 < i → i < 2 ^ 28 → V.hd i = none → V.ob o = none →
      Q i { V with hd := upd V.hd i (some o), n := V.n + 1, ob := upd V.ob o (some (.res rt rep false (some sc) 0)), nb := upd V.nb sc (V.nb sc + 1) }
  | .rep rt i, Q => ∃ o rep own s' n, V.hd i = some o ∧ V.ob o = some (.res rt rep own s' n) ∧ Q rep V
  | .isOwn rt i, Q => ∃ o rep own s', V.hd i = some o ∧ V.ob o = some (.res rt rep own s' 0) ∧ Q (if own then 1 else 0) V
  | .drop rt i, Q => ∃ o rep own s', V.hd i = some o ∧ V.ob o = some (.res rt rep own s' 0) ∧
      match own, s' with
      | false, some j => tk j ∧ Q rep { V with hd := upd V.hd i none, n := V.n - 1, ob := upd V.ob o none, nb := upd V.nb j (V.nb j - 1) }
      | _, _ => Q rep { V with hd := upd V.hd i none, n := V.n - 1, ob := upd V.ob o none }
  | .endTask sc, Q => tk sc ∧ V.nb sc = 0 ∧ Q 0 V
  | .endSubtask sc, Q => ∃ x ls, V.ob sc = some (.subtask x) ∧ x.lenders = some ls ∧ (∀ o ∈ ls, o ≠ sc ∧ ∃ rt rep own s' n, V.ob o = some (.res rt rep own s' n)) ∧
      Q 0 { V with ob := upd (ls.foldl (fun ob o => lendOb ob (-1) o) V.ob) sc (some (.subtask { x with lenders := none })) }
  | .liftErrorContext i, Q => ∃ o m, V.hd i = some o ∧ V.ob o = some (.errorContext m) ∧ Q o V
  | .lowerErrorContext v, Q => (T ∨ V.n < TMAX) ∧ ∀ i, 0 < i → i < 2 ^ 28 → V.hd i = none → Q i { V with hd := upd V.hd i (some v), n := V.n + 1 }
  | .liftStream t i, Q => ∃ o e, V.hd i = some o ∧ V.ob o = some (.send e) ∧ EndOk e true t ∧
      Q o { V with hd := upd V.hd i none, n := V.n - 1, ob := upd V.ob o (some (.send { e with owned := false, index := none })) }
  | .liftFuture t i, Q => ∃ o e, V.hd i = some o ∧ V.ob o = some (.send e) ∧ EndOk e false t ∧
      Q o { V with hd := upd V.hd i none, n := V.n - 1, ob := upd V.ob o (some (.send { e with owned := false, index := none })) }
  | .lowerStream _ e, Q | .lowerFuture _ e, Q => ∃ x, V.ob e = some (.send x) ∧ (T ∨ V.n < TMAX) ∧ ∀ i, 0 < i → i < 2 ^ 28 → V.hd i = none →
      Q i { V with hd := upd V.hd i (some e), n := V.n + 1, ob := upd V.ob e (some (.send { x with owned := true, index := some i })) }

theorem HV.op_mono {V : HV} {T : Prop} {tk : Nat → Prop} {op : HandleOp} {Q Q' : Nat → HV → Prop} (h : ∀ r V', Q r V' → Q' r V') (h1 : V.op T tk op Q) : V.op T tk op Q' := by
  cases op <;> simp only [HV.op] at h1 ⊢
  case liftOwn => obtain ⟨a, b, c, h2, h3, h4⟩ := h1; exact ⟨a, b, c, h2, h3, h _ _ h4⟩
  case liftBorrow => obtain ⟨a, b, c, d, e, f, g, h2, h3, h4, h5, h6⟩ := h1; exact ⟨a, b, c, d, e, f, g, h2, h3, h4, h5, h _ _ h6⟩
  case addOwn => exact ⟨h1.1, fun i o a b c d => h _ _ (h1.2 i o a b c d)⟩
  case addBorrow => exact ⟨h1.1, h1.2.1, fun i o a b c d => h _ _ (h1.2.2 i o a b c d)⟩
  case rep => obtain ⟨a, b, c, d, e, h2, h3, h4⟩ := h1; exact ⟨a, b, c, d, e, h2, h3, h _ _ h4⟩
  case isOwn => obtain ⟨a, b, c, d, h2, h3, h4⟩ := h1; exact ⟨a, b, c, d, h2, h3, h _ _ h4⟩
  case drop =>
    obtain ⟨a, b, c, d, h2, h3, h4⟩ := h1
    refine ⟨a, b, c, d, h2, h3, ?_⟩
    split at h4
    · exact ⟨h4.1, h _ _ h4.2⟩
    · exact h _ _ h4
  case endTask => exact ⟨h1.1, h1.2.1, h _ _ h1.2.2⟩
  case endSubtask => obtain ⟨x, ls, h2, h3, h4, h5⟩ := h1; exact ⟨x, ls, h2, h3, h4, h _ _ h5⟩
  case liftErrorContext => obtain ⟨o, m, h2, h3, h4⟩ := h1; exact ⟨o, m, h2, h3, h _ _ h4⟩
  case lowerErrorContext => exact ⟨h1.1, fun i a b c => h _ _ (h1.2 i a b c)⟩
  case liftStream => obtain ⟨o, m, h2, h3, h4, h5⟩ := h1; exact ⟨o, m, h2, h3, h4, h _ _ h5⟩
  case liftFuture => obtain ⟨o, m, h2, h3, h4, h5⟩ := h1; exact ⟨o, m, h2, h3, h4, h _ _ h5⟩
  all_goals obtain ⟨x, h2, h3, h4⟩ := h1; exact ⟨x, h2, h3, fun i a b c => h _ _ (h4 i a b c)⟩

section
variable {V : HV} {hs : HState}

theorem ntt_res {a b c d e} : ¬ IsTT (.res a b c d e) := id
theorem ntt_sub {x} : ¬ IsTT (.subtask x) := id
theorem ntt_send {x} : ¬ IsTT (.send x) := id

theorem lend_fold : ∀ (ls : List Nat) {V : HV} {hs : HState}, Rel V hs → (∀ o ∈ ls, ∃ rt rep own s' n, V.ob o = some (.res rt rep own s' n)) →
    Rel { V with ob := ls.foldl (fun ob o => lendOb ob (-1) o) V.ob } (ls.foldl (fun s o => s.modLends (-1) o) hs) ∧ SK hs (ls.foldl (fun s o => s.modLends (-1) o) hs) ∧
      ∀ u, u ∉ ls → (ls.foldl (fun ob o => lendOb ob (-1) o) V.ob) u = V.ob u
  | [], _, hs, h, _ => ⟨h, .refl _, fun _ _ => rfl⟩
  | o :: ls, V, hs, h, hl => by
    obtain ⟨rt, rep, own, s', n, h1⟩ := hl o (List.mem_cons_self ..)
    have e1 : hs.modLends (-1) o = hs.setObj o (.res rt rep own s' ((n : Int) + (-1)).toNat) := by unfold HState.modLends; rw [(h.ob _ _ h1).1]
    have e2 : lendOb V.ob (-1) o = upd V.ob o (some (.res rt rep own s' ((n : Int) + (-1)).toNat)) := by unfold lendOb; rw [h1]
    have h2 := h.set h1 (y := .res rt rep own s' ((n : Int) + (-1)).toNat) ntt_res
    simp only [List.foldl_cons, e1, e2]
    obtain ⟨h3, h4, h5⟩ := lend_fold ls h2 (fun u hu => by
      simp only [upd]
      split
      · exact ⟨_, _, _, _, _, rfl⟩
      · exact hl u (.tail _ hu))
    refine ⟨h3, (sk_set (h.ob _ _ h1).1 ntt_res ntt_res).trans h4, fun u hu => ?_⟩
    simp only [List.mem_cons, not_or] at hu
    refine (h5 u hu.2).trans ?_
    simp [upd, hu.1]

/-- 표가 차서 새 핸들을 못 얻는다 -/
theorem add_cases' {t : Table} {g : Nat → Option Nat} {n a : Nat} (h : TabOk t g n) : n < TMAX ∨ t.add a = none := by
  by_cases h1 : n < TMAX
  · exact .inl h1
  · right
    have h2 := h.len; have h3 := h.lim
    unfold Table.add
    cases hf : t.free.getLast? with
    | none => dsimp only; rw [if_pos (by unfold TABLE_MAX_LENGTH; unfold TMAX at *; omega)]
    | some i =>
      have : t.free ≠ [] := by intro h0; simp [h0] at hf
      have := List.length_pos_iff.mpr this
      exfalso; omega

theorem add_cases (h : Rel V hs) {T : Prop} (hn : T ∨ V.n < TMAX) (o : Nat) : (T ∧ hs.handles.add o = none) ∨
    ∃ i t, hs.handles.add o = some (i, t) ∧ 0 < i ∧ i < 2 ^ 28 ∧ V.hd i = none ∧ Rel { V with hd := upd V.hd i (some o), n := V.n + 1 } { hs with handles := t } := by
  by_cases h1 : V.n < TMAX
  · exact .inr (h.hadd h1 o)
  · exact .inl ⟨hn.resolve_right h1, (add_cases' h.hd).resolve_left h1⟩

theorem op_sound (h : Rel V hs) {T : Prop} {tk : Nat → Prop} (htk : ∀ o, tk o → ∃ t, hs.task? o = some t) {op : HandleOp} {Q : Nat → HV → Prop} (hq : V.op T tk op Q) :
    (T ∧ hs.apply op = none) ∨ ∃ r hs' V', hs.apply op = some (r, hs') ∧ Rel V' hs' ∧ SK hs hs' ∧ Q r V' := by
  cases op <;> simp only [HV.op] at hq
  case liftOwn rt i =>
    right
    obtain ⟨o, rep, sc, h1, h2, h3⟩ := hq
    obtain ⟨t, h4, h5⟩ := h.hrem h1
    refine ⟨rep, _, _, ?_, h5.drop h2 trivial, sk_hd _ _, h3⟩
    simp only [HState.apply, h4, (h.ob _ _ h2).1]; simp
  case liftBorrow sc rt i =>
    right
    obtain ⟨o, rep, own, s', n, x, ls, h1, h2, h3, h4, h5⟩ := hq
    have h6 := h.set h2 (y := .res rt rep own s' (n + 1)) ntt_res
    have hne : sc ≠ o := by rintro rfl; rw [h2] at h3; cases h3
    have h7 : (upd V.ob o (some (.res rt rep own s' (n + 1)))) sc = some (.subtask x) := by simp [upd, hne, h3]
    refine ⟨rep, _, _, ?_, h6.set h7 (y := .subtask { x with lenders := some (ls ++ [o]) }) ntt_sub, (sk_set (h.ob _ _ h2).1 ntt_res ntt_res).trans (sk_set (h6.ob _ _ h7).1 ntt_sub ntt_sub), h5⟩
    have e1 : hs.handles.get i = some o := (h.hd.get i).trans h1
    have e2 : hs.modLends 1 o = hs.setObj o (.res rt rep own s' (n + 1)) := by unfold HState.modLends; rw [(h.ob _ _ h2).1]; rfl
    simp only [HState.apply, e1, (h.ob _ _ h2).1, (h.ob _ _ h3).1, h4, e2]; simp
  case addOwn rt rep =>
    obtain ⟨h1, h2⟩ := hq
    rcases add_cases (h.new (x := .res rt rep true none 0) ntt_res) h1 hs.objs.length with ⟨hT, h3⟩ | ⟨i, t, h3, h4, h5, h6, h7⟩
    · left; refine ⟨hT, ?_⟩
      simp only [HState.apply, HState.addHandle]
      rw [show (hs.newObj (.res rt rep true none 0)).1 = hs.objs.length from rfl, h3]; rfl
    right
    refine ⟨i, _, _, ?_, h7, (sk_new _ (by simp)).trans (sk_hd _ _), h2 i _ h4 h5 h6 (h.fresh (Nat.le_refl _))⟩
    simp only [HState.apply, HState.addHandle]
    rw [show (hs.newObj (.res rt rep true none 0)).1 = hs.objs.length from rfl, h3]; rfl
  case addBorrow sc rt rep =>
    obtain ⟨h0, h1, h2⟩ := hq
    obtain ⟨tk, h0⟩ := htk _ h0
    rcases add_cases (h.new (x := .res rt rep false (some sc) 0) ntt_res) h1 hs.objs.length with ⟨hT, h3⟩ | ⟨i, t, h3, h4, h5, h6, h7⟩
    · left; refine ⟨hT, ?_⟩
      simp only [HState.apply, HState.addHandle]
      rw [show (hs.newObj (.res rt rep false (some sc) 0)).1 = hs.objs.length from rfl, h3]; rfl
    right
    have hl := obj_lt (tsk_obj.mp h0)
    have h8 : ({ (hs.newObj (.res rt rep false (some sc) 0)).2 with handles := t } : HState).task? sc = some tk := by
      rw [tsk_obj]; show (hs.newObj _).2.obj sc = _; rw [obj_new, if_neg (by omega)]; exact tsk_obj.mp h0
    have h9 := h7.tsk h8 { tk with numBorrows := tk.numBorrows + 1 }
    rw [show ({ tk with numBorrows := tk.numBorrows + 1 } : TaskObj).numBorrows = V.nb sc + 1 by rw [← h.nb _ _ h0]] at h9
    refine ⟨i, _, _, ?_, h9, ((sk_new _ (by simp)).trans (sk_hd _ _)).trans (sk_nb h8 _), h2 i _ h4 h5 h6 (h.fresh (Nat.le_refl _))⟩
    simp only [HState.apply, HState.addHandle]
    rw [show (hs.newObj (.res rt rep false (some sc) 0)).1 = hs.objs.length from rfl, h3]
    have := tsk_obj.mp h8
    simp only [Option.map_some, HState.modTask, this]
  case rep rt i =>
    right
    obtain ⟨o, rep, own, s', n, h1, h2, h3⟩ := hq
    refine ⟨rep, _, _, ?_, h, .refl _, h3⟩
    have e1 : hs.handles.get i = some o := (h.hd.get i).trans h1
    simp only [HState.apply, e1, Option.bind_some, (h.ob _ _ h2).1]; simp
  case isOwn rt i =>
    right
    obtain ⟨o, rep, own, s', h1, h2, h3⟩ := hq
    refine ⟨_, _, _, ?_, h, .refl _, h3⟩
    have e1 : hs.handles.get i = some o := (h.hd.get i).trans h1
    simp only [HState.apply, e1, Option.bind_some, (h.ob _ _ h2).1]; simp
  case drop rt i =>
    right
    obtain ⟨o, rep, own, s', h1, h2, h3⟩ := hq
    obtain ⟨t, h4, h5⟩ := h.hrem h1
    have h6 := h5.drop h2 trivial
    split at h3
    · rename_i j
      obtain ⟨h8, h9⟩ := h3
      obtain ⟨tk, h8⟩ := htk _ h8
      have h7 := h6.tsk (o := j) (t := tk) h8 { tk with numBorrows := tk.numBorrows - 1 }
      rw [show ({ tk with numBorrows := tk.numBorrows - 1 } : TaskObj).numBorrows = V.nb j - 1 by rw [← h.nb _ _ h8]] at h7
      refine ⟨rep, _, _, ?_, h7, (sk_hd _ _).trans (sk_nb (hs := { hs with handles := t }) h8 _), h9⟩
      have : ({ hs with handles := t } : HState).obj j = some (.task tk) := tsk_obj.mp h8
      simp only [HState.apply, h4, (h.ob _ _ h2).1]
      simp only [and_self, if_true, HState.modTask, this]
    · rename_i hn
      refine ⟨rep, _, _, ?_, h6, sk_hd _ _, h3⟩
      simp only [HState.apply, h4, (h.ob _ _ h2).1]
      cases own <;> cases s' <;> simp
  case endTask sc =>
    right
    obtain ⟨h1, h2, h3⟩ := hq
    obtain ⟨t, h1⟩ := htk _ h1
    refine ⟨0, _, _, ?_, h, .refl _, h3⟩
    simp [HState.apply, h1, h.nb _ _ h1, h2]
  case endSubtask sc =>
    right
    obtain ⟨x, ls, h1, h2, h3, h4⟩ := hq
    obtain ⟨h5, h6, h7⟩ := lend_fold ls h fun o ho => (h3 o ho).2
    have h8 : (ls.foldl (fun ob o => lendOb ob (-1) o) V.ob) sc = some (.subtask x) := (h7 sc fun hs => (h3 sc hs).1 rfl).trans h1
    refine ⟨0, _, _, ?_, h5.set h8 (y := .subtask { x with lenders := none }) ntt_sub, h6.trans (sk_set (h5.ob _ _ h8).1 ntt_sub ntt_sub), h4⟩
    simp only [HState.apply, (h.ob _ _ h1).1, h2]
  case liftErrorContext i =>
    right
    obtain ⟨o, m, h1, h2, h3⟩ := hq
    refine ⟨o, _, _, ?_, h, .refl _, h3⟩
    have e1 : hs.handles.get i = some o := (h.hd.get i).trans h1
    simp only [HState.apply, e1, (h.ob _ _ h2).1]
  case lowerErrorContext v =>
    obtain ⟨h1, h2⟩ := hq
    rcases add_cases h h1 v with ⟨hT, h3⟩ | ⟨i, t, h3, h4, h5, h6, h7⟩
    · left; exact ⟨hT, by simp only [HState.apply, h3]; rfl⟩
    right
    refine ⟨i, _, _, ?_, h7, sk_hd _ _, h2 i h4 h5 h6⟩
    simp only [HState.apply, h3]; rfl
  case liftStream t i =>
    right
    obtain ⟨o, e, h1, h2, h3, h4⟩ := hq
    obtain ⟨tb, h5, h6⟩ := h.hrem h1
    refine ⟨o, _, _, ?_, h6.set h2 (y := .send { e with owned := false, index := none }) ntt_send, (sk_hd _ _).trans (sk_set (h6.ob _ _ h2).1 ntt_send ntt_send), h4⟩
    unfold EndOk at h3
    simp only [HState.apply, HState.liftEnd, h5, (h.ob _ _ h2).1, h3, if_true]
  case liftFuture t i =>
    right
    obtain ⟨o, e, h1, h2, h3, h4⟩ := hq
    obtain ⟨tb, h5, h6⟩ := h.hrem h1
    refine ⟨o, _, _, ?_, h6.set h2 (y := .send { e with owned := false, index := none }) ntt_send, (sk_hd _ _).trans (sk_set (h6.ob _ _ h2).1 ntt_send ntt_send), h4⟩
    unfold EndOk at h3
    simp only [HState.apply, HState.liftEnd, h5, (h.ob _ _ h2).1, h3, if_true]
  all_goals
    obtain ⟨x, h0, h1, h2⟩ := hq
    rename_i e
    rcases add_cases h h1 e with ⟨hT, h3⟩ | ⟨i, t, h3, h4, h5, h6, h7⟩
    · left; exact ⟨hT, by simp only [HState.apply, HState.lowerEnd, (h.ob _ _ h0).1, h3]; rfl⟩
    right
    refine ⟨i, _, _, ?_, h7.set h0 (y := .send { x with owned := true, index := some i }) ntt_send, (sk_hd _ _).trans (sk_set (h7.ob _ _ h0).1 ntt_send ntt_send), h2 i h4 h5 h6⟩
    simp only [HState.apply, HState.lowerEnd, (h.ob _ _ h0).1, h3]; rfl

end
end Jeongbon.Assemble.React
