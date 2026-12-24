import Jeongbon.Assemble.CompRun

/-!
# 성분 export 호출 하나 (무신뢰, design.md 8.12의 3)

동기 `canon lift`를 처음부터 끝까지 돌린다: 태스크와 스레드 만들기, 인자 내리기(안쪽 `realloc` 포함), 코어 호출,
결과 들어올리기, 반환, `post-return`. 남는 의무는 값 변환과 코어 계약만 말하는 `Lifted`이다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Abi

section
variable {C : CompSpec} {K : Contracts} {J0 : C.A → store → Prop} {re : Bool} {cn : Canon} {me : Nat}

theorem hwp_cont {α : Type} {p : Prog α} {Q Q' : α → Ph C.A → HState → store → Prop} {q hs s} (h1 : HWP C K re cn me p Q q hs s)
    (h : ∀ a q hs s, Q a q hs s → Q' a q hs s) : HWP C K re cn me p Q' q hs s := hwp_mono h h1

/-! ## 값 층의 WP: 호스트 상태가 나오지 않는다 -/

/-- 값 변환 프로그램의 WP. `T`: trap이 허락되는가 -/
def VWP (K : Contracts) (cn : Canon) (T : Prop) {α : Type} : Prog α → (α → store → Prop) → store → Prop
  | .ret a, Q, s => Q a s
  | .trap, _, _ => T
  | .read a p n k, Q, s => ∀ bs : List byte, bs.length = n → HostAccess s (.memRead a p bs false) s → VWP K cn T (k (bs.map byteNat)) Q s
  | .write a p bs k, Q, s => ∀ s', HostAccess s (.memWrite a p (bs.map byte.«%») false) s' → VWP K cn T k Q s'
  | .size a k, Q, s => ∀ n, HostAccess s (.memSize a n) s → VWP K cn T (k n) Q s
  | .realloc o os al ns k, Q, s => ∃ f, cn.realloc = some f ∧ f ∈ K.names ∧
      let pt : CoreValType := if cn.cx.mem64 then .i64 else .i32
      ∀ vs, CarriesAll [(pt, o), (pt, os), (pt, al), (pt, ns)] vs → K.pre f T s vs ∧
        ∀ s' vs', K.post f s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if cn.cx.mem64 then 64 else 32) ∧ VWP K cn T (k r) Q s'
  | .pick P k, Q, s => ∀ n, P n → VWP K cn T (k n) Q s
  | _, _, _ => False

theorem Ext.refl (used : List (Nat × Nat)) (hs : HState) : Ext used hs hs := ⟨Nat.le_refl _, fun _ _ => rfl, id, id⟩
theorem Ext.trans {used : List (Nat × Nat)} {a b c : HState} (h : Ext used a b) (h' : Ext used b c) : Ext used a c :=
  ⟨Nat.le_trans h.len h'.len, fun o ho => (h'.old o (Nat.lt_of_lt_of_le ho h.len)).trans (h.old o ho), fun hc => h'.calm (h.calm hc), fun ht => h'.tab (h.tab ht)⟩

theorem vwp_hwp {α : Type} (p : Prog α) (Q : α → store → Prop) (used : List (Nat × Nat)) (hu : re = true → used.length < 10) (hre : re = true ∨ cn.realloc = none) :
    ∀ {q : Ph C.A} {hs s}, Calm hs → TOk hs.threads used → VWP K cn (trapOk C q) p Q s →
      HWP C K re cn me p (fun a q' hs' s' => q' = q ∧ Ext used hs hs' ∧ Q a s') q hs s := by
  induction p with
  | ret a => exact fun _ _ h => ⟨rfl, .refl _ _, h⟩
  | trap => exact fun _ _ h => h
  | read a p n k ih => exact fun hc ht h bs h1 h2 => ih _ hc ht (h bs h1 h2)
  | write a p bs k ih => exact fun hc ht h s' h1 => ih hc ht (h s' h1)
  | size a k ih => exact fun hc ht h n h1 => ih _ hc ht (h n h1)
  | pick P k ih => exact fun hc ht h n h1 => ih _ hc ht (h n h1)
  | realloc o os al ns k ih =>
    rintro q hs s hc ht ⟨f, h1, h2, h3⟩
    have hr' : re = true := hre.elim id (fun h => by rw [h] at h1; cases h1)
    refine ⟨hr', hc, used, ⟨hu hr', ht⟩, f, h1, h2, fun vs hv => ⟨(h3 vs hv).1, fun s' vs' hp => ?_⟩⟩
    obtain ⟨r, h4, h5, h6⟩ := (h3 vs hv).2 s' vs' hp
    exact ⟨r, h4, h5, fun hs' he => hwp_cont (ih _ (he.calm hc) (he.tab ht) h6) fun _ _ _ _ ⟨g1, g2, g3⟩ => ⟨g1, he.trans g2, g3⟩⟩
  | _ => exact fun _ _ h => h.elim

theorem vwp_mono {T : Prop} {α : Type} {p : Prog α} {Q Q' : α → store → Prop} (h : ∀ a s, Q a s → Q' a s) :
    ∀ {s}, VWP K cn T p Q s → VWP K cn T p Q' s := by
  induction p with
  | ret a => exact h _ _
  | trap => exact id
  | read a p n k ih => exact fun h1 bs h2 h3 => ih _ (h1 bs h2 h3)
  | write a p bs k ih => exact fun h1 s' h2 => ih (h1 s' h2)
  | size a k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | pick P k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | realloc o os al ns k ih =>
    rintro s ⟨f, h1, h2, h3⟩
    refine ⟨f, h1, h2, fun vs hv => ⟨(h3 vs hv).1, fun s' vs' hp => ?_⟩⟩
    obtain ⟨r, h4, h5, h6⟩ := (h3 vs hv).2 s' vs' hp
    exact ⟨r, h4, h5, ih _ h6⟩
  | _ => exact fun h => h.elim

theorem vwp_bind {T : Prop} {α β : Type} {p : Prog α} {f : α → Prog β} {Q : β → store → Prop} :
    ∀ {s}, VWP K cn T p (fun a => VWP K cn T (f a) Q) s → VWP K cn T (p.bind f) Q s := by
  induction p with
  | ret a => exact id
  | trap => exact id
  | read a p n k ih => exact fun h1 bs h2 h3 => ih _ (h1 bs h2 h3)
  | write a p bs k ih => exact fun h1 s' h2 => ih (h1 s' h2)
  | size a k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | pick P k ih => exact fun h1 n h2 => ih _ (h1 n h2)
  | realloc o os al ns k ih =>
    rintro s ⟨f, h1, h2, h3⟩
    refine ⟨f, h1, h2, fun vs hv => ⟨(h3 vs hv).1, fun s' vs' hp => ?_⟩⟩
    obtain ⟨r, h4, h5, h6⟩ := (h3 vs hv).2 s' vs' hp
    exact ⟨r, h4, h5, ih _ h6⟩
  | _ => exact fun h => h.elim

/-! ## 도는 태스크의 호스트 상태 -/

/-- 태스크 `task`가 `t`이고 스레드 `me`가 그 스레드이다. `n0`번 앞의 객체는 `old` 그대로이다. -/
structure BS (n0 : Nat) (old : Nat → Option Obj) (task me : Nat) (idx : Option Nat) (used : List (Nat × Nat)) (t : TaskObj) (hs : HState) : Prop where
  tk : hs.obj task = some (.task t)
  th : ∃ x, hs.obj me = some (.thread x) ∧ x.ready = none ∧ x.index = idx ∧ x.task = task
  calm : Calm hs
  tab : TOk hs.threads used
  le : n0 ≤ hs.objs.length
  old : ∀ o, o < n0 → hs.obj o = old o
  lt : n0 ≤ task ∧ n0 ≤ me ∧ task ≠ me

variable {n0 : Nat} {old : Nat → Option Obj} {task : Nat} {idx : Option Nat} {used : List (Nat × Nat)} {t : TaskObj}

theorem BS.ext {hs hs' : HState} (h : BS n0 old task me idx used t hs) (he : Ext used hs hs') : BS n0 old task me idx used t hs' := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h.th
  exact ⟨(he.old _ (obj_lt h.tk)).trans h.tk, ⟨x, (he.old _ (obj_lt h1)).trans h1, h2, h3, h4⟩, he.calm h.calm, he.tab h.tab,
    Nat.le_trans h.le he.len, fun o ho => (he.old o (Nat.lt_of_lt_of_le ho h.le)).trans (h.old o ho), h.lt⟩

theorem calm_set {hs : HState} {o : Nat} {x : Obj} (hc : Calm hs) (ho : o < hs.objs.length)
    (hx : match x with | .task _ => True | .thread t => t.ready = none | _ => False) : Calm (hs.setObj o x) := by
  intro u y hy
  rw [obj_set _ _ _ _ ho] at hy
  by_cases h : u = o
  · rw [if_pos h] at hy; cases hy; exact hx
  · rw [if_neg h] at hy; exact hc u y hy

theorem calm_new {hs : HState} {x : Obj} (hc : Calm hs)
    (hx : match x with | .task _ => True | .thread t => t.ready = none | _ => False) : Calm (hs.newObj x).2 := by
  intro u y hy
  rw [obj_new] at hy
  by_cases h : u = hs.objs.length
  · rw [if_pos h] at hy; cases hy; exact hx
  · rw [if_neg h] at hy; exact hc u y hy

/-- 객체와 스레드 표가 같으면 -/
theorem BS.same {hs hs' : HState} (h : BS n0 old task me idx used t hs) (h1 : hs'.objs = hs.objs) (h2 : hs'.threads = hs.threads) :
    BS n0 old task me idx used t hs' := by
  have e : ∀ o, hs'.obj o = hs.obj o := fun o => by unfold HState.obj; rw [h1]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  exact ⟨by rw [e]; exact g1, by rw [e]; exact g2, fun o x hx => g3 o x (by rw [← e]; exact hx), by rw [h2]; exact g4, by rw [h1]; exact g5,
    fun o ho => by rw [e]; exact g6 o ho, g7⟩

theorem BS.setTask {hs : HState} (h : BS n0 old task me idx used t hs) (t' : TaskObj) : BS n0 old task me idx used t' (hs.setObj task (.task t')) := by
  have hl := obj_lt h.tk
  obtain ⟨x, h1, h2, h3, h4⟩ := h.th
  refine ⟨by rw [obj_set _ _ _ _ hl, if_pos rfl], ⟨x, by rw [obj_set _ _ _ _ hl, if_neg (Ne.symm h.lt.2.2)]; exact h1, h2, h3, h4⟩,
    calm_set h.calm hl trivial, h.tab, by simp [HState.setObj]; exact h.le, fun o ho => ?_, h.lt⟩
  rw [obj_set _ _ _ _ hl, if_neg (by have := h.lt.1; omega)]; exact h.old o ho

/-! ## 프로그램 조각의 규칙 -/

variable {β : Type} {q : Ph C.A} {hs : HState} {s : store} {Q : β → Ph C.A → HState → store → Prop}

theorem r_getTask {me' : Nat} (h : BS n0 old task me idx used t hs) {f : TaskObj → Prog β} (h1 : HWP C K re cn me' (f t) Q q hs s) :
    HWP C K re cn me' ((getTask task).bind f) Q q hs s := by
  show HWP C K re cn me' ((need (hs.task? task)).bind f) Q q hs s
  rw [show hs.task? task = some t by unfold HState.task?; rw [h.tk]]; exact h1

theorem r_modTask (h : BS n0 old task me idx used t hs) {g : TaskObj → TaskObj} {f : Unit → Prog β}
    (h1 : ∀ hs', BS n0 old task me idx used (g t) hs' → HWP C K re cn me (f ()) Q q hs' s) :
    HWP C K re cn me ((Abi.modTask task g).bind f) Q q hs s := by
  have e : hs.modTask task g = hs.setObj task (.task (g t)) := by unfold HState.modTask; rw [h.tk]
  show hs.objs.length ≤ (hs.modTask task g).objs.length ∧ HWP C K re cn me (f ()) Q q (hs.modTask task g) s
  rw [e]; exact ⟨by simp [HState.setObj], h1 _ (h.setTask _)⟩

theorem r_modify {me' : Nat} (h : BS n0 old task me idx used t hs) {g : HState → HState} {f : Unit → Prog β} (e1 : (g hs).objs = hs.objs) (e2 : (g hs).threads = hs.threads)
    (h1 : ∀ hs', BS n0 old task me idx used t hs' → HWP C K re cn me' (f ()) Q q hs' s) :
    HWP C K re cn me' ((modify g).bind f) Q q hs s :=
  ⟨by rw [e1]; exact Nat.le_refl _, h1 _ (h.same e1 e2)⟩

theorem r_pure {f : Unit → Prog β} (h1 : HWP C K re cn me (f ()) Q q hs s) : HWP C K re cn me ((Prog.ret ()).bind f) Q q hs s := h1

theorem r_self {f : Nat → Prog β} (h1 : HWP C K re cn me (f me) Q q hs s) : HWP C K re cn me (currentThread.bind f) Q q hs s := h1

/-- 스레드 표에 자기를 넣고 번호를 적는다 -/
theorem r_enter (h : BS n0 old task me idx used t hs) (hu : used.length < 800) {f : Bool → Prog β} (ha : t.ft.async_ = false)
    (h1 : ∀ hs' i, BS n0 old task me (some i) ((i, me) :: used) { t with thread := some me } hs' → HWP C K re cn me (f true) Q q hs' s) :
    HWP C K re cn me ((enterImplicitThread task).bind f) Q q hs s := by
  unfold enterImplicitThread
  refine hwp_bind ?_
  refine r_self (r_modTask h fun hs1 b1 => r_getTask b1 ?_)
  simp only [ha, Bool.false_and, Bool.false_eq_true, ite_false]
  obtain ⟨i, tb, e1, e2⟩ := b1.tab.add (by omega) me
  obtain ⟨x, g1, g2, g3, g4⟩ := b1.th
  refine hwp_bind ?_
  show HWP C K re cn me ((need (hs1.threads.add me)).bind _) _ q hs1 s
  rw [e1]
  let hs2 : HState := { hs1 with threads := tb }
  have g1' : hs2.obj me = some (.thread x) := g1
  refine ⟨Nat.le_refl _, ?_⟩
  show HWP C K re cn me (((need (hs2.thread? me)).bind fun x => Abi.setObj me (.thread { x with index := some i })).bind fun _ => .ret true)
    (fun a => HWP C K re cn me (f a) Q) q hs2 s
  rw [show hs2.thread? me = some x by unfold HState.thread?; rw [g1']]
  have hl := obj_lt g1'
  refine ⟨by simp [HState.setObj], h1 _ i ?_⟩
  have hne := b1.lt
  refine ⟨?_, ⟨{ x with index := some i }, ?_, g2, rfl, g4⟩, calm_set (hs := hs2) (fun o y hy => b1.calm o y hy) hl g2, e2, by simp [HState.setObj]; exact b1.le, fun o ho => ?_, b1.lt⟩
  · rw [obj_set _ _ _ _ hl, if_neg hne.2.2]; exact b1.tk
  · rw [obj_set _ _ _ _ hl, if_pos rfl]
  · rw [obj_set _ _ _ _ hl, if_neg (by omega)]; exact b1.old o ho

theorem r_exit {i : Nat} (h : BS n0 old task me (some i) ((i, me) :: used) t hs) (ht : t.thread = some me) (ha : t.ft.async_ = false) {f : Unit → Prog β}
    (h1 : ∀ hs', BS n0 old task me (some i) used t hs' → HWP C K re cn me (f ()) Q q hs' s) :
    HWP C K re cn me ((exitImplicitThread task).bind f) Q q hs s := by
  unfold exitImplicitThread
  refine hwp_bind (r_getTask h ?_)
  simp only [ha, ht, Bool.false_and, Bool.false_eq_true, ite_false]
  obtain ⟨x, g1, g2, g3, g4⟩ := h.th
  obtain ⟨tb, e1, e2⟩ := h.tab.remove
  show HWP C K re cn me ((need (hs.thread? me)).bind _) _ q hs s
  rw [show hs.thread? me = some x by unfold HState.thread?; rw [g1]]
  show HWP C K re cn me ((need x.index).bind _) _ q hs s
  rw [g3]
  show HWP C K re cn me ((need (hs.threads.remove i)).bind _) _ q hs s
  rw [e1]
  exact ⟨Nat.le_refl _, h1 _ ⟨h.tk, ⟨x, g1, g2, g3, g4⟩, fun o y hy => h.calm o y hy, e2, h.le, h.old, h.lt⟩⟩

/-- 반환이 단계를 바꾸는 방식 -/
noncomputable def retQ (C : CompSpec) (q : Ph C.A) (r : Resolver) (res : List Val) : Ph C.A :=
  match r with
  | .exported c => C.step q (.ret c res)
  | .internal => q

theorem r_return (h : BS n0 old task me idx used t hs) (hs0 : t.state ≠ .RESOLVED) (hb : t.numBorrows = 0) {res : List Val} {f : Unit → Prog β}
    (hq : retQ C q t.resolver res ≠ .bad)
    (h1 : ∀ hs', BS n0 old task me idx used { t with result := some (some res), state := .RESOLVED } hs' → HWP C K re cn me (f ()) Q (retQ C q t.resolver res) hs' s) :
    HWP C K re cn me ((taskReturn task res).bind f) Q q hs s := by
  unfold taskReturn
  refine hwp_bind (r_getTask h ?_)
  simp only [hs0, trapIf, hb, ite_false, Nat.lt_irrefl, gt_iff_lt]
  show HWP C K re cn me ((taskOnResolve task (some res)).bind _) _ q hs s
  unfold taskOnResolve
  refine hwp_bind (r_getTask h (r_modTask h fun hs1 b1 => ?_))
  cases hr : t.resolver with
  | exported c =>
    rw [hr] at hq h1
    refine ⟨hq, b1.calm, ?_⟩
    exact r_modTask b1 (f := fun _ => .ret ()) fun hs2 b2 => h1 _ (by simpa only [hr] using b2)
  | internal =>
    rw [hr] at hq h1
    exact r_modTask b1 (f := fun _ => .ret ()) fun hs2 b2 => h1 _ (by simpa only [hr] using b2)

theorem r_val {α : Type} {p : Prog α} {R : α → store → Prop} {f : α → Prog β} (h : BS n0 old task me idx used t hs) (hu : re = true → used.length < 10) (hre : re = true ∨ cn.realloc = none)
    (hv : VWP K cn (trapOk C q) p R s)
    (h1 : ∀ a hs' s', BS n0 old task me idx used t hs' → R a s' → HWP C K re cn me (f a) Q q hs' s') :
    HWP C K re cn me (p.bind f) Q q hs s := by
  refine hwp_bind (hwp_cont (vwp_hwp p R used hu hre h.calm h.tab hv) ?_)
  rintro a q' hs' s' ⟨rfl, he, hr⟩
  exact h1 a hs' s' (h.ext he) hr

theorem r_call {nm : String} {xs : List (CoreValType × Nat)} {f : List Nat → Prog β} (hn : nm ∈ K.names)
    (h1 : ∀ vs, CarriesAll xs vs → K.pre nm (trapOk C q) s vs ∧ ∀ s' vs' rs, K.post nm s vs s' vs' → coreResults vs' = some rs →
      HWP C K re cn me (f rs) Q q hs s') :
    HWP C K re cn me ((callCore nm xs).bind f) Q q hs s :=
  ⟨hn, rfl, fun vs hv => ⟨(h1 vs hv).1, fun s' vs' rs h2 h3 => (h1 vs hv).2 s' vs' rs h2 h3⟩⟩

theorem bind_ret {α : Type} (p : Prog α) : p.bind .ret = p := by
  induction p <;> simp_all [Prog.bind]
  rename_i h; funext r; cases r
  · exact h.1
  · exact h.2

theorem prog_assoc {α β γ : Type} (p : Prog α) (f : α → Prog β) (g : β → Prog γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp_all [Prog.bind]
  rename_i h; funext r; cases r
  · exact h.1
  · exact h.2

instance : LawfulMonad Prog := LawfulMonad.mk'
  (id_map := fun p => bind_ret p) (pure_bind := fun _ _ => rfl) (bind_assoc := prog_assoc)

/-! ## `canon lift`의 몸체 -/

/-- 동기 `canon lift` 하나의 값 층 의무. 태스크 `t`를 단계 `q`에서 돌려 `Fin res q' s'`에 닿는다. -/
def Lifted (C : CompSpec) (K : Contracts) (cx : Opts) (t : TaskObj) (q : Ph C.A) (Fin : List Val → Ph C.A → store → Prop) (s : store) : Prop :=
  let ft := flattenFunctype cx t.ft
  VWP K t.canon (trapOk C q) (lowerFlatValues cx.reverseDirection MAX_FLAT_PARAMS t.args t.ft.params) (fun flat s1 =>
    t.callee ∈ K.names ∧ ∀ vs, CarriesAll (typedFlat ft.params flat) vs → K.pre t.callee (trapOk C q) s1 vs ∧
      ∀ s2 vs' rs, K.post t.callee s1 vs s2 vs' → coreResults vs' = some rs →
        VWP K t.canon (trapOk C q) (liftFlatValues cx MAX_FLAT_RESULTS t.ft.result (typedFlat ft.results rs)) (fun r s3 =>
          retQ C q t.resolver r.1 ≠ .bad ∧
          match t.canon.postReturn with
          | none => Fin r.1 (retQ C q t.resolver r.1) s3
          | some pr => pr ∈ K.names ∧ ∀ vs, CarriesAll (typedFlat ft.results rs) vs → K.pre pr (trapOk C (retQ C q t.resolver r.1)) s3 vs ∧
              ∀ s4 vs' rs', K.post pr s3 vs s4 vs' → coreResults vs' = some rs' → Fin r.1 (retQ C q t.resolver r.1) s4) s2) s

theorem lift_body (h : BS n0 old task me idx used t hs) (hu : used.length < 100) (hu' : re = true → used.length < 9) (ha : t.ft.async_ = false) (hre : re = true ∨ t.canon.realloc = none) (hs0 : t.state ≠ .RESOLVED)
    (hsy : t.canon.cx.async_ = false) (hb : t.numBorrows = 0) {Fin : List Val → Ph C.A → store → Prop}
    (hl : Lifted C K { t.canon.cx with direction := .lift, scope := task } t q Fin s) :
    HWP C K re t.canon me (liftBody task) (fun _ q' hs' s' => ∃ res t' i, BS n0 old task me (some i) used t' hs' ∧ t'.ft.async_ = false ∧
      t'.state = .RESOLVED ∧ t'.result = some (some res) ∧ Fin res q' s') q hs s := by
  unfold liftBody
  refine r_enter h (by omega) ha fun hs1 i b1 => ?_
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  refine r_getTask b1 (r_modTask b1 fun hs2 b2 => ?_)
  dsimp only
  split
  case' h_1 => refine ⟨b2.calm, r_pure ?_⟩
  all_goals
    refine r_val b2 (fun h => by have := hu' h; simp; omega) hre hl fun flat hs3 s1 b3 hc => r_modTask b3 fun hs4 b4 => ?_
    rw [if_pos (by simp [hsy])]
    obtain ⟨hn, hc⟩ := hc
    refine r_call hn fun vs hv => ⟨(hc vs hv).1, fun s2 vs' rs hp hrs => ?_⟩
    refine r_val b4 (fun h => by have := hu' h; simp; omega) hre ((hc vs hv).2 s2 vs' rs hp hrs) ?_
    rintro ⟨res, it⟩ hs5 s3 b5 ⟨hq, hpost⟩
    refine r_return b5 (by simp) hb hq fun hs6 b6 => ?_
    have hend : ∀ {q' hs' s'}, BS n0 old task me (some i) ((i, me) :: used) { t with thread := some me, state := .RESOLVED, args := [], result := some (some res) } hs' →
        Fin res q' s' → HWP C K re t.canon me (exitImplicitThread task) (fun _ q' hs' s' => ∃ res t' i, BS n0 old task me (some i) used t' hs' ∧ t'.ft.async_ = false ∧
        t'.state = .RESOLVED ∧ t'.result = some (some res) ∧ Fin res q' s') q' hs' s' := by
      intro q' hs' s' b hf
      have := r_exit (C := C) (K := K) (re := re) (cn := t.canon) (q := q') (s := s') (f := fun _ => .ret ())
        (Q := fun _ q' hs' s' => ∃ res t' i, BS n0 old task me (some i) used t' hs' ∧ t'.ft.async_ = false ∧
          t'.state = .RESOLVED ∧ t'.result = some (some res) ∧ Fin res q' s') b rfl ha (fun hs7 b7 => ⟨res, _, i, b7, ha, rfl, rfl, hf⟩)
      rwa [show (fun _ : Unit => Prog.ret ()) = Prog.ret from rfl, bind_ret] at this
    dsimp only at hpost
    cases hpr : t.canon.postReturn with
    | none => rw [hpr] at hpost; simp only [hpr]; exact hend b6 hpost
    | some pr =>
      rw [hpr] at hpost
      simp only [hpr]
      obtain ⟨hn', hc'⟩ := hpost
      refine r_modify b6 rfl rfl fun hs7 b7 => ?_
      refine r_call hn' fun vs hv => ⟨(hc' vs hv).1, fun s4 vs'' rs' hp' hrs' => ?_⟩
      refine r_modify b7 rfl rfl fun hs8 b8 => ?_
      exact hend b8 ((hc' vs hv).2 _ _ _ hp' hrs')

/-! ## 안쪽 호출 (`store.invoke`) -/

theorem BS.exited {hs : HState} (h : BS n0 old task me idx used t hs) :
    ∃ x, hs.thread? me = some x ∧ BS n0 old task me idx used t (hs.setObj me (.thread { x with status := .exited })) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h.th
  have hl := obj_lt h1
  refine ⟨x, by unfold HState.thread?; rw [h1], ?_, ⟨{ x with status := .exited }, ?_, h2, h3, h4⟩, calm_set h.calm hl h2, h.tab, by simp [HState.setObj]; exact h.le, fun o ho => ?_, h.lt⟩
  · rw [obj_set _ _ _ _ hl, if_neg h.lt.2.2]; exact h.tk
  · rw [obj_set _ _ _ _ hl, if_pos rfl]
  · rw [obj_set _ _ _ _ hl, if_neg (by have := h.lt; omega)]; exact h.old o ho

/-- 새 스레드의 처음 -/
def thr (task n : Nat) : Obj := .thread { task := task, body := .lift task, tid := n, status := .running }

theorem BS.fresh {hs : HState} {t0 : TaskObj} (h1 : hs.obj task = some (.task t0)) (hc : Calm hs) (ht : TOk hs.threads used) (hn : n0 ≤ task) (n : Nat) :
    BS n0 hs.obj task hs.objs.length none used t0 (hs.newObj (thr task n)).2 := by
  have hl := obj_lt h1
  refine ⟨?_, ⟨{ task := task, body := .lift task, tid := n, status := .running }, ?_, rfl, rfl, rfl⟩, calm_new hc rfl, ht, by simp [HState.newObj]; omega, fun o ho => ?_, by omega⟩
  · rw [obj_new, if_neg (by omega)]; exact h1
  · rw [obj_new, if_pos rfl]; rfl
  · rw [obj_new, if_neg (by omega)]

theorem run_prog {re' : Bool} (hR : re' = true → ReSound C K J0) {α : Type} (p : Prog α) (Q : α → Ph C.A → HState → store → Prop)
    (f : α → Prog Unit) {a : Nat} {st : List Frame} {m : Mach} {q : Ph C.A} {s : store} (hq : QOk C q) {p0 : Prog Unit} (hr : Runs m a p0 cn st) (e : p0 = p.bind f)
    (h : HWP C K re' cn a p Q q m.hs s)
    (hk : ∀ r q' m' s', Q r q' m'.hs s' → QOk C q' → After m m' a (f r) cn st → MW C K J0 ⟨q', m'⟩ s') : MW C K J0 ⟨q, m⟩ s :=
  hwp_sound hR p Q f a cn st m q s hq (e ▸ hr) h hk

theorem invoke_sound {re' : Bool} (hR : re' = true → ReSound C K J0) {m : Mach} {a : Nat} {cn : Canon} {st : List Frame} {q : Ph C.A} {s : store} {t0 : TaskObj} {f : Unit → Prog Unit}
    {Fin : List Val → Ph C.A → store → Prop}
    (hq : QOk C q) (hr : Runs m a ((invoke task).bind f) cn st) (h1 : m.hs.obj task = some (.task t0)) (hasy : t0.ft.async_ = false)
    (hc : Calm m.hs) (ht : TOk m.hs.threads used) (hn : n0 ≤ task)
    (hw : ∀ hs, BS n0 m.hs.obj task m.hs.objs.length none used t0 hs → HWP C K re' t0.canon m.hs.objs.length (liftBody task)
      (fun _ q' hs' s' => ∃ res t' i, BS n0 m.hs.obj task m.hs.objs.length (some i) used t' hs' ∧ t'.ft.async_ = false ∧
      t'.state = .RESOLVED ∧ t'.result = some (some res) ∧ Fin res q' s') q hs s)
    (hk : ∀ res t' i q' m' s', BS n0 m.hs.obj task m.hs.objs.length (some i) used t' m'.hs → t'.result = some (some res) → Fin res q' s' → QOk C q' →
      After m m' a (f ()) cn st → MW C K J0 ⟨q', m'⟩ s') : MW C K J0 ⟨q, m⟩ s := by
  let b : Obj := .thread { task := task, body := .lift task }
  let tail : Prog Unit := (do if !(← getTask task).ft.async_ then Prog.waitResolved task (.ret ()) : Prog Unit).bind f
  -- 스레드 객체
  refine run_prog (re' := false) (by simp) (.get fun hs => .put (hs.newObj b).2 (.ret (hs.newObj b).1)) (fun r q' hs' s' => r = m.hs.objs.length ∧ q' = q ∧ s' = s ∧ hs' = (m.hs.newObj b).2)
    (fun th => .spawn th (.resume th tail)) hq hr rfl ⟨by simp [HState.newObj], rfl, rfl, rfl, rfl⟩ ?_
  rintro _ q m1 s ⟨rfl, rfl, rfl, e1⟩ hq a1
  have hlt := hr.lt
  have hne : a ≠ m.hs.objs.length := by omega
  -- 몸체를 준비한다
  refine mw_run hq a1.runs.dead a1.runs.active a1.runs.prog (by rintro ⟨_, _, h⟩; cases h) ?_
  intro oe oc m2' hh
  cases hh
  rename_i t task1 n g2 g1
  have e2 : m1.hs.obj m.hs.objs.length = some b := by rw [e1, obj_new, if_pos rfl]
  obtain rfl : t = { task := task, body := .lift task } := by
    unfold HState.thread? at g1; rw [e2] at g1; cases g1; rfl
  have e3 : m1.hs.obj task = some (.task t0) := by rw [e1, obj_new, if_neg (by have := obj_lt h1; omega)]; exact h1
  obtain rfl : task1 = t0 := by unfold HState.task? at g2; rw [e3] at g2; cases g2; rfl
  have hl1 : m1.hs.objs.length = m.hs.objs.length + 1 := by rw [e1]; simp [HState.newObj]
  show MW C K J0 ⟨q, _⟩ s
  generalize hm2 : Mach.run _ a _ cn = m2
  have a2 : Runs m2 a (.resume m.hs.objs.length tail) cn st := by
    subst hm2
    exact ⟨a1.runs.dead, a1.runs.active, by simp [Mach.run, Mach.setProg, Mach.setSlot, hne, a1.runs.slot], by simp [Mach.run, Mach.setProg, Mach.setSlot, HState.setObj]; omega⟩
  have hs2 : m2.hs = m1.hs.setObj m.hs.objs.length (.thread { task := task, body := .lift task, tid := n, status := .blocked }) := by subst hm2; rfl
  have hc2 : m2.chain = m.chain := by subst hm2; exact a1.chain
  have hsl : m2.slot m.hs.objs.length = ⟨some (liftBody task, task1.canon), []⟩ := by
    subst hm2; simp [Mach.run, Mach.setProg, Mach.setSlot, Ne.symm hne, bodyOf]
  have hso : ∀ o, o ≠ a → o < m.hs.objs.length → m2.slot o = m.slot o := by
    intro o h2 h3
    have h4 : o ≠ m.hs.objs.length := by omega
    subst hm2; simp only [Mach.run, Mach.setProg, Mach.setSlot, if_neg h2, if_neg h4]
    exact a1.slots o h2 h3
  -- 넘어간다
  refine mw_run hq a2.dead a2.active a2.prog (by rintro ⟨_, _, h⟩; cases h) ?_
  intro oe oc m3' hh
  cases hh
  show MW C K J0 ⟨q, _⟩ s
  have hth : m2.hs.obj m.hs.objs.length = some (.thread { task := task, body := .lift task, tid := n, status := .blocked }) := by
    rw [hs2, obj_set _ _ _ _ (by omega), if_pos rfl]
  have hwk : (m2.run a tail cn).wake m.hs.objs.length = { m2.run a tail cn with hs := (m.hs.newObj (thr task n)).2 } := by
    have : (m2.run a tail cn).hs = m2.hs := rfl
    unfold Mach.wake Mach.modThread HState.thread?
    rw [this, hth]
    simp only
    congr 1
    rw [hs2, e1]
    simp [HState.setObj, HState.newObj, thr]
  rw [hwk]
  generalize hm3 : ({ { m2.run a tail cn with hs := (m.hs.newObj (thr task n)).2 } with active := some m.hs.objs.length, chain := a :: m2.chain } : Mach) = m3
  have a3 : Runs m3 m.hs.objs.length (liftBody task) task1.canon [] := by
    subst hm3
    exact ⟨a2.dead, rfl, by simp only [Mach.run, Mach.setProg, Mach.setSlot, if_neg (Ne.symm hne)]; exact hsl, by simp [HState.newObj]⟩
  have hs3 : m3.hs = (m.hs.newObj (thr task n)).2 := by subst hm3; rfl
  have hc3 : m3.chain = a :: m.chain := by subst hm3; simp [hc2]
  have hsa : m3.slot a = ⟨some (tail, cn), st⟩ := by subst hm3; simp [Mach.run, Mach.setProg, Mach.setSlot, a2.slot]
  have hso3 : ∀ o, o ≠ a → o < m.hs.objs.length → m3.slot o = m.slot o := by
    intro o h2 h3; subst hm3; simp only [Mach.run, Mach.setProg, Mach.setSlot, if_neg h2]; exact hso o h2 h3
  refine run_prog hR (liftBody task) _ .ret hq a3 (bind_ret _).symm (hw _ (by rw [hs3]; exact .fresh h1 hc ht hn n)) ?_
  rintro ⟨⟩ q' m4 s' ⟨res, t', i, b4, e4, e5, e6, hf⟩ hq' a4
  -- 스레드가 끝난다
  refine mw_run hq' a4.runs.dead a4.runs.active a4.runs.prog (by rintro ⟨_, _, h⟩; cases h) ?_
  intro oe oc m5' hh
  cases hh
  show MW C K J0 ⟨q', _⟩ s'
  obtain ⟨x, hx, b5⟩ := b4.exited
  rw [if_pos (by rw [a4.runs.slot])]
  have hmt : ((m4.setProg m.hs.objs.length none).modThread m.hs.objs.length fun t => { t with status := .exited }) =
      { m4.setProg m.hs.objs.length none with hs := m4.hs.setObj m.hs.objs.length (.thread { x with status := .exited }) } := by
    unfold Mach.modThread
    rw [show (m4.setProg m.hs.objs.length none).hs = m4.hs from rfl, hx]
  rw [hmt]
  have hpop : (({ m4.setProg m.hs.objs.length none with hs := m4.hs.setObj m.hs.objs.length (.thread { x with status := .exited }) } : Mach)).popChain =
      { m4.setProg m.hs.objs.length none with hs := m4.hs.setObj m.hs.objs.length (.thread { x with status := .exited }), active := some a, chain := m.chain } := by
    unfold Mach.popChain
    simp only [show (m4.setProg m.hs.objs.length none).chain = a :: m.chain from a4.chain.trans hc3]
  rw [hpop]
  generalize hm5 : ({ m4.setProg m.hs.objs.length none with hs := m4.hs.setObj m.hs.objs.length (.thread { x with status := .exited }), active := some a, chain := m.chain } : Mach) = m5
  have hs5 : m5.hs = m4.hs.setObj m.hs.objs.length (.thread { x with status := .exited }) := by subst hm5; rfl
  rw [← hs5] at b5
  have hl3 : m3.hs.objs.length = m.hs.objs.length + 1 := by rw [hs3]; simp [HState.newObj]
  have hl5 : m.hs.objs.length ≤ m5.hs.objs.length := by
    rw [hs5]; simp [HState.setObj]; have := a4.len; omega
  have a5 : After m m5 a tail cn st := by
    refine ⟨⟨by subst hm5; exact a4.runs.dead, by subst hm5; rfl, ?_, by omega⟩, by subst hm5; rfl, fun o h2 h3 => ?_, hl5, fun hf o h2 => ?_⟩
    · subst hm5; simp only [Mach.setProg, Mach.setSlot, if_neg hne]
      rw [a4.slots a hne (by omega)]; exact hsa
    · subst hm5; simp only [Mach.setProg, Mach.setSlot, if_neg (show o ≠ m.hs.objs.length by omega)]
      rw [a4.slots o (by omega) (by omega)]; exact hso3 o h2 h3
    · have h3 : m4.hs.objs.length ≤ o := by rw [hs5] at h2; simpa [HState.setObj] using h2
      have h4 := a4.len
      subst hm5; simp only [Mach.setProg, Mach.setSlot, if_neg (show o ≠ m.hs.objs.length by omega)]
      refine a4.fr (fun o h5 => ?_) o h3
      have h6 := a1.fr hf
      have h8 : o ≠ a := by omega
      have h9 : o ≠ m.hs.objs.length := by omega
      have h7 := h6 o (by omega)
      subst hm3; subst hm2
      simpa only [Mach.run, Mach.setProg, Mach.setSlot, if_neg h8, if_neg h9] using h7
  -- 돌아와서 해결을 확인한다
  have ht5 : m5.hs.task? task = some t' := by unfold HState.task?; rw [b5.tk]
  refine run_prog (re' := false) (by simp) (.get fun hs => .ret hs) (fun r q'' hs' s'' => r = m5.hs ∧ q'' = q' ∧ s'' = s' ∧ hs' = m5.hs)
    (fun hs => ((need (hs.task? task)).bind fun t => if !t.ft.async_ then Prog.waitResolved task (.ret ()) else .ret ()).bind f) hq' a5.runs rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
  rintro _ q' m6 s' ⟨rfl, rfl, rfl, e7⟩ hq' a6
  have a6r := a6.runs
  rw [ht5] at a6r
  have a6' : Runs m6 a (.waitResolved task (f ())) cn st := by
    have : ((need (some t')).bind fun t => if !t.ft.async_ then Prog.waitResolved task (.ret ()) else .ret ()).bind f = .waitResolved task (f ()) := by
      simp [need, Prog.bind, e4]
    rwa [this] at a6r
  refine mw_run hq' a6'.dead a6'.active a6'.prog (by rintro ⟨_, _, h⟩; cases h) ?_
  intro oe oc m7' hh
  cases hh with
  | waitOther h => exfalso; rw [e7, ht5] at h; exact h (by simp [e5])
  | waitDone =>
    show MW C K J0 ⟨q', _⟩ s'
    have a7 := a6'.run (f ())
    refine hk res t' i q' _ s' (by show BS _ _ _ _ _ _ _ m6.hs; rw [e7]; exact b5) e6 hf hq' ?_
    exact (a5.trans ⟨a6', a6.chain, a6.slots, a6.len, a6.fr⟩).trans a7

/-! ## 안쪽 `realloc` -/

theorem BS.toExt {hs0 hs : HState} (h : BS hs0.objs.length old task me idx used t hs) (ho : ∀ o, o < hs0.objs.length → old o = hs0.obj o) : Ext used hs0 hs :=
  ⟨h.le, fun o h1 => (h.old o h1).trans (ho o h1), fun _ => h.calm, fun _ => h.tab⟩

theorem re_lifted {nm : String} {m64 : Bool} {mem o os al ns tk : Nat} {q : Ph C.A} {s : store} {Post : Nat → store → Prop} (hn : nm ∈ K.names) (hq : q ≠ .bad)
    (h : let pt : CoreValType := if m64 then .i64 else .i32
         ∀ vs, CarriesAll [(pt, o), (pt, os), (pt, al), (pt, ns)] vs → K.pre nm (trapOk C q) s vs ∧
          ∀ s' vs', K.post nm s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if m64 then 64 else 32) ∧ Post r s') :
    let pt : ValType := if m64 then .u64 else .u32
    let cx : Opts := { direction := .lift, mem64 := m64, mem := mem }
    Lifted C K { cx with direction := .lift, scope := tk }
      { callee := nm, ft := ⟨[pt, pt, pt, pt], [pt], false⟩, canon := { cx := cx }, args := [.int o, .int os, .int al, .int ns], resolver := .internal } q
      (fun res q' s' => ∃ r : Nat, res = [.int r] ∧ q' = q ∧ Post r s') s := by
  have low : ∀ (cx : Opts), cx.mem64 = m64 → lowerFlatValues cx MAX_FLAT_PARAMS [.int o, .int os, .int al, .int ns] (List.replicate 4 (if m64 then .u64 else .u32)) = .ret [o, os, al, ns] := by
    intro cx h
    cases m64 <;> simp [lowerFlatValues, flattenTypes, flattenType, MAX_FLAT_PARAMS, lowerFlat, List.replicate, List.flatMapM_cons] <;> rfl
  have lif : ∀ (cx : Opts) (r : Nat), r < 2 ^ (if m64 then 64 else 32) → liftFlatValues cx MAX_FLAT_RESULTS [if m64 then .u64 else .u32] [(if m64 then .i64 else .i32, r)] = .ret ([.int r], []) := by
    intro cx r hr
    cases m64 <;> simp at hr <;> simp [liftFlatValues, flattenTypes, flattenType, MAX_FLAT_RESULTS, liftFlat, liftFlatUnsigned, next, coerce, pure, bind, Prog.bind, StateT.bind, StateT.pure, hr]
    all_goals exact Int.emod_eq_of_lt (by omega) (by omega)
  intro pt cx
  have e1 : ([pt, pt, pt, pt] : List ValType) = List.replicate 4 (if m64 then .u64 else .u32) := rfl
  unfold Lifted
  simp only [e1]
  rw [low _ rfl]
  refine ⟨hn, fun vs hv => ?_⟩
  have hv' : CarriesAll [((if m64 then CoreValType.i64 else .i32), o), ((if m64 then CoreValType.i64 else .i32), os), ((if m64 then CoreValType.i64 else .i32), al), ((if m64 then CoreValType.i64 else .i32), ns)] vs := by
    cases m64 <;> exact hv
  refine ⟨(h vs hv').1, fun s2 vs' rs hp hrs => ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := (h vs hv').2 s2 vs' hp
  rw [h1] at hrs; cases hrs
  have e2 : (flattenFunctype { cx with direction := .lift, scope := tk } ⟨List.replicate 4 (if m64 then .u64 else .u32), [pt], false⟩).results = [if m64 then .i64 else .i32] := by
    cases m64 <;> rfl
  rw [e2]
  show VWP K _ _ (liftFlatValues _ MAX_FLAT_RESULTS [if m64 then .u64 else .u32] [(if m64 then .i64 else .i32, r)]) _ _
  rw [lif _ r h2]
  exact ⟨hq, r, rfl, rfl, h3⟩

theorem re_sound : ReSound C K J0 := by
  intro q m a cn st s o os al ns k g used hq hr hc hu ht hg hn h
  refine mw_run hq hr.dead hr.active hr.prog (by rintro ⟨_, _, h⟩; cases h) ?_
  intro oe oc m1 hh
  cases hh
  show MW C K J0 ⟨q, _⟩ s
  have a1 := hr.run ((reallocInvoke cn o os al ns).bind k)
  have e0 : (m.run a ((reallocInvoke cn o os al ns).bind k) cn).hs = m.hs := rfl
  generalize m.run a ((reallocInvoke cn o os al ns).bind k) cn = m1 at a1 e0
  let pt : ValType := if cn.cx.mem64 then .u64 else .u32
  let T : TaskObj := { callee := g, ft := ⟨[pt, pt, pt, pt], [pt], false⟩, canon := { cx := { direction := .lift, mem64 := cn.cx.mem64, mem := cn.cx.mem } }, args := [.int o, .int os, .int al, .int ns], resolver := .internal }
  let tail (tk : Nat) : Prog Nat := ((getTask tk).bind fun t => match t.result with
    | some (some vs) => .ret vs
    | _ => .trap).bind fun r => (modify fun s => { s with mayLeave := true }).bind fun _ => match r with
      | [.int p] => .ret p.toNat
      | _ => .trap
  let hs1 : HState := ({ m.hs with mayLeave := false }.newObj (.task T)).2
  refine run_prog (re' := false) (by simp) (.get fun s => .put { s with mayLeave := false } (.get fun s => .put (s.newObj (.task T)).2 (.ret (s.newObj (.task T)).1)))
    (fun r q' hs' s' => r = m.hs.objs.length ∧ q' = q ∧ s' = s ∧ hs' = hs1) (fun tk => (invoke tk).bind fun _ => (tail tk).bind k) hq a1.runs ?_ ?_ ?_
  · unfold reallocInvoke invokeInternal
    rw [hg]
    have hb : ∀ {α β : Type} (p : Prog α) (f : α → Prog β), (p >>= f) = p.bind f := fun _ _ => rfl
    simp only [hb, prog_assoc]
    simp only [need, Prog.bind, Abi.modify, newObj, tail, prog_assoc, HState.newObj]
    congr 1
  · refine ⟨Nat.le_refl _, ?_, ?_⟩
    · simp [HState.newObj]
    · rw [e0]; exact ⟨rfl, rfl, rfl, rfl⟩
  rintro _ q m2 s ⟨rfl, rfl, rfl, e2⟩ hq a2
  have ob : ∀ u, m2.hs.obj u = if u = m.hs.objs.length then some (.task T) else m.hs.obj u := by
    intro u; rw [e2]; exact obj_new _ _ _
  have hl2 : m2.hs.objs.length = m.hs.objs.length + 1 := by rw [e2]; simp [hs1, HState.newObj]
  refine invoke_sound (re' := false) (by simp) (used := used) (n0 := m.hs.objs.length) (Fin := fun res q' s' => ∃ r : Nat, res = [.int r] ∧ q' = q ∧
      (∀ m', Ext used m.hs m'.hs → After m m' a (k r) cn st → MW C K J0 ⟨q, m'⟩ s')) hq a2.runs (by rw [ob, if_pos rfl]) rfl (by rw [e2]; exact calm_new hc trivial) (by rw [e2]; exact ht) (Nat.le_refl _) ?_ ?_
  · intro hs b
    refine lift_body b (by omega) (by simp) rfl (.inr rfl) (by simp [T]) rfl rfl ?_
    exact re_lifted hn hq.1 h
  · rintro res t' i q' m3 s' b e3 ⟨r, rfl, rfl, hk⟩ hq' a3
    refine run_prog (re' := false) (by simp) (tail m.hs.objs.length) (fun r' q'' hs' s'' => r' = r ∧ q'' = q' ∧ s'' = s' ∧ Ext used m.hs hs') k hq' a3.runs rfl ?_ ?_
    · refine hwp_bind (r_getTask b ?_)
      rw [e3]
      show HWP C K false cn a ((Abi.modify fun s => { s with mayLeave := true }).bind fun _ => Prog.ret ((r : Int)).toNat) _ q' m3.hs s'
      refine r_modify b rfl rfl fun hs' b' => ?_
      exact ⟨by simp, rfl, rfl, b'.toExt fun u hu => by rw [ob, if_neg (by omega)]⟩
    · rintro _ q' m4 s' ⟨rfl, rfl, rfl, he⟩ hq' a4
      exact hk m4 he ((a1.trans a2).trans (a3.trans a4))

/-! ## 성분 export 호출 -/

/-- 쉬는 동안의 불변식: 저장소는 `J`, 스레드 표는 빈 채 -/
theorem obj_task {hs : HState} {x : TaskObj} : (hs.newObj (.task x)).2.obj hs.objs.length = some (.task x) := by rw [obj_new, if_pos rfl]

end

section
variable {C : CompSpec} {K : Contracts}

/-- 성분 export 하나의 의무: 허락된 인자로 부르면 값 변환과 코어 계약이 맞물려 명세의 결과와 다음 상태에 닿는다.
`cx`는 `canon lift`의 문맥이고 `tk`는 태스크 번호(빌린 핸들에만 쓰인다)이다. -/
def ExportOkC (C : CompSpec) (K : Contracts) (J : C.A → store → Prop) (nm : String) (ex : Export) : Prop :=
  ex.ft.async_ = false ∧ ex.canon.cx.async_ = false ∧
  ∀ a args s hs, J a s → C.req a nm args → Given hs ex.ft.params args → ∀ tk,
    let cx : Opts := { ex.canon.cx with direction := .lift, scope := tk }
    let ft := flattenFunctype cx ex.ft
    let T := C.mayTrap a nm args
    VWP K ex.canon T (lowerFlatValues cx.reverseDirection MAX_FLAT_PARAMS args ex.ft.params) (fun flat s1 =>
      ex.core ∈ K.names ∧ ∀ vs, CarriesAll (typedFlat ft.params flat) vs → K.pre ex.core T s1 vs ∧
        ∀ s2 vs' rs, K.post ex.core s1 vs s2 vs' → coreResults vs' = some rs →
          VWP K ex.canon T (liftFlatValues cx MAX_FLAT_RESULTS ex.ft.result (typedFlat ft.results rs)) (fun r s3 =>
            C.ok a nm args r.1 ∧
            match ex.canon.postReturn with
            | none => J (C.next a nm args r.1) s3
            | some pr => pr ∈ K.names ∧ ∀ vs, CarriesAll (typedFlat ft.results rs) vs → K.pre pr False s3 vs ∧
                ∀ s4 vs' rs', K.post pr s3 vs s4 vs' → coreResults vs' = some rs' → J (C.next a nm args r.1) s4) s2) s

/-- **성분 호출의 시작**: export마다의 의무에서 읽기의 WP가 나온다. -/
theorem begins_of {J : C.A → store → Prop} (h : ∀ nm ex, C.iface.exports nm = some ex → ExportOkC C K J nm ex) : Begins C K J := by
  rintro a m s y hi hj ⟨c0, nm, args, hyq⟩ hs
  obtain ⟨oc, hm, ⟨-, ha⟩, hq⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  cases oc with
  | none => rw [hyq] at hq; cases hq
  | some e =>
    rw [hyq] at hq
    have he : e = .call c0 nm args := by
      cases e <;> simp [CompSpec.step] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq; rfl
    subst he
    obtain ⟨-, hrq⟩ := ha
    generalize hmy : y.m = m' at hm
    generalize hoe : (none : Option Ev) = oe at hm
    generalize hoc : some (CEvent.call c0 nm args) = oc at hm
    have hym : y = ⟨.busy c0 nm args a, m'⟩ := by cases y; simp only at hyq hmy; rw [hyq, hmy]
    cases hm <;> first | (cases hoe; done) | (cases hoc; done) | skip
    case emit h' _ => have h' : m.active = _ := h'; rw [h2] at h'; cases h'
    case recv h' _ _ => have h' : m.active = _ := h'; rw [h2] at h'; cases h'
    case outsideCopy hh _ _ _ _ _ => have := h3 _ _ hh; simp at this
    case start ch nm' ex args' n _ ho hex hgv _ =>
      cases hoc
      have ech : ch = [] := by
        have : m.outside = some [] := by simp [Mach.outside, h2]
        have ho : m.outside = some ch := ho
        rw [this] at ho; cases ho; rfl
      subst ech
      obtain ⟨g1, g2, g3⟩ := h nm ex hex
      have g3 := g3 a args s m.hs hj hrq hgv m.hs.objs.length
      let T : TaskObj := { callee := ex.core, ft := ex.ft, canon := ex.canon, args := args, resolver := .exported (m.hs.objs.length + 1) }
      let b : Obj := .thread { task := m.hs.objs.length, body := .lift m.hs.objs.length, tid := n, status := .running }
      let hs1 := (m.hs.newObj (.task T)).2
      have hl1 : hs1.objs.length = m.hs.objs.length + 1 := by simp [hs1, HState.newObj]
      rw [hym]
      show MW C K J ⟨_, { ({ m with hs := (hs1.newObj b).2 } : Mach).run hs1.objs.length (invoke m.hs.objs.length) ex.canon with active := some hs1.objs.length, chain := [] }⟩ s
      generalize hm1 : ({ ({ m with hs := (hs1.newObj b).2 } : Mach).run hs1.objs.length (invoke m.hs.objs.length) ex.canon with active := some hs1.objs.length, chain := [] } : Mach) = m1
      have e1 : m1.hs = (hs1.newObj b).2 := by subst hm1; rfl
      have r1 : Runs m1 hs1.objs.length (invoke m.hs.objs.length) ex.canon [] := by
        subst hm1
        refine ⟨h1, rfl, ?_, by simp [Mach.run, Mach.setProg, Mach.setSlot, HState.newObj]⟩
        simp only [Mach.run, Mach.setProg, Mach.setSlot, ite_true]
        rw [h5 _ (by omega)]
      have o1 : m1.hs.obj m.hs.objs.length = some (.task T) := by
        rw [e1, obj_new, if_neg (by omega), obj_new, if_pos rfl]
      have fr1 : ∀ o, m1.hs.objs.length ≤ o → m1.slot o = {} := by
        intro o ho
        rw [e1] at ho; simp [HState.newObj] at ho
        subst hm1
        simp only [Mach.run, Mach.setProg, Mach.setSlot, if_neg (show o ≠ hs1.objs.length by omega)]
        exact h5 o (by omega)
      have ch1 : m1.chain = [] := by subst hm1; rfl
      have hqb : QOk C (.busy (m.hs.objs.length + 1) nm args a) := ⟨by simp, by simp, by simp⟩
      refine invoke_sound (re' := true) (fun _ => re_sound) (used := []) (n0 := m.hs.objs.length) (Fin := fun res q' s' => q' = .idle (C.next a nm args res) ∧ J (C.next a nm args res) s')
        (f := .ret) hqb (by rw [bind_ret]; exact r1) o1 g1 (by rw [e1]; exact calm_new (calm_new h3 trivial) rfl) (by rw [e1]; exact h4) (Nat.le_refl _) ?_ ?_
      · intro hs b
        refine lift_body b (by simp) (by simp) g1 (.inl rfl) (by simp [T]) g2 rfl ?_
        refine vwp_mono ?_ g3
        rintro flat s1 ⟨h6, h7⟩
        refine ⟨h6, fun vs hv => ⟨(h7 vs hv).1, fun s2 vs' rs hp hrs => vwp_mono ?_ ((h7 vs hv).2 s2 vs' rs hp hrs)⟩⟩
        rintro ⟨res, it⟩ s3 ⟨h8, h9⟩
        have eq : retQ C (.busy (m.hs.objs.length + 1) nm args a) T.resolver res = .idle (C.next a nm args res) := by
          simp only [retQ, T, CompSpec.step]; rw [if_pos ⟨rfl, h8⟩]
        rw [eq]
        refine ⟨by simp, ?_⟩
        show match ex.canon.postReturn with | none => _ | some pr => _
        cases hpr : ex.canon.postReturn with
        | none => rw [hpr] at h9; exact ⟨rfl, h9⟩
        | some pr =>
          rw [hpr] at h9
          exact ⟨h9.1, fun vs hv => ⟨(h9.2 vs hv).1, fun s4 vs' rs' h10 h11 => ⟨rfl, (h9.2 vs hv).2 _ _ _ h10 h11⟩⟩⟩
      · rintro res t' i q' m2 s' b2 e3 ⟨rfl, hj'⟩ hq' a2
        refine mw_run hq' a2.runs.dead a2.runs.active a2.runs.prog (by rintro ⟨_, _, h⟩; cases h) ?_
        intro oe oc m3 hh
        cases hh
        show MW C K J ⟨.idle _, _⟩ s'
        rw [if_pos (by rw [a2.runs.slot])]
        refine .idle ?_ hj'
        have hc2 : m2.chain = [] := a2.chain.trans ch1
        have key : ∀ hs' : HState, Calm hs' → hs'.threads = m2.hs.threads → hs'.objs.length = m2.hs.objs.length →
            Idle ({ m2.setProg hs1.objs.length none with hs := hs' } : Mach).popChain := by
          intro hs' k1 k2 k3
          have : ({ m2.setProg hs1.objs.length none with hs := hs' } : Mach).popChain = { m2.setProg hs1.objs.length none with hs := hs', active := none, chain := [] } := by
            unfold Mach.popChain
            simp only [show (m2.setProg hs1.objs.length none).chain = [] from hc2]
          rw [this]
          refine ⟨a2.runs.dead, rfl, k1, by rw [k2]; exact b2.tab, fun o ho => ?_⟩
          have ho : m2.hs.objs.length ≤ o := by rw [← k3]; exact ho
          have := a2.runs.lt
          simp only [Mach.setProg, Mach.setSlot, if_neg (show o ≠ hs1.objs.length by omega)]
          exact a2.fr fr1 o ho
        unfold Mach.modThread
        cases hth : (m2.setProg hs1.objs.length none).hs.thread? hs1.objs.length with
        | none => exact key m2.hs b2.calm rfl rfl
        | some x =>
          have hth : m2.hs.thread? hs1.objs.length = some x := hth
          have ho : m2.hs.obj hs1.objs.length = some (.thread x) := by
            unfold HState.thread? at hth; split at hth <;> cases hth; assumption
          exact key _ (calm_set b2.calm (obj_lt ho) (b2.calm _ _ ho)) rfl (by simp [HState.setObj]; rfl)

end
end Jeongbon.Assemble
