import Jeongbon.Assemble.ReactV

/-!
# 성분 프로그램 WP 위의 공통 규칙 2: 안쪽 호출과 `UWP`의 건전성 (무신뢰, design.md 8.12.1의 2)
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid
universe u

/-- 어떤 `J`도 받아들이지 않는 메모: 자리를 내줄 일이 없는 동안에 쓴다 -/
def DeadL {C : RSpec} {Λ : Type u} (S : Sys C Λ) (l0 : Λ) : Prop := ∀ L q hs s i, S.J L q hs s → L i ≠ some l0

section
variable {E : Env0} {Λ : Type u} {S : Sys E.C Λ} {An : List (CoreValType × Nat) → SP E.C Λ} {Go : Body → SP E.C Λ} {cn : Canon} {a : Nat} {α β : Type}
variable {V : HV} {hs : HState} {q : RSpec.Ph E.C.W} {L : Nat → Option Λ} {d : Bool} {s : store} {Q : β → SP E.C Λ} {K : Contracts} {T : Prop}

/-- 계약이 있는 코어 함수를 부른다 (import를 부르지 않는다) -/
theorem t_kcall (hK : KOk.{u} E K) (hs0 : StOk E s) (hT : T → TrapOk E.C q) {nm : String} (hn : nm ∈ K.names) {args : List (CoreValType × Nat)} {f : List Nat → Prog β}
    (h : ∀ vs, CarriesAll args vs → K.pre nm T s vs ∧ ∀ s' vs' rs, K.post nm s vs s' vs' → coreResults vs' = some rs → StOk E s' →
      TWP E S (SX E S) An Go cn a (f rs) Q ⟨q, hs, L, d, none⟩ s') :
    TWP E S (SX E S) An Go cn a ((callCore nm args).bind f) Q ⟨q, hs, L, d, none⟩ s := by
  refine ⟨rfl, rfl, fun vs hv => SX_fold.2.1 _ _ _ _ _ _ _ ?_⟩
  obtain ⟨h1, h2⟩ := h vs hv
  obtain ⟨fa, fi, t1, t2, e1, e2, e3, e4⟩ := hK nm T s vs hs0 hn h1
  refine ⟨fa, fi, t1, t2, T, e1, e2, e3, hT, fun ha => ?_⟩
  obtain ⟨Z, h3, h4⟩ := e4 ha (hostOf E S (SX E S) a cn T) ⟨q, hs, L, d, none⟩
  refine ⟨Z, h3, fun w z l hz => wpa_mono ?_ (h4 w z l hz)⟩
  rintro z l (⟨rfl, h5, s', f', vs', rfl, rfl, h6', h6⟩ | h5)
  · refine .inl ⟨h5, s', f', vs', rfl, rfl, h6', fun hs' rs hrs => h2 s' vs' rs (h6 hs') hrs hs'⟩
  · exact .inr h5

theorem TabOk.uniq {t : Table} {g g' : Nat → Option Nat} {n n' : Nat} (h : TabOk t g n) (h' : TabOk t g' n') : g = g' ∧ n = n' :=
  ⟨funext fun i => (h.get i).symm.trans (h'.get i), h.cnt.symm.trans h'.cnt⟩

theorem keep_new {hs : HState} {live} (x : Obj) (hx : ∀ t, x = .thread t → t.ready = none) : Keep a live hs (hs.newObj x).2 := by
  refine ⟨by simp [HState.newObj], fun o t h2 => ⟨t, by rw [thr_new, if_neg (Nat.ne_of_lt (thr_lt h2))]; exact h2, rfl, rfl, .inl⟩, fun o t h2 => ?_, fun o t h2 h3 => h3.back h2 (by rw [thr_new, if_neg (Nat.ne_of_lt (thr_lt h2))]; exact h2) rfl fun tk h => ⟨tk, TS.new _ _ _ _ h, rfl⟩⟩
  rw [thr_new] at h2; split at h2
  · rename_i e; cases x <;> simp at h2; subst h2; exact .inr ⟨Nat.le_of_eq e.symm, hx _ rfl⟩
  · exact .inl ⟨t, h2⟩

/-- 안쪽 호출 하나의 값 층 의무 -/
def InnerOk (K : Contracts) (T : Prop) (callee : String) (ft : FuncType) (m64 : Bool) (mem : Nat) (args : List Val) (Fin : List Val → store → Prop) (s : store) : Prop :=
  callee ∈ K.names ∧ ft.async_ = false ∧ ∀ task : Nat,
    let cx : Opts := { direction := .lift, scope := task, mem64 := m64, mem := mem }
    let c0 : Canon := { cx := { direction := .lift, mem64 := m64, mem := mem } }
    let fl := flattenFunctype cx ft
    VWP K c0 T (lowerFlatValues cx.reverseDirection MAX_FLAT_PARAMS args ft.params) (fun flat s1 =>
      ∀ vs, CarriesAll (typedFlat fl.params flat) vs → K.pre callee T s1 vs ∧
        ∀ s2 vs' rs, K.post callee s1 vs s2 vs' → coreResults vs' = some rs →
          VWP K c0 T (liftFlatValues cx MAX_FLAT_RESULTS ft.result (typedFlat fl.results rs)) (fun r s3 => Fin r.1 s3) s2) s

/-- `realloc`이 없는 문맥의 값 변환 -/
theorem vwp_twp {X : Sem E.C Λ} {c0 : Canon} (hc : c0.realloc = none) (hT : T → TrapOk E.C q) (p : Prog α) : ∀ {R : α → store → Prop} {s : store}, StOk E s → VWP K c0 T p R s →
    TWP E S X An Go cn a p (fun r w' s' => w' = ⟨q, hs, L, d, none⟩ ∧ StOk E s' ∧ R r s') ⟨q, hs, L, d, none⟩ s := by
  induction p with
  | ret r => exact fun h0 h => ⟨rfl, h0, h⟩
  | trap => exact fun _ h => hT h
  | read m p n k ih => exact fun h0 h bs h1 h2 => ih _ h0 (h bs h1 h2)
  | write m p bs k ih => exact fun _ h s' h1 h2 => ih h2 (h s' h1)
  | size m k ih => exact fun h0 h n h1 => ih _ h0 (h n h1)
  | realloc o os al ns k ih => rintro R s h0 ⟨f, h1, -⟩; rw [hc] at h1; cases h1
  | pick P k ih => exact fun h0 h n h1 => ih _ h0 (h n h1)
  | _ => exact fun _ h => h.elim

/-- **호스트가 게스트 함수를 부른다** -/
theorem inner_run (hK : KOk.{u} E K) {l0 : Λ} (hD : DeadL S l0) (hs0 : StOk E s) (hT : T → TrapOk E.C q) {callee : String} {ft : FuncType} {c : Canon} {args : List Val} {Fin : List Val → store → Prop}
    {t0 : ThreadObj} (ht0 : hs.thread? a = some t0) (hL : LOk L hs) (hLa : L a = none) (hrel : Rel V { hs with mayLeave := true })
    {g : Nat → Option Nat} {n : Nat} (hg : TabOk hs.threads g n) (hn : n < TMAX ∨ T)
    (h : InnerOk K T callee ft c.cx.mem64 c.cx.mem args Fin s) {Q : List Val → SP E.C Λ}
    (h1 : ∀ res s' hs', Fin res s' → StOk E s' → Rel V { hs' with mayLeave := true } → hs'.mayLeave = hs.mayLeave → SK hs hs' → Q res ⟨q, hs', L, d, none⟩ s') :
    TWP E S (SX E S).nc An Go cn a (invokeInternal callee ft c args) Q ⟨q, hs, L, d, none⟩ s := by
  obtain ⟨hcn, hfa, h⟩ := h
  let cx0 : Opts := { direction := .lift, mem64 := c.cx.mem64, mem := c.cx.mem }
  let tk0 : TaskObj := { callee := callee, ft := ft, canon := { cx := cx0 }, args := args, resolver := .internal }
  let task := hs.objs.length
  let hs1 : HState := (hs.newObj (.task tk0)).2
  let me := hs1.objs.length
  have l1 : me = hs.objs.length + 1 := by simp [hs1, me, HState.newObj]
  have l2 : task ≠ me := by rw [l1]; simp [task]
  let th0 : ThreadObj := { task := task, body := .lift task }
  let hs2 : HState := (hs1.newObj (.thread th0)).2
  have hla : a < hs.objs.length := thr_lt ht0
  have hane : me ≠ a := by rw [l1]; omega
  have t2 : hs2.thread? me = some th0 := by simp only [hs2, me, thr_new, if_true]
  have k2 : hs2.task? task = some tk0 := by
    rw [tsk_obj]; simp only [hs2]; rw [obj_new, if_neg l2, obj_new, if_pos rfl]
  have r2 : Rel V { hs2 with mayLeave := true } := by
    have := (hrel.hid (x := .task tk0) trivial (fun t e => by cases e; exact ⟨rfl, rfl⟩)).hid (x := .thread th0) trivial (fun t e => by cases e)
    exact this
  -- 태스크와 스레드를 만든다
  refine ⟨rfl, keep_new (hs := hs) (.task tk0) (by simp), ?_⟩
  refine ⟨rfl, keep_new (hs := hs1) (.thread th0) (by rintro t ⟨⟩; rfl), ?_⟩
  refine ⟨th0, tk0, t2, k2, hL.fresh (by show _ ≤ me; rw [l1]; omega), ⟨hane, fun ⟨t, h1, _, h2⟩ => by cases t2.symm.trans h1; exact h2 tk0 k2 rfl⟩, rfl, rfl, fun m hm => .inl ?_⟩
  show TWP E S _ An Go cn a _ Q ⟨q, hs2.setObj me (.thread { th0 with tid := m, status := .blocked }), L, d, some me⟩ s
  let hs3 := hs2.setObj me (.thread { th0 with tid := m, status := .blocked })
  have t3 : hs3.thread? me = some { th0 with tid := m, status := .blocked } := by rw [thr_set t2, if_pos rfl]
  have r3 : Rel V { hs3 with mayLeave := true } := r2.thr (o := me) (t := th0) t2 _
  have k3 : hs3.task? task = some tk0 := by
    rw [tsk_obj, obj_set _ _ _ _ (obj_lt (thr_obj.mp t2)), if_neg l2]; exact tsk_obj.mp k2
  let hs4 := wakeHs hs3 me
  have e4 : hs4 = hs3.setObj me (.thread { th0 with tid := m, status := .running, ready := none }) := by show modT hs3 me _ = _; unfold modT; rw [t3]
  have t4 : hs4.thread? me = some { th0 with tid := m, status := .running, ready := none } := by rw [e4, thr_set t3, if_pos rfl]
  have sk4 : SK0 (fun o => o = task ∨ o = me) hs hs4 := by
    rw [e4]
    refine ((sk_new (.task tk0) (by simp)).toSK0.wk fun _ h => h.elim).trans (SK0.trans ?_ ((sk0_thr t2 (.inr rfl)).trans (sk0_thr t3 (.inr rfl))))
    have : SK0 (fun o => o = task ∨ o = me) hs1 hs2 := by
      refine ⟨by simp [hs2, HState.newObj], fun o t h0 h2 => by simp only [hs2]; rw [thr_new, if_neg (Nat.ne_of_lt (thr_lt h2))]; exact h2, fun o t h0 h2 => ?_, fun o t h0 h2 => ⟨t.numBorrows, ?_⟩, rfl⟩
      · simp only [hs2] at h2; rw [thr_new, if_neg (fun e => h0 (.inr e))] at h2; exact .inl h2
      · simp only [hs2]; rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt (obj_lt (tsk_obj.mp h2)))]; exact tsk_obj.mp h2
    exact this
  have O : Own hs V task me tk0 { th0 with tid := m, status := .running, ready := none } g n hs.mayLeave hs.exclusive hs4 := by
    refine ⟨?_, by rw [e4]; rfl, by rw [e4]; rfl, sk4, ?_, t4, by rw [e4]; exact hg⟩
    · rw [e4]; exact r3.thr (o := me) t3 _
    · rw [e4, tsk_obj, obj_set _ _ _ _ (obj_lt (thr_obj.mp t3)), if_neg l2]; exact tsk_obj.mp k3
  -- 스레드를 돌린다
  refine ⟨hane, l0, _, t3, fun L' q' hs' s' hJ _ _ hl _ => (hD _ _ _ _ _ hJ hl).elim, .inl ⟨rfl, tk0, k3, ?_⟩⟩
  refine SX_fold.1 _ _ _ _ _ _ ?_
  show TWP E S (SX E S) Never _ { cx := cx0 } me (liftBody task) _ ⟨q, hs4, updL L a (some l0), true, none⟩ s
  unfold liftBody
  refine t_enter O (.inl hfa) (hn.imp id hT) fun i hs5 hi0 hi O5 => ?_
  simp only [hfa, Bool.false_and, Bool.false_eq_true, if_false] at O5
  refine t_getTask O5.tsk (t_tk O5 rfl (fun hs6 O6 => ?_) (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  refine twp_bind _ (twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (vwp_twp (K := K) (T := T) (c0 := { cx := cx0 }) rfl hT _ hs0 (h task)))
  rintro flat w s1 ⟨rfl, hs1', h2⟩
  refine t_tk O6 rfl (fun hs7 O7 => ?_) (.inl rfl) (.inr (hrel.prf (Nat.le_refl _)))
  refine t_kcall hK hs1' hT hcn fun vs hv => ⟨(h2 vs hv).1, fun s2 vs' rs hp hrs hs2' => ?_⟩
  refine twp_bind _ (twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (vwp_twp (K := K) (T := T) (c0 := { cx := cx0 }) rfl hT _ hs2' ((h2 vs hv).2 s2 vs' rs hp hrs)))
  rintro ⟨res, it⟩ w s3 ⟨rfl, hs3', h3⟩
  have hnb : (0 : Nat) = V.nb task := (hrel.nbf task (Nat.le_refl _)).symm
  refine twp_bind _ (t_getTask O7.tsk ?_)
  show TWP E S (SX E S) _ _ _ me ((taskOnResolve task (some res)).bind _) _ _ s3
  unfold taskOnResolve
  refine twp_bind _ (t_getTask O7.tsk (t_tk O7 rfl fun hs8 O8 => ?_))
  refine t_tk O8 rfl (fun hs9 O9 => ?_) (.inr (.inl rfl))
  refine t_pure ?_
  rw [← bind_ret (exitImplicitThread task)]
  refine t_exit O9 rfl rfl (by simp [upd]) fun hsA OA => ?_
  simp only [hfa, Bool.false_and, Bool.false_eq_true, if_false] at OA
  rw [show upd (upd g i (some me)) i none = g by funext j; simp only [upd]; split <;> simp_all, Nat.add_sub_cancel] at OA
  refine ⟨rfl, ?_⟩
  rw [if_pos rfl]
  have OB := OA.setTh { ({ th0 with tid := m, status := .running, ready := none, index := some i } : ThreadObj) with status := .exited }
  have eB : exitHs hsA me = hsA.setObj me (.thread { ({ th0 with tid := m, status := .running, ready := none, index := some i } : ThreadObj) with status := .exited }) := by
    unfold exitHs modT; rw [OA.thr]
  rw [← eB] at OB
  refine twp_bind _ ?_
  show TWP E S (SX E S).nc (fun _ _ _ => False) Go cn a ((getTask task).bind fun t => if (!t.ft.async_) = true then Prog.waitResolved task (.ret ()) else .ret ()) _
    ⟨q, exitHs hsA me, updL (updL L a (some l0)) a none, d, none⟩ s3
  generalize exitHs hsA me = hsB at OB ⊢
  refine t_getTask OB.tsk ?_
  dsimp only
  rw [if_pos (by rw [hfa]; rfl)]
  refine .inl ⟨by unfold Resolved; rw [OB.tsk]; rfl, ?_⟩
  refine t_getTask (task := task) OB.tsk ?_
  show Q res ⟨q, hsB, updL (updL L a (some l0)) a none, d, none⟩ s3
  rw [updL_id hLa]
  refine h1 res s3 hsB h3 hs3' OB.rel OB.ml ⟨OB.sk.fresh ?_, fun g' n' h4 => ?_, by rw [OB.ex]; simp [tk0, hfa]⟩
  · rintro o (rfl | rfl)
    · refine .inr ⟨Nat.le_refl _, fun t h4 => ?_⟩
      rw [thr_obj, tsk_obj.mp OB.tsk] at h4; cases h4
    · refine .inr ⟨by rw [l1]; omega, fun t h4 => ?_⟩
      rw [OB.thr] at h4; cases h4; exact ⟨rfl, by simp⟩
  · obtain ⟨rfl, rfl⟩ := hg.uniq h4
    exact OB.tab


/-- `realloc` 하나의 값 층 의무 -/
theorem re_inner {nm : String} {m64 : Bool} {mem o os al ns : Nat} {s : store} {Post : Nat → store → Prop} (hn : nm ∈ K.names)
    (h : ∀ vs, CarriesAll (let pt : CoreValType := if m64 then .i64 else .i32; [(pt, o), (pt, os), (pt, al), (pt, ns)]) vs → K.pre nm T s vs ∧
          ∀ s' vs', K.post nm s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if m64 then 64 else 32) ∧ Post r s') :
    let pt : ValType := if m64 then .u64 else .u32
    InnerOk K T nm ⟨[pt, pt, pt, pt], [pt], false⟩ m64 mem [.int o, .int os, .int al, .int ns] (fun res s' => ∃ r : Nat, res = [.int r] ∧ Post r s') s := by
  have low : ∀ (cx : Opts), cx.mem64 = m64 → lowerFlatValues cx MAX_FLAT_PARAMS [.int o, .int os, .int al, .int ns] (List.replicate 4 (if m64 then .u64 else .u32)) = .ret [o, os, al, ns] := by
    intro cx h
    cases m64 <;> simp [lowerFlatValues, flattenTypes, flattenType, MAX_FLAT_PARAMS, lowerFlat, List.replicate, List.flatMapM_cons] <;> rfl
  have lif : ∀ (cx : Opts) (r : Nat), r < 2 ^ (if m64 then 64 else 32) → liftFlatValues cx MAX_FLAT_RESULTS [if m64 then .u64 else .u32] [(if m64 then .i64 else .i32, r)] = .ret ([.int r], []) := by
    intro cx r hr
    cases m64 <;> simp at hr <;> simp [liftFlatValues, flattenTypes, flattenType, MAX_FLAT_RESULTS, liftFlat, liftFlatUnsigned, next, coerce, pure, bind, Prog.bind, StateT.bind, StateT.pure, hr]
    all_goals exact Int.emod_eq_of_lt (by omega) (by omega)
  intro pt
  refine ⟨hn, rfl, fun task => ?_⟩
  have e1 : ([pt, pt, pt, pt] : List ValType) = List.replicate 4 (if m64 then .u64 else .u32) := rfl
  simp only [e1]
  rw [low _ rfl]
  intro vs hv
  have hv' : CarriesAll [((if m64 then CoreValType.i64 else .i32), o), ((if m64 then CoreValType.i64 else .i32), os), ((if m64 then CoreValType.i64 else .i32), al), ((if m64 then CoreValType.i64 else .i32), ns)] vs := by
    cases m64 <;> exact hv
  refine ⟨(h vs hv').1, fun s2 vs' rs hp hrs => ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := (h vs hv').2 s2 vs' hp
  rw [h1] at hrs; cases hrs
  have e2 : (flattenFunctype { direction := .lift, scope := task, mem64 := m64, mem := mem } ⟨List.replicate 4 (if m64 then .u64 else .u32), [pt], false⟩).results = [if m64 then .i64 else .i32] := by
    cases m64 <;> rfl
  rw [e2]
  show VWP K _ _ (liftFlatValues _ MAX_FLAT_RESULTS [if m64 then .u64 else .u32] [(if m64 then .i64 else .i32, r)]) _ _
  rw [lif _ r h2]
  exact ⟨r, rfl, h3⟩

theorem Sem.nc_self {C : RSpec} (X : Sem C Λ) : X.nc.Le X := ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h⟩

/-- 스레드 `a`가 도는 동안 값 층이 알아야 하는 것 -/
structure Env1 (V : HV) (a : Nat) (L : Nat → Option Λ) (tk : Nat → Prop) (n : Nat) (hs : HState) : Prop where
  rel : Rel V hs
  thr : ∃ t, hs.thread? a = some t
  lok : LOk L hs
  la : L a = none
  tab : ∃ g, TabOk hs.threads g n
  tks : ∀ o, tk o → ∃ t, hs.task? o = some t

theorem Env1.sk {V' : HV} {tk : Nat → Prop} {n : Nat} {hs' : HState} (h : Env1 V a L tk n hs) (h1 : Rel V' hs') (h2 : SK hs hs') : Env1 V' a L tk n hs' := by
  obtain ⟨t, h3⟩ := h.thr
  obtain ⟨g, h4⟩ := h.tab
  refine ⟨h1, ⟨t, h2.thr _ _ id h3⟩, h.lok.sk h2, h.la, ⟨g, h2.tab _ _ h4⟩, fun o ho => ?_⟩
  obtain ⟨t, h5⟩ := h.tks o ho
  obtain ⟨k, h6⟩ := h2.tsk _ _ id h5
  exact ⟨_, h6⟩

/-- **값 변환 WP의 건전성** -/
theorem uwp_nc (hK : KOk.{u} E K) {l0 : Λ} (hD : DeadL S l0) (hT : T → TrapOk E.C q) {tk : Nat → Prop} {n : Nat} (hn : n < TMAX ∨ T)
    {p : Prog α} {R : α → HV → store → Prop} (h : UWP K cn T tk R p V s) : ∀ {hs : HState}, StOk E s → Env1 V a L tk n hs →
    TWP E S (SX E S).nc An Go cn a p (fun r w' s' => ∃ V' hs', w' = ⟨q, hs', L, d, none⟩ ∧ StOk E s' ∧ Env1 V' a L tk n hs' ∧ SK hs hs' ∧ R r V' s') ⟨q, hs, L, d, none⟩ s := by
  induction h with
  | ret h1 => exact fun h0 he => ⟨_, _, rfl, h0, he, .refl _, h1⟩
  | trap h1 => exact fun _ _ => hT h1
  | read _ ih => exact fun h0 he bs h1 h2 => ih bs h1 h2 h0 he
  | write _ ih => exact fun h0 he s' h1 h2 => ih s' h1 h2 he
  | size _ ih => exact fun h0 he n h1 => ih n h1 h0 he
  | pick _ ih => exact fun h0 he n h1 => ih n h1 h0 he
  | @realloc o os al ns k V s R1 f h1 h2 h3 _ ih =>
    intro hs h0 he
    refine SX_fold.2.2 _ _ _ _ _ _ ?_
    show TWP E S (SX E S).nc Never Never cn a (reallocInvoke cn o os al ns) _ _ s
    unfold reallocInvoke
    rw [h1]
    refine t_pure (t_modify (fun _ => keep_same rfl) ?_)
    obtain ⟨t0, ht⟩ := he.thr
    obtain ⟨g, hg⟩ := he.tab
    refine twp_bind _ (inner_run (V := V) (n := n) (g := g) hK hD h0 hT (t0 := t0) (hs := { hs with mayLeave := false }) ht he.lok he.la (he.rel.same rfl rfl rfl he.rel.bp he.rel.nw) hg hn
      (re_inner (Post := R1) h2 h3) ?_)
    rintro _ s' hs' ⟨r, rfl, hr⟩ hs1 hr1 hm hk
    refine ⟨rfl, keep_same rfl, ?_⟩
    have hk' : SK hs { hs' with mayLeave := true } := ⟨hk.toSK0.trans (sk0_same rfl rfl) |> fun h => ⟨h.len, h.thr, h.thn, h.tsk, h.det⟩, hk.tab, hk.ex⟩
    show TWP E S (SX E S).nc An Go cn a (k ((r : Int)).toNat) _ _ s'
    rw [Int.toNat_natCast]
    refine twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (ih r s' hr hs1 (he.sk hr1 hk'))
    rintro x w s2 ⟨V', hs2, e, a1, a2, a3, a4⟩
    exact ⟨V', hs2, e, a1, a2, hk'.trans a3, a4⟩
  | @reallocBy c o os al ns k V s R1 f h1 h2 h3 _ ih =>
    intro hs h0 he
    refine SX_fold.2.2 _ _ _ _ _ _ ?_
    show TWP E S (SX E S).nc Never Never cn a (reallocInvoke c o os al ns) _ _ s
    unfold reallocInvoke
    rw [h1]
    refine t_pure (t_modify (fun _ => keep_same rfl) ?_)
    obtain ⟨t0, ht⟩ := he.thr
    obtain ⟨g, hg⟩ := he.tab
    refine twp_bind _ (inner_run (V := V) (n := n) (g := g) hK hD h0 hT (t0 := t0) (hs := { hs with mayLeave := false }) ht he.lok he.la (he.rel.same rfl rfl rfl he.rel.bp he.rel.nw) hg hn
      (re_inner (Post := R1) h2 h3) ?_)
    rintro _ s' hs' ⟨r, rfl, hr⟩ hs1 hr1 hm hk
    refine ⟨rfl, keep_same rfl, ?_⟩
    have hk' : SK hs { hs' with mayLeave := true } := ⟨hk.toSK0.trans (sk0_same rfl rfl) |> fun h => ⟨h.len, h.thr, h.thn, h.tsk, h.det⟩, hk.tab, hk.ex⟩
    show TWP E S (SX E S).nc An Go cn a (k ((r : Int)).toNat) _ _ s'
    rw [Int.toNat_natCast]
    refine twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (ih r s' hr hs1 (he.sk hr1 hk'))
    rintro x w s2 ⟨V', hs2, e, a1, a2, a3, a4⟩
    exact ⟨V', hs2, e, a1, a2, hk'.trans a3, a4⟩
  | look _ ih => exact fun h0 he => ih _ he.rel h0 he
  | @act kk V s R1 h1 _ ih =>
    intro hs h0 he
    show TWP E S _ An Go cn a (kk hs) _ _ s
    rcases h1 hs he.rel with ⟨h2, h3⟩ | ⟨hs', V', k', h2, h3, h4, h5⟩
    · rw [h3]; exact hT h2
    · rw [h2]
      refine ⟨rfl, h4.keep _ _, ?_⟩
      refine twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (ih k' V' h5 h0 (he.sk h3 h4))
      rintro x w s2 ⟨V2, hs2, e, a1, a2, a3, a4⟩
      exact ⟨V2, hs2, e, a1, a2, h4.trans a3, a4⟩
  | @op o k V s R1 h1 _ ih =>
    intro hs h0 he
    rcases op_sound he.rel he.tks h1 with ⟨hT', h2⟩ | ⟨r, hs', V', h2, h3, h4, h5⟩
    · show TWP E S _ An Go cn a ((match hs.apply o with | some (r, s) => do putState s; pure r | none => Prog.trap).bind k) _ _ s
      rw [h2]; exact hT hT'
    · show TWP E S _ An Go cn a ((match hs.apply o with | some (r, s) => do putState s; pure r | none => Prog.trap).bind k) _ _ s
      rw [h2]
      refine ⟨rfl, h4.keep _ _, ?_⟩
      refine twp_mono (Sem.Le.refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ ?_ (ih r V' h5 h0 (he.sk h3 h4))
      rintro x w s2 ⟨V2, hs2, e, a1, a2, a3, a4⟩
      exact ⟨V2, hs2, e, a1, a2, h4.trans a3, a4⟩

theorem uwp_twp (hK : KOk.{u} E K) {l0 : Λ} (hD : DeadL S l0) (hT : T → TrapOk E.C q) {tk : Nat → Prop} {n : Nat} (hn : n < TMAX ∨ T)
    {p : Prog α} {R : α → HV → store → Prop} (h : UWP K cn T tk R p V s) {hs : HState} (h0 : StOk E s) (he : Env1 V a L tk n hs) :
    TWP E S (SX E S) An Go cn a p (fun r w' s' => ∃ V' hs', w' = ⟨q, hs', L, d, none⟩ ∧ StOk E s' ∧ Env1 V' a L tk n hs' ∧ SK hs hs' ∧ R r V' s') ⟨q, hs, L, d, none⟩ s :=
  twp_mono (Sem.nc_self _) (fun _ _ _ h => h) (fun _ _ _ h => h) _ (fun _ _ _ h => h) (uwp_nc hK hD hT hn h h0 he)

end
end Jeongbon.Assemble.React
