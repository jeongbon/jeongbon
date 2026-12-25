import Jeongbon.Assemble.ReactW

/-!
# 표준 불변식 위의 import 3: 오류 문맥, `subtask.cancel`과 전부를 묶은 `imp_run` (무신뢰, design.md 8.12.1의 2)
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

section
variable (E : Env0) (K : Contracts) {G : Type} (I : CW E.C (WT G) → store → Prop)

/-- `subtask.cancel` -/
def SubCancelOk (as : Bool) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  ∃ t i o x, xs[0]? = some (t, i) ∧ W.V.hd i = some o ∧ W.V.ob o = some (.subtask x) ∧ x.lenders ≠ none ∧ x.cancelReq = false ∧ x.w.wset = none ∧
    let fin (W : CW E.C (WT G)) (s : store) : Prop := ∃ x, W.V.ob o = some (.subtask x) ∧ x.w.pending ≠ none ∧
      TakeEv W.V (CanTrap E W) (· = r.task) o fun _ V => ∃ x, V.ob o = some (.subtask x) ∧ Q [(.i32, x.state.toNat)] r { W with V := V } s
    let sub (x : SubtaskObj) (b : Bool) : SubtaskObj := { x with w := { x.w with hasSyncWaiter := b } }
    if x.state.resolved then fin W s
    else E.C.ok W.w (.importCancel o) ∧
      Trn E K { W with w := E.C.next W.w (.importCancel o), V := W.V.setO o (some (.subtask { x with cancelReq := true, w := { x.w with hasSyncWaiter := true } })) } s fun W1 s1 =>
        ∃ x1, W1.V.ob o = some (.subtask x1) ∧
          if x1.state.resolved then fin { W1 with V := W1.V.setO o (some (.subtask (sub x1 false))) } s1
          else if as then Q [(.i32, BLOCKED)] r { W1 with V := W1.V.setO o (some (.subtask (sub x1 false))) } s1
          else CoreWait E K I r W1 s1 (.resolved o) fun W2 s2 => ∃ x2, W2.V.ob o = some (.subtask x2) ∧ (x2.state.resolved = true → fin { W2 with V := W2.V.setO o (some (.subtask (sub x2 false))) } s2)

/-- import마다의 의무 -/
def ImpOk (im : Import) (cn : Canon) (xs : List (CoreValType × Nat)) (r : CS) (W : CW E.C (WT G)) (s : store) (Q : AnsP E.C G) : Prop :=
  match im with
  | .func n ft c => FuncOk E K I n ft c xs r W s Q
  | .resourceNew rt => ResNewOk E rt xs r W s Q
  | .resourceRep rt t => ResRepOk E rt t xs r W s Q
  | .resourceDrop rt t d => ResDropOk E K rt t d xs r W s Q
  | .contextGet t i => CtxGetOk E t i r W s Q
  | .contextSet i => CtxSetOk E i xs r W s Q
  | .taskReturn rts c => TaskRetOk E K cn rts c xs r W s Q
  | .taskCancel => TaskCxlOk E K r W s Q
  | .waitableSetNew => WsNewOk E r W s Q
  | .waitableSetWait c => WsWaitOk E K I cn c xs r W s Q
  | .waitableSetPoll c => WsPollOk E K cn c xs r W s Q
  | .waitableSetDrop => WsDropOk E xs r W s Q
  | .waitableJoin => JoinOk E xs r W s Q
  | .subtaskCancel a => SubCancelOk E K I a xs r W s Q
  | .subtaskDrop => SubDropOk E xs r W s Q
  | .threadYield => YieldOk E K I r W s Q
  | .backpressureInc => BpIncOk E r W s Q
  | .backpressureDec => BpDecOk E r W s Q
  | .errorContextNew c => ErrNewOk E K cn c xs r W s Q
  | .errorContextDebugMessage c => ErrMsgOk E K cn c xs r W s Q
  | .errorContextDrop => ErrDropOk E xs r W s Q
  | .endsNew st t => EndsNewOk E K cn st t r W s Q
  | .copy st rd t c => CopyOk E K I cn st rd t c xs r W s Q
  | .cancelCopy st rd t as => CancelOk E K I cn st rd t as xs r W s Q
  | .dropEnd st rd t => DropEndOk E K cn st rd t xs r W s Q
  | .forward st t => ForwardOk E K cn st t xs r W s Q
  | .threadIndex => ThrIdxOk E r W s Q
  | .threadNewIndirect tb b => ThrNewOk E K I tb b xs r W s Q
  | .threadResumeLater => ResLaterOk E xs r W s Q
  | .threadSuspend => Slp E K I r W s true none Q
  | .threadSuspendThenResume => ThenResOk E K I false xs r W s Q
  | .threadYieldThenResume => ThenResOk E K I true xs r W s Q
  | .threadSuspendThenPromote => ThenProOk E K I false xs r W s Q
  | .threadYieldThenPromote => ThenProOk E K I true xs r W s Q

end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q0 : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))} {Q : AnsP E.C G} {xs : List (CoreValType × Nat)}

theorem Ans.dir (hA : Ans E K r d An Q) {d' : Bool} (h : d' = true → d = true) : Ans E K r d' An Q :=
  fun rs r' W' s' d'' wd' a1 a2 => hA rs r' W' s' d'' wd' a1 fun a3 => h (a2 a3)

theorem On.world (h : On E K r W d wd) (w' : E.C.W) : On E K r { W with w := w' } d { wd with q := .up w' } := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hb := hw.run.base
  exact ⟨tk, th, hs, L, rfl, ht, ⟨rfl, rfl, ⟨hb.rel, hb.ex, hb.gs, hb.tab, hb.mem, hb.ext⟩, hw.run.la, hw.run.thr⟩, hw.slt, hw.st, hw.nt, hw.cal, hw.sd, hw.sn⟩

theorem o_emit (h : On E K r W d wd) {e : CEvent} (he : E.C.step (.up W.w) e = .up (E.C.next W.w e)) {f : Unit → Prog β}
    (h1 : ∀ wd', On E K r { W with w := E.C.next W.w e } d wd' → TWP E (stdS E K I) X An Go cn r.a (f ()) Q0 wd' s) :
    TWP E (stdS E K I) X An Go cn r.a ((Prog.emit e (.ret ())).bind f) Q0 wd s := by
  have h2 := h.world (E.C.next W.w e)
  obtain ⟨hs, L, rfl⟩ := h.fr
  show Up E.C (E.C.step (.up W.w) e) ∧ TWP E _ X An Go cn _ (f ()) Q0 ⟨E.C.step (.up W.w) e, hs, L, d, none⟩ s
  rw [he]
  exact ⟨⟨by simp, by simp, by simp⟩, h1 _ h2⟩

theorem i_errNew (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {c : Canon} (h1 : ErrNewOk E K cn c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin (.errorContextNew c) xs) Never wd s := by
  obtain ⟨t, ptr, t', len, h2, h3, h4, h5, h6⟩ := h1
  have fin : ∀ {m : Val} {W1 : CW E.C (WT G)} {wd1 s1}, StOk E s1 → On E K r W1 d wd1 →
      (∀ o, W1.V.ob o = none → HAdd (CanTrap E W1) (W1.V.setO o (some (.errorContext m))) o fun i V => Q [(.i32, i)] r { W1 with V := V } s1) →
      TWP E (stdS E K I) X An Go cn r.a ((newObj (.errorContext m)).bind fun o => (handlesAdd o).bind fun i => answer [(.i32, i)]) Never wd1 s1 := fun a1 a2 a3 =>
    o_new a2 (x := .errorContext _) id fun o wd' b2 b3 => o_hadd b3 (a3 o b2) fun i V' wd'' b4 b5 => i_ans hA b5 a1 b4
  refine o_ml h ?_
  have h0 := h
  obtain ⟨hs, L, rfl⟩ := h.fr
  have hj : ∀ n : Nat, TWP E (stdS E K I) X An Go cn r.a (if n = 0 then (newObj (.errorContext (.string "" .UTF8 0))).bind fun o => (handlesAdd o).bind fun i => answer [(.i32, i)]
      else (arg xs 0).bind fun p => (arg xs 1).bind fun l => (loadStringFromRange { c.cx with direction := .lift } p l).bind fun _ =>
        (Prog.recv (fun | .hostString v => Typed hs .string v | _ => False) fun | .hostString v => .ret v | _ => .trap).bind fun m =>
          (newObj (.errorContext m)).bind fun o => (handlesAdd o).bind fun i => answer [(.i32, i)]) Never ⟨.up W.w, hs, L, d, none⟩ s := by
    intro n
    split
    · exact fin hs0 h0 h4
    · refine i_arg h2 (i_arg h3 (o_uwp hK hX h0 hs0 h5 h6 fun _ V' wd' s' h7 h8 h9 => ?_))
      obtain ⟨hs', L', rfl⟩ := h8.fr
      intro e he hq
      cases e with
      | hostString v =>
        obtain ⟨w, e1, h10⟩ := hq _ rfl rfl
        cases e1
        have h11 : ∃ x h n, v = .string x h n ∧ StrOk x h n := by
          cases he with
          | string x h n h12 => exact ⟨x, h, n, rfl, h12⟩
          | int _ h12 => cases h12
          | special h12 => exact (h12 rfl).elim
        obtain ⟨x, h, n, rfl, h12⟩ := h11
        have e2 := step_ok (E := E) (w := W.w) (e := .hostString (.string x h n)) (.inl rfl) (by simp) (by simp) (by simp)
        show Up E.C (E.C.step (.up W.w) _) ∧ TWP E _ X An Go cn _ _ _ ⟨E.C.step (.up W.w) _, hs', L', d, none⟩ s'
        rw [e2]
        exact ⟨⟨by simp, by simp, by simp⟩, fin h9 (h8.world _) (h7 x h n h12 h10)⟩
      | _ => exact he.elim
  cases hd : hs.deterministic with
  | true =>
    have := hj 0
    show TWP E _ X An Go cn _ (if hs.deterministic = true then _ else _) _ _ _
    rw [if_pos hd]
    exact this
  | false =>
    show TWP E _ X An Go cn _ (if hs.deterministic = true then _ else _) _ _ _
    rw [if_neg (by simp [hd])]
    intro n _
    exact hj n

theorem i_errMsg (hK : KOk.{0} E K) (hX : (SX E (stdS E K I)).nc.Le X) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {c : Canon} (h1 : ErrMsgOk E K cn c xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin (.errorContextDebugMessage c) xs) Never wd s := by
  obtain ⟨t, i, t', ptr, o, m, h2, h3, h4, h5, h6, h7⟩ := h1
  refine o_ml h (i_arg h2 (o_hget h h4 (o_getObj h h5 (i_arg h3 ?_))))
  have e : ((dbgPre c ptr m).bind fun _ => answer []) = ((trapIf (ptr ≠ alignTo ptr (alignment { c.cx with direction := .lower } .string))).bind fun _ => (memLen c.cx.mem).bind fun n =>
      (trapIf (ptr + elemSize { c.cx with direction := .lower } .string > n)).bind fun _ => ((store { c.cx with direction := .lower } ptr .string m).via c).bind fun _ => answer []) := by
    unfold dbgPre
    show ((trapIf _).bind _).bind _ = _
    rw [prog_assoc]
    congr 1; funext _
    show ((memLen _).bind _).bind _ = _
    rw [prog_assoc]
    congr 1; funext _
    show ((trapIf _).bind _).bind _ = _
    rw [prog_assoc]
  show TWP E _ X An Go cn _ ((trapIf (ptr ≠ alignTo ptr (alignment { c.cx with direction := .lower } .string))).bind fun _ => (memLen c.cx.mem).bind fun n =>
      (trapIf (ptr + elemSize { c.cx with direction := .lower } .string > n)).bind fun _ => ((store { c.cx with direction := .lower } ptr .string m).via c).bind fun _ => answer []) _ _ _
  rw [← e]
  exact o_uwp hK hX h hs0 h6 h7 fun _ V' wd' s' h8 h9 h10 => i_ans hA h9 h10 h8

theorem i_subCancel (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {as : Bool} (h1 : SubCancelOk E K I as xs r W s Q) :
    TWP E (stdS E K I) X An Go cn r.a (builtin (.subtaskCancel as) xs) Never wd s := by
  obtain ⟨t, i, o, x, h2, h3, h4, h5, h6, h7, h8⟩ := h1
  have fin : ∀ {W : CW E.C (WT G)} {wd s d'}, (d' = true → d = true) → StOk E s → On E K r W d' wd → (∃ x, W.V.ob o = some (.subtask x) ∧ x.w.pending ≠ none ∧
      TakeEv W.V (CanTrap E W) (· = r.task) o fun _ V => ∃ x, V.ob o = some (.subtask x) ∧ Q [(.i32, x.state.toNat)] r { W with V := V } s) →
      TWP E (stdS E K I) X An Go cn r.a ((getPendingEvent o).bind fun _ => (getSubtask o).bind fun x => answer [(.i32, x.state.toNat)]) Never wd s := by
    rintro W wd s d' hd hs0 h ⟨x, h1, h2, h3⟩
    refine o_take h h3 ?_ fun ev V' wd' h4 h5 => ?_
    · obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
      have := (hw.run.base.rel.ob _ _ h1).1
      dsimp only at this
      unfold HState.hasPendingEvent HState.waitable?
      dsimp only
      rw [this]; simpa [Option.isSome_iff_ne_none] using h2
    · obtain ⟨x', h6, h7⟩ := h4
      exact o_getSub h5 h6 (i_ans (hA.dir hd) h5 hs0 h7)
  refine o_ml h (i_arg h2 (o_hget h h3 (o_getSub h h4 ?_)))
  have h0 := h
  obtain ⟨hs, L, rfl⟩ := h.fr
  refine trap_if (by simpa using h5) (trap_if (by simp [h6]) (trap_if (by simp [h7]) ?_))
  -- 바깥 차례 뒤에 이어지는 부분
  let jp : Bool → Prog Unit := fun b => if b = true then answer [(.i32, BLOCKED)] else (getPendingEvent o).bind fun _ => (getSubtask o).bind fun x => answer [(.i32, x.state.toNat)]
  have tail : ∀ {W2 : CW E.C (WT G)} {wd2 s2 d' x2}, (d' = true → d = true) → StOk E s2 → On E K r W2 d' wd2 → W2.V.ob o = some (.subtask x2) →
      (let W3 : CW E.C (WT G) := { W2 with V := W2.V.setO o (some (.subtask { x2 with w := { x2.w with hasSyncWaiter := false } })) }
        if x2.state.resolved = true then ∃ x, W3.V.ob o = some (.subtask x) ∧ x.w.pending ≠ none ∧
          TakeEv W3.V (CanTrap E W3) (· = r.task) o (fun _ V => ∃ x, V.ob o = some (.subtask x) ∧ Q [(.i32, x.state.toNat)] r { W3 with V := V } s2) else Q [(.i32, BLOCKED)] r W3 s2) →
      TWP E (stdS E K I) X An Go cn r.a ((modSubtask o fun x => { x with w := { x.w with hasSyncWaiter := false } }).bind fun _ => (getSubtask o).bind fun x => (Prog.ret (!x.state.resolved)).bind jp) Never wd2 s2 := by
    intro W2 wd2 s2 d' x2 b1 b2 b3 b4 b5
    refine o_modSub b3 b4 fun wd3 b6 => ?_
    have e1 : (upd W2.V.ob o (some (.subtask { x2 with w := { x2.w with hasSyncWaiter := false } }))) o = some (.subtask { x2 with w := { x2.w with hasSyncWaiter := false } }) := by simp [upd]
    refine o_getSub b6 e1 ?_
    show TWP E _ X An Go cn _ (if (!x2.state.resolved) = true then _ else _) _ _ _
    cases hr : x2.state.resolved with
    | true =>
      simp only [hr, if_true] at b5
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact fin b1 b2 b6 b5
    | false =>
      simp only [hr, Bool.false_eq_true, if_false] at b5
      simp only [Bool.not_false, if_true]
      exact i_ans (hA.dir b1) b6 b2 b5
  show TWP E _ X An Go cn _ (if (!x.state.resolved) = true then (modSubtask o fun x => { x with cancelReq := true, w := { x.w with hasSyncWaiter := true } }).bind fun _ =>
      (Prog.emit (.importCancel o) (.ret ())).bind fun _ => (outsideTurn).bind fun _ => (getSubtask o).bind fun y => if (!as && !y.state.resolved) = true then (waitUntil (.resolved o)).bind fun _ =>
        (modSubtask o fun x => { x with w := { x.w with hasSyncWaiter := false } }).bind fun _ => (getSubtask o).bind fun x => (Prog.ret (!x.state.resolved)).bind jp
      else (modSubtask o fun x => { x with w := { x.w with hasSyncWaiter := false } }).bind fun _ => (getSubtask o).bind fun x => (Prog.ret (!x.state.resolved)).bind jp
    else (Prog.ret false).bind jp) _ _ _
  dsimp only at h8
  cases hr : x.state.resolved with
  | true =>
    rw [if_pos hr] at h8
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    exact fin id hs0 h0 h8
  | false =>
    rw [if_neg (by simp [hr])] at h8
    simp only [Bool.not_false, if_true]
    obtain ⟨h9, h10⟩ := h8
    refine o_modSub h0 h4 fun wd1 a1 => o_emit a1 (step_ok (.inr h9) (by simp) (by simp) (by simp)) fun wd2 a2 => o_turn a2 h10 fun W1 s1 q1 hs1 L1 a3 a4 a5 a6 => ?_
    obtain ⟨x1, a7, a8⟩ := a3
    refine o_getSub a6 a7 ?_
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rw [if_neg (by simp [hc.2]), if_neg (by simp [hc.1])] at a8
      refine o_wait a6 a4 a8 fun W2 s2 q2 hs2 L2 d2 c1 c2 c3 c4 c5 => ?_
      obtain ⟨x2, c6, c7⟩ := c1
      have c8 := resolved_ob c5 c6 c3
      exact tail c4 c2 c5 c6 (by dsimp only; rw [if_pos c8]; exact c7 c8)
    · rename_i hc
      refine tail id a4 a6 a7 ?_
      dsimp only
      split at a8
      · rename_i e; rw [if_pos e]; exact a8
      · rename_i e
        rw [if_neg e]
        have : as = true := by cases as with | true => rfl | false => simp [e] at hc
        rw [if_pos this] at a8; exact a8

/-- **import 하나를 부른다** -/
theorem i_all (hK : KOk.{0} E K) (hA : Ans E K r d An Q) (h : On E K r W d wd) (hs0 : StOk E s) {im : Import} (h1 : ImpOk E K I im cn xs r W s Q) :
    TWP E (stdS E K I) (SX E (stdS E K I)).nc An Go cn r.a (impProg im xs) Never wd s := by
  have hX := Sem.Le.refl (SX E (stdS E K I)).nc
  cases im with
  | func => exact i_func hA h hs0 h1
  | resourceNew => exact i_resNew hA h hs0 h1
  | resourceRep => exact i_resRep hA h hs0 h1
  | resourceDrop => exact i_resDrop hK hA h hs0 h1
  | contextGet => exact i_ctxGet (xs := xs) hA h hs0 h1
  | contextSet => exact i_ctxSet hA h hs0 h1
  | taskReturn => exact i_taskRet hK hX hA h hs0 h1
  | taskCancel => exact i_taskCxl (xs := xs) hA h hs0 h1
  | waitableSetNew => exact i_wsNew (xs := xs) hA h hs0 h1
  | waitableSetWait => exact i_wsWait hK hX hA h hs0 h1
  | waitableSetPoll => exact i_wsPoll hK hX hA h hs0 h1
  | waitableSetDrop => exact i_wsDrop hA h hs0 h1
  | waitableJoin => exact i_join hA h hs0 h1
  | subtaskCancel => exact i_subCancel hA h hs0 h1
  | subtaskDrop => exact i_subDrop hA h hs0 h1
  | threadYield => exact i_yield (xs := xs) hA h hs0 h1
  | backpressureInc => exact i_bpInc (xs := xs) hA h hs0 h1
  | backpressureDec => exact i_bpDec (xs := xs) hA h hs0 h1
  | errorContextNew => exact i_errNew hK hX hA h hs0 h1
  | errorContextDebugMessage => exact i_errMsg hK hX hA h hs0 h1
  | errorContextDrop => exact i_errDrop hA h hs0 h1
  | endsNew => exact i_endsNew (xs := xs) hK hX hA h hs0 h1
  | copy => exact i_copy hK hX hA h hs0 h1
  | cancelCopy => exact i_cancel hK hX hA h hs0 h1
  | dropEnd => exact i_dropEnd hK hX hA h hs0 h1
  | forward => exact i_forward hK hX hA h hs0 h1
  | threadIndex => exact i_thrIdx (xs := xs) hA h hs0 h1
  | threadNewIndirect => exact i_thrNew hA h hs0 hX h1
  | threadResumeLater => exact i_resLater hA h hs0 h1
  | threadSuspend => exact i_suspend (xs := xs) hA h h1
  | threadSuspendThenResume => exact i_thenRes (y := false) hA h h1
  | threadYieldThenResume => exact i_thenRes (y := true) hA h h1
  | threadSuspendThenPromote => exact i_thenPro (y := false) hA h hs0 h1
  | threadYieldThenPromote => exact i_thenPro (y := true) hA h hs0 h1

/-- 코어가 import를 부를 때의 규칙. 증명하는 사람은 `ImpOk`만 보이면 된다. -/
theorem imp_run (hK : KOk.{0} E K) {T : Prop} {nm : String} {t1 t2 : List valtype} {args : List val} {im : Import} {cn0 : Canon} {P : Wd E.C (Memo E.C (WT G)) → store → List val → Prop}
    (h : On E K r W d wd) (h1 : E.C.iface.imports nm = some im) (h2 : args.mapM valNat = some xs) (h3 : StOk E s → ImpOk E K I im (impCanon im cn0) xs r W s Q)
    (h4 : ∀ rs r' W' s', Q rs r' W' s' → (T → CanTrap E W') ∧ ∀ vs d' wd', CarriesAll rs vs → WellTyped s' vs t2 → (d' = true → d = true) →
      On E K r' W' d' wd' → StOk E s' → r'.task = r.task → r'.ex = r.ex → r'.me = r.me → P wd' s' vs) :
    (hostOf E (stdS E K I) (SX E (stdS E K I)) r.a cn0 T).run nm t1 t2 args wd s P := by
  intro hs0
  refine ⟨im, xs, h1, h2, i_all hK ?_ h hs0 (h3 hs0)⟩
  intro rs r' W' s' d' wd' a1 a2 a3 a4 a5 a6 a6'
  have a1 := h4 _ _ _ _ a1
  refine ⟨fun ht => ?_, fun vs a7 a8 => a1.2 vs d' wd' a7 a8 a2 a3 a4 a5 a6 a6'⟩
  obtain ⟨hs, L, rfl⟩ := a3.fr
  exact a1.1 ht

end
end Jeongbon.Assemble.React
