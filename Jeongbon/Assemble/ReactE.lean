import Jeongbon.Assemble.ReactC

/-!
# 표준 불변식 위의 `canon lift` 3: 호출의 시작부터 끝까지 (무신뢰, design.md 8.12.1의 2)

`lift_ok`: `canon lift`의 몸체. `sys_ok`: `ExpOk`, `CbOk`, `Moves`가 서면 표준 불변식이 `SysOk`이다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {W : CW E.C (WT G)} {d : Bool} {s : store}
variable {An : List (CoreValType × Nat) → SP E.C (Memo E.C (WT G))} {Go : Body → SP E.C (Memo E.C (WT G))} {cn : Canon} {α β : Type} {Q : β → SP E.C (Memo E.C (WT G))}
variable {X : Sem E.C (Memo E.C (WT G))} {r : CS} {wd : Wd E.C (Memo E.C (WT G))}

/-- `post-return`을 부른다 -/
theorem o_post (hK : KOk.{0} E K) (h : On E K r W d wd) (hs0 : StOk E s) {pr : String} (hn : pr ∈ K.names) {args : List (CoreValType × Nat)} {f : Unit → Prog β}
    (h1 : ∀ vs, CarriesAll args vs → K.pre pr (CanTrap E W) s vs ∧ ∀ s5 vs' rs', K.post pr s vs s5 vs' → coreResults vs' = some rs' → StOk E s5 →
      TWP E (stdS E K I) (SX E (stdS E K I)) An Go cn (r.task + 2) (f ()) Q wd s5) :
    TWP E (stdS E K I) (SX E (stdS E K I)) An Go cn (r.task + 2)
      ((Abi.modify fun s => { s with mayLeave := false }).bind fun _ => (callCore pr args).bind fun _ => (Abi.modify fun s => { s with mayLeave := true }).bind f) Q wd s := by
  obtain ⟨tk, th, hs, L, rfl, ht, hw⟩ := h
  have hml := hw.run.base.rel.ml
  dsimp only at hml
  refine t_modify (fun _ => keep_same rfl) ?_
  refine t_kcall hK hs0 (T := CanTrap E W) (q := .up W.w) (fun h => h) hn fun vs hv => ⟨(h1 vs hv).1, fun s5 vs' rs' h2 h3 h4 => ?_⟩
  refine t_modify (fun _ => keep_same rfl) ?_
  have e : ({ ({ hs with mayLeave := false } : HState) with mayLeave := true } : HState) = hs := by cases hs; simp only at hml; subst hml; rfl
  rw [e]
  exact (h1 vs hv).2 s5 vs' rs' h2 h3 h4

theorem lift_ok (hK : KOk.{0} E K) {nm : String} {e : Export} {args : List Val} {task : Nat} {n : Nat} (hE : ExpOk E K I nm e) (hW : e.ft.async_ = true → EntOk E K I nm e) (hC : ∀ cb, e.canon.callback = some cb → e.ft.async_ = true → CbOk E K I cb e)
    {w0 : E.C.W} (hI : I W s) (hg : ∃ hs, Rel W.V hs ∧ Given hs e.ft.params args) (hr : E.C.req W.w (.call (task + 1) nm args)) (hnb : W.V.nb task = 0) (hwL : W.L (task + 2) = none)
    (e0 : w0 = E.C.next W.w (.call (task + 1) nm args)) {hs : HState} {L : Nat → Option (Memo E.C (WT G))} (hs0 : StOk E s)
    (h : Wk (K := K) (task + 2) { callee := e.core, ft := e.ft, canon := e.canon, args := args, resolver := .exported (task + 1) } { task := task, body := .lift task, tid := n, status := .running } { W with w := w0 } ⟨.up w0, hs, L, d, none⟩)
    {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D task) :
    TWP E (stdS E K I) (SX E (stdS E K I)) Never (fun b w s => (SX E (stdS E K I)).B b (task + 2) e.canon D w s) e.canon (task + 2) (liftBody task) (fun _ => Exit E (stdS E K I) (task + 2) D) ⟨.up w0, hs, L, d, none⟩ s := by
  subst e0
  obtain ⟨hE0, hE⟩ := hE
  obtain ⟨hE1, hE2⟩ := hE W s task args hI hwL hnb hr hg
  have hXn := Sem.nc_self (SX E (stdS E K I))
  unfold liftBody
  refine w_enterA (th := { task := task, body := .lift task, tid := n, status := .running }) (R := BodyOk E K I { task := task, ex := e } args) h hs0 rfl rfl (by simp) (fun h1 => hE1 h1)
    (fun h1 h2 => ?_) fun i W0 hs1 L0 d0 s0 hB hs00 hd0 g1 => ?_
  · obtain ⟨g, g1⟩ := hE2 h1 h2
    exact ⟨_, g1, fun W' s' a1 a2 a3 a4 => hW h1 W' s' g { task := task, ex := e } args a1 a2 rfl rfl a3 a4⟩
  have hD := fun h => hD (hd0 h)
  clear hE1 hE2 hs0 hd0
  obtain ⟨P, h3, h4, h5⟩ := hB
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  refine w_getTask g1 fun k _ _ => ?_
  refine w_tk (f := fun t => { t with state := .STARTED }) g1 (fun _ _ => rfl) fun hs2 g2 => ?_
  refine w_turn g2 (P := P) ?_ h3 fun W1 L1 hs3 s1 k1 k2 _ g3 => ?_
  · exact h4
  obtain ⟨h6, h7⟩ := h5 _ _ k1
  refine w_uwp hK hXn g3 k2 h6 h7 fun flat V2 hs4 s2 h8 g4 k3 => ?_
  refine w_tk (f := fun t => { t with args := [] }) g4 (fun _ _ => rfl) fun hs5 g5 => ?_
  have o5 : On E K { task := task, ex := e } { W1 with V := V2 } d0 ⟨.up W1.w, hs5, L1, d0, none⟩ :=
    ⟨{ callee := e.core, ft := e.ft, canon := e.canon, args := [], resolver := .exported (task + 1), state := .STARTED, thread := some (task + 2) }, _, _, _, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨i, rfl⟩, rfl, rfl, rfl⟩, g5⟩
  by_cases hca : e.canon.cx.async_ = false
  · rw [if_pos (by simp [hca])]
    refine o_core (r := { task := task, ex := e }) (.refl _) o5 k3 h8 ?_
    intro vs' r' W' d' wd' s' rs hd' a1 a2 a3 a4 a5 a6
    have a5 := a5 rs a6
    rw [if_pos hca] at a5
    obtain ⟨b1, b2⟩ := a5
    obtain ⟨tk, th, hs6, L6, rfl, ht, hw⟩ := a1
    obtain ⟨task', ex', ret', sto'⟩ := r'
    dsimp only at a2 a3
    subst a2 a3
    have et := ht.task
    dsimp only at et
    refine w_uwp (tk := tk) (th := th) hK hXn hw a4 b1 (by rw [et]; exact b2) fun res V3 hs7 s3 h9 g6 k4 => ?_
    dsimp only
    refine o_return (r := ⟨task', ex', ret', sto'⟩) (W := { W' with V := V3 }) g6 ht h9 fun W4 s4 wd4 h10 k5 o6 => ?_
    cases hp : ex'.canon.postReturn with
    | none =>
      rw [hp] at h10
      exact o_exit o6 k5 rfl (fun h => hD (hd' h)) h10
    | some pr =>
      rw [hp] at h10
      obtain ⟨b3, b4⟩ := h10
      refine o_post (r := ⟨task', ex', true, sto'⟩) hK o6 k5 b3 fun vs hv => ⟨(b4 vs hv).1, fun s5 vs' rs' b5 b6 b7 => ?_⟩
      exact o_exit o6 b7 rfl (fun h => hD (hd' h)) ((b4 vs hv).2 _ _ _ b5 b6)
  · have hct : e.canon.cx.async_ = true := by simpa using hca
    have hfa : e.ft.async_ = true := by
      cases h9 : e.ft.async_ with
      | true => rfl
      | false => rw [hE0 h9] at hct; cases hct
    rw [if_neg (by simp [hct])]
    cases hcb : e.canon.callback with
    | none =>
      refine o_core (r := { task := task, ex := e }) (.refl _) o5 k3 h8 ?_
      intro vs' r' W' d' wd' s' rs hd' a1 a2 a3 a4 a5 a6
      have a5 := a5 rs a6
      rw [if_neg hca, hcb] at a5
      have := o_exit (An := Never) (Go := fun b w s => (SX E (stdS E K I)).B b (task + 2) e.canon D w s) (cn := e.canon) (X := SX E (stdS E K I)) a1 a4 a5.1 (D := D) (by rw [a2]; exact fun h => hD (hd' h)) (by rw [a3]; exact a5.2)
      rw [a2] at this; exact this
    | some cb =>
      refine o_core (r := { task := task, ex := e }) (.refl _) o5 k3 h8 ?_
      intro vs' r' W' d' wd' s' rs hd' a1 a2 a3 a4 a5 a6
      have a5 := a5 rs a6
      rw [if_neg hca, hcb] at a5
      obtain ⟨p, rfl, a5⟩ := a5
      have := to_loop hK (r := r') ⟨by rw [a3]; exact hfa, ⟨cb, by rw [a3]; exact hcb, by rw [a3]; exact hC cb hcb hfa⟩⟩ a1 a4 a5 (D := D) (by rw [a2]; exact fun h => hD (hd' h))
      rw [a2, a3] at this; exact this


/-! ## 호출을 시작한다 -/

variable (E K I) in
/-- 성분의 불변식과 의무 -/
structure RInv : Prop where
  moves : Moves E K I
  exps : ∀ nm e, E.C.iface.exports nm = some e → ExpOk E K I nm e
  ents : ∀ nm e, E.C.iface.exports nm = some e → e.ft.async_ = true → EntOk E K I nm e
  cbs : ∀ nm e cb, E.C.iface.exports nm = some e → e.canon.callback = some cb → e.ft.async_ = true → CbOk E K I cb e

theorem std_start (hK : KOk.{0} E K) (hV : RInv E K I) : ∀ L w hs s nm ex args n, (stdS E K I).J L (.up w) hs s → StOk E s → E.C.iface.exports nm = some ex → Given hs ex.ft.params args →
    E.C.req w (.call (hs.objs.length + 1) nm args) → (∀ o x, hs.thread? o = some x → x.tid ≠ n) →
    (∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) →
    TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never ex.canon (hs.objs.length + 1) (invoke hs.objs.length) (fun _ => Exit E (stdS E K I) (hs.objs.length + 1) NoP)
      ⟨E.C.step (.up w) (.call (hs.objs.length + 1) nm args), startHs hs ex args n, L, false, none⟩ s := by
  intro L w hs s nm ex args n hJ hs0 hnm hgiv hreq htid hblk
  have hnt := std_blk L _ hs s hJ hblk
  obtain ⟨W, P, hq, hb, hp, hP⟩ := hJ
  cases hq
  have hPI : P = I := by
    rcases hp with ⟨a, tk, th, h1, -⟩ | ⟨-, h1⟩
    · exact (hnt _ _ _ _ h1).elim
    · exact h1
  subst hPI
  have fr := fun i => hb.lok.fresh (i := i)
  rw [step_ok (.inl rfl) (by simp) (by simp) (by simp)]
  generalize ew : E.C.next W.w (.call (hs.objs.length + 1) nm args) = w0
  let task := hs.objs.length
  let tk0 : TaskObj := { callee := ex.core, ft := ex.ft, canon := ex.canon, args := args, resolver := .exported (task + 1) }
  let tc : ThreadObj := { task := task, body := .lift task, tid := n, status := .running }
  let hsa : HState := (hs.newObj (.task tk0)).2
  let hs1 : HState := (hsa.newObj (.thread tc)).2
  let me := hs1.objs.length
  have l0 : hsa.objs.length = task + 1 := by simp [hsa, task, HState.newObj]
  have l1 : me = task + 2 := by simp [hs1, hsa, me, task, HState.newObj]
  have ska : SK hs hs1 := (sk_new (.task tk0) (by simp)).trans (sk_new (.thread tc) (by rintro t ⟨⟩; exact ⟨rfl, by simp [tc]⟩))
  have r1 : Rel W.V hs1 := (hb.rel.hid (x := .task tk0) trivial (by rintro t ⟨⟩; rfl)).hid (x := .thread tc) trivial (by rintro t ⟨⟩)
  let th0 : ThreadObj := { task := task, body := .lift task }
  let hs2 : HState := (hs1.newObj (.thread th0)).2
  have t2 : hs2.thread? me = some th0 := by simp only [hs2, me, thr_new, if_true]
  have k1 : hs1.task? task = some tk0 := by
    rw [tsk_obj]; simp only [hs1]; rw [obj_new, if_neg (by rw [l0]; omega), obj_new, if_pos rfl]
  have c1 : hs1.thread? (task + 1) = some tc := by
    simp only [hs1]; rw [thr_new, if_pos l0.symm]
  have k2 : hs2.task? task = some tk0 := by
    rw [tsk_obj]; simp only [hs2]; rw [obj_new, if_neg (by show task ≠ me; omega)]; exact tsk_obj.mp k1
  show TWP E _ _ Never Never ex.canon (task + 1) (invoke task) _ ⟨.up w0, hs1, L, false, none⟩ s
  refine ⟨rfl, keep_new (hs := hs1) (.thread th0) (by rintro t ⟨⟩; rfl), ?_⟩
  refine ⟨th0, tk0, t2, k2, fr _ (by show hs.objs.length ≤ me; rw [l1]; omega), by show me ≠ _; omega, rfl, rfl, fun m hm => .inl ?_⟩
  let hs3 := hs2.setObj me (.thread { th0 with tid := m, status := .blocked })
  have t3 : hs3.thread? me = some { th0 with tid := m, status := .blocked } := by rw [thr_set t2, if_pos rfl]
  have k3 : hs3.task? task = some tk0 := by
    rw [tsk_obj, obj_set _ _ _ _ (obj_lt (thr_obj.mp t2)), if_neg (by omega)]; exact tsk_obj.mp k2
  let hs4 := wakeHs hs3 me
  have e4 : hs4 = hs3.setObj me (.thread { th0 with tid := m, status := .running, ready := none }) := by show modT hs3 me _ = _; unfold modT; rw [t3]
  have t4 : hs4.thread? me = some { th0 with tid := m, status := .running, ready := none } := by rw [e4, thr_set t3, if_pos rfl]
  have k4 : hs4.task? task = some tk0 := by
    rw [e4, tsk_obj, obj_set _ _ _ _ (obj_lt (thr_obj.mp t3)), if_neg (by omega)]; exact tsk_obj.mp k3
  have s4 : SK0 (fun o => o = me) hs1 hs4 := by
    rw [e4]
    refine SK0.trans ?_ ((sk0_thr (x := fun o => o = me) t2 rfl).trans (sk0_thr (x := fun o => o = me) t3 rfl))
    refine ⟨by simp [hs2, HState.newObj], fun o t h0 h2 => by simp only [hs2]; rw [thr_new, if_neg (Nat.ne_of_lt (thr_lt h2))]; exact h2, fun o t h0 h2 => ?_, fun o t h0 h2 => ⟨t.numBorrows, ?_⟩, rfl⟩
    · simp only [hs2] at h2; rw [thr_new, if_neg h0] at h2; exact .inl h2
    · simp only [hs2]; rw [tsk_obj, obj_new, if_neg (Nat.ne_of_lt (obj_lt (tsk_obj.mp h2)))]; exact tsk_obj.mp h2
  have r4 : Rel W.V hs4 := by
    rw [e4]
    exact Rel.thr (Rel.thr (r1.hid (x := .thread th0) trivial (by rintro t ⟨⟩)) t2 _) t3 _
  have sk4 : SK hs hs4 := by
    refine ska.trans ⟨s4.fresh ?_, fun g n h => by rw [e4]; exact h, by rw [e4]; rfl⟩
    rintro o rfl
    exact .inr ⟨Nat.le_refl _, fun t h => by rw [t4] at h; cases h; exact ⟨rfl, by simp⟩⟩
  have b4 := hb.sk r4 sk4
  have c4 : hs4.thread? (task + 1) = some tc := s4.thr _ _ (by omega) c1
  have a0 : L (task + 1) = none := fr _ (by show hs.objs.length ≤ _; omega)
  have m0 : L (task + 2) = none := fr _ (by show hs.objs.length ≤ _; omega)
  have hw : Wk (K := K) (task + 2) tk0 { th0 with tid := m, status := .running } { W with w := w0 } ⟨.up w0, hs4, updL L (task + 1) (some (.call task)), true, none⟩ := by
    rw [l1] at t4
    refine ⟨⟨rfl, rfl, ⟨b4.rel, b4.ex, fun i => ?_, b4.tab, fun i mm hi => ?_⟩, by dsimp only; rw [updL_ne' _ (by omega)]; exact m0, ⟨_, t4, by simp⟩⟩, ⟨t4, ⟨0, k4⟩, rfl, by rintro j ⟨⟩, ⟨_, c4, by simp [tc]⟩⟩, by simp, fun i φ tk th h => ?_, .inr (updL_eq' _ _ _)⟩
    · dsimp only
      by_cases e : i = task + 1
      · rw [e, updL_eq']; have := b4.gs (task + 1); rw [a0] at this; exact this
      · rw [updL_ne' _ e]; exact b4.gs i
    · dsimp only at hi
      by_cases e : i = task + 1
      · subst e; rw [updL_eq'] at hi; cases hi
        exact ⟨⟨rfl, thr_lt t4⟩, ⟨_, c4, by simp [tc]⟩, tk0, k4, fun _ _ h => (h rfl).elim⟩
      · rw [updL_ne' _ e] at hi
        refine (b4.mem i mm hi).congr (fun t e1 h2 _ => ⟨?_, by simp⟩) fun t _ e1 => ?_
        · dsimp only at h2
          by_cases e2 : t + 2 = task + 1
          · rw [e2]; exact a0
          · rw [updL_ne' _ e2] at h2; exact h2
        · refine .inl (updL_ne' _ ?_ _)
          intro e2
          rw [show i = task + 2 by omega, m0] at hi; cases hi
    · dsimp only at h
      by_cases e : i = task + 1
      · rw [e, updL_eq'] at h; cases h
      · rw [updL_ne' _ e] at h; exact hnt _ _ _ _ h
  refine ⟨by show me ≠ _; omega, .call task, _, t3, ?_, .inl ⟨rfl, tk0, k3, ?_⟩⟩
  · rintro L' q' hs' s' hJ' _ _ hl hch
    obtain ⟨W', P', rfl, hb', hp', h3⟩ := hJ'
    obtain ⟨h5, h6, tk, h7, h8⟩ := hb'.mem _ _ hl
    refine call_end ⟨W', P', rfl, hb', hp', h3⟩ (.inr hl) h6 ⟨tk, h7, fun ha => ?_⟩
    cases hm : L' (task + 2) with
    | none => exact h8 ha hm (by simp)
    | some mm =>
      obtain ⟨t, h9, h10⟩ := hch mm (by show L' me = _; rw [l1]; exact hm)
      have h9 : hs'.thread? me = some t := h9
      rw [l1] at h9
      have h11 := hb'.mem _ _ hm
      cases mm with
      | dead => exact h11.elim
      | call t' => obtain ⟨-, ⟨t'', h12, h13⟩, -⟩ := h11; rw [h9] at h12; cases h12; exact (h13 h10).elim
      | turn φ tk' th' => obtain ⟨h12, -, h13, -⟩ := h11; have := h12.thr; rw [h9] at this; cases this; exact (h13 h10).elim
      | wait g tk' th' =>
        obtain ⟨h12, -, -, h13⟩ := h11
        have e1 : th'.task = task := by have := h12.num; omega
        obtain ⟨k, h14⟩ := h12.tsk
        rw [e1, h7] at h14; cases h14
        rw [h13] at ha; cases ha
  · show (SX E (stdS E K P)).B (.lift task) me ex.canon _ ⟨.up w0, hs4, updL L (task + 1) (some (.call task)), true, none⟩ s
    rw [l1]
    refine SX_fold.1 _ _ _ _ _ _ ?_
    refine lift_ok hK (hV.exps nm ex hnm) (hV.ents nm ex hnm) (hV.cbs nm ex · hnm) hP ⟨hs, hb.rel, hgiv⟩ hreq (hb.rel.nbf _ (Nat.le_refl _)) (by rw [hb.gs, m0]; rfl) ew.symm hs0 hw fun _ => ?_
    intro L' q' hs' s' a1 a2 a3 a4 a5
    exact call_end a1 a3 a4 a5


/-- **성분의 불변식**: 의무가 서면 호스트와 스케줄러까지 맞다 -/
theorem sys_ok (hK : KOk.{0} E K) (hV : RInv E K I) : SysOk E (stdS E K I) :=
  ⟨std_blk, std_start hK hV, std_move hV.moves, std_run hV.moves hK⟩

theorem react_gw (hK : KOk.{0} E K) (hV : RInv E K I) (hs0 : StOk E s) (hI : I { w := E.C.init } s) {x : E.C.Rd} (hx : E.C.Run ⟨.up E.C.init, initMach E.C.deterministic⟩ [] x) :
    GW E x s (fun _ => []) := by
  refine sys_gw (sys_ok hK hV) hs0 ⟨{ w := E.C.init }, I, rfl, ⟨.init _, rfl, fun _ => rfl, ⟨_, .init⟩, fun i m h => (by cases h)⟩, .inr ⟨fun _ _ _ _ h => (by cases h), rfl⟩, hI⟩ hx

end
end Jeongbon.Assemble.React
