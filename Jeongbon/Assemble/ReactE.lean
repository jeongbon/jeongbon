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
      TWP E (stdS E K I) (SX E (stdS E K I)) An Go cn r.a (f ()) Q wd s5) :
    TWP E (stdS E K I) (SX E (stdS E K I)) An Go cn r.a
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

theorem lift_ok (hK : KOk.{0} E K) {nm : String} {e : Export} {args : List Val} {task : Nat} {n : Nat} (hE : ExpOk E K I nm e) (hW : e.ft.async_ = true → EntOk E K I nm e ∧ EntCxl E K I nm e) (hC : ∀ cb, e.canon.callback = some cb → e.ft.async_ = true → CbOk E K I cb e)
    {w0 : E.C.W} (hI : I W s) (hg : ∃ hs, Rel W.V hs ∧ Given hs e.ft.params args) (hr : E.C.req W.w (.call (task + 1) nm args)) (hnb : W.V.nb task = 0) (hwL : W.L (task + 2) = none)
    (e0 : w0 = E.C.next W.w (.call (task + 1) nm args)) {hs : HState} {L : Nat → Option (Memo E.C (WT G))} (hs0 : StOk E s)
    (h : Wk (K := K) (task + 2) { callee := e.core, ft := e.ft, canon := e.canon, args := args, resolver := .exported (task + 1) } { task := task, body := .lift task, tid := n, status := .running } { W with w := w0, V := W.V.prm task (Val.endsList args) } ⟨.up w0, hs, L, d, none⟩)
    {D : SP E.C (Memo E.C (WT G))} (hD : d = true → Dk E K I D task) :
    TWP E (stdS E K I) (SX E (stdS E K I)) Never (fun b w s => (SX E (stdS E K I)).B b (task + 2) e.canon D w s) e.canon (task + 2) (liftBody task) (fun _ => Exit E (stdS E K I) (task + 2) D) ⟨.up w0, hs, L, d, none⟩ s := by
  subst e0
  obtain ⟨hE0, hE⟩ := hE
  obtain ⟨hE1, hE2⟩ := hE W s task args hI hwL hnb hr hg
  have hXn := Sem.nc_self (SX E (stdS E K I))
  unfold liftBody
  refine w_enterA (th := { task := task, body := .lift task, tid := n, status := .running }) (R := BodyOk E K I { task := task, ex := e } args) (R' := fun W s => I { W with V := W.V.clr task (Val.endsList args) } s) h hs0 rfl rfl rfl rfl rfl (fun h1 => hE1 h1)
    (fun h1 h2 => ?_) (fun i W0 hs1 L0 d0 s0 hB hs00 hd0 g1 => ?_) fun W0 hs1 L0 d0 s0 hB hs00 hd0 hso g1 => ?_
  · obtain ⟨g, g1⟩ := hE2 h1 h2
    exact ⟨_, g1, fun W' s' a1 a2 a3 => (hW h1).2 W' s' g { task := task, ex := e } args a1 a2 rfl rfl rfl rfl a3,
      fun W' s' a1 a2 a0 a3 a4 => (hW h1).1 W' s' g { task := task, ex := e } args a1 a2 rfl rfl rfl rfl a0 a3 a4⟩
  rotate_left
  · simp only [Bool.not_false, if_true]
    show TWP E _ _ _ _ _ _ (Abi.modTask task fun t => { t with args := [] }) _ _ s0
    rw [← bind_ret (Abi.modTask _ _)]
    obtain ⟨g1, g0⟩ := g1.clr
    refine w_tk (f := fun t => { t with args := [] }) g1 (fun _ _ => rfl) (fun hs2 g2 => ?_) (.inl rfl) (.inr g0) (.inl hso)
    exact w_exit0 g2 hs00 rfl (fun h => hD (hd0 h)) hB
  have hD := fun h => hD (hd0 h)
  clear hE1 hE2 hs0 hd0
  have hso := g1.solo rfl
  dsimp only at hso
  obtain ⟨P, h3, h4, h5⟩ := hB
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  refine w_getTask g1 fun k _ _ => ?_
  refine w_tk (f := fun t => { t with state := .STARTED }) g1 (fun _ _ => rfl) (fun hs2 g2 => ?_) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (.inl rfl) (.inl hso)
  refine w_turn g2 (P := P) ?_ h3 fun W1 L1 hs3 s1 k1 k2 _ gs g3 => ?_
  · exact h4
  have hso : W1.sh task = none := by dsimp only at gs; rw [hso] at gs; cases h : W1.sh task with | none => rfl | some => rw [h] at gs; cases gs
  obtain ⟨h6, h7⟩ := h5 _ _ k1
  refine w_uwp hK hXn g3 k2 h6 h7 fun flat V2 hs4 s2 h8 g4 k3 => ?_
  obtain ⟨g4, g0⟩ := g4.clr
  refine w_tk (f := fun t => { t with args := [] }) g4 (fun _ _ => rfl) (fun hs5 g5 => ?_) (.inl rfl) (.inr g0) (.inl hso)
  have o5 : On E K { task := task, ex := e } { W1 with V := V2.clr task (Val.endsList args) } d0 ⟨.up W1.w, hs5, L1, d0, none⟩ :=
    ⟨{ callee := e.core, ft := e.ft, canon := e.canon, args := [], resolver := .exported (task + 1), state := .STARTED, thread := some (task + 2) }, _, _, _, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, ⟨i, rfl⟩, rfl, rfl, rfl, rfl, by dsimp only; rw [hso]; rfl, rfl⟩, g5⟩
  by_cases hca : e.canon.cx.async_ = false
  · rw [if_pos (by simp [hca])]
    refine o_core (r := { task := task, ex := e }) (.refl _) o5 k3 h8 ?_
    intro vs' r' W' d' wd' s' rs hd' a1 a2 a3 a3' a4 a5 a6
    have a5 := a5 rs a6
    rw [if_pos hca] at a5
    obtain ⟨b1, b2⟩ := a5
    obtain ⟨tk, th, hs6, L6, rfl, ht, hw⟩ := a1
    obtain ⟨task', ex', ret', sto', can', me', solo'⟩ := r'
    dsimp only at a2 a3 a3'
    subst a2 a3 a3'
    have et := ht.task
    dsimp only at et
    refine w_uwp (tk := tk) (th := th) hK hXn hw a4 b1 (by rw [et]; exact b2) fun res V3 hs7 s3 h9 g6 k4 => ?_
    dsimp only
    refine o_return (r := ⟨task', ex', ret', sto', can', none, solo'⟩) (W := { W' with V := V3 }) g6 ht h9 fun W4 s4 wd4 h10 k5 o6 h11 => ?_
    cases hp : ex'.canon.postReturn with
    | none =>
      rw [hp] at h10
      exact o_exit rfl o6 k5 (.of h11) (fun h => hD (hd' h)) h10
    | some pr =>
      rw [hp] at h10
      obtain ⟨b3, b4⟩ := h10
      refine o_post (r := ⟨task', ex', true, sto', can', none, solo'⟩) hK o6 k5 b3 fun vs hv => ⟨(b4 vs hv).1, fun s5 vs' rs' b5 b6 b7 => ?_⟩
      exact o_exit rfl o6 b7 (.of h11) (fun h => hD (hd' h)) ((b4 vs hv).2 _ _ _ b5 b6)
  · have hct : e.canon.cx.async_ = true := by simpa using hca
    have hfa : e.ft.async_ = true := by
      cases h9 : e.ft.async_ with
      | true => rfl
      | false => rw [hE0 h9] at hct; cases hct
    rw [if_neg (by simp [hct])]
    cases hcb : e.canon.callback with
    | none =>
      refine o_core (r := { task := task, ex := e }) (.refl _) o5 k3 h8 ?_
      intro vs' r' W' d' wd' s' rs hd' a1 a2 a3 a3' a4 a5 a6
      have a5 := a5 rs a6
      rw [if_neg hca, hcb] at a5
      have := o_exit (An := Never) (Go := fun b w s => (SX E (stdS E K I)).B b (task + 2) e.canon D w s) (cn := e.canon) (X := SX E (stdS E K I)) (by exact a3') a1 a4 a5.1 (D := D) (by rw [a2]; exact fun h => hD (hd' h)) (by rw [a3]; exact a5.2)
      rw [a2] at this; exact this
    | some cb =>
      refine o_core (r := { task := task, ex := e }) (.refl _) o5 k3 h8 ?_
      intro vs' r' W' d' wd' s' rs hd' a1 a2 a3 a3' a4 a5 a6
      have a5 := a5 rs a6
      rw [if_neg hca, hcb] at a5
      obtain ⟨p, rfl, a5⟩ := a5
      have := to_loop (r := r') (by exact a3') hK ⟨by rw [a3]; exact hfa, ⟨cb, by rw [a3]; exact hcb, by rw [a3]; exact hC cb hcb hfa⟩⟩ a1 a4 a5 (D := D) (by rw [a2]; exact fun h => hD (hd' h))
      rw [a2, a3] at this; exact this


/-! ## 호출을 시작한다 -/

variable (E K I) in
/-- 성분의 불변식과 의무 -/
structure RInv : Prop where
  moves : Moves E K I
  exps : ∀ nm e, E.C.iface.exports nm = some e → ExpOk E K I nm e
  ents : ∀ nm e, E.C.iface.exports nm = some e → e.ft.async_ = true → EntOk E K I nm e
  /-- 줄을 선 호출이 취소될 때 -/
  cxls : ∀ nm e, E.C.iface.exports nm = some e → e.ft.async_ = true → EntCxl E K I nm e
  /-- 바깥이 취소를 요청한다: 기다리는 호출이고, 표시만 남기면 된다 -/
  cancel : ∀ W s c, I W s → E.C.req W.w (.cancel c) → ∃ task, c = task + 1 ∧ ((∃ m, W.L (task + 2) = some m ∧ W.sd (task + 2) = false) ∨ W.sh task ≠ none) ∧
    (W.V.cq task = false → I { W with w := E.C.next W.w (.cancel c), V := { W.V with cq := upd W.V.cq task true } } s)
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
    rcases hp with ⟨a, so, tk, th, h1, -⟩ | ⟨-, h1⟩
    · exact (hnt _ _ _ _ _ h1).elim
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
  have r1 : Rel W.V hs1 := (hb.rel.hid (x := .task tk0) trivial (by rintro t ⟨⟩; exact ⟨rfl, rfl⟩)).hid (x := .thread tc) trivial (by rintro t ⟨⟩)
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
    refine ⟨⟨rfl, rfl, ⟨b4.rel, b4.ex, fun i => ?_, b4.tab, fun i mm hi => ?_, b4.ext.map (fun t h1 _ _ => ⟨?_, by simp⟩) (fun i b _ h => updL_ne' _ (by rintro rfl; exact h a0) _) fun i m' th h1 h2 h3 => ?_⟩, by dsimp only; rw [updL_ne' _ (by omega)]; exact m0, ⟨_, t4, by simp⟩⟩,
      ⟨t4, ⟨0, k4⟩, .inl ⟨rfl, rfl⟩, by rintro j ⟨⟩, ⟨_, c4, by simp [tc], rfl, rfl⟩⟩, by simp, fun i so φ tk th h => ?_, .inr (updL_eq' _ _ _), (by rintro ⟨⟩), by rintro ⟨⟩⟩
    · dsimp only
      by_cases e : i = task + 1
      · rw [e, updL_eq']; have := b4.gs (task + 1); rw [a0] at this; exact this
      · rw [updL_ne' _ e]; exact b4.gs i
    · dsimp only at hi
      by_cases e : i = task + 1
      · subst e; rw [updL_eq'] at hi; cases hi
        exact ⟨⟨rfl, _, t4, rfl⟩, ⟨_, c4, by simp [tc]⟩, tk0, k4, fun _ _ h => (h rfl).elim⟩
      · rw [updL_ne' _ e] at hi
        refine (b4.mem i mm hi).congr (fun t e1 h2 _ => ⟨?_, by simp⟩) fun t e1 => ?_
        · dsimp only at h2
          by_cases e2 : t + 2 = task + 1
          · rw [e2]; exact a0
          · rw [updL_ne' _ e2] at h2; exact h2
        · refine .inl (updL_ne' _ ?_ _)
          intro e2
          have e3 := ((b4.mem i mm hi).cal e1).2.2
          rw [fr i (by show task ≤ i; omega)] at hi; cases hi
    · dsimp only at h1
      by_cases e2 : t + 2 = task + 1
      · rw [e2]; exact a0
      · rw [updL_ne' _ e2] at h1; exact h1
    · dsimp only at h1
      by_cases e : i = task + 1
      · rw [e, updL_eq'] at h1; cases h1; cases h2
      · rw [updL_ne' _ e] at h1; exact b4.ext.sds _ _ _ h1 h2 h3
    · dsimp only at h
      by_cases e : i = task + 1
      · rw [e, updL_eq'] at h; cases h
      · rw [updL_ne' _ e] at h; exact hnt _ _ _ _ _ h
  refine ⟨by show me ≠ _; omega, .call task, _, t3, ?_, .inl ⟨rfl, tk0, k3, ?_⟩⟩
  · rintro L' q' hs' s' hJ' _ _ hl hch
    obtain ⟨W', P', rfl, hb', hp', h3⟩ := hJ'
    obtain ⟨⟨-, u, h5, h5'⟩, h6, tk, h7, h8⟩ := hb'.mem _ _ hl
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
      | turn so φ tk' th' => obtain ⟨h12, -, h13, -⟩ := h11; have := h12.thr; rw [h9] at this; cases this; exact (h13 h10).elim
      | wait so g tk' th' =>
        obtain ⟨h12, -, -, h13, -⟩ := h11
        have e1 : th'.task = task := by
          obtain ⟨t', h14, h15⟩ := h12.thr
          rw [h5] at h14; cases h14
          rw [h15.side] at h5'
          rcases h12.num with ⟨-, h⟩ | ⟨h, -⟩
          · omega
          · rw [h5'] at h; cases h
        obtain ⟨k, tk1, h14, h15⟩ := h12.tsk
        rw [e1, h7] at h14; cases h14
        have h16 : tk1.ft = tk'.ft := h15.ft
        dsimp only at ha
        rw [h16, h13] at ha; cases ha
  · show (SX E (stdS E K P)).B (.lift task) me ex.canon _ ⟨.up w0, hs4, updL L (task + 1) (some (.call task)), true, none⟩ s
    rw [l1]
    refine SX_fold.1 _ _ _ _ _ _ ?_
    refine lift_ok hK (hV.exps nm ex hnm) (fun h => ⟨hV.ents nm ex hnm h, hV.cxls nm ex hnm h⟩) (hV.cbs nm ex · hnm) hP ⟨hs, hb.rel, hgiv⟩ hreq (hb.rel.nbf _ (Nat.le_refl _)) (by rw [hb.gs, m0]; rfl) ew.symm hs0 (hw.view (Rel.prm (t := tk0) r4 k4)) fun _ => ?_
    intro L' q' hs' s' a1 a2 a3 a4 a5
    exact call_end a1 a3 a4 a5


/-- 부른 자리를 메모에 더한다 -/
theorem Base.addCall {W : CW E.C (WT G)} {L : Nat → Option (Memo E.C (WT G))} {hs : HState} {task : Nat} (hb : Base E K W L hs none) (hl : L (task + 1) = none) (h1 : ∃ t, hs.thread? (task + 2) = some t ∧ side t = false)
    (h2 : ∃ t, hs.thread? (task + 1) = some t ∧ t.status ≠ .blocked) {tk : TaskObj} (h3 : hs.task? task = some tk) (h4 : tk.ft.async_ = true) :
    Base E K W (updL L (task + 1) (some (.call task))) hs none := by
  refine ⟨hb.rel, hb.ex, fun i => ?_, hb.tab, fun i mm hi => ?_, hb.ext.map (fun t h1 _ _ => ⟨?_, by simp⟩) (fun i b _ h => updL_ne' _ (by rintro rfl; exact h hl) _) fun i m' th h1 h2 h3 => ?_⟩
  · by_cases e : i = task + 1
    · rw [e, updL_eq']; have := hb.gs (task + 1); rw [hl] at this; exact this
    · rw [updL_ne' _ e]; exact hb.gs i
  · by_cases e : i = task + 1
    · subst e; rw [updL_eq'] at hi; cases hi
      exact ⟨⟨rfl, h1⟩, h2, tk, h3, fun h => by rw [h4] at h; cases h⟩
    · rw [updL_ne' _ e] at hi
      have hm := hb.mem i mm hi
      have hc : ∀ t, L (t + 1) = none ∨ L (t + 1) = some (.call t) → updL L (task + 1) (some (.call task)) (t + 1) = none ∨ updL L (task + 1) (some (.call task)) (t + 1) = some (.call t) := by
        intro t h
        by_cases e2 : t + 1 = task + 1
        · obtain rfl : t = task := by omega
          rw [updL_eq']; exact .inr rfl
        · rw [updL_ne' _ e2]; exact h
      cases mm with
      | dead => exact hm.elim
      | call t =>
        refine hm.congr (fun t e1 h2 _ => ⟨?_, by simp⟩) (by rintro _ ⟨⟩)
        by_cases e2 : t + 2 = task + 1
        · rw [e2]; exact hl
        · rw [updL_ne' _ e2] at h2; exact h2
      | wait so g tk' th' => exact ⟨hm.1, hc _ hm.2.1, hm.2.2⟩
      | turn so g tk' th' => exact ⟨hm.1, hc _ hm.2.1, hm.2.2⟩
  · by_cases e2 : t + 2 = task + 1
    · rw [e2]; exact hl
    · rw [updL_ne' _ e2] at h1; exact h1
  · by_cases e : i = task + 1
    · rw [e, updL_eq'] at h1; cases h1; cases h2
    · rw [updL_ne' _ e] at h1; exact hb.ext.sds _ _ _ h1 h2 h3

theorem t_modTask {q : RSpec.Ph E.C.W} {hs hs1 : HState} {L a t} {f : TaskObj → TaskObj} {k : Unit → Prog β} (e : hs.modTask t f = hs1) (h : Keep a (fun o => L o ≠ none) hs hs1)
    (h1 : TWP E (stdS E K I) X An Go cn a (k ()) Q ⟨q, hs1, L, d, none⟩ s) : TWP E (stdS E K I) X An Go cn a ((Abi.modTask t f).bind k) Q ⟨q, hs, L, d, none⟩ s := by
  subst e; exact ⟨rfl, h, h1⟩

/-- **바깥의 취소 요청** (`Task.request_cancellation`) -/
theorem std_cancel (hV : RInv E K I) : ∀ L q hs s n c c0 p cn hs', (stdS E K I).J L q hs s → StOk E s → OMove hs n (some (.cancel c)) (some (c0, p, cn)) hs' → ReqOk E.C q (some (.cancel c)) → L c0 = none →
    (∀ i t, L i ≠ none → hs.thread? i = some t → t.status = .blocked) →
    (∀ t, hs.thread? c0 = some t → t.status ≠ .blocked) ∧
    TWP E (stdS E K I) (SX E (stdS E K I)).nc Never Never cn c0 p (fun _ => Exit E (stdS E K I) c0 NoP) ⟨stepO E.C q (some (.cancel c)), hs', L, false, none⟩ s := by
  intro L q hs s n c c0 p cn hs' hJ hs0 hm hr hl hblk
  have hnt := std_blk L _ hs s hJ hblk
  obtain ⟨W, P, rfl, hb, hp, hP⟩ := hJ
  have hPI : P = I := by
    rcases hp with ⟨a, so, tk, th, h1, -⟩ | ⟨-, h1⟩
    · exact (hnt _ _ _ _ _ h1).elim
    · exact h1
  subst hPI
  obtain ⟨w, h4, h5⟩ := hr _ rfl rfl
  cases h4
  cases hm with
  | outsideCopy _ _ _ _ h => rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  | @cancel _ t tobj h1 h2 h3 h4 =>
  obtain ⟨task, rfl, h6, h7⟩ := hV.cancel _ _ _ hP h5
  -- 취소할 태스크와 그 첫 스레드
  obtain ⟨tk, k4, k2, k3, g6, g5, x0, k0, k0'⟩ : ∃ tk, hs.task? task = some tk ∧ t.status ≠ .blocked ∧ t.task = task ∧ tk.thread = some (task + 2) ∧ ((∃ so g tk' th, L (task + 2) = some (.wait so g tk' th)) → tk.ft.async_ = true) ∧
      ∃ x, hs.thread? (task + 2) = some x ∧ side x = false ∧ (L (task + 2) = none → x.status ≠ .blocked) := by
    by_cases hsh : W.sh task = none
    · obtain ⟨m, h8, h9⟩ := h6.resolve_right (fun h => h hsh)
      have hgs := hb.gs (task + 2)
      rw [h8] at hgs
      cases hL : L (task + 2) with
      | none => rw [hL] at hgs; cases hgs
      | some mm =>
      rw [hL] at hgs
      cases mm with
      | call => cases hgs
      | turn => cases hgs
      | dead => cases hgs
      | wait so g tk th =>
      obtain ⟨g2, g3, g4, g5, g6, -, -⟩ := hb.mem _ _ hL
      have hsd : side th = false := by cases h : side th with | false => rfl | true => have := hb.ext.sds _ _ _ hL rfl h; rw [h9] at this; cases this
      have e1 : th.task = task := by have := g2.num; rw [hsd] at this; simp at this; omega
      obtain ⟨tc, k1, k2, k3, -⟩ := g2.cal
      obtain ⟨x, k0, k0'⟩ := g2.thr
      obtain ⟨k, tk1, k4, hch⟩ := g2.tsk
      rw [e1] at k1 k3 k4 g6
      rw [h1] at k1; cases k1
      have : ∃ st res, tk1 = { tk with state := st, result := res } := by
        unfold TkCh at hch; split at hch
        · obtain ⟨st, -, h⟩ := hch; exact ⟨st, tk.result, h⟩
        · exact hch
      obtain ⟨st, res, rfl⟩ := this
      exact ⟨_, k4, k2, k3, g6, fun _ => g5, x, k0, k0'.side.trans hsd, by rintro ⟨⟩⟩
    · obtain ⟨⟨b, c⟩, h8⟩ := Option.ne_none_iff_exists'.mp hsh
      obtain ⟨⟨tk, k4, -, g6⟩, h9⟩ := hb.ext.shs _ _ _ h8
      obtain ⟨⟨tc, k1, k2, k3, -⟩, x, k0, k0'⟩ := hb.ext.shc _ hsh
      rw [h1] at k1; cases k1
      refine ⟨tk, k4, k2, k3, g6, ?_, x, k0, k0', fun h => ?_⟩
      · rintro ⟨so, g, tk', th, hL⟩
        obtain ⟨g2, -, -, g5, -⟩ := hb.mem _ _ hL
        obtain ⟨x', k5, k6⟩ := g2.thr
        rw [k0] at k5; cases k5
        have e1 : th.task = task := by have := g2.num; rw [← k6.side, k0'] at this; simp at this; omega
        obtain ⟨k, tk1, k7, hch⟩ := g2.tsk
        rw [e1, k4] at k7
        have : tk1.ft = tk'.ft := hch.ft
        cases k7; dsimp only; rw [this]; exact g5
      · obtain ⟨y, h10, h11⟩ := h9 h (by simp); rw [k0] at h10; cases h10; exact h11
  rw [k3, k4] at h2
  injection h2 with h2
  rw [← h2] at h4
  clear h2
  have hcq := (hb.rel.cq _ _ k4).2 h4
  have hI := h7 hcq
  refine ⟨fun t' h => by rw [h1] at h; cases h; exact k2, ?_⟩
  simp only [stepO]
  rw [step_ok (.inl rfl) (by simp) (by simp) (by simp), k3]
  let tk1 : TaskObj := { tk with state := .PENDING_CANCEL }
  let hs1 := hs.setObj task (.task tk1)
  let W1 : CW E.C (WT G) := { W with w := E.C.next W.w (.cancel (task + 1)), V := { W.V with cq := upd W.V.cq task true } }
  have hrel : Rel W1.V hs1 := hb.rel.cancel k4
  have hsk : SK0 (fun o => o = task) hs hs1 := sk0_tsk k4 rfl
  have ttk : ∀ {o t}, hs.thread? o = some t → o ≠ task := by rintro o t h rfl; rw [thr_obj] at h; rw [tsk_obj, h] at k4; cases k4
  have k5 : hs1.task? task = some tk1 := by rw [tsk_obj, obj_set _ _ _ _ (obj_lt (tsk_obj.mp k4)), if_pos rfl]
  have k6 : hs1.thread? (task + 1) = some t := hsk.thr _ _ (by omega) h1
  have k7 : hs1.thread? (task + 2) = some x0 := hsk.thr _ _ (by omega) k0
  have hb1 : Base E K W1 L hs1 none := by
    refine ⟨hrel, hb.ex, hb.gs, hb.tab, fun i mm hi => ?_, ?_⟩
    · have hm := hb.mem i mm hi
      by_cases hon : mm.on = some task
      · cases mm with
        | call => cases hon
        | dead => exact hm.elim
        | turn => exact (hnt _ _ _ _ _ hi).elim
        | wait so g tk' th' =>
          have e1 : th'.task = task := by injection hon
          obtain ⟨⟨tk2, th2, g1, g2, g3⟩, g4⟩ := hm
          have e2 : th2.task = task := g2.task.trans e1
          obtain ⟨k, k8⟩ := g3.tsk
          rw [e2, k4] at k8
          have e3 : tk = { tk2 with numBorrows := k } := by injection k8
          refine ⟨⟨{ tk2 with state := .PENDING_CANCEL }, th2, ?_, g2, hsk.thr _ _ (ttk g3.thr) g3.thr, ⟨k, ?_⟩, g3.num, g3.idx, ?_⟩, g4⟩
          · unfold TkCh at g1 ⊢
            split at g1
            · rename_i hso; rw [if_pos hso]
              obtain ⟨st, h, rfl⟩ := g1
              refine ⟨.PENDING_CANCEL, ?_, rfl⟩
              rw [e3] at h4; dsimp only at h4
              rcases h with rfl | ⟨rfl, -⟩
              · exact .inr ⟨rfl, h4⟩
              · simp at h4
            · rename_i hso; rw [if_neg hso]
              obtain ⟨st, res, rfl⟩ := g1; exact ⟨_, _, rfl⟩
          · rw [e2, k5]; show some { tk with state := .PENDING_CANCEL } = _; rw [e3]
          · rw [e2]
            obtain ⟨c, h, h'⟩ := g3.cal
            rw [e2] at h h'
            exact ⟨c, hsk.thr _ _ (by omega) h, h'⟩
      · obtain ⟨t', h8⟩ := hm.lt
        refine hm.sk hsk (fun _ _ _ h => h) (ttk h8) (fun t2 hc => ⟨by rintro rfl; exact hon hc, ?_⟩) (fun t2 e2 h9 => ?_) fun o t h9 h10 => (ttk h10 h9).elim
        · obtain ⟨-, ⟨x, h9, -⟩, -⟩ := hm.cal hc
          exact ttk h9
        · subst e2 h9
          have := hm.1.1
          rw [this, hl] at hi; cases hi
    · refine hb.ext.sk hsk (fun t2 b c h8 => ?_) (fun o t h9 h10 => (ttk h10 h9).elim) (by rintro _ ⟨⟩)
      by_cases e : t2 = task
      · subst e
        obtain ⟨⟨tk2, h9, h10, h11⟩, -⟩ := hb.ext.shs _ _ _ h8
        rw [k4] at h9; cases h9
        refine .inr ⟨⟨b, c, h8⟩, tk1, k5, ?_, h11⟩
        unfold ShOk at h10 ⊢
        cases b
        · cases c
          · simp [tk1]
          · simp only [Bool.false_eq_true, if_false, if_true] at h10; rw [h10] at h4; simp at h4
        · simp only [if_true] at h10; rw [h10] at h4; simp at h4
      · exact .inl ⟨e, h8⟩
  have hp1 : Pick P L P := .inr ⟨hnt, rfl⟩
  have hJ1 : (stdS E K P).J L (.up W1.w) hs1 s := ⟨W1, P, rfl, hb1, hp1, hI⟩
  have hxx := call_exit hJ1 (.inl hl) ⟨t, k6, k2⟩ ⟨_, k5⟩
  rw [show updL L (task + 1) none = L by funext j; unfold updL; split <;> simp_all] at hxx
  -- 깨운다
  have wake : (tk.state = .INITIAL ∨ hs1.threadReady (task + 2) = true) →
      TWP E (stdS E K P) (SX E (stdS E K P)).nc Never Never defaultCanon (task + 1) (Prog.resume (task + 2) (.ret ())) (fun _ => Exit E (stdS E K P) (task + 1) NoP) ⟨.up W1.w, hs1, L, false, none⟩ s := by
    intro hw
    obtain ⟨so, g, tk', th, hL⟩ : ∃ so g tk' th, L (task + 2) = some (.wait so g tk' th) := by
      cases hL : L (task + 2) with
      | none =>
        exfalso
        rcases hw with hw | hw
        · obtain ⟨m, h8, -⟩ := h6.resolve_right fun h => by
            obtain ⟨⟨b, c⟩, h8⟩ := Option.ne_none_iff_exists'.mp h
            obtain ⟨⟨tk2, h9, h10, -⟩, -⟩ := hb.ext.shs _ _ _ h8
            rw [k4] at h9; cases h9; exact h10.ne hw
          have := hb.gs (task + 2); rw [h8, hL] at this; cases this
        · have := k0'.2 hL
          unfold HState.threadReady at hw; rw [k7] at hw; simp [this] at hw
      | some mm =>
        have hm := hb.mem _ _ hL
        cases mm with
        | dead => exact hm.elim
        | call T => have e := hm.1.1; obtain ⟨-, -, tk2, h8, -⟩ := hm; rw [show T = task + 1 by omega, tsk_obj, thr_obj.mp h1] at h8; cases h8
        | turn => exact (hnt _ _ _ _ _ hL).elim
        | wait so g tk' th => exact ⟨so, g, tk', th, rfl⟩
    have g5 := g5 ⟨so, g, tk', th, hL⟩
    obtain ⟨g2, -, g4, -⟩ := hb.mem _ _ hL
    obtain ⟨y, k8, k9⟩ := g2.thr
    rw [k0] at k8; cases k8
    refine ⟨by omega, .call task, x0, k7, ?_, .inr ⟨rfl, k9.status.trans g4, _, hL, ⟨W1, P, rfl, hb1.addCall hl ⟨x0, k7, k0'.1⟩ ⟨t, k6, k2⟩ k5 g5, .inr ⟨fun i so φ tk th h => ?_, rfl⟩, hI⟩, ?_, fun i so φ tk th h => ?_⟩⟩
    · rintro L' q' hs' s' hJ' _ _ hl' -
      have hJ'' := hJ'
      obtain ⟨W', P', rfl, hb', -, -⟩ := hJ'
      obtain ⟨-, h8, tk', h9, -⟩ := hb'.mem _ _ hl'
      exact call_exit hJ'' (.inr hl') h8 ⟨tk', h9⟩
    · dsimp only at h
      by_cases e : i = task + 1
      · rw [e, updL_eq'] at h; cases h
      · rw [updL_ne' _ e] at h; exact hnt _ _ _ _ _ h
    · show hs1.threadReady (task + 2) = true ∨ _
      rcases hw with h | h
      · have hsd : side th = false := k9.side.symm.trans k0'.1
        have e1 : th.task = task := by have := g2.num; rw [hsd] at this; simp at this; omega
        obtain ⟨k, tk2, k8, hch⟩ := g2.tsk
        rw [e1, k4] at k8
        by_cases hr : hs1.threadReady (task + 2) = true
        · exact .inl hr
        refine .inr (.inl ⟨?_, hsd, by unfold HState.hasPendingCancel; rw [e1, k5]; rfl⟩)
        have e4 : tk.state = tk2.state := by cases k8; rfl
        unfold TkCh at hch
        split at hch
        · obtain ⟨st, h8, rfl⟩ := hch
          dsimp only at e4
          rcases h8 with rfl | ⟨rfl, -⟩
          · rw [← e4]; exact h
          · rw [h] at e4; cases e4
        · rename_i hso
          exfalso
          have h8 := (hb.mem _ _ hL).2.2.2.2.2.1
          rw [e1] at h8
          cases h9 : W.sh task with
          | none => rw [h9] at h8; exact hso h8.symm
          | some p =>
            obtain ⟨⟨tk3, h10, h11, -⟩, -⟩ := hb.ext.shs _ p.1 p.2 h9
            rw [k4] at h10; cases h10; exact h11.ne h
      · exact .inl h
    · dsimp only at h
      by_cases e : i = task + 1
      · rw [e, updL_eq'] at h; cases h
      · rw [updL_ne' _ e] at h; exact hnt _ _ _ _ _ h
  have em : hs.modTask task (fun t => { t with state := .PENDING_CANCEL }) = hs1 := by unfold HState.modTask; rw [tsk_obj.mp k4]
  have hkp : ∀ {live}, Keep (task + 1) live hs hs1 := keep_tk k4 _
  unfold requestCancellation
  refine t_getTask k4 ?_
  rw [g6]
  show TWP E _ _ _ _ _ _ (if tk.state = .INITIAL then _ else _) _ _ s
  split
  · rename_i hi
    exact t_modTask em hkp (wake (.inl hi))
  · refine t_modTask em hkp ?_
    refine t_getThread k7 ?_
    refine t_get ?_
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact wake (.inr hc.2)
    · exact hxx

/-- **성분의 불변식**: 의무가 서면 호스트와 스케줄러까지 맞다 -/
theorem sys_ok (hK : KOk.{0} E K) (hV : RInv E K I) : SysOk E (stdS E K I) :=
  ⟨std_blk, std_start hK hV, std_move hV.moves, fun L q hs s n oc c p cn hs' h1 h2 h3 h4 h5 h6 h7 => by
    by_cases h : ∃ c', oc = some (.cancel c')
    · obtain ⟨c', rfl⟩ := h
      exact std_cancel hV L q hs s n c' c p cn hs' h1 h2 h4 h5 h6 (h7 _ rfl)
    · exact std_run hV.moves hK L q hs s n oc c p cn hs' h1 h2 h3 h4 h5 h6 fun c' e => h ⟨c', e⟩⟩

theorem react_gw (hK : KOk.{0} E K) (hV : RInv E K I) (hs0 : StOk E s) (hI : I { w := E.C.init } s) {x : E.C.Rd} (hx : E.C.Run ⟨.up E.C.init, initMach E.C.deterministic⟩ [] x) :
    GW E x s (fun _ => []) := by
  refine sys_gw (sys_ok hK hV) hs0 ⟨{ w := E.C.init }, I, rfl, ⟨.init _, rfl, fun _ => rfl, ⟨_, .init⟩, fun i m h => (by cases h), ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (h rfl).elim, fun _ _ _ h => (by cases h)⟩⟩, .inr ⟨fun _ _ _ _ _ h => (by cases h), rfl⟩, hI⟩ hx

end
end Jeongbon.Assemble.React
