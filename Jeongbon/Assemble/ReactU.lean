import Jeongbon.Assemble.ReactT

/-!
# 스트림이 태어나고 인자로 건너온다 (무신뢰, design.md 8.12.1의 2)

- `moves_or`: 스트림이 없는 세상 `φ`에서 바깥이 새 끝을 만들면 스트림이 있는 세상 `ψ`가 된다.
- `pipe_born`: 갓 만든 두 끝은 `Pipe`이다.
- `exp_stream`: 스트림 하나를 인자로 받는 콜백 export의 첫 호출. 건네기로 한 뒤 내리기 전에는 바깥이 읽는 끝을 만지지 못한다 (`HV.pr`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop}

/-- 조용한 세상 `φ`에서 할 수 있는 일은 새 끝을 만드는 것뿐이고, 그러면 `ψ`가 된다 -/
theorem moves_or {φ ψ : CW E.C (WT G) → store → Prop} (h : Moves E K ψ) (hq : ∀ W s, φ W s → Quiet W.V) (he : ∀ W s v u, φ W s → ¬ E.C.req W.w (.newErrorContext v u))
    (hn : ∀ W s st t a, φ W s → E.C.req W.w (.newEnds st t a (a + 1)) → W.V.ob a = none → W.V.ob (a + 1) = none →
      ψ { W with w := E.C.next W.w (.newEnds st t a (a + 1)), V := two W.V a (a + 1) { t := t, stream := st, readable := true, other := some (a + 1) } { t := t, stream := st, readable := false, other := some a } } s) :
    Moves E K (fun W s => φ W s ∨ ψ W s) where
  start W s sub x h1 h2 h3 := by
    rcases h1 with h1 | h1
    · have := (hq W s h1).1 _ _ h2; rw [h3] at this; cases this
    · obtain ⟨a, b⟩ := h.start W s sub x h1 h2 h3
      exact ⟨a, b.mono fun _ _ _ ⟨x', c1, c2, c3⟩ => ⟨x', c1, c2, .inr c3⟩⟩
  ret W s sub x rs h1 h2 h3 h4 h5 := by
    rcases h1 with h1 | h1
    · have := (hq W s h1).1 _ _ h2; rw [h3] at this; cases this
    · obtain ⟨a, b⟩ := h.ret W s sub x rs h1 h2 h3 h4 h5
      exact ⟨a, b.mono fun _ _ _ ⟨x', c1, c2⟩ => ⟨x', c1, .inr c2⟩⟩
  errctx W s v o h1 h2 := h1.elim (fun h1 => (he _ _ _ _ h1 h2).elim) fun h1 => .inr (h.errctx W s v o h1 h2)
  cancelled W s sub x h1 h2 h3 h4 h5 := by
    rcases h1 with h1 | h1
    · have := (hq W s h1).1 _ _ h2; rw [h4] at this; cases this
    · exact .inr (h.cancelled W s sub x h1 h2 h3 h4 h5)
  ends := {
    new := fun W s st t a h1 h2 h3 h4 => h1.elim (fun h1 => .inr (hn _ _ _ _ _ h1 h2 h3 h4)) fun h1 => .inr (h.ends.new W s st t a h1 h2 h3 h4)
    copy := fun W s e x b ev h1 h2 h3 hz h4 h5 h6 => by
      rcases h1 with h1 | h1
      · rw [(hq W s h1).2 _ _ h2] at h3; cases h3
      · exact (h.ends.copy W s e x b ev h1 h2 h3 hz h4 h5 h6).imp id (·.mono fun _ _ _ => .inr)
    cancel := fun W s e x h1 h2 h3 hz h4 h5 => by
      rcases h1 with h1 | h1
      · rw [(hq W s h1).2 _ _ h2] at h3; cases h3
      · exact (h.ends.cancel W s e x h1 h2 h3 hz h4 h5).imp id (·.mono fun _ _ _ => .inr)
    drop := fun W s e x h1 h2 h3 hz h4 h5 h6 => by
      rcases h1 with h1 | h1
      · rw [(hq W s h1).2 _ _ h2] at h3; cases h3
      · exact (h.ends.drop W s e x h1 h2 h3 hz h4 h5 h6).imp id (·.mono fun _ _ _ => .inr)
    take := fun W s e x h1 h2 h3 hz h4 => by
      rcases h1 with h1 | h1
      · rw [(hq W s h1).2 _ _ h2] at h3; cases h3
      · exact (h.ends.take W s e x h1 h2 h3 hz h4).imp id (·.mono fun _ _ _ h => ⟨h.1, .inr h.2⟩) }

/-- 바깥이 쥐고 있는, 갓 만든 스트림 -/
theorem pipe_born {t : ValType} {V : HV} {a : Nat} {s : store} {Mm : List Val → store → Prop} (hM : Mm [] s) :
    PipeV t { own := false } V a (a + 1) none [] Mm {} (two V a (a + 1) { t := some t, stream := true, readable := true, other := some (a + 1) } { t := some t, stream := true, readable := false, other := some a }) s :=
  ⟨_, _, [], .idle, .idle rfl rfl, rfl, hM⟩

/-- **스트림 하나를 받는 콜백 export의 첫 호출** (줄을 설 일이 없을 때) -/
theorem exp_stream (h0 : E.mi.MEMS[0]? = some 0) {nm : String} {e : Export} {cb : String} {t : ValType} (h1 : e.ft.async_ = true) (h2 : e.canon.cx.async_ = true ∧ e.canon.cx.mem = 0) (h3 : e.canon.callback = some cb)
    (hp : e.ft.params = [.stream (some t)]) (ht : ∀ n, PlainTs (List.replicate n t) = true)
    (hb : ∀ W s task o, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm [.stream o]) →
      let w0 := E.C.next W.w (.call (task + 1) nm [.stream o])
      (W.V.bp ≤ 0 ∧ W.ex = none ∧ W.V.nw = 0) ∧ ∃ (st : Led → E.C.W) (V : HV) (p : Nat) (l : Led) (M : List Val → store → Prop), o ≠ p ∧ Src E.C o p st ∧ w0 = st l ∧ l.seen = false ∧ PipeV t { own := false } V o p none [] M l W.V s ∧
        (∀ l, W.nt + 1 < TMAX ∨ E.C.ok (st l) .trap) ∧ V.n < TMAX ∧ V.pr task = [] ∧ (∀ u x, u ≠ o → u ≠ p → V.ob u = some (.send x) → x.outside = false) ∧ (∀ u x, V.ob u = some (.subtask x) → x.state.resolved = true) ∧
        ∀ i l V' s', 0 < i → i < 2 ^ 28 → V.hd i = none → PipeV t { ix := some i } { V with hd := upd V.hd i (some o), n := V.n + 1 } o p none [] M l V' s' →
          CoreC E K I e.core [i32c i] { task := task, ex := e } { W with w := st l, V := V', nt := W.nt + 1, ex := some (task + 2) } s' (Back1 E K I)) :
    ExpOk E K I nm e := by
  useI E.I, noHost
  refine ⟨fun h => (by rw [h1] at h; cases h), fun W s task args hI hL hnb hreq hg => ?_⟩
  obtain ⟨hs, -, hg⟩ := hg
  -- 인자는 스트림 하나이다
  obtain ⟨o, rfl⟩ : ∃ o, args = [.stream o] := by
    obtain ⟨⟨hl, hg⟩, -⟩ := hg
    rw [hp] at hl
    match args, hl with
    | [v], _ =>
      have := hg 0 (by rw [hp]; exact Nat.zero_lt_one) Nat.zero_lt_one
      simp only [hp, List.getElem_cons_zero] at this
      cases this with
      | stream _ o _ => exact ⟨o, rfl⟩
      | int _ h => cases h
      | special h => exact (h rfl).elim
  obtain ⟨⟨a1, a2, a3⟩, st, V, p, l, M, hne, hS, hw, hsn, hP, hrm, hn, hpr, hq, hq1, hk⟩ := hb W s task o hI hL hnb hreq
  have nb : ¬ Blk E e { W with w := E.C.next W.w (.call (task + 1) nm [.stream o]), V := W.V.prm task (Val.endsList [.stream o]) } := by
    show ¬ (0 < W.V.bp ∨ (NeedEx e = true ∧ W.ex ≠ none) ∨ 0 < W.V.nw)
    rintro (h | ⟨-, h⟩ | h)
    · omega
    · exact h a2
    · omega
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ h => (nb h).elim⟩
  · show W.nt < TMAX ∨ E.C.ok (E.C.next W.w _) .trap
    rw [hw]; exact (hrm l).imp (fun h => by omega) id
  have he : Exc e = true := by unfold Exc; rw [h1, h3]; simp
  unfold BodyOk
  dsimp only
  rw [he, hw]
  obtain ⟨rd, wr, got, g1, g2, hV, g4⟩ := hP
  obtain ⟨rfl, a, b, c, d, rfl, g3⟩ := g2.recast (R' := { own := false, pm := true }) (by unfold Rd.sn; exact hsn.symm)
  -- 건네기로 한 동안
  refine ⟨Pipe st t { own := false, pm := true } { W with V := { V with pr := upd V.pr task [o] }, nt := W.nt + 1, ex := some (task + 2) } o p none [] M,
    pipe_moves hne (fun _ => ⟨task, by simp [upd]⟩) hS (by rintro _ ⟨⟩) ht hrm hq hq1, ⟨l, _, ⟨_, wr, [], g1, g3, rfl, g4⟩, ?_⟩, ?_⟩
  · rw [hV]; rfl
  rintro W' s' ⟨l', V', ⟨rd', wr', got', k1, k2, rfl, k4⟩, rfl⟩
  refine ⟨hrm l', ?_⟩
  obtain ⟨rfl, a', b', c', d', rfl, -⟩ := k2.recast (R' := { own := false, pm := true }) rfl
  have e1 : (flattenFunctype { e.canon.cx with direction := .lift, scope := task } e.ft).params = [.i32] := by
    unfold flattenFunctype
    dsimp only
    rw [if_neg (by rw [h2.1]; simp), hp]
    rfl
  rw [e1, hp]
  show UWP K e.canon _ _ _ (Prog.bind (Prog.bind (handleOp (.lowerStream (some t) o)) _) _) _ s'
  rw [prog_assoc]
  refine .op (fun i V2 => 0 < i ∧ i < 2 ^ 28 ∧ V.hd i = none ∧ V2 = two { V with pr := upd V.pr task [o], hd := upd V.hd i (some o), n := V.n + 1 } o p (rdE t { ix := some i } a' b' c' d') wr')
    ⟨_, two_o hne, .inr hn, fun i i1 i2 i3 => ⟨i1, i2, i3, ?_⟩⟩ ?_
  · refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
    simp only [two, upd]
    by_cases h1 : j = o
    · subst h1; simp [hne]; rfl
    · simp [h1]
  rintro i _ ⟨i1, i2, i3, rfl⟩
  refine .ret fun vs hv => ?_
  have hv : CarriesAll [(.i32, i)] vs := hv
  obtain ⟨ws, -, rfl, hv'⟩ := carries_cons hv
  obtain rfl := carries_nil hv'
  -- 내린 뒤에는 성분의 것이다
  have k3 : RdS t { ix := some i } p none (rdE t { ix := some i } a' b' c' d') l' [] := by
    generalize hx : rdE t { own := false, pm := true } a' b' c' d' = x at k2
    cases k2 with
    | idle q1 q2 => cases hx; exact .idle q1 rfl
    | shut q1 q2 => cases hx; exact .shut q1 rfl
    | done _ q2 => cases q2
  have := hk i l' (two { V with hd := upd V.hd i (some o), n := V.n + 1 } o p (rdE t { ix := some i } a' b' c' d') wr') s' i1 i2 i3 ⟨_, wr', [], k1, k3, rfl, k4⟩
  have e2 : (two { V with pr := upd V.pr task [o], hd := upd V.hd i (some o), n := V.n + 1 } o p (rdE t { ix := some i } a' b' c' d') wr').clr task (Val.endsList [.stream o]) =
      two { V with hd := upd V.hd i (some o), n := V.n + 1 } o p (rdE t { ix := some i } a' b' c' d') wr' := by
    have e3 : upd (upd V.pr task [o]) task [] = V.pr := by
      funext j; simp only [upd]; split
      · rename_i h; rw [h, hpr]
      · rfl
    show ({ two _ o p _ wr' with pr := upd (upd V.pr task [o]) task [] } : HV) = _
    rw [e3]; rfl
  dsimp only
  rw [e2]
  refine this.mono fun _ _ _ _ _ _ _ h rs hrs => ?_
  rw [if_neg (by rw [h2.1]; simp), h3]
  exact h.rs rs hrs


variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 평탄 값 하나짜리 값을 메모리에 적는다 -/
theorem store_one {cn : Canon} {T : Prop} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) (hz : cn.cx.mem = 0) {cx : Opts} (hc : CxOk cx cn) {t : ValType} (h1 : isOne t) {a : Val} (hv : Fits AnyH t a) {q : Nat} {s : store}
    (hM : MemOk s m x0) (ha : szOne t ∣ q) (hl : q + szOne t ≤ mlen s m) : VWP K cn T (Abi.store cx q t a) (fun _ s' => Wrote m t q a s s') s := by
  obtain ⟨e1, e2⟩ := size_one (cx := cx) h1
  have hp : PlainT t ∧ ScalarT t := by cases t <;> simp only [isOne, Bool.false_eq_true] at h1 <;> exact ⟨rfl, rfl⟩
  have hin : In [(q, elemSize cx t)] q (elemSize cx t) := ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
  refine (nr_store t hp.2 q a).vwp (vwp_mono ?_ (store_ok (inw_arena h0 hz (s0 := s) (q := q) (n := elemSize cx t)) ⟨hc.mem, hc.m64⟩ (P := AnyH) (fun _ _ => .inr (ghost_mover h0 hz fun w hb => w.inb _ hb)) t hp.1 hv
    (by rw [e2]; exact ha) ⟨by simp, by simpa [e1] using hl, by simp, .refl hM, rfl, fun _ => rfl⟩ hin))
  rintro - s' ⟨L', w, -, -, h3⟩
  exact ⟨by have := w.eff; rw [e1] at this; exact this, w.len, w.glob, holds_ld h1 hv h3⟩

/-! ## `u32` 버퍼 -/

/-- 받은 값 `got`이 `p`부터 놓여 있다 -/
def Words (m : moduleinst) (p : Nat) (got : List Val) (s : store) : Prop := got = (wds s m p got.length).map fun x : Nat => Val.int x

/-- `u32` 배열은 스트림에서 읽은 값의 자리이다. `Mem`은 메모리의 다른 사실이고, 배열 밖만 지키면 남는다. -/
theorem dst_words {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {f : Buf} (hz : f.c.cx.mem = 0) (hc : CxOk f.cx f.c) (ha : 4 ∣ f.ptr) {Mem : store → Prop} (hM : ∀ s, Mem s → MemOk s m x0 ∧ f.ptr + 4 * f.n ≤ mlen s m)
    (hk : ∀ s s', Mem s → Eff m s s' (fun x => x < f.ptr ∨ f.ptr + 4 * f.n ≤ x) → mlen s' m = mlen s m → (∀ x, sgval s' m x = sgval s m x) → Mem s') :
    Dst K .u32 f fun got s => Mem s ∧ Words m f.ptr got s := by
  rintro T got v s ⟨h1, h2⟩ h3 h4
  obtain ⟨x, rfl⟩ : ∃ x, v = .int x := by cases v <;> simp [Fits] at h4; exact ⟨_, rfl⟩
  obtain ⟨g1, g2⟩ := hM s h1
  have e1 : elemSize f.cx .u32 = 4 := (size_one (cx := f.cx) (t := .u32) rfl).1
  rw [e1]
  refine vwp_mono ?_ (store_one h0 hz hc (t := .u32) rfl h4 g1 (show 4 ∣ _ by omega) (show _ + 4 ≤ _ by omega))
  rintro - s' ⟨w1, w2, w3, w4⟩
  dsimp only [szOne, AtOne] at w1 w4
  refine ⟨hk s s' h1 ⟨w1.funcs, w1.mem, w1.len, w1.cap, fun a b c => w1.same a b (by omega)⟩ w2 w3, ?_⟩
  unfold Words at *
  simp only [Fits] at h4
  rw [List.length_append, List.length_singleton, wds_succ, List.map_append]
  have e2 : wds s' m f.ptr got.length = wds s m f.ptr got.length := wds_congr fun i hi => w1.ld _ (by omega) fun j hj => .inl (by omega)
  rw [e2, ← h2]
  refine congrArg _ ?_
  rw [Nat.mul_comm 4 got.length, show sld32 s' m x0 (f.ptr + got.length * 4) = x.toNat from w4]
  simp; omega

end
end Jeongbon.Assemble.React
