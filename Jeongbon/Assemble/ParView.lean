import Jeongbon.Assemble.ParDef
import Jeongbon.Logic.Pool

/-!
# 여러 스레드 조립: 인스턴스마다의 시야 (무신뢰, design.md 8.6·8.12)

스레드의 가상 저장소와 실제 저장소의 관계 `Vw`를 스텝마다 잇는다. 인스턴스를 함께 쓰면 `Virt` 그대로이고, 따로 쓰면 자기 부분만
같은 `Vs`다. `bridge`는 두 경우를 하나로 묶어 실제 스텝을 `Virt`인 저장소의 스텝으로 옮긴다. `sp_*`는 인스턴스들의 상태를 잇는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Assemble Jeongbon.Wasm.ScDrf Relaxed RA Obl
set_option linter.unusedSectionVars false

theorem lenC_mems {acts : Nat → Option (Actor × WAct)} {n : Nat} {A B : store} (e : B.MEMS = A.MEMS) (h : LenC acts n A) : LenC acts n B := by
  unfold LenC at *; rwa [bytesOf_mems e]
theorem datC_mems {acts : Nat → Option (Actor × WAct)} {n : Nat} {A B : store} (e : B.MEMS = A.MEMS) (h : DatC acts n A) : DatC acts n B := by
  unfold DatC at *; rwa [bytesOf_mems e]
theorem shr_mems {A B : store} (e : B.MEMS = A.MEMS) {a : Nat} : Shr B a ↔ Shr A a := by unfold Shr; rw [e]

section
variable {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] {M : ConcMod I m S U}

theorem Vw.shr {p : PR S.A U} {A : store} {ws : List Activation} (h : Vw M p A ws) {a : Nat} : Shr p.S0 a ↔ Shr A a := by
  rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact shr_virt h
  · exact h.shr
theorem Vw.len {p : PR S.A U} {A : store} {ws : List Activation} (h : Vw M p A ws) (a : Nat) : (bytesOf A a).length = (bytesOf p.S0 a).length := by
  rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact virt_len h a
  · exact h.len a

/-- 활성 기록만 바꾼다 -/
theorem Vw.act {p p' : PR S.A U} {A : store} {a a' : Activation} (h : Vw M p A [a]) (hS : p'.S0 = p.S0) (hw : p'.w = p.w)
    (ho : OwnA p.w.2 p.S0 a → OwnA p.w.2 p.S0 a') : Vw M p' A [a'] := by
  unfold Vw at *; rw [hS, hw]
  exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun b hb => by cases hb; exact ho (h3 a rfl)⟩

/-- 실제 저장소의 변화가 남에게 보이는 것 -/
def Ot (M : ConcMod I m S U) (mi : moduleinst) (A A' : store) (b : Prop) : Prop :=
  (¬ M.sep ∧ (b → Virt A A')) ∨ (M.sep ∧ Frm mi A A' ∧ MV A.MEMS A'.MEMS)

/-- **실제 스텝을 `Virt`인 저장소로 옮긴다** -/
theorem bridge {p : PR S.A U} {a : Activation} {A s' : store} {f' : frame} {l' : List instr} {as : List Act} (hV : Vw M p A [a]) (hwA : store.wf A)
    (hwS : store.wf p.S0) (hwx : a.waitx = none) (hR : Real I A a.frame a.instrs s' f' l' as) :
    ∃ B B', B.MEMS = A.MEMS ∧ Virt B p.S0 ∧ Real I B a.frame a.instrs B' f' l' as ∧ (commit A s' as).MEMS = (commit B B' as).MEMS ∧
      ∀ V1 S' S'', Virt p.S0 V1 → store.wf V1 → IStep I noHost (mkConfig V1 a.frame a.instrs) (mkConfig S' f' l') → Virt (commit B B' as) S' →
        store.wf S' → Virt S' S'' → (¬ M.sep → a.boot = none → Virt p.S0 S'') →
        store.wf (commit A s' as) ∧ (∀ p' : PR S.A U, p'.w = p.w → p'.S0 = S'' → Vw M p' (commit A s' as) [{ a with frame := f', instrs := l' }]) ∧
          Ot M p.w.2 A (commit A s' as) (a.boot = none) := by
  rcases hV with ⟨hs, hV⟩ | ⟨hs, hV, hO⟩
  · refine ⟨A, s', rfl, hV, hR, rfl, fun V1 S' S'' h1 h2 h3 h4 h5 h6 h8 => ⟨commit_wf h4 h5, fun p' e1 e2 => .inl ⟨hs, ?_⟩, .inl ⟨hs, fun hb => ?_⟩⟩⟩
    · rw [e2]; exact virt_trans h4 h6
    · exact virt_trans hV (virt_trans (h8 hs hb) (virt_symm (virt_trans h4 h6)))
  · obtain ⟨hoc, -⟩ := hO a rfl
    obtain ⟨B', h1, h2, h3, h4⟩ := vs_real hV hwA hwS hoc hR
    have em : (commit A s' as).MEMS = (commit (pm A.MEMS p.S0) B' as).MEMS := h2.mems.symm
    refine ⟨pm A.MEMS p.S0, B', rfl, hV.virt, h1, em, fun V1 S' S'' g1 g2 g3 g4 g5 g6 _ => ?_⟩
    have hmv : MV A.MEMS (commit A s' as).MEMS := by
      rw [em]; exact ((hV.mv.trans g1.mv).trans (step_mv g3 hR.wild g2)).trans g4.mv.symm
    have ho1 : OwnC p.w.2 (mkConfig S' f' l') := own_next g3 ⟨(virt_symm g1).own hoc.1, hoc.2.1, hoc.2.2⟩
    refine ⟨h4 S' g4 g5, fun p' e1 e2 => .inr ⟨hs, ?_, fun b hb => ?_⟩, .inr ⟨hs, h3, hmv⟩⟩
    · rw [e1, e2]
      have g7 := virt_trans g4 g6
      refine ⟨?_, by rw [em]; exact g7.mv, hV.sh.mv hmv⟩
      rw [em, ← (virt_symm g7).pm]; exact h2
    · cases hb; rw [e1, e2]
      exact ⟨⟨(virt_symm g6).own ho1.1, ho1.2.1, ho1.2.2⟩, fun w hw => by rw [show a.waitx = some w from hw] at hwx; cases hwx⟩

theorem vw_prog {p : PR S.A U} {a : Activation} {A : store} (hV : Vw M p A [a]) (hwA : store.wf A) (hwS : store.wf p.S0) {V' : store} {f' : frame} {l' : List instr}
    (h : IStep I noHost (mkConfig p.S0 a.frame a.instrs) (mkConfig V' f' l')) :
    ∃ s', IStep I noHost (mkConfig (withSnap A (bytesOf p.S0)) a.frame a.instrs) (mkConfig s' f' l') := by
  rcases hV with ⟨-, hV⟩ | ⟨-, hV, hO⟩
  · exact ⟨V', by rw [snap_self hV]; exact h⟩
  · exact vs_prog hV hwA hwS (hO a rfl).1 h

theorem vw_deep {p : PR S.A U} {a : Activation} {A s' : store} (hV : Vw M p A [a]) (hwA : store.wf A) (hwS : store.wf p.S0) {f' : frame} {l' : List instr}
    (h : IStep I noHost (mkConfig A a.frame a.instrs) (mkConfig s' f' l')) (hd : depth a.instrs < depth l') :
    fpF a.frame a.instrs = [] ∧ ∃ S', IStep I noHost (mkConfig p.S0 a.frame a.instrs) (mkConfig S' f' l') := by
  rcases hV with ⟨-, hV⟩ | ⟨-, hV, hO⟩
  · exact deep_step hV hwS h hd
  · exact vs_deep hV hwA hwS (hO a rfl).1 h hd

/-! ## 인스턴스들 -/

variable {h h' : List Ev} {c c' : Cfg} {rs : Option Nat → PR S.A U} {t : Nat} {p' : PR S.A U} {W W' : Conc.World (GG S.A U)}

theorem setR_ne {u : Nat} (hu : u ≠ t) : setR rs (some t) p' (some u) = rs (some u) := by
  have hne : some u ≠ some t := fun e => hu (by injection e)
  simp only [setR, hne, ite_false]
theorem setR_eq : setR rs (some t) p' (some t) = p' := by simp only [setR, ite_true]

theorem setR_w (hw : p'.w = (rs (some t)).w) (u : Nat) : (setR rs (some t) p' (some u)).w = (rs (some u)).w := by
  by_cases hu : u = t
  · subst hu; rw [setR_eq, hw]
  · rw [setR_ne hu]

/-- 기록 뒤에 다른 스레드의 호출이 아닌 사건이 붙어도 마지막 호출은 그대로다 -/
theorem LastCall.snoc {h : List Ev} {u i : Nat} {ev : Ev} (hl : LastCall h u i) (hn : ∀ j nm args, ev ≠ .call u j nm args) : LastCall (h ++ [ev]) u i := by
  obtain ⟨a, nm, args, b, rfl, h2⟩ := hl
  refine ⟨a, nm, args, b ++ [ev], by simp, fun j nm' args' hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · exact h2 j nm' args' hm
  · exact hn j nm' args' (List.mem_singleton.1 hm).symm

theorem LastCall.mem {h : List Ev} {u i : Nat} (hl : LastCall h u i) : ∃ nm args, Event.call u i nm args ∈ h := by
  obtain ⟨a, nm, args, b, rfl, -⟩ := hl; exact ⟨nm, args, by simp⟩

theorem lastCall_new (h : List Ev) (t i : Nat) (nm : String) (args : List val) : LastCall (h ++ [.call t i nm args]) t i :=
  ⟨h, nm, args, [], rfl, fun _ _ _ hm => by cases hm⟩

theorem crashed_mono {h : List Ev} {i : Nat} {ev : Ev} (hc : Crashed h i) : Crashed (h ++ [ev]) i := by
  obtain ⟨a, t, nm, args, b, x, d, rfl, h2⟩ := hc
  exact ⟨a, t, nm, args, b, x, d ++ [ev], by simp, h2⟩

theorem LastCall.crash {h : List Ev} {t i : Nat} (hl : LastCall h t i) (x : Unit) : Crashed (h ++ [.trap t x]) i := by
  obtain ⟨a, nm, args, b, rfl, h2⟩ := hl
  exact ⟨a, t, nm, args, b, x, [], by simp, h2⟩

/-- `i`번 인스턴스의 자리가 같다 -/
def SameP (M : ConcMod I m S U) (W W' : World (GG S.A U)) (i : Nat) : Prop :=
  W'.ri (M.pl i) = W.ri (M.pl i) ∧ W'.gi (M.pl i) = W.gi (M.pl i) ∧ W'.anc (M.pl i) = W.anc (M.pl i)

theorem le_max {L : List Nat} {x : Nat} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem pl_notin (i : Nat) : M.pl i ∉ M.Ys.map (·.1) := fun h => by
  have := le_max h; unfold ConcMod.pl at this; omega

theorem pl_inj {i j : Nat} (h : M.pl i = M.pl j) : i = j := by unfold ConcMod.pl at h; omega

theorem reg_pl {cb : Nat} (h : ∀ ι p, W.reg ι = some p ↔ ∃ y, (ι, y) ∈ M.Ys ∧ p = (y, cb)) (i : Nat) : W.reg (M.pl i) = none := by
  cases hr : W.reg (M.pl i) with
  | none => rfl
  | some p => obtain ⟨y, h1, -⟩ := (h _ p).1 hr; exact absurd (List.mem_map_of_mem (f := (·.1)) h1) (pl_notin i)

/-- 자리를 하나 바꾸어도 다른 자리는 그대로다 -/
theorem same_put {i j : Nat} (hj : j ≠ i) {ri gi e} : SameP M W (W.put (M.pl i) ri gi e) j := by
  have : M.pl j ≠ M.pl i := fun e => hj (pl_inj e)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [World.put, upd, this, ite_false]

theorem Kept.same {i : Nat} {mi : moduleinst} {V : store} (hk : Kept M W i mi V) (hs : SameP M W W' i) : Kept M W' i mi V := by
  obtain ⟨h1, π, g, h2, h3, h4, h5, h6⟩ := hk
  obtain ⟨e1, e2, e3⟩ := hs
  exact ⟨h1, π, g, h2, h3, e1.trans h4, e2.trans h5, by rw [e1, e3]; exact h6⟩

/-- 기록에 `t`의 사건 하나가 붙었거나 그대로다 -/
def Hs (h h' : List Ev) (t : Nat) : Prop := h' = h ∨ ∃ ev, h' = h ++ [ev] ∧ ∀ u, u ≠ t → ∀ j nm args, ev ≠ .call u j nm args

theorem Hs.last {h h' : List Ev} {t u i : Nat} (hh : Hs h h' t) (hu : u ≠ t) (hl : LastCall h u i) : LastCall h' u i := by
  rcases hh with rfl | ⟨ev, rfl, h1⟩
  · exact hl
  · exact hl.snoc (h1 u hu)

theorem Hs.crash {h h' : List Ev} {t i : Nat} (hh : Hs h h' t) (hn : ¬ Crashed h' i) : ¬ Crashed h i := fun hc => by
  rcases hh with rfl | ⟨ev, rfl, -⟩
  · exact hn hc
  · exact hn (crashed_mono hc)

theorem Sp.djt (hS : Sp M h c rs W) {u : Nat} {a b : Activation} (ht : c.stacks t = [a]) (hu : c.stacks u = [b]) (hne : u ≠ t) :
    Dj (rs (some u)).w.2 (rs (some t)).w.2 := by
  obtain ⟨is, h1, h2, -⟩ := hS.act t a ht
  obtain ⟨js, h3, h4, -⟩ := hS.act u b hu
  rw [← h2, ← h4]
  exact hS.dj _ _ _ _ (fun e => hne (hS.uni u t (by rw [hu]; simp) (by rw [ht]; simp) e)) h3 h1

theorem vw_other {p : PR S.A U} {mi : moduleinst} {A A' : store} {ws : List Activation} {b : Prop} (hV : Vw M p A ws) (hO : Ot M mi A A' b) (hb : ¬ M.sep → b)
    (hd : M.sep → Dj p.w.2 mi) : Vw M p A' ws := by
  rcases hV with ⟨hs, hV⟩ | ⟨hs, hV, h3⟩
  · rcases hO with ⟨-, hO⟩ | ⟨h, -⟩
    · exact .inl ⟨hs, virt_trans (virt_symm (hO (hb hs))) hV⟩
    · exact absurd h hs
  · rcases hO with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · exact absurd hs h
    · exact .inr ⟨hs, vs_other hV h1 (hd hs) h2, h3⟩

/-- 내부 스텝 -/
theorem sp_int (hS : Sp M h c rs W) {a a' : Activation} {B : store} (ht : c.stacks t = [a]) (hb : a'.boot = a.boot) (hw : p'.w = (rs (some t)).w)
    (hF : Frm (rs (some t)).w.2 c.st B) (hM : MV c.st.MEMS B.MEMS) (hc1 : c'.insts = c.insts) (hc2 : c'.st = B)
    (hc3 : ∀ u, c'.stacks u = if u = t then [a'] else c.stacks u) (hWp : ∀ i, SameP M W W' i) : Sp M h c' (setR rs (some t) p') W' := by
  have alive : ∀ u, c'.stacks u ≠ [] ↔ c.stacks u ≠ [] := fun u => by
    rw [hc3]; split
    · subst u; simp [ht]
    · rfl
  refine ⟨by rw [hc1]; exact hS.ph, fun u b hu => ?_, fun u v hu hv e => ?_, fun i is hi hr hno hcr => ?_, fun u hu => ?_, fun i hi => ?_, by rw [hc1]; exact hS.dj,
    fun i is hi => by rw [hc2]; rw [hc1] at hi; exact (hS.rng i is hi).frm hF, by rw [hc2]; exact hS.mv.trans hM, by rw [hc1]; exact hS.ne, fun u hu => ?_⟩
  · rw [setR_w hw, hc1]
    rw [hc3] at hu; split at hu
    · cases hu; subst u; rw [hb]; exact hS.act t a ht
    · exact hS.act u b hu
  · rw [setR_w hw, setR_w hw] at e
    exact hS.uni u v ((alive u).1 hu) ((alive v).1 hv) e
  · rw [hc1] at hi
    simp only [setR_w hw] at hno
    obtain ⟨V, h1, h2, h3, h4⟩ := hS.idl i is hi hr (fun u hu => hno u ((alive u).2 hu)) hcr
    obtain ⟨js, g1, g2, -⟩ := hS.act t a ht
    have hd : Dj is.inst (rs (some t)).w.2 := by
      rw [← g2]; exact hS.dj _ _ _ _ (fun e => hno t ((alive t).2 (by rw [ht]; simp)) e.symm) hi g1
    exact ⟨V, by rw [hc2]; exact vs_other h1 hF hd hM, h2, h3, h4.same (hWp i)⟩
  · rw [setR_w hw, (hWp _).1, (hWp _).2.1]; exact hS.emp u ((alive u).1 hu)
  · rw [(hWp i).1, (hWp i).2.1]; exact hS.pol i (by rw [← hc1]; exact hi)
  · have := (alive u).1 hu
    rw [hc3]; split
    · exact ⟨_, rfl⟩
    · exact hS.one u this

/-- 하던 일이 끝나 인스턴스가 쉰다 -/
theorem sp_rest (hS : Sp M h c rs W) {a : Activation} (ht : c.stacks t = [a]) (hw : p'.w = (rs (some t)).w)
    (hV : Vs (rs (some t)).w.2 c.st (rs (some t)).S0) (hwf : store.wf (rs (some t)).S0) (hO : OwnS (rs (some t)).w.2 (rs (some t)).S0)
    (hB : ¬ Crashed h' (rs (some t)).w.1 → Kept M W' (rs (some t)).w.1 (rs (some t)).w.2 (rs (some t)).S0)
    (hWp : ∀ i, i ≠ (rs (some t)).w.1 → SameP M W W' i) (hh : Hs h h' t) (hc2 : c'.st = c.st)
    (hc3 : ∀ u, c'.stacks u = if u = t then [] else c.stacks u)
    (hc1 : ∀ i, c'.insts[i]? = if i = (rs (some t)).w.1 then (c.insts[i]?).map fun is => { is with phase := .ready } else c.insts[i]?) :
    Sp M h' c' (setR rs (some t) p') W' := by
  obtain ⟨it, g1, g2, -⟩ := hS.act t a ht
  have alive : ∀ u, c'.stacks u ≠ [] ↔ u ≠ t ∧ c.stacks u ≠ [] := fun u => by
    rw [hc3]; split
    · subst u; simp
    · rename_i hu; simp [hu]
  have get : ∀ i is, c'.insts[i]? = some is → ∃ js, c.insts[i]? = some js ∧ is.inst = js.inst ∧ ((i = (rs (some t)).w.1 ∧ is.phase = .ready) ∨ (i ≠ (rs (some t)).w.1 ∧ is = js)) := by
    intro i is hi
    rw [hc1] at hi; split at hi
    · rename_i e
      cases hj : c.insts[i]? with
      | none => rw [hj] at hi; cases hi
      | some js => rw [hj] at hi; cases hi; exact ⟨js, rfl, rfl, .inl ⟨e, rfl⟩⟩
    · rename_i e; exact ⟨is, hi, rfl, .inr ⟨e, rfl⟩⟩
  refine ⟨fun i is hi => ?_, fun u b hu => ?_, fun u v hu hv e => ?_, fun i is hi hr hno hcr => ?_, fun u hu => ?_, fun i hi => ?_, fun i j is js hij hi hj => ?_, fun i is hi => ?_, by rw [hc2]; exact hS.mv, fun e => ?_, fun u hu => ?_⟩
  · obtain ⟨js, g3, -, g4 | ⟨-, rfl⟩⟩ := get i is hi
    · exact .inl g4.2
    · exact hS.ph i _ g3
  · have hu1 := (alive u).1 (by rw [hu]; simp)
    rw [hc3, if_neg hu1.1] at hu
    rw [setR_ne hu1.1]
    obtain ⟨is, k1, k2, k3⟩ := hS.act u b hu
    have hne : (rs (some u)).w.1 ≠ (rs (some t)).w.1 := fun e => hu1.1 (hS.uni u t hu1.2 (by rw [ht]; simp) e)
    exact ⟨is, by rw [hc1, if_neg hne]; exact k1, k2, k3.imp (fun ⟨x1, x2, x3⟩ => ⟨x1, x2, hh.last hu1.1 x3⟩) id⟩
  · have h1 := (alive u).1 hu; have h2 := (alive v).1 hv
    rw [setR_ne h1.1, setR_ne h2.1] at e
    exact hS.uni u v h1.2 h2.2 e
  · obtain ⟨js, g3, g4, g5⟩ := get i is hi
    rw [hc2, g4]
    by_cases hit : i = (rs (some t)).w.1
    · subst hit; rw [g1] at g3; cases g3
      rw [g2]; exact ⟨_, hV, hwf, hO, hB hcr⟩
    · rcases g5 with ⟨e, -⟩ | ⟨-, rfl⟩
      · exact absurd e hit
      · obtain ⟨V, l1, l2, l3, l4⟩ := hS.idl i _ g3 hr (fun u hu e => by
          by_cases hut : u = t
          · subst hut; exact hit e.symm
          · exact hno u ((alive u).2 ⟨hut, hu⟩) (by rw [setR_ne hut]; exact e)) (hh.crash hcr)
        exact ⟨V, l1, l2, l3, l4.same (hWp i hit)⟩
  · have h1 := (alive u).1 hu
    have hne : (rs (some u)).w.1 ≠ (rs (some t)).w.1 := fun e => h1.1 (hS.uni u t h1.2 (by rw [ht]; simp) e)
    rw [setR_ne h1.1, (hWp _ hne).1, (hWp _ hne).2.1]; exact hS.emp u h1.2
  · have hlen : ∀ j, c'.insts[j]? = none → c.insts[j]? = none := fun j hj => by
      rw [hc1] at hj; split at hj
      · exact List.getElem?_eq_none_iff.2 (by simpa using hj)
      · exact hj
    have hi' := List.getElem?_eq_none_iff.1 (hlen i (List.getElem?_eq_none_iff.2 hi))
    have hne : i ≠ (rs (some t)).w.1 := fun e => by
      have := (List.getElem?_eq_some_iff.mp g1).1; omega
    rw [(hWp _ hne).1, (hWp _ hne).2.1]; exact hS.pol i hi'
  · obtain ⟨is', g3, g4, -⟩ := get i is hi
    obtain ⟨js', g5, g6, -⟩ := get j js hj
    rw [g4, g6]; exact hS.dj i j _ _ hij g3 g5
  · obtain ⟨is', g3, g4, -⟩ := get i is hi
    rw [hc2, g4]; exact hS.rng i _ g3
  · have := hc1 (rs (some t)).w.1; rw [if_pos rfl, g1, e] at this; cases this
  · have h1 := (alive u).1 hu; rw [hc3, if_neg h1.1]; exact hS.one u h1.2

/-- 기록만 늘어난다 -/
theorem Sp.hist (hS : Sp M h c rs W) {ev : Ev} (hh : ∀ u j nm args, ev ≠ .call u j nm args) : Sp M (h ++ [ev]) c rs W :=
  { hS with act := fun u b hu => (hS.act u b hu).imp fun _ ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.imp (fun ⟨x1, x2, x3⟩ => ⟨x1, x2, x3.snoc (hh u)⟩) id⟩
            idl := fun i is hi hr hno hcr => hS.idl i is hi hr hno fun hc => hcr (crashed_mono hc) }

/-- 쉬는 인스턴스 하나를 부르거나, 새 인스턴스가 시작 함수를 돌린다 -/
theorem sp_push (hS : Sp M h c rs W) {a : Activation} (ht : c.stacks t = []) (hh : Hs h h' t) (hA : App c.st c'.st)
    (hc3 : ∀ u, c'.stacks u = if u = t then [a] else c.stacks u) (hc1 : ∃ e, c'.insts = c.insts ++ e)
    (hno : ∀ u, c.stacks u ≠ [] → (rs (some u)).w.1 ≠ p'.w.1)
    (hnew : ∀ i is, c'.insts[i]? = some is → c.insts.length ≤ i → i = p'.w.1 ∧ is.phase = .booting ∧ NewI is.inst c.st ∧ InR is.inst c'.st)
    (hact : ∃ is : InstSt, c'.insts[p'.w.1]? = some is ∧ is.inst = p'.w.2 ∧
      ((a.boot = none ∧ is.phase = .ready ∧ LastCall h' t p'.w.1) ∨ (a.boot = some p'.w.1 ∧ p'.w.1 ≠ 0 ∧ is.phase = .booting)))
    (hWp : ∀ i, i ≠ p'.w.1 → SameP M W W' i) (hWe : W'.ri (M.pl p'.w.1) = RA.unit ∧ W'.gi (M.pl p'.w.1) = RA.unit) :
    Sp M h' c' (setR rs (some t) p') W' := by
  have old : ∀ i is, c'.insts[i]? = some is → i < c.insts.length → c.insts[i]? = some is := fun i is hi hl => by rwa [app_get hc1 hl] at hi
  have up : ∀ i is, c.insts[i]? = some is → c'.insts[i]? = some is := fun i is hi => by rw [app_get hc1 (List.getElem?_eq_some_iff.mp hi).1]; exact hi
  have ne : ∀ u, u ≠ t → c'.stacks u = c.stacks u := fun u hu => by rw [hc3, if_neg hu]
  refine ⟨fun i is hi => ?_, fun u b hu => ?_, fun u v hu hv e => ?_, fun i is hi hr hn hcr => ?_, fun u hu => ?_, fun i hi => ?_, fun i j is js hij hi hj => ?_, fun i is hi => ?_, by rw [hA.mems]; exact hS.mv, fun e => ?_, fun u hu => ?_⟩
  · rcases Nat.lt_or_ge i c.insts.length with hl | hl
    · exact hS.ph i is (old i is hi hl)
    · exact .inr (hnew i is hi hl).2.1
  · by_cases hut : u = t
    · subst hut; rw [hc3, if_pos rfl] at hu; cases hu; rw [setR_eq]; exact hact
    · rw [ne u hut] at hu; rw [setR_ne hut]
      obtain ⟨is, k1, k2, k3⟩ := hS.act u b hu
      exact ⟨is, up _ _ k1, k2, k3.imp (fun ⟨x1, x2, x3⟩ => ⟨x1, x2, hh.last hut x3⟩) id⟩
  · by_cases hut : u = t
    · by_cases hvt : v = t
      · rw [hut, hvt]
      · subst hut; rw [setR_eq, setR_ne hvt] at e; rw [ne v hvt] at hv; exact absurd e.symm (hno v hv)
    · by_cases hvt : v = t
      · subst hvt; rw [setR_eq, setR_ne hut] at e; rw [ne u hut] at hu; exact absurd e (hno u hu)
      · rw [setR_ne hut, setR_ne hvt] at e; rw [ne u hut] at hu; rw [ne v hvt] at hv; exact hS.uni u v hu hv e
  · rcases Nat.lt_or_ge i c.insts.length with hl | hl
    · obtain ⟨V, k1, k2, k3, k4⟩ := hS.idl i is (old i is hi hl) hr (fun u hu e => by
        have hut : u ≠ t := fun e => by subst e; exact hu ht
        exact hn u (by rw [ne u hut]; exact hu) (by rw [setR_ne hut]; exact e)) (hh.crash hcr)
      have hit : i ≠ p'.w.1 := fun e => hn t (by rw [hc3, if_pos rfl]; simp) (by rw [setR_eq]; exact e.symm)
      exact ⟨V, vs_app k1 (hS.rng i is (old i is hi hl)) hA, k2, k3, k4.same (hWp i hit)⟩
    · rw [(hnew i is hi hl).2.1] at hr; cases hr
  · by_cases hut : u = t
    · subst hut; rw [setR_eq]; exact hWe
    · rw [ne u hut] at hu
      rw [setR_ne hut, (hWp _ (hno u hu)).1, (hWp _ (hno u hu)).2.1]; exact hS.emp u hu
  · have hl : c.insts.length ≤ c'.insts.length := app_len hc1
    have hit : i ≠ p'.w.1 := fun e => by
      obtain ⟨is, h1, -⟩ := hact
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
    rw [(hWp i hit).1, (hWp i hit).2.1]; exact hS.pol i (by omega)
  · rcases Nat.lt_or_ge i c.insts.length with hl | hl <;> rcases Nat.lt_or_ge j c.insts.length with hl' | hl'
    · exact hS.dj i j is js hij (old _ _ hi hl) (old _ _ hj hl')
    · exact (hnew j js hj hl').2.2.1.dj (hS.rng i is (old _ _ hi hl))
    · exact ((hnew i is hi hl).2.2.1.dj (hS.rng j js (old _ _ hj hl'))).symm
    · exact absurd ((hnew i is hi hl).1.trans (hnew j js hj hl').1.symm) hij
  · rcases Nat.lt_or_ge i c.insts.length with hl | hl
    · exact (hS.rng i is (old i is hi hl)).app hA
    · exact (hnew i is hi hl).2.2.2
  · obtain ⟨x, hx⟩ := hc1; rw [e] at hx; exact hS.ne (List.append_eq_nil_iff.1 hx.symm).1
  · by_cases hut : u = t
    · subst hut; rw [hc3, if_pos rfl]; exact ⟨_, rfl⟩
    · rw [ne u hut] at hu ⊢; exact hS.one u hu

/-- 첫 인스턴스가 준비되었다 -/
theorem sp_first {o : Nat} {V : store} {rs : Option Nat → PR S.A U} (h1 : c.insts = [⟨o, .ready, M.f0.MODULE⟩]) (h2 : ∀ t, c.stacks t = []) (h3 : Vs M.f0.MODULE c.st V)
    (h4 : store.wf V) (h5 : OwnS M.f0.MODULE V) (h6 : Kept M W 0 M.f0.MODULE V) (h7 : InR M.f0.MODULE c.st) (h8 : MV M.s0.MEMS c.st.MEMS)
    (h9 : ∀ i, 1 ≤ i → W.ri (M.pl i) = RA.unit ∧ W.gi (M.pl i) = (.none, M.tk i)) : Sp M h c rs W := by
  have one : ∀ i is, c.insts[i]? = some is → i = 0 ∧ is = ⟨o, .ready, M.f0.MODULE⟩ := fun i is hi => by
    rw [h1] at hi
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; exact ⟨rfl, hi.symm⟩
    | succ i => simp at hi
  refine ⟨fun i is hi => ?_, fun u b hu => (by rw [h2] at hu; cases hu), fun u v hu => absurd (h2 u) hu, fun i is hi _ _ _ => ?_, fun u hu => absurd (h2 u) hu, fun i hi => h9 i (by rw [h1] at hi; exact hi), fun i j is js hij hi hj => ?_, fun i is hi => ?_, h8, by rw [h1]; simp, fun u hu => absurd (h2 u) hu⟩
  · obtain ⟨-, rfl⟩ := one i is hi; exact .inl rfl
  · obtain ⟨rfl, rfl⟩ := one i is hi; exact ⟨V, h3, h4, h5, h6⟩
  · exact absurd ((one i is hi).1.trans (one j js hj).1.symm) hij
  · obtain ⟨-, rfl⟩ := one i is hi; exact h7

end
end Jeongbon.Logic.Conc
