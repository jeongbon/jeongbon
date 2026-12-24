import Jeongbon.Lib.Sort
import Jeongbon.Lib.Txt
import Jeongbon.Tool.FnExt
import Jeongbon.Assemble.BootMem

/-!
# 모듈 불변식을 함수 하나의 결과 너머로 옮기기 (무신뢰, design.md §8.12의 4)

모듈의 정적 `Vec`들과 글은 서로 다른 자리에 산다. 함수의 계약은 자기가 만진 것과 `Eff`(그 밖은 그대로)만 말하고,
나머지 `Vec`·글이 그대로라는 것은 `jb_frame`이 문맥에서 모아 낸다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Assemble

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL} {fs : List funcinst} {m : moduleinst} {S S' : store} {L L' L'' : List (Nat × Nat)} {P : Nat → Prop} {g : Option val}

theorem own_congr {c e p : Nat} (h : L.Perm L') : (own c e p L).Perm (own c e p L') := by
  unfold own; split
  · exact h
  · exact h.cons _

theorem own_front {c e p c' e' p' : Nat} (h : L.Perm (own c' e' p' L')) : (own c e p L).Perm (own c' e' p' (own c e p L')) :=
  (own_congr h).trans own_perm

/-- 블록 목록의 포함 -/
def OwnSub (L L' : List (Nat × Nat)) : Prop := ∀ b ∈ L, b ∈ L'

theorem OwnSub.refl : OwnSub L L := fun _ h => h
theorem OwnSub.nil : OwnSub [] L := fun _ h => nomatch h
theorem OwnSub.skip {c e p : Nat} (h : OwnSub L L') : OwnSub L (own c e p L') := fun b hb => mem_own (h b hb)
theorem OwnSub.congr {c e p : Nat} (h : OwnSub L L') : OwnSub (own c e p L) (own c e p L') := fun b hb => by
  unfold own at *; split at hb
  · rw [if_pos ‹_›]; exact h b hb
  · rw [if_neg ‹_›]
    rcases List.mem_cons.mp hb with h1 | h1
    · exact h1 ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h b h1)
theorem Kept.own {a : Nat} (hk : Kept H L a) (h : OwnSub L L') : Kept H L' a := hk.sub h

theorem VecS.perm {rv e n : Nat} (h : VecS H fs m S rv e n L g) (hp : L.Perm L') : VecS H fs m S rv e n L' g :=
  ⟨h.1.perm (own_congr hp), h.2⟩

theorem VecS.world {rv e n : Nat} (h : VecS H fs m S rv e n L g) :
    World H fs m S (own (sld32 S m x0 rv) e (sld32 S m x0 (rv + 4)) L) g := h.1

theorem VecS.bnd {rv e n : Nat} (h : VecS H fs m S rv e n L g) : H.lo ≤ mlen S m ∧ mlen S m ≤ capB ∧ S.FUNCS = fs ∧ MemOk S m x0 :=
  ⟨h.1.lo, h.1.cap, h.1.funcs, h.1.mem⟩

theorem World.bnd3 (h : World H fs m S L g) : H.lo ≤ mlen S m ∧ mlen S m ≤ capB ∧ S.FUNCS = fs ∧ MemOk S m x0 := ⟨h.lo, h.cap, h.funcs, h.mem⟩
end

/-- `own` 사슬의 순서 바꾸기 -/
syntax "wpe_perm" : tactic
syntax "wpe_perm1" : tactic
macro_rules
  | `(tactic| wpe_perm) => `(tactic| ((try simp only [Nat.reduceAdd]); wpe_perm1))
macro_rules
  | `(tactic| wpe_perm1) => `(tactic| first
      | with_reducible exact List.Perm.refl _
      | (with_reducible apply own_front; wpe_perm1)
      | (with_reducible apply own_congr; wpe_perm1))

/-- 블록 목록의 포함 -/
syntax "wpe_own_sub" : tactic
macro_rules
  | `(tactic| wpe_own_sub) => `(tactic| first
      | with_reducible exact OwnSub.refl
      | with_reducible exact OwnSub.nil
      | (with_reducible apply OwnSub.congr; wpe_own_sub)
      | (with_reducible apply OwnSub.skip; wpe_own_sub))

/-- 지켜지는 자리: `P a` -/
macro "wpe_keeps" : tactic => `(tactic| (
  intro _a _hk _hr
  (try dsimp only at _hr ⊢)
  (try simp only [Nat.reduceAdd] at _hk)
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact True.intro
    | omega
    | (with_reducible exact _hk)
    | ((with_reducible refine Kept.own _hk ?_); wpe_own_sub)
    | exact Kept.low (by omega) (by omega) (by omega)))

/-- 고른 가정들로 고쳐 쓸 수 있는 등식인가: 왼쪽이 메모리 읽기 -/
private def isRead (e : Lean.Expr) : Bool :=
  [``sld32, ``sld, ``wds, ``txt].any fun n => e.getAppFn.isConstOf n

open Lean Meta Elab Tactic in
/-- 가정마다 부를 수 있는 이름을 준다 -/
def nameHyps : TacticM Unit := do
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap id
  let mut g ← getMainGoal
  let mut i := 0
  for d in ds do
    if d.isImplementationDetail then continue
    i := i + 1
    if d.userName.hasMacroScopes || d.userName == `this then g ← g.rename d.fvarId (.mkSimple s!"_j{i}_{d.fvarId.name.hash}")
  replaceMainGoal [g]

theorem MemS.bnd {fs : List funcinst} {m : moduleinst} {S : store} {n : Nat} (h : MemS fs m S n) :
    S.FUNCS = fs ∧ n ≤ mlen S m ∧ mlen S m ≤ capB := ⟨h.1, h.2.2.1, h.2.2.2⟩

open Lean Meta Elab Tactic in
/-- 함수의 결과(`Eff m S S' P`) 앞에 있던 `Vec`·글 가운데 그대로인 것을 뒤의 사실로 더한다 -/
elab "jb_frame" : tactic => do
  let try? (what : String) (t : TacticM Unit) : TacticM Unit := do
    let s ← saveState
    let t0 ← IO.monoMsNow
    let ok ← try
        Core.resetMessageLog
        t
        if (← Core.getMessageLog).hasErrors then throwError "실패"
        Core.setMessageLog s.term.meta.core.messages
        pure true
      catch _ => s.restore; pure false
    Jeongbon.Tool.jbLog s!"frame {what}: {ok} {(← IO.monoMsNow) - t0}ms"
  nameHyps
  let (effs, vecs, worlds, reads) ← withMainContext do
    let mut effs := #[]; let mut vecs := #[]; let mut worlds := #[]; let mut reads := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let f := t.getAppFn
      if f.isConstOf ``Eff then effs := effs.push (d.userName, t.getArg! 1, t.getArg! 2)
      else if f.isConstOf ``VecS then
        vecs := vecs.push (d.userName, t.getArg! 3); worlds := worlds.push (d.userName, true, t.getArg! 3)
      else if f.isConstOf ``World then worlds := worlds.push (d.userName, false, t.getArg! 3)
      else if let some (_, a, _) := t.eq? then
        if a.isAppOf ``txt || a.isAppOf ``wds || a.isAppOf ``sld || a.isAppOf ``sld32 then reads := reads.push (d.userName, a.getAppFn.constName!)
    return (effs, vecs, worlds, reads)
  for d in ← withMainContext getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOf ``MemS then
      let w := mkIdent d.userName
      try? "mem" (evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := MemS.bnd $w)))
  for (w, v, _) in worlds do
    let w := mkIdent w
    let t ← if v then `(tactic| obtain ⟨_, _, _, _⟩ := VecS.bnd $w) else `(tactic| obtain ⟨_, _, _, _⟩ := World.bnd3 $w)
    try? "bnd" (evalTactic t)
  for (e, sa, sb) in effs do
    let e := mkIdent e
    for (v, sv) in vecs do
      unless sv == sa do continue
      let v := mkIdent v
      for (w, isV, sw) in worlds do
        unless sw == sb do continue
        let w := mkIdent w
        let w ← if isV then `(VecS.world $w) else `($w)
        let t ← `(tactic| (have _jk := VecS.keep $v (World.perm $w (by wpe_perm)) $e (by omega) (by wpe_keeps);
                                (try simp only [Nat.reduceAdd] at _jk); obtain ⟨_, _, _, _⟩ := _jk))
        try? s!"keep {v} {w}" (evalTactic t)
    for (r, c) in reads do
      let r := mkIdent r
      let side ← `(tactic| (intro _i _hi; (try dsimp only); repeat' (with_reducible apply And.intro)
                            all_goals first | with_reducible exact True.intro | omega | exact Kept.low (by omega) (by omega) (by omega)))
      let t ← if c == ``txt then `(tactic| have := (Eff.txt $e (by omega) (by $side:tactic)).trans $r)
        else if c == ``wds then `(tactic| have := (Eff.wds $e (by omega) (by $side:tactic)).trans $r)
        else if c == ``sld32 then `(tactic| have := (Eff.ld $e _ (by omega) (by $side:tactic)).trans $r)
        else `(tactic| have := (Eff.ldk $e _ _ (by omega) (by $side:tactic)).trans $r)
      try? s!"read {r}" (evalTactic t)

attribute [jb_norm] List.length_append List.length_cons List.length_nil List.length_mergeSort Nat.mul_add Nat.mul_one
  srt_eq wsum_eq List.append_nil wds_zero own_zero

theorem mul_zero' (n : Nat) : n * 0 = 0 := by omega
theorem add_zero' (n : Nat) : n + 0 = n := by omega
theorem zero_add' (n : Nat) : 0 + n = n := by omega
attribute [jb_norm] mul_zero' add_zero' zero_add' List.length_set wds_length

open Lean Meta Elab Tactic in
/-- 메모리 읽기에 관한 가정들과 `jb_norm`으로 목표를 고쳐 쓴다 -/
elab "jb_simp" : tactic => do
  nameHyps
  let hs ← withMainContext do
    let mut hs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let r ← forallTelescope t fun _ b => pure (match b.eq? with | some (_, a, _) => isRead a | none => false)
      if r then hs := hs.push d.userName
    return hs
  let ls ← hs.mapM fun h => `(Parser.Tactic.simpLemma| $(mkIdent h):term)
  evalTactic (← `(tactic| simp (disch := first | omega | (with_reducible assumption) | (simp only [jb_norm]; first | done | omega)) only
    [jb_norm, ite_eq_left, ite_eq_right, $ls,*]))

open Lean Elab Tactic in
/-- 걸린 시간을 적는다 (환경 변수 `JB_LOG`가 있을 때) -/
elab "jb_time " s:str t:tactic : tactic => do
  let t0 ← IO.monoMsNow
  let log := fun (ok : Bool) => do
    Jeongbon.Tool.jbLog s!"{s.getString}: {ok} {(← IO.monoMsNow) - t0}ms"
  Jeongbon.Tool.jbLog s!"{s.getString} …"
  try evalTactic t catch e => log false; throw e
  log true

/-- 불변식의 조각 하나 -/
macro "jb_piece" : tactic => `(tactic| first
  | with_reducible exact True.intro
  | jb_time "rrfl" (with_reducible rfl)
  | jb_time "ass" (with_reducible assumption)
  | jb_time "simp" (jb_simp; done)
  | jb_time "etc" ((try jb_simp); first
      | with_reducible assumption
      | exact VecS.perm (by with_reducible assumption) (by wpe_perm)
      | (with_reducible exact (World.perm (by with_reducible assumption) (by wpe_perm)))
      | omega
      | exact ⟨_, _, by assumption, rfl⟩
      | exact ⟨_, by assumption, rfl⟩
      | exact rfl)
  | ((try jb_simp); fail "jb_piece: 닫지 못한 조각"))

/-! ## 처음 상태 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {M : module}

/-- 할당자가 없는 모듈의 처음 메모리 -/
theorem boot_memS (hs : CShape M) (hc : bootMemB M = true) {n : Nat} (hn : decide (n ≤ 65536 * bootPages M) = true) :
    MemS (cS M).FUNCS (cM M) (bootS M) n := by
  obtain ⟨hm, hp⟩ := boot_memOk hs hc
  have hl := boot_mlen hs
  exact ⟨runItems_FUNCS _ _, hm, by have := of_decide_eq_true hn; rw [← hl] at this; exact this, by show (smbytes _ _ _).length ≤ _; rw [hl]; show _ ≤ 57344 * 65536; omega⟩

theorem boot_ld32 (hs : CShape M) (hb : bootB M = true) {e v : Nat} (h : decide (e + 4 ≤ 65536 * bootPages M) = true) (hv : bootLd M e 4 = v) :
    sld32 (bootS M) (cM M) x0 e = v := by
  rw [← sld_four, boot_sld hs hb 4 e (of_decide_eq_true h), hv]

theorem boot_ldk (hs : CShape M) (hb : bootB M = true) {k e v : Nat} (h : decide (e + k ≤ 65536 * bootPages M) = true) (hv : bootLd M e k = v) :
    sld k (bootS M) (cM M) x0 e = v := by rw [boot_sld hs hb k e (of_decide_eq_true h), hv]

theorem boot_txt (hs : CShape M) (hb : bootB M = true) {p n : Nat} (h : decide (p + n ≤ 65536 * bootPages M) = true) :
    txt (bootS M) (cM M) p n = (List.range n).map fun i => bootLd M (p + i) 1 :=
  List.map_congr_left fun i hi => boot_sld hs hb 1 _ (by have := List.mem_range.mp hi; have := of_decide_eq_true h; omega)

theorem boot_wds (hs : CShape M) (hb : bootB M = true) {p n : Nat} {l : List Nat} (h : decide (p + 4 * n ≤ 65536 * bootPages M) = true)
    (hl : ((List.range n).map fun i => bootLd M (p + 4 * i) 4) = l) : wds (bootS M) (cM M) p n = l := by
  rw [← hl]
  exact List.map_congr_left fun i hi => boot_ld32 hs hb (by have := List.mem_range.mp hi; have := of_decide_eq_true h; exact decide_eq_true (by omega)) rfl
end

end Jeongbon.Lib
