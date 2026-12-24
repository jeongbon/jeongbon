import Jeongbon.Rules.VecFam2

/-!
# SIMD 명령 족: 레인 변환(`vcvtop`)과 느슨한 내적 더하기 (무신뢰, design.md 8.13)
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode Lean Elab Tactic Meta
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
attribute [local instance low] Classical.propDecidable
attribute [local irreducible] «$lanes_» «$inv_lanes_»

/-! ## 추측의 결과 -/
macro "mstep " p:term : tactic => `(tactic| (
  (try dsimp only)
  split
  · rename_i h; exact absurd (h.symm.trans $p) (by simp)
  rename_i a h; have h := Option.some.inj (h.symm.trans $p); subst h))
theorem guess_mem {G : Type} {ok : G → Prop} {k : G → Option (Option G)} {l : List G} (hl : AllP ok l)
    (hk : ∀ g, ∃ d : Decidable (g ∈ l), k g = if @decide _ d = true then some (some g) else none) : ∃ c, guessC ok k = some (some c) ∧ ok c := by
  have hk1 : ∀ g, g ∈ l → k g = some (some g) := fun g hg => by
    obtain ⟨d, e⟩ := hk g; exact e.trans (ite_eq_left (@decide_eq_true _ d hg))
  have hk2 : ∀ g r, k g = some (some r) → g = r ∧ g ∈ l := by
    intro g r h; obtain ⟨d, e⟩ := hk g; have h := e.symm.trans h
    split at h
    · rename_i hh; injection h with h; injection h with h; exact ⟨h, @of_decide_eq_true _ d hh⟩
    · cases h
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hl.1
  have h : ∃ r g, ok g ∧ k g = some (some r) := ⟨g, g, hl.2 g hg, hk1 g hg⟩
  refine ⟨Classical.choose h, by unfold guessC; rw [dite_eq_left h], ?_⟩
  obtain ⟨g', a1, a2⟩ := Classical.choose_spec h
  exact (hk2 _ _ a2).1 ▸ a1
theorem guess_none {G R : Type} {ok : G → Prop} {k : G → Option (Option R)} (g : G) (hg : ok g) (hk : ∀ g, k g = none) : guessC ok k = none := by
  have h : ¬ ∃ r g, ok g ∧ k g = some (some r) := by rintro ⟨r, g, -, h⟩; rw [hk] at h; cases h
  unfold guessC; rw [dite_eq_right h, ite_eq_left ⟨g, hg, hk g⟩]
theorem gm_none {R : Type} {o : Option (Option R)} {k : Option R} {r : Option R} (h : o = none) (h2 : k = r) :
    (match (generalizing := false) o with | none => k | some v => v) = r := by subst h; exact h2
theorem gm_some {R : Type} {o : Option (Option R)} {k : Option R} {r : Option R} (h : o = some r) :
    (match (generalizing := false) o with | none => k | some v => v) = r := by subst h; rfl

/-! ## 레인 변환의 세 갈래 -/
/-! ## 명세의 큰 함수를 한 갈래만 열기

명세의 함수는 `let κ1 := …; let κ0 := …; κ0 ()`처럼 갈래가 사슬로 이어진다. 통째로 펼치면 커널이 멈추므로
사슬을 지역 정의로 꺼내 두고(`fn_open`), 필요한 고리만 연다(`fn_step`). -/
/-- 목표 `l = r` 또는 `∃ c, l = some c ∧ ok c`에서 `l`과 다시 끼우는 함수 -/
def fnLhs (t : Expr) : MetaM (Expr × (Expr → Expr)) := do
  let t := t.consumeMData.headBeta
  match t with
  | .app (.app (.app eq et) l) r => return (l, fun l => .app (.app (.app eq et) l) r)
  | .app hd (.lam n d b bi) =>
    let .app (.app a (.app (.app (.app eq et) l) r)) q := b.consumeMData | throwError "fnLhs"
    return (l, fun l => .app hd (.lam n d (.app (.app a (.app (.app (.app eq et) l) r)) q) bi))
  | _ => throwError "fnLhs"
theorem ex_trans {α : Type} {a b : Option α} {ok : α → Prop} (h : a = b) (h2 : ∃ c, b = some c ∧ ok c) : ∃ c, a = some c ∧ ok c := h ▸ h2
theorem ex_ctx {G : Type} (d : Option (Option G)) (f : Option (Option G) → Option G) (ok : G → Prop) (hf : ∀ c, f (some (some c)) = some c)
    (h : ∃ c, d = some (some c) ∧ ok c) : ∃ c, f d = some c ∧ ok c := by obtain ⟨c, h1, h2⟩ := h; exact ⟨c, by rw [h1]; exact hf c, h2⟩
/-- `∃ c, (match guessC … with | none => 나머지 | some v => v) = some c ∧ ok c` → `∃ c, guessC … = some (some c) ∧ ok c` -/
elab "fn_guess" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let .app (.app _ G) (.lam n dm b bi) := t | throwError "fn_guess 1"
  let .app (.app _ (.app (.app _ l) _)) q := b.consumeMData | throwError "fn_guess 2"
  let some d := l.find? (·.isAppOf ``guessC) | throwError "fn_guess 3"
  let f := Expr.lam `x (← inferType d) (l.replace fun e => if e == d then some (.bvar 0) else none) .default
  let hf := Expr.lam `c G (mkApp2 (.const ``Eq.refl [1]) (.app (.const ``Option [0]) G) (mkApp2 (.const ``Option.some [0]) G (.bvar 0))) .default
  let pre := mkApp5 (.const ``ex_ctx []) G d f (.lam n dm q bi) hf
  let .forallE _ a _ _ ← whnfCore (← inferType pre) | throwError "fn_guess 4"
  let h ← mkFreshExprSyntheticOpaqueMVar a.headBeta
  g.assign (.app pre h)
  replaceMainGoal [h.mvarId!]
theorem ex_ctx0 {G : Type} (d : Option (Option G)) (f : Option (Option G) → Option G) (ok : G → Prop) (h0 : d = none)
    (h : ∃ c, f none = some c ∧ ok c) : ∃ c, f d = some c ∧ ok c := by rw [h0]; exact h
/-- 앞 갈래의 `guessC …`가 `none`임을 받아 나머지로 넘어간다 -/
elab "fn_none " q:term : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let .app (.app _ G) (.lam n dm b bi) := t | throwError "fn_none 1"
  let .app (.app _ (.app (.app _ l) _)) q' := b.consumeMData | throwError "fn_none 2"
  let some d := l.find? (·.isAppOf ``guessC) | throwError "fn_none 3"
  let f := Expr.lam `x (← inferType d) (l.replace fun e => if e == d then some (.bvar 0) else none) .default
  let h0 ← Tactic.elabTermEnsuringType q (← mkEq d (← mkAppOptM ``Option.none #[← mkAppM ``Option #[G]]))
  let pre := mkApp5 (.const ``ex_ctx0 []) G d f (.lam n dm q' bi) h0
  let .forallE _ a _ _ ← whnfCore (← inferType pre) | throwError "fn_none 4"
  let (l, mk) ← fnLhs a
  let h ← mkFreshExprSyntheticOpaqueMVar (mk l.headBeta)
  g.assign (.app pre h)
  replaceMainGoal [h.mvarId!]
elab "fn_open" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, mk) ← fnLhs (← instantiateMVars (← g.getType))
  let l := (← unfoldDefinition? l).getD l
  let rec go (b : Expr) (fs : Array Expr) : TacticM MVarId := do
    match b with
    | .letE n t v b _ =>
      let t := t.instantiateRev fs; let v := v.instantiateRev fs
      withLetDecl n t v fun x => go b (fs.push x)
    | _ =>
      let t ← mkLetFVars (usedLetOnly := false) fs (mk (b.instantiateRev fs))
      let g ← g.replaceTargetDefEq t
      return (← g.introNP fs.size).2
  replaceMainGoal [← go l #[]]
partial def fnCore (l : Expr) : MetaM Expr := do
  let l ← withConfig (fun c => { c with zetaDelta := false }) (whnfCore l)
  if let .fvar x := l.getAppFn then
    if let some v ← x.getValue? then return ← fnCore (v.beta l.getAppArgs)
  return l
elab "fn_step" : tactic => withMainContext do
  let g ← getMainGoal
  let (l, mk) ← fnLhs (← instantiateMVars (← g.getType))
  replaceMainGoal [← g.replaceTargetDefEq (mk (← fnCore l))]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl]
  {v v1 v2 v3 : vec_ .V128} {M1 M2 : dim}

theorem vbitmaskop_tot {sh : ishape} (hsh : ishape.wf sh) (hi : IL («$lanetype» (match sh with | .«%» s => s))) :
    ∃ c, «$vbitmaskop_» sh v = some c ∧ num_.wf .I32 c := by
  rcases sh with ⟨⟨t, M⟩⟩
  have hM := shOk_of (ish_wf hsh); have hs := sh_ok hM
  obtain ⟨c, h1, h2⟩ := ivbitmaskop_tot (v := v) hi hM
  refine ⟨c, ?_, h2⟩
  rcases hi with e | e | e | e <;> (have e : t = _ := e; subst e; exact bind_ok (bind_ok hs h1) rfl)

theorem packs {t : lanetype} {M : dim} {ls : List (List (lane_ t))} (hM : ShOk t (dimv M)) (hl : ls.length = dimv M)
    (h : ∀ l ∈ ls, AllP (lane_.wf t) l) : ∃ rs, List.mapM (fun c : List (lane_ t) => (@shape.«%X%».ok? t M) >>= fun _ => «$inv_lanes_» (.«%X%» t M) c) («$setproduct_» (lane_ t) ls) = some rs ∧ AllP (vec_.wf .V128) rs := by
  obtain ⟨h1, h2⟩ := sp_ok h
  obtain ⟨rs, a1, a2, a3⟩ := mapM_tot (cs := «$setproduct_» (lane_ t) ls) (Q := vec_.wf .V128)
    (f := fun c : List (lane_ t) => (@shape.«%X%».ok? t M) >>= fun _ => «$inv_lanes_» (.«%X%» t M) c) h2 (fun c hc => by
      obtain ⟨r, r1, r2, -⟩ := inv_lanes_ok (t := t) (M := M) hM (cs := c) ⟨hc.1.trans hl, hc.2⟩
      exact ⟨r, bind_ok (sh_ok hM) r1, r2⟩)
  exact ⟨rs, a1, fun e => h1 (List.length_eq_zero_iff.mp (a2.symm.trans (by rw [e]; rfl))), a3⟩
elab "lhs_core" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "lhs_core"
  let l := (← unfoldDefinition? l).getD l
  let l ← whnfCore l
  replaceMainGoal [← g.replaceTargetDefEq (← mkEq l r)]
theorem guess_go {G : Type} {ok ok' : G → Prop} {f : G → Option (Option G)} {k : Option G} (h : ∃ c, guessC ok f = some (some c) ∧ ok' c) :
    ∃ c, (match guessC ok f with | none => k | some v => v) = some c ∧ ok' c := by
  obtain ⟨c, h1, h2⟩ := h; exact ⟨c, by rw [h1], h2⟩
macro "gsome " q:term : tactic => `(tactic| (split
                                             · rename_i h; exact absurd (h.symm.trans $q) (by simp)
                                             · rename_i h; exact Option.some.inj (h.symm.trans $q)))
macro "gnone " q:term : tactic => `(tactic| (split
                                             rotate_left
                                             · rename_i h; exact absurd (h.symm.trans $q) (by simp)))
theorem v0wf : vec_.wf .V128 (mkuN 128 0) := mkuN_wf

section
variable {t1 t2 : lanetype} {op : vcvtop__ (.«%X%» t1 M1) (.«%X%» t2 M2)}
/-- 레인 하나의 변환 (명세의 `mapM` 몸통) -/
noncomputable abbrev cvF (t1 t2 : lanetype) (M1 M2 : dim) (op : vcvtop__ (.«%X%» t1 M1) (.«%X%» t2 M2)) (c : lane_ t1) : Option (List (lane_ t2)) :=
  (@shape.«%X%».ok? t1 M1) >>= fun _ => (@shape.«%X%».ok? t2 M2) >>= fun _ => «$lcvtop__» (.«%X%» t1 M1) (.«%X%» t2 M2) op c
noncomputable abbrev cvI (t2 : lanetype) (M2 : dim) (c : List (lane_ t2)) : Option (vec_ .V128) :=
  (@shape.«%X%».ok? t2 M2) >>= fun _ => «$inv_lanes_» (.«%X%» t2 M2) c
theorem cv_half (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) (h : half) (hd : dimv M1 = 2 * dimv M2)
    (hf : ∀ c, lane_.wf t1 c → Tot (AllP (lane_.wf t2)) («$lcvtop__» (.«%X%» t1 M1) (.«%X%» t2 M2) op c)) :
    ∃ cs ls rs, listSlice («$lanes_» (.«%X%» t1 M1) v) («$half» h 0 (dimv M2)) (dimv M2) = some cs ∧
      List.mapM (cvF t1 t2 M1 M2 op) cs = some ls ∧
      List.mapM (cvI t2 M2) («$setproduct_» (lane_ t2) ls) = some rs ∧ AllP (vec_.wf .V128) rs := by
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have h0 := lanes_ok (t := t1) (M := M1) (v := v)
  obtain ⟨cs, a1, a2, a3⟩ := slice_ok (l := «$lanes_» (.«%X%» t1 M1) v) (i := «$half» h 0 (dimv M2)) (n := dimv M2) (by
    refine Nat.le_trans ?_ (Nat.le_of_eq h0.1.symm)
    cases h <;> simp only [«$half»] <;> omega)
  obtain ⟨ls, b1, b2, b3⟩ := mapM_tot (cs := cs) (P := lane_.wf t1) (Q := AllP (lane_.wf t2)) (f := cvF t1 t2 M1 M2 op)
    (fun c hc => h0.2 c (a3 c hc)) (fun c hc => by obtain ⟨r, r1, r2⟩ := hf c hc; exact ⟨r, bind_ok hs1 (bind_ok hs2 r1), r2⟩)
  obtain ⟨rs, c1, c2⟩ := packs h2 (b2.trans a2) b3
  exact ⟨cs, ls, rs, a1, b1, c1, c2⟩
theorem cv_zero (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) (hd : dimv M2 = 2 * dimv M1)
    (hz : Tot (lane_.wf t2) («$zero» t2))
    (hf : ∀ c, lane_.wf t1 c → Tot (AllP (lane_.wf t2)) («$lcvtop__» (.«%X%» t1 M1) (.«%X%» t2 M2) op c)) :
    ∃ z ls rs, «$zero» t2 = some z ∧ List.mapM (cvF t1 t2 M1 M2 op) («$lanes_» (.«%X%» t1 M1) v) = some ls ∧
      List.mapM (cvI t2 M2) («$setproduct_» (lane_ t2) (List.append ls (List.replicate (dimv M1) [z]))) = some rs ∧ AllP (vec_.wf .V128) rs := by
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have h0 := lanes_ok (t := t1) (M := M1) (v := v)
  obtain ⟨z, z1, z2⟩ := hz
  obtain ⟨ls, b1, b2, b3⟩ := mapM_tot (cs := «$lanes_» (.«%X%» t1 M1) v) (P := lane_.wf t1) (Q := AllP (lane_.wf t2)) (f := cvF t1 t2 M1 M2 op)
    h0.2 (fun c hc => by obtain ⟨r, r1, r2⟩ := hf c hc; exact ⟨r, bind_ok hs1 (bind_ok hs2 r1), r2⟩)
  obtain ⟨rs, c1, c2⟩ := packs (M := M2) (ls := List.append ls (List.replicate (dimv M1) [z])) h2
    (List.length_append.trans ((congr (congrArg HAdd.hAdd (b2.trans h0.1)) List.length_replicate).trans (by omega)))
    (fun l hl => (List.mem_append.mp hl).elim (b3 l) (fun h => (List.eq_of_mem_replicate h) ▸ .one z2))
  exact ⟨z, ls, rs, z1, b1, c1, c2⟩
theorem cv_plain (h1 : ShOk t1 (dimv M1)) (h2 : ShOk t2 (dimv M2)) (hd : dimv M1 = dimv M2)
    (hf : ∀ c, lane_.wf t1 c → Tot (AllP (lane_.wf t2)) («$lcvtop__» (.«%X%» t1 M1) (.«%X%» t2 M2) op c)) :
    ∃ ls rs, List.mapM (cvF t1 t2 M1 M2 op) («$lanes_» (.«%X%» t1 M1) v) = some ls ∧
      List.mapM (cvI t2 M2) («$setproduct_» (lane_ t2) ls) = some rs ∧ AllP (vec_.wf .V128) rs := by
  have hs1 := sh_ok h1; have hs2 := sh_ok h2
  have h0 := lanes_ok (t := t1) (M := M1) (v := v)
  obtain ⟨ls, b1, b2, b3⟩ := mapM_tot (cs := «$lanes_» (.«%X%» t1 M1) v) (P := lane_.wf t1) (Q := AllP (lane_.wf t2)) (f := cvF t1 t2 M1 M2 op)
    h0.2 (fun c hc => by obtain ⟨r, r1, r2⟩ := hf c hc; exact ⟨r, bind_ok hs1 (bind_ok hs2 r1), r2⟩)
  obtain ⟨rs, c1, c2⟩ := packs h2 (b2.trans (h0.1.trans hd)) b3
  exact ⟨ls, rs, b1, c1, c2⟩
end
end
end Jeongbon.Rules
