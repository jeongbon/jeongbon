import Jeongbon.Lib.World

/-!
# 메모리의 단어 배열 `wds` (무신뢰, design.md 단계 6)

`wds S m p n`: 주소 `p`부터 4바이트 단어 `n`개를 읽은 목록. 술어가 아니라 함수로 두어, 쓰기 뒤의 배열을
`sld32`처럼 다시 쓰기만으로 계산한다(`wpe_ld`): 안에 쓰면 `List.set`, 밖에 쓰면 그대로.
호출 너머로는 `Eff.wds`(틀)와 `Copied.wds`(복사)로 옮긴다. 원소가 여러 단어이면 단어로 편 목록으로 본다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

def wds (S : store) (m : moduleinst) (p n : Nat) : List Nat := (List.range n).map fun i => sld32 S m x0 (p + 4 * i)

variable {m : moduleinst} {S S' : store} {P : Nat → Prop} {p n : Nat}

@[simp] theorem wds_length : (wds S m p n).length = n := by simp [wds]
@[simp] theorem wds_zero : wds S m p 0 = [] := rfl

theorem wds_get {i : Nat} (h : i < n) : (wds S m p n)[i]? = some (sld32 S m x0 (p + 4 * i)) := by simp [wds, h]

@[wpe_ld] theorem wds_getD {i : Nat} (h : i < n) : (wds S m p n).getD i 0 = sld32 S m x0 (p + 4 * i) := by
  simp [List.getD, wds_get h]

@[wpe_ld] theorem wds_getD_out {i : Nat} (h : n ≤ i) : (wds S m p n).getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none (l := wds S m p n) (i := i) (by simpa using h)]

theorem wds_congr {q : Nat} (h : ∀ i, i < n → sld32 S' m x0 (p + 4 * i) = sld32 S m x0 (q + 4 * i)) :
    wds S' m p n = wds S m q n := List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- 원소가 하나 이상임이 보이면 끝 원소를 드러낸다 -/
theorem wds_succ : wds S m p (n + 1) = wds S m p n ++ [sld32 S m x0 (p + 4 * n)] := by
  simp [wds, List.range_succ]

/-- 길이가 `n + k`이면 마지막 칸을 떼어 낸다. 길이가 수 하나(`16`)인 배열은 통째로 둔다. -/
simproc_decl wdsSucc (wds _ _ _ (_ + _)) := fun e => do
  let l := e.appArg!
  unless l.isAppOfArity ``HAdd.hAdd 6 do return .continue
  let some (k + 1) := l.appArg!.nat? | return .continue
  let b := l.appFn!.appArg!
  if b.nat?.isSome then return .continue
  let n ← if k == 0 then pure b else Lean.Meta.mkAppM ``HAdd.hAdd #[b, Lean.mkNatLit k]
  let (ms, bis, ty) ← Lean.Meta.forallMetaTelescope (← Lean.Meta.inferType (← Lean.Meta.mkConstWithFreshMVarLevels ``wds_succ))
  let some (_, lhs, r) := ty.eq? | return .continue
  unless ← Lean.Meta.isDefEq lhs (e.appFn!.app (← Lean.Meta.mkAppM ``HAdd.hAdd #[n, Lean.mkNatLit 1])) do return .continue
  for (x, b) in ms.zip bis do
    if b.isInstImplicit && !(← x.mvarId!.isAssigned) then x.mvarId!.assign (← Lean.Meta.synthInstance (← Lean.Meta.inferType x))
  let r ← Lean.instantiateMVars r
  let pf ← Lean.instantiateMVars (Lean.mkAppN (← Lean.Meta.mkConstWithFreshMVarLevels ``wds_succ) ms)
  return .visit { expr := r, proof? := ← Lean.Meta.mkExpectedTypeHint pf (← Lean.Meta.mkEq e r) }
attribute [wpe_ld_proc ↓] wdsSucc

theorem wds_lt {ls : List (Option val)} (hz : state.wf (.«%;%» S ⟨ls, m⟩)) {v : Nat} (h : v ∈ wds S m p n) : v < 2 ^ 32 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; exact sld32_lt _ _ hz

/-- 모두 32비트 값 -/
def Small (l : List Nat) : Prop := ∀ v ∈ l, v < 2 ^ 32

theorem wds_small {ls : List (Option val)} (hz : state.wf (.«%;%» S ⟨ls, m⟩)) : Small (wds S m p n) := fun _ h => wds_lt hz h

/-- 앞부분 -/
theorem wds_take {k : Nat} (h : k ≤ n) : (wds S m p n).take k = wds S m p k := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < k
  · rw [List.getElem?_take_of_lt hi, wds_get (by omega), wds_get hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

@[wpe_ld] theorem wds_sgSet (m' : moduleinst) (x : idx) (v : val) : wds (sgSet S m' x v) m p n = wds S m p n :=
  wds_congr fun _ _ => sld32_sgSet ..

/-- 배열 밖에 쓰기 -/
@[wpe_ld] theorem wds_set_out {ea : Nat} {bs : List byte} (hb : ea + bs.length ≤ mlen S m)
    (h : p + 4 * n ≤ ea ∨ ea + bs.length ≤ p) : wds (smemSet S m x0 ea bs) m p n = wds S m p n :=
  wds_congr fun i hi => by
    exact sld32_set_disj hb (by omega)

/-- 배열 안의 단어 하나를 쓰기 -/
@[wpe_ld] theorem wds_set_in {ea v : Nat} (hb : ea + 4 ≤ mlen S m) (h1 : p ≤ ea) (h2 : ea + 4 ≤ p + 4 * n)
    (h3 : (ea - p) % 4 = 0) (hv : v < 2 ^ 32) :
    wds (smemSet S m x0 ea (leb 4 v)) m p n = (wds S m p n).set ((ea - p) / 4) v := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < n
  · rw [wds_get hi, List.getElem?_set]
    by_cases he : (ea - p) / 4 = i
    · rw [if_pos he, if_pos (by simp; omega), show p + 4 * i = ea by omega, sld32_set_same hv hb]
    · rw [if_neg he, wds_get hi, sld32_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- 배열의 `j`번 단어를 쓰기 (주소의 겉모양과 무관) -/
theorem wds_set_at {ea j v : Nat} (he : ea = p + 4 * j) (hj : j < n) (hb : p + 4 * n ≤ mlen S m) (hv : v < 2 ^ 32) :
    wds (smemSet S m x0 ea (leb 4 v)) m p n = (wds S m p n).set j v := by
  rw [wds_set_in (by omega) (by omega) (by omega) (by omega) hv, show (ea - p) / 4 = j by omega]

/-- 찾은 자리 `j`에 쓰기: `j`가 단어 번호 `i`와 같음은 따로 보인다 -/
theorem wds_set_ix {ea j v : Nat} (i : Nat) (he : ea = p + 4 * i) (hi : i < n) (hb : p + 4 * n ≤ mlen S m) (hv : v < 2 ^ 32) (hj : i = j) :
    wds (smemSet S m x0 ea (leb 4 v)) m p n = (wds S m p n).set j v := by rw [wds_set_at he hi hb hv, hj]
/-- 못 찾았으면 쓴 것이 없다 -/
theorem wds_set_end {l : List Nat} {j v : Nat} (hl : l = wds S m p n) (hj : n = j) : l = (wds S m p n).set j v := by
  rw [hl, List.set_eq_of_length_le (by simp; omega)]

/-- 배열의 `i`번 단어를 읽기 (주소의 겉모양과 무관) -/
theorem wds_at {ea i : Nat} (he : ea = p + 4 * i) (h : i < n) : (wds S m p n)[i]? = some (sld32 S m x0 ea) := by
  rw [he]; exact wds_get h

theorem Eff.wds (h : Eff m S S' P) (hl : p + 4 * n ≤ mlen S m) (hp : ∀ i, i < 4 * n → P (p + i)) :
    wds S' m p n = wds S m p n :=
  wds_congr fun i hi => h.ld _ (by omega) fun j hj => by rw [Nat.add_assoc]; exact hp _ (by omega)

theorem Copied.wds {q k : Nat} (h : Copied m S S' p q k) (hl : 4 * n ≤ k) : wds S' m p n = wds S m q n :=
  wds_congr fun i hi => h.ld _ (by omega)

/-- 배열의 합 -/
def wsum (S : store) (m : moduleinst) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wsum S m p n + sld32 S m x0 (p + 4 * n)

theorem wsum_eq : ∀ n, wsum S m p n = (wds S m p n).sum
  | 0 => rfl
  | n + 1 => by rw [wsum, wds_succ, List.sum_append, wsum_eq n]; simp

theorem app_congr {a a' b b' : List Nat} (h : a = a') (h' : b = b') : a ++ b = a' ++ b' := by rw [h, h']

end

section
open Lean Meta Elab Tactic

/-- 목표에 나오는 `f S …` 꼴의 (묶인 변수 없는) 식들 -/
partial def termsOf (f : Name) (arity : Nat) (e : Expr) : Array Expr := go e #[]
where
  go (s : Expr) (a : Array Expr) : Array Expr :=
    let a := if s.isAppOfArity f arity && !s.hasLooseBVars && !a.contains s then a.push s else a
    match s with
    | .app g x => go x (go g a)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t a)
    | .mdata _ b => go b a
    | _ => a

/-- 메모리 한 칸의 읽기: 단어 `sld32 S m x a`와 바이트 `sld 1 S m x a`. 둘 다 마지막 인자가 주소이다. -/
def isLd (e : Expr) : Bool := e.isAppOfArity ``sld32 4 || (e.isAppOfArity ``sld 5 && ((e.getArg! 0).nat? == some 1 || (e.getArg! 0).rawNatLit? == some 1))
/-- 읽은 저장소 -/
def ldStore (e : Expr) : Expr := if e.isAppOfArity ``sld 5 then e.getArg! 1 else e.getArg! 0
/-- 한 칸의 바이트 수 -/
def ldSize (e : Expr) : Nat := if e.isAppOfArity ``sld 5 then 1 else 4
/-- 식 안의 읽기들 -/
def ldTerms (e : Expr) : Array Expr := termsOf ``sld32 4 e ++ (termsOf ``sld 5 e).filter isLd

/-- 틀: 호출 뒤 저장소의 읽기(`sld32`·`wds`)를, 그 호출이 건드리지 않은 자리면 호출 앞의 읽기로 고쳐 쓴다.
그런 다음 셈이 같은 주소를 한 모양으로 맞춘다. 바뀐 것이 없으면 실패한다. -/
elab "wpe_frame" : tactic => do
  unless (← withMainContext do whnfR (← instantiateMVars (← getMainTarget))).isAppOfArity ``Eq 3 do throwError "wpe_frame: 등식이 아니다"
  let mut any := false
  let effs ← withMainContext do
    return (← (← getLCtx).foldlM (init := #[]) fun a d => do
      if !d.isImplementationDetail && (← instantiateMVars d.type).isAppOf ``Eff then return a.push d.fvarId else return a).reverse
  for h in effs do
    let ts ← withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      let ea := (← instantiateMVars (← h.getType)).getAppArgs
      return ((ldTerms t).map (·, true) ++ (termsOf ``wds 4 t).map (·, false)).filter fun (x, one) => ea.contains (if one then ldStore x else x.getArg! 0)
    for (x, one) in ts do
      let saved ← saveState
      try
        withMainContext do
          let hs ← Term.exprToSyntax (mkFVar h)
          let xs ← Term.exprToSyntax x
          if one && ldSize x == 1 then evalTactic (← `(tactic| rw [show $xs = _ from Eff.ldk $hs _ _ (by wpe_mrng) (by wpe_addr)]))
          else if one then evalTactic (← `(tactic| rw [show $xs = _ from Eff.ld $hs _ (by wpe_mrng) (by wpe_addr)]))
          else evalTactic (← `(tactic| rw [show $xs = _ from Eff.wds $hs (by wpe_mrng) (by wpe_addr)]))
        any := true
      catch _ => restoreState saved
      if (← getUnsolvedGoals).isEmpty then return
  let ts ← withMainContext do return ldTerms (← instantiateMVars (← getMainTarget))
  for i in [0:ts.size] do
    for j in [i+1:ts.size] do
      let (x, y) := (ts[i]!, ts[j]!)
      unless x.appFn! == y.appFn! do continue
      let saved ← saveState
      try
        withMainContext do
          let xs ← Term.exprToSyntax x.appArg!
          let ys ← Term.exprToSyntax y.appArg!
          evalTactic (← `(tactic| rw [show $ys = $xs from by wpe_omega]))
        any := true
      catch _ => restoreState saved
      if (← getUnsolvedGoals).isEmpty then return
  unless any do throwError "wpe_frame: 바뀐 것이 없다"
end

macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (wpe_frame; try first | wpe_omega | (wpe_congr; done)))

/-- `wds S' … = wds S …` 목표: 이어 붙인 조각을 나누고, 복사나 틀로 옮긴다 -/
syntax "wpe_wds" : tactic
macro_rules
  | `(tactic| wpe_wds) => `(tactic| first
      | wpe_rfl
      | (with_reducible assumption)
      | (simp only [wds_zero, List.range_zero]; done)
      | (with_reducible apply app_congr; (focus wpe_wds); wpe_wds)
      | exact Copied.wds (by assumption) (by wpe_rng)
      | exact (Copied.wds (by assumption) (by wpe_rng)).trans (by assumption)
      | (with_reducible apply Eff.wds; (with_reducible assumption); wpe_mrng; wpe_addr))
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (wpe_wds))

end Jeongbon.Lib
