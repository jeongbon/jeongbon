import Jeongbon.Lib.Vec
import Jeongbon.Lib.Txt

/-!
# 배열을 한 칸씩 다루는 반복문의 사실 (무신뢰, design.md 8.13)

반복문이 `[p, …)`의 앞 `e`칸을 처리했다는 말을 칸마다 적는다: `∀ j < e, 읽은 값 = F.getD j 0`.
`F`는 사후조건이 말하는 목록 전체이다. 나머지는 `Eff`가 처음 그대로라고 말한다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {S X : store} {m : moduleinst} {p n : Nat}

/-- 앞 `e`칸의 단어가 `F`의 앞 `e`개 -/
@[irreducible] def Upto (X : store) (m : moduleinst) (p : Nat) (F : List Nat) (e : Nat) : Prop := ∀ j, j < e → sld32 X m x0 (p + 4 * j) = F.getD j 0

theorem upto_def {F : List Nat} {e : Nat} : Upto X m p F e ↔ ∀ j, j < e → sld32 X m x0 (p + 4 * j) = F.getD j 0 := by unfold Upto; exact Iff.rfl

theorem wds_of {F : List Nat} {e : Nat} (h : Upto X m p F e) (h1 : n ≤ e) (h2 : F.length = n) : wds X m p n = F := by
  rw [upto_def] at h
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · rw [wds_get hj, h j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-! ### `getD`를 안으로 -/

theorem getD_map {f : Nat → Nat} {l : List Nat} {j : Nat} (h : j < l.length) : (l.map f).getD j 0 = f (l.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
theorem getD_zipWith {f : Nat → Nat → Nat} {l r : List Nat} {j : Nat} (h : j < l.length) (h1 : j < r.length) : (List.zipWith f l r).getD j 0 = f (l.getD j 0) (r.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h1]
theorem getD_replicate {v j : Nat} (h : j < n) : (List.replicate n v).getD j 0 = v := by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]
theorem getD_range {j : Nat} (h : j < n) : (List.range n).getD j 0 = j := by simp [List.getD_eq_getElem?_getD, List.getElem?_range h]
theorem getD_reverse {l : List Nat} {j : Nat} (h : j < l.length) : l.reverse.getD j 0 = l.getD (l.length - 1 - j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_reverse h]
theorem getD_take {l : List Nat} {j k : Nat} (h : j < k) : (l.take k).getD j 0 = l.getD j 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem getD_drop {l : List Nat} {j k : Nat} : (l.drop k).getD j 0 = l.getD (k + j) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_wds {j : Nat} (h : j < n) : (wds S m p n).getD j 0 = sld32 S m x0 (p + 4 * j) := wds_getD h

theorem Eff.ldg {P : Nat → Prop} (h : Eff m S X P) (e : Nat) (hl : e + 4 ≤ mlen S m) (hp : ∀ a, e ≤ a → a < e + 4 → P a) : sld32 X m x0 e = sld32 S m x0 e :=
  h.ld e hl fun j hj => hp _ (by omega) (by omega)

/-- 쓰기 하나 너머의 단어: 그 자리이거나 아예 떨어져 있다 -/
theorem ld_set_cases {a ea v r : Nat} (hb : ea + 4 ≤ mlen X m) (al : a = ea ∨ a + 4 ≤ ea ∨ ea + 4 ≤ a) (hv : v < 2 ^ 32)
    (h1 : a = ea → v = r) (h2 : a + 4 ≤ ea ∨ ea + 4 ≤ a → sld32 X m x0 a = r) :
    sld32 (smemSet X m x0 ea (leb 4 v)) m x0 a = r := by
  rcases al with h | h
  · rw [h, sld32_set_same hv hb]; exact h1 h
  · rw [sld32_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; exact h)]; exact h2 h

theorem mod_cases {x M B : Nat} (h : x < B) (hB : B = M + M) : (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M = x - M) := by
  subst hB
  by_cases h1 : x < M
  · exact .inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · exact .inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩

theorem findIdx_eq {l : List Nat} {f : Nat → Bool} {e : Nat} (h : ∀ j, j < e → f (l.getD j 0) = false) (h1 : e ≤ l.length)
    (h2 : e = l.length ∨ f (l.getD e 0) = true) : e = l.findIdx f := by
  symm
  rcases h2 with h2 | h2
  · subst h2
    apply List.findIdx_eq_length.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  · by_cases he : e < l.length
    · rw [List.findIdx_eq he]
      refine ⟨?_, fun j hj => ?_⟩
      · rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he] at h2
      · have := h j hj
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    · have : e = l.length := by omega
      subst this
      apply List.findIdx_eq_length.mpr
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := h j hj
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this

theorem getD_app_left {l r : List Nat} {j : Nat} (h : j < l.length) : (l ++ r).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_right {l r : List Nat} {j : Nat} (h : l.length ≤ j) : (l ++ r).getD j 0 = r.getD (j - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
theorem getD_one {v j : Nat} (h : j = 0) : [v].getD j 0 = v := by subst h; rfl

/-- 두 배열이 같으면 칸마다 같다 -/
theorem wds_at_eq {p' i : Nat} (h : wds S m p n = wds X m p' n) (hi : i < n) : sld32 S m x0 (p + 4 * i) = sld32 X m x0 (p' + 4 * i) := by
  have := congrArg (fun l => l[i]?) h
  simp only [wds_get hi] at this; exact Option.some.inj this

/-- 배열을 옮긴 뒤의 단어 배열 -/
theorem wds_copy {q k : Nat} (h1 : 4 * n ≤ k) (h2 : q + k ≤ mlen S m) (h3 : p + k ≤ mlen X m) (e : smbytes X m x0 = smbytes S m x0) :
    wds (smemSet X m x0 p (((smbytes S m x0).drop q).take k)) m p n = wds S m q n := by
  refine wds_congr fun i hi => ?_
  have hc : Copied m S (smemSet X m x0 p (((smbytes S m x0).drop q).take k)) p q k := by
    intro j hj
    have hl : (((smbytes S m x0).drop q).take k).length = k := by rw [List.length_take, List.length_drop]; omega
    rw [get_set _ _ (by omega) _ (by omega), window_get, if_pos hj]
  exact hc.ld _ (by omega)

theorem take_len {α : Type} {l : List α} {k : Nat} (h : l.length ≤ k) : l.take k = l := List.take_of_length_le h


/-! ### 바이트 배열: 같은 사실을 한 칸 1바이트로 -/

/-- 앞 `e`칸의 바이트가 `F`의 앞 `e`개 -/
@[irreducible] def UptoB (X : store) (m : moduleinst) (p : Nat) (F : List Nat) (e : Nat) : Prop := ∀ j, j < e → sld 1 X m x0 (p + j) = F.getD j 0

theorem uptoB_def {F : List Nat} {e : Nat} : UptoB X m p F e ↔ ∀ j, j < e → sld 1 X m x0 (p + j) = F.getD j 0 := by unfold UptoB; exact Iff.rfl

theorem txt_of {F : List Nat} {e : Nat} (h : UptoB X m p F e) (h1 : n ≤ e) (h2 : F.length = n) : txt X m p n = F := by
  rw [uptoB_def] at h
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · rw [txt_get hj, h j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem txt_extB {F : List Nat} (h2 : F.length = n) (h : UptoB X m p F n) : txt X m p n = F := txt_of h (Nat.le_refl _) h2

theorem getD_txt {j : Nat} (h : j < n) : (txt S m p n).getD j 0 = sld 1 S m x0 (p + j) := by simp [List.getD, txt_get h]

theorem txt_take {k : Nat} (h : k ≤ n) : (txt S m p n).take k = txt S m p k := by
  have := txt_part (s := S) (m := m) (p := p) (n := n) (k := 0) (l := k) (by omega)
  simpa using this.symm

theorem txt_snoc : txt S m p (n + 1) = txt S m p n ++ [sld 1 S m x0 (p + n)] := by
  rw [txt_app]; rfl

theorem Eff.ldgB {P : Nat → Prop} (h : Eff m S X P) (e : Nat) (hl : e + 1 ≤ mlen S m) (hp : ∀ a, e ≤ a → a < e + 1 → P a) : sld 1 X m x0 e = sld 1 S m x0 e :=
  h.ldk 1 e hl fun j hj => hp _ (by omega) (by omega)

/-- 바이트 쓰기 하나 너머의 바이트 -/
theorem byte_set_cases {a ea v r : Nat} (hb : ea + 1 ≤ mlen X m) (h1 : a = ea → v % 256 = r) (h2 : a ≠ ea → sld 1 X m x0 a = r) :
    sld 1 (smemSet X m x0 ea (leb 1 v)) m x0 a = r := by
  by_cases h : a = ea
  · exact byte_one h hb (h1 h)
  · exact (sld_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; omega)).trans (h2 h)

/-- 단어 쓰기 너머의 바이트 -/
theorem byte_set_out {a ea k v r : Nat} (hb : ea + k ≤ mlen X m) (hd : a < ea ∨ ea + k ≤ a) (h2 : sld 1 X m x0 a = r) :
    sld 1 (smemSet X m x0 ea (leb k v)) m x0 a = r :=
  (sld_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; omega)).trans h2

theorem txt_at_eq {p' i : Nat} (h : txt S m p n = txt X m p' n) (hi : i < n) : sld 1 S m x0 (p + i) = sld 1 X m x0 (p' + i) := by
  have := congrArg (fun l => l[i]?) h
  simp only [txt_get hi] at this; exact Option.some.inj this

theorem txt_congr' {q : Nat} (h : ∀ i, i < n → sld 1 X m x0 (p + i) = sld 1 S m x0 (q + i)) : txt X m p n = txt S m q n := txt_ext h

end

/-- 길이가 `n + k`이면 마지막 바이트를 떼어 낸다 -/
simproc_decl txtSucc (txt _ _ _ (_ + _)) := fun e => do
  let l := e.appArg!
  unless l.isAppOfArity ``HAdd.hAdd 6 do return .continue
  let some (k + 1) := l.appArg!.nat? | return .continue
  let b := l.appFn!.appArg!
  if b.nat?.isSome then return .continue
  let n ← if k == 0 then pure b else Lean.Meta.mkAppM ``HAdd.hAdd #[b, Lean.mkNatLit k]
  let as := e.getAppArgs
  let pf ← Lean.Meta.mkAppOptM ``txt_snoc #[as[0]!, as[1]!, as[2]!, n]
  let some (_, _, r) := (← Lean.Meta.inferType pf).eq? | return .continue
  return .visit { expr := r, proof? := ← Lean.Meta.mkExpectedTypeHint pf (← Lean.Meta.mkEq e r) }


open Lean Elab Tactic in
/-- 실패를 기록만 하고 넘어가지 않는 실행 (`by omega`가 실패하면 예외가 된다) -/
def evalTacStr (s : Syntax) : TacticM Unit := Tactic.withoutRecover (evalTactic s)

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 구간이 법의 배수 하나를 걸치는 나머지(음수에서 0으로 올라오는 카운터)를 두 경우로 나눈다 -/
elab "arr_mods" : tactic => do
  let mut go := true
  let mut n := 0
  while go && n < 4 do
    go := false; n := n + 1
    let gs ← getGoals
    let mut out := []
    for g in gs do
      setGoals [g]
      let r ← withMainContext do
        let fs ← scanFacts
        let mut ms ← collectMods (← instantiateMVars (← getMainTarget)) #[]
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          unless ← Meta.isProp d.type do continue
          let t ← instantiateMVars d.type
          if t.isForall then continue
          ms ← collectMods t ms
        for (e, M) in ms do
          let iv ← ivOf fs (e.appFn!.appArg!)
          let some h := iv.hi | continue
          if M ≤ 2 * iv.lo && iv.lo < M && M ≤ h && h < 2 * M then return some (e, iv.deps)
        return none
      match r with
      | none => out := out ++ (← getGoals)
      | some (e, deps) =>
        go := true
        let (g1, g2) ← g.withContext do
          let x := e.appFn!.appArg!
          let M := e.appArg!
          let some c ← litOf? M | throwError "arr_mods"
          let hb ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[x, mkNatLit (2 * c)])
          -- 근거 가정만 남긴다: `t % 2^32 = 0` 꼴의 가정이 있으면 `omega`가 큰 수를 끝없이 편다
          let mut gb := hb.mvarId!
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            unless ← Meta.isProp d.type do continue
            unless deps.contains d.fvarId do gb ← gb.tryClear d.fvarId
          setGoals [gb]
          evalTacStr (← `(tactic| wpe_omega))
          let hM ← mkDecideProof (← mkEq (mkNatLit (2 * c)) (← mkAppM ``HAdd.hAdd #[M, M]))
          let pf ← mkAppM ``mod_cases #[← instantiateMVars hb, hM]
          let ty := mkApp2 (mkConst ``Or) (mkApp2 (mkConst ``And) (← mkAppM ``LT.lt #[x, M]) (← mkEq e x))
            (mkApp2 (mkConst ``And) (← mkAppM ``LE.le #[M, x]) (← mkEq e (← mkAppM ``HSub.hSub #[x, M])))
          let tgt ← g.getType
          let k1 ← mkFreshExprSyntheticOpaqueMVar (← mkArrow ty.appFn!.appArg! tgt)
          let k2 ← mkFreshExprSyntheticOpaqueMVar (← mkArrow ty.appArg! tgt)
          g.assign (mkApp6 (mkConst ``Or.elim) ty.appFn!.appArg! ty.appArg! tgt pf k1 k2)
          return (k1.mvarId!, k2.mvarId!)
        setGoals [g1, g2]
        evalTacStr (← `(tactic| all_goals (intro _mc; have _me := And.right _mc; have _mb := And.left _mc; clear _mc; simp only [_me] at *; clear _me)))
        out := out ++ (← getGoals)
    setGoals out

/-- 비트 마스크를 나머지와 내림으로 (`&&&`가 없으면 하는 일이 없다) -/
elab "arr_masks" : tactic => do
  try Jeongbon.Elab.maskStep catch _ => pure ()

/-- 주소·범위 부수 조건 -/
macro "arr_side" : tactic => `(tactic| first
  | wpe_omega
  | ((simp only [List.length_map, List.length_zipWith, List.length_replicate, List.length_range, List.length_reverse,
        List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, wds_length, txt_len, Nat.min_def])
     all_goals ((repeat' split) <;> wpe_omega))
  | wpe_mrng
  -- 마지막 갈래에서는 `all_goals`가 실패를 기록만 하고 넘어간다: 실패가 실패로 남게 한다
  | fail "arr_side")

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 목표의 읽기 주소를 가정이나 목표의 다른 읽기 주소와 겉모양까지 맞춘다. 일차식으로 같은 것만 `omega`로 확인한다. -/
elab "arr_unify" : tactic => do
  let ts ← withMainContext do return ldTerms (← instantiateMVars (← getMainTarget))
  let hs ← withMainContext do
    let mut acc : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← Meta.isProp d.type do continue
      let t ← instantiateMVars d.type
      if t.isForall && !t.isArrow then continue
      for x in ldTerms t do unless acc.contains x do acc := acc.push x
    return acc
  let mut all := hs
  for x in ts do
    if hs.contains x then continue
    let mut hit := false
    for y in all do
      if hit then break
      unless x.appFn! == y.appFn! do continue
      if x == y then continue
      let d ← withMainContext do return (← linOf x.appArg!).add ((← linOf y.appArg!).scale (-1))
      unless d.terms.isEmpty && d.c == 0 do continue
      let saved ← saveState
      try
        withMainContext do
          let xs ← Term.exprToSyntax x.appArg!
          let ys ← Term.exprToSyntax y.appArg!
          evalTacStr (← `(tactic| rw [show $xs = $ys from by wpe_omega]))
        hit := true
      catch _ => restoreState saved
    unless hit do all := all.push x
    if (← getUnsolvedGoals).isEmpty then return

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 칸 번호 `j`의 등식 `p + 4*j = ea`를 `j = …`로 풀어 대입한다. 가정은 이름의 뿌리로 찾는다: 다른 매크로(`arr_peel`)가 들인 이름은 위생 규칙 때문에 그대로는 보이지 않는다. -/
elab "arr_substj " h:ident j:ident : tactic => withMainContext do
  let nm := h.getId.eraseMacroScopes
  let some d := (← getLCtx).decls.toArray.reverse.findSome? fun d? => d?.bind fun d => if d.userName.eraseMacroScopes == nm then some d else none | throwError "arr_substj"
  let some dj := (← getLCtx).findFromUserName? j.getId | throwError "arr_substj"
  let some (_, a, b) := (← instantiateMVars d.type).eq? | throwError "arr_substj"
  let l := (← linOf b).add ((← linOf a).scale (-1))
  let k := l.coeff (mkFVar dj.fvarId)
  if k == 0 then throwError "arr_substj"
  let r : Lin := { l with terms := l.terms.filter (·.1 != mkFVar dj.fvarId) }
  let r := r.scale (if k < 0 then 1 else -1)
  unless r.terms.all (·.2 % k == 0) && r.c % k == 0 do throwError "arr_substj"
  let r : Lin := { terms := r.terms.map fun (e, c) => (e, c / k.natAbs), c := r.c / k.natAbs }
  unless r.terms.all (·.2 > 0) && r.c ≥ 0 do throwError "arr_substj"
  let mut e : Option Expr := none
  for (x, c) in r.terms do
    let t ← Jeongbon.Elab.mkMul (mkNatLit c.toNat) x
    e := some (← match e with | none => pure t | some y => Meta.mkAppM ``HAdd.hAdd #[y, t])
  let v ← match e with
    | none => pure (mkNatLit r.c.toNat)
    | some y => Jeongbon.Elab.mkAdd y (mkNatLit r.c.toNat)
  let es ← Term.exprToSyntax v
  evalTacStr (← `(tactic| (have _hsj : $j = $es := by wpe_omega
                           subst _hsj)))

/-- 목록 셈의 한 걸음: 뒤에 붙은 칸들을 밖으로 -/
macro "arr_step" : tactic => `(tactic| simp (disch := arr_side) only [Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.zero_mod, Nat.zero_div,
  List.take_zero, wds_take, take_len, wds_length, wdsSucc, wds_zero, wds_sgSet, wds_set_out, txt_take, txt_len, txtSucc, txt_zero, txt_sgSet, txt_set, List.nil_append, List.append_nil,
  List.sum_append, List.sum_cons, List.sum_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_append, List.countP_cons, List.countP_nil,
  List.filter_append, List.filter_cons, List.filter_nil, List.length_append, List.length_cons, List.length_nil, List.map_append, List.map_cons, List.map_nil,
  List.all_append, List.all_cons, List.all_nil, List.any_append, List.any_cons, List.any_nil,
  Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.max_zero, Nat.zero_max,
  beq_iff_eq, decide_eq_true_eq, b01, eq_self, ↓reduceIte, wpe_ld])

open Lean Meta Elab Tactic in
/-- 세거나 고른 수는 목록의 길이를 넘지 않는다 -/
elab "arr_lens" : tactic => do
  let t ← withMainContext do instantiateMVars (← getMainTarget)
  let mut pfs := #[]
  for e in termsOf ``List.countP 3 t do pfs := pfs.push (← withMainContext do mkAppOptM ``List.countP_le_length #[none, e.getArg! 1, e.getArg! 2])
  for e in termsOf ``List.filter 3 t do pfs := pfs.push (← withMainContext do mkAppM ``List.length_filter_le #[e.getArg! 1, e.getArg! 2])
  for pf in pfs do
    let g ← getMainGoal
    let ty ← g.withContext do inferType pf
    let (_, g) ← (← g.assert `_ln ty pf).intro `_ln
    replaceMainGoal [g]
    evalTacStr (← `(tactic| (try simp only [wds_length, txt_len, List.length_take, List.length_drop] at $(mkIdent `_ln):ident)))

/-- 갈래에서 정해진 조건식을 푼다 -/
macro "arr_cond" : tactic => `(tactic| simp (disch := first | with_reducible assumption | wpe_omega) only [decide_eq_true_eq, ite_eq_left, ite_eq_right,
  List.append_nil, List.nil_append, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero])

open Lean Meta Elab Tactic in
/-- 바뀐 메모리의 읽기를 틀(`Eff`)을 따라 처음 메모리의 읽기로 되돌린다: 가정과 목표 모두. 목록의 앞부분도 한 모양으로 적는다. -/
elab "arr_base" : tactic => do
  let effs ← withMainContext do
    return (← (← getLCtx).foldlM (init := #[]) fun a d => do
      if d.isImplementationDetail then return a
      let t ← instantiateMVars d.type
      return if t.isAppOf ``Eff && t.appFn!.appArg!.isFVar then a.push (d.fvarId, t.appFn!.appArg!) else a)
  if effs.isEmpty then return
  let isT (t : Expr) : Bool := (t.find? (·.isAppOf ``List.filter)).isSome
  let (lds, flt) ← withMainContext do
    let mut acc : Array Expr := #[]
    let mut flt := isT (← instantiateMVars (← getMainTarget))
    let mut tys := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← Meta.isProp d.type do continue
      let t ← instantiateMVars d.type
      if isT t then flt := true
      if t.isForall && !t.isArrow then continue
      tys := tys.push t
    for t in tys do
      for x in ldTerms t do unless acc.contains x || x.hasLooseBVars do acc := acc.push x
    return (acc, flt)
  unless flt do return
  let mut eqs : Array (TSyntax `ident) := #[]
  for x in lds do
    let some (h, _) := effs.find? (·.2 == ldStore x) | continue
    let saved ← saveState
    let nm := mkIdent (← mkFreshUserName `_be)
    try
      withMainContext do
        let hs ← Term.exprToSyntax (mkFVar h)
        let xs ← Term.exprToSyntax x
        if ldSize x == 1 then
          evalTacStr (← `(tactic| have $nm:ident : $xs = _ := Eff.ldgB $hs _ (by wpe_mrng) (by first | (intro _a _ha _hb; (try dsimp only); wpe_omega) | wpe_addr)))
        else evalTacStr (← `(tactic| have $nm:ident : $xs = _ := Eff.ldg $hs _ (by wpe_mrng) (by first | (intro _a _ha _hb; (try dsimp only); wpe_omega) | wpe_addr)))
      eqs := eqs.push nm
    catch _ => restoreState saved
  unless eqs.isEmpty do
    -- 규칙이 된 등식 자신은 고치지 않도록, 다른 가정과 목표만
    let names ← withMainContext do
      let mut acc := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || eqs.any (·.getId == d.userName) then continue
        unless ← Meta.isProp d.type do continue
        let t ← instantiateMVars d.type
        if t.isForall && !t.isArrow then continue
        if lds.any fun x => (t.find? (· == x)).isSome then acc := acc.push d.fvarId
      return acc
    for h in names do
      withMainContext do
        let some d := (← getLCtx).find? h | return
        let nm := mkIdent d.userName
        try evalTacStr (← `(tactic| simp only [$[$eqs:ident],*] at $nm:ident)) catch _ => pure ()
    try evalTacStr (← `(tactic| simp only [$[$eqs:ident],*])) catch _ => pure ()
  -- `take k (배열 n칸)`을 `배열 k칸`으로
  let tk ← withMainContext do
    let mut acc := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if (t.find? (·.isAppOf ``List.take)).isSome && !t.isForall then acc := acc.push d.fvarId
    return acc
  for h in tk do
    withMainContext do
      let some d := (← getLCtx).find? h | return
      let hs ← Term.exprToSyntax (mkFVar d.fvarId)
      try
        let nm := mkIdent (← mkFreshUserName `_tk)
        evalTacStr (← `(tactic| (have $nm:ident := $hs; simp (disch := wpe_omega) only [wds_take, txt_take] at $nm:ident)))
        let g ← getMainGoal
        setGoals [← g.tryClear h]
      catch _ => pure ()
  try evalTacStr (← `(tactic| simp (disch := wpe_omega) only [wds_take, txt_take])) catch _ => pure ()

theorem ite_bnd {p : Prop} [Decidable p] {a b : Nat} : (if p then a else b) = a ∨ (if p then a else b) = b := by split <;> simp

open Lean Meta Elab Tactic in
/-- 조건식을 이름으로 바꾸고 두 값 중 하나라는 사실만 남긴다 -/
elab "arr_ites" : tactic => do
  let its ← withMainContext do
    let mut acc := termsOf ``ite 5 (← instantiateMVars (← getMainTarget))
    return acc.filter fun e => (e.getArg! 0).isConstOf ``Nat && (termsOf ``ite 5 e).size ≤ 1
  for e in its do
    withMainContext do
      let es ← Term.exprToSyntax e
      evalTacStr (← `(tactic| (have _hb := ite_bnd (p := $(← Term.exprToSyntax (e.getArg! 1))) (a := $(← Term.exprToSyntax (e.getArg! 3))) (b := $(← Term.exprToSyntax (e.getArg! 4)))
                               generalize $es = _it at *)))

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 상수 길이의 배열을 불변식에 나오는 "앞 `e`칸"에 이어 적는다: `wds S m p 1000` → `wds S m p (5*q + 5)` -/
elab "arr_len" : tactic => do
  let ts ← withMainContext do let t ← instantiateMVars (← getMainTarget); return termsOf ``wds 4 t ++ termsOf ``txt 4 t
  -- 앞 `e`칸은 가정(불변식)에서도 찾는다
  let us ← withMainContext do
    let mut acc := ts
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isForall then continue
      for x in termsOf ``wds 4 t ++ termsOf ``txt 4 t do unless acc.contains x || x.hasLooseBVars do acc := acc.push x
    return acc
  for t in ts do
    let isC := t.appArg!.nat?.isSome || t.appArg!.rawNatLit?.isSome
    let u? := us.find? fun u => u.appFn! == t.appFn! && u != t && u.appArg!.nat?.isNone && u.appArg!.rawNatLit?.isNone
    unless isC do
      -- 길이가 식인 배열: 빈 배열이거나, 다른 "앞 `e`칸"보다 길 때만 본다
      let tryLen (tac : TacticM Unit) : TacticM Bool := do
        let saved ← saveState
        try tac; return true catch _ => restoreState saved; return false
      if ← tryLen (withMainContext do
          let ns ← Term.exprToSyntax t.appArg!
          let fs ← Term.exprToSyntax t.appFn!
          evalTacStr (← `(tactic| rw [show $fs $ns = $fs 0 from congrArg $fs (by wpe_omega)]))) then continue
      let some u := u? | continue
      let le ← withMainContext do
        let g ← mkFreshExprSyntheticOpaqueMVar (← Meta.mkAppM ``LT.lt #[u.appArg!, t.appArg!])
        let saved ← saveState
        let ok ← try
            let gs ← getGoals
            setGoals [g.mvarId!]; evalTacStr (← `(tactic| wpe_omega)); setGoals gs; pure true
          catch _ => pure false
        restoreState saved
        return ok
      unless le do continue
    let some u := u? | continue
    for d in [0:65] do
      let saved ← saveState
      let ok ← try
          withMainContext do
            let ns ← Term.exprToSyntax t.appArg!
            let e' ← Jeongbon.Elab.mkAdd u.appArg! (mkNatLit d)
            let es ← Term.exprToSyntax e'
            let fs ← Term.exprToSyntax t.appFn!
            evalTacStr (← `(tactic| rw [show $fs $ns = $fs $es from congrArg $fs (by wpe_omega)]))
          pure true
        catch _ => restoreState saved; pure false
      if ok then break

/-- 누적값: 목록 셈을 앞부분과 새 칸으로 나누어 견준다 -/
macro "arr_acc" : tactic => `(tactic| (
  (try arr_step)
  first
    | done
    | with_reducible rfl
    | ((try arr_len); (try arr_step); (try wpe_frame); (try arr_unify); (try arr_cond)
       first
        | done
        | with_reducible rfl
        | (simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.max_assoc, Nat.max_comm, Nat.max_left_comm]; done)
        | wpe_omega
        | (arr_lens; arr_ites; wpe_omega)
        | ((repeat' split) <;> first | with_reducible rfl | wpe_omega)
        | fail "arr_acc")))

open Lean Meta Elab Tactic in
/-- 앞서 처리한 칸의 사실(`Upto`)로 닫는다 -/
elab "arr_prev" : tactic => withMainContext do
  let hs := (← (← getLCtx).foldlM (init := #[]) fun a d => do
    if !d.isImplementationDetail && (← instantiateMVars d.type).getAppFn.constName?.any (fun n => n == ``Upto || n == ``UptoB) then return a.push d.fvarId else return a).reverse
  -- 그대로 닫히는 것이 먼저, 없으면 모양만 바꾼다
  for fin in [true, false] do
    if fin && hs.size ≤ 1 then continue
    for h in hs do
      let s ← saveState
      try
        let h ← Term.exprToSyntax (mkFVar h)
        if fin then evalTacStr (← `(tactic| ((first | with_reducible refine (upto_def.mp $h _ ?_).trans ?_ | with_reducible refine (uptoB_def.mp $h _ ?_).trans ?_); (focus arr_side); with_reducible rfl)))
        else evalTacStr (← `(tactic| ((first | with_reducible refine (upto_def.mp $h _ ?_).trans ?_ | with_reducible refine (uptoB_def.mp $h _ ?_).trans ?_); (focus arr_side); try with_reducible rfl)))
        return
      catch _ => restoreState s
  throwError "arr_prev"

open Lean Meta Elab Tactic in
/-- 목표에 골라 담은 목록이 있을 때만 통과 -/
elab "arr_is_app" : tactic => withMainContext do
  unless ((← instantiateMVars (← getMainTarget)).find? (·.isAppOf ``List.filter)).isSome do throwError "arr_is_app"

open Lean Meta Elab Tactic in
/-- 칸 번호 `j`를 이어 붙인 앞 목록의 길이로 나눈다 -/
elab "arr_cut" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := t.find? fun e => e.isAppOfArity ``List.getD 4 && (e.getArg! 1).isAppOfArity ``HAppend.hAppend 6 | throwError "arr_cut"
  let l ← Term.exprToSyntax ((e.getArg! 1).getArg! 4)
  let j ← Term.exprToSyntax (e.getArg! 2)
  evalTacStr (← `(tactic| (rcases Nat.lt_or_ge $j (List.length $l) with _hc | _hc <;>
    (try simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at _hc))))

open Lean Meta Elab Tactic in
/-- 왼쪽이 바뀐 메모리의 읽기일 때: 틀을 따라 처음 메모리로 옮기고 주소를 셈으로 맞춘다 -/
elab "arr_old" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).isAppOf ``Eff do continue
    let s ← saveState
    try
      let h ← Term.exprToSyntax (mkFVar d.fvarId)
      evalTacStr (← `(tactic| (first | with_reducible refine (Eff.ldg $h _ ?_ ?_).trans ?_ | with_reducible refine (Eff.ldgB $h _ ?_ ?_).trans ?_
                               focus wpe_omega
                               focus (intro _a _ha _hb; (try dsimp only); wpe_omega)
                               first | with_reducible rfl | exact congrArg (sld32 _ _ _) (by wpe_omega) | exact congrArg (sld _ _ _ _) (by wpe_omega))))
      return
    catch _ => restoreState s
  throwError "arr_old"

/-- 이어 붙인 목록의 칸: 앞이냐 뒤냐로 나눈다 -/
macro "arr_app" : tactic => `(tactic| (
  arr_is_app
  repeat' first
    | (rw [getD_app_left (by arr_side)])
    | (rw [getD_app_right (by arr_side)])
  (try simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add])
  (try simp (disch := arr_side) only [getD_one, getD_drop, getD_wds, getD_txt])
  first
    | done
    | with_reducible rfl
    | (arr_prev; done)
    | arr_old
    | (arr_unify; done)
    | (wpe_frame; first | done | with_reducible rfl)
    | (wpe_congr; done)
    | (wpe_frame; wpe_congr; done)))

theorem byte_all {P : Nat → Prop} (h : ∀ b : Fin 256, P b.val) {b : Nat} (hb : b < 256) : P b := h ⟨b, hb⟩

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 바이트 하나에 관한 등식: 읽은 바이트 말고는 닫힌 식이면 256가지를 커널로 다 본다 -/
elab "arr_byte" : tactic => do
  let t ← withMainContext do instantiateMVars (← getMainTarget)
  let [x] := ((termsOf ``sld 5 t).filter isLd).toList | throwError "arr_byte: 바이트가 하나가 아니다"
  let P ← withMainContext do
    let P := t.replace fun e => if e == x then some (.bvar 0) else none
    pure (Expr.lam `b (mkConst ``Nat) P .default)
  if P.hasFVar || P.hasMVar then throwError "arr_byte: 닫힌 식이 아니다"
  withMainContext do
    let Ps ← Term.exprToSyntax P
    evalTacStr (← `(tactic| (refine byte_all (P := $Ps) ?_ (sld1_bw (by with_reducible assumption) _); decide +kernel)))

/-- 칸 하나의 값: 목록 쪽을 안으로 풀고, 바뀌지 않은 자리의 읽기를 처음 저장소로 옮겨 맞춘다 -/
macro "arr_val" : tactic => `(tactic| first
  | (exfalso; wpe_omega)
  -- 갈래마다 `wpe_safe`: 재귀 상한은 `first`가 잡지 못해서, 한 갈래가 걸리면 다음 갈래가 돌지 않는다
  | wpe_safe (with_reducible assumption)
  | wpe_safe (arr_prev; done)
  | wpe_safe (arr_app)
  | ((try wpe_safe (arr_prev))
     (try simp (disch := arr_side) only [getD_map, getD_zipWith, getD_replicate, getD_range, getD_reverse, getD_take, getD_drop, getD_wds, getD_txt, wds_length, txt_len, wpe_ld])
     first
      | done
      | wpe_safe (with_reducible rfl)
      | wpe_safe (arr_unify; first | done | with_reducible rfl | with_reducible assumption | (simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]; done))
      | wpe_safe (wpe_omega)
      | wpe_safe (arr_byte)
      | wpe_safe (wpe_frame; first | done | with_reducible rfl | (simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]; done))
      | wpe_safe (wpe_frame; first | done | with_reducible rfl | wpe_omega | (wpe_congr; done) | arr_byte)
      | wpe_safe (arr_acc)
      | wpe_safe (wpe_congr; done))
  | fail "arr_val")

/-- 쓴 뒤의 메모리 길이: 쓰기를 먼저 걷고 셈한다 (쓴 값이 큰 식이면 `omega`가 길을 잃는다) -/
macro "arr_mlen" : tactic => `(tactic| (
  (try simp only [smbytes_set, smbytes_sgSet, splice_length, leb_length, List.length_take, List.length_drop])
  first | done | wpe_omega | wpe_mrng))

/-- 쓰기 하나를 벗긴다 -/
macro "arr_peel" : tactic => `(tactic| first
  -- 부수 조건은 모양이 맞은 뒤에 푼다: `(by …)`로 적으면 모양이 안 맞을 때도 빈칸이 든 채로 돌아 끝없이 편다
  | (with_reducible refine ld_set_cases ?_ ?_ ?_ ?_ ?_
     (focus arr_mlen); (focus wpe_omega); (focus first | wpe_omega | (wpe_small; done))
     all_goals intro _he)
  | (with_reducible refine byte_set_cases ?_ ?_ ?_; (focus arr_mlen); all_goals intro _he)
  | (with_reducible refine byte_set_out ?_ ?_ ?_; (focus arr_mlen); (focus wpe_omega)))

/-- `Upto`: 칸마다, 쓰기를 바깥부터 벗긴다 -/
macro "arr_upto" : tactic => `(tactic| (
  (try (arr_is_app; (try arr_step); (try arr_unify); (try arr_cond); (try arr_lens)))
  (first | rw [upto_def] | rw [uptoB_def]); intro _j _hj
  repeat' arr_peel
  all_goals (try arr_substj _he _j)
  all_goals arr_val))

theorem wds_ext {F : List Nat} [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {X : store} {m : moduleinst} {p n : Nat} (h2 : F.length = n) (h : Upto X m p F n) : wds X m p n = F := wds_of h (Nat.le_refl _) h2

open Lean Meta Elab Tactic in
/-- 목표의 머리 상수로 갈래를 고른다: 맞지 않는 풀이를 돌리지 않게 -/
elab "arr_is " n:ident : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let n ← realizeGlobalConstNoOverload n
  let t := t.consumeMData
  let t := if t.isAppOfArity ``Eq 3 then t.appFn!.appArg! else t
  unless t.getAppFn.isConstOf n do throwError "arr_is: {t.getAppFn} {n}"

/-- `앞 ++ 뒤`의 칸마다: 앞이면 불변식에서, 뒤면 틀에서 -/
macro "arr_splitj" : tactic => `(tactic| (
  (first | rw [upto_def] | rw [uptoB_def]); intro _j _hj
  repeat' arr_peel
  all_goals (try arr_substj _he _j)
  all_goals first
    | (arr_cut <;> arr_val)
    | arr_val))

macro "arr_wds" : tactic => `(tactic| first
  | with_reducible rfl
  | (arr_is_app; (first | with_reducible refine wds_ext ?_ ?_ | with_reducible refine txt_extB ?_ ?_); (focus (arr_lens; arr_side))
     (try arr_len); (try arr_step); (try arr_unify); (try arr_cond); (try arr_lens); arr_splitj)
  | (with_reducible refine wds_of (by with_reducible assumption) ?_ ?_ <;> arr_side)
  | (with_reducible refine txt_of (by with_reducible assumption) ?_ ?_ <;> arr_side)
  | ((try simp (disch := wpe_mrng) only [wds_set_out, txt_set]); (first | with_reducible apply Eff.wds | with_reducible apply Eff.txt); (with_reducible assumption); wpe_mrng; (first | wpe_safe (intro _a _ha; (try dsimp only); wpe_omega) | wpe_safe (wpe_addr)); done)
  | (with_reducible refine wds_copy ?_ ?_ ?_ (by with_reducible rfl) <;> wpe_mrng)
  | (with_reducible refine wds_ext ?_ ?_; (focus arr_side); arr_upto)
  | (with_reducible refine txt_extB ?_ ?_; (focus arr_side); arr_upto)
  | fail "arr_wds")

/-- 칸 하나에 관한 명제 -/
macro "arr_point" : tactic => `(tactic| (
  (try simp (disch := arr_side) only [getD_map, getD_zipWith, getD_replicate, getD_range, getD_reverse, getD_take, getD_drop, getD_wds, getD_txt, wds_length, txt_len,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, ne_eq])
  first | done | with_reducible assumption | (arr_unify; first | with_reducible assumption | wpe_omega | with_reducible exact Eq.symm (by with_reducible assumption)) | wpe_omega | fail "arr_point"))

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- `∀ j, j < e' → P j`: 앞의 칸들은 가정에서, 이번에 본 칸들은 하나씩 -/
elab "arr_all" : tactic => do
  evalTacStr (← `(tactic| intro _j _hj))
  let s ← saveState
  try evalTacStr (← `(tactic| (exfalso; wpe_omega))); return
  catch _ => restoreState s
  let hs ← withMainContext do
    let mut acc := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let some e := (match t with
        | .forallE _ (.const ``Nat _) (.forallE _ l _ _) _ => if l.isAppOfArity ``LT.lt 4 && (l.getArg! 2) == Expr.bvar 0 then some (l.getArg! 3) else none
        | _ => none) | continue
      unless e.hasLooseBVars do acc := acc.push (d.fvarId, e)
    return acc
  for (h, e) in hs do
    let saved ← saveState
    try
      withMainContext do
        let hS ← Term.exprToSyntax (mkFVar h)
        let es ← Term.exprToSyntax e
        evalTacStr (← `(tactic| (refine (Nat.lt_or_ge _j $es).elim (fun _hl => ?_) (fun _hl => ?_); focus (have _hp := $hS _j _hl; arr_point; done))))
      -- 남은 칸
      let mut i := 0
      while i < 64 do
        let s ← saveState
        let fin ← try evalTacStr (← `(tactic| (exfalso; wpe_omega))); pure true catch _ => restoreState s; pure false
        if fin then return
        withMainContext do
          let e' ← Jeongbon.Elab.mkAdd e (mkNatLit i)
          let es ← Term.exprToSyntax e'
          evalTacStr (← `(tactic| (refine (Nat.eq_or_lt_of_le _hl).elim (fun _hk => ?_) (fun _hk => ?_)
                                   focus (have _hk : _j = $es := by wpe_omega
                                          subst _hk; arr_point; done)
                                   clear _hl; have _hl := _hk; clear _hk)))
        i := i + 1
      throwError "arr_all"
    catch _ => restoreState saved
  evalTacStr (← `(tactic| arr_point))

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 같다고 한 두 배열에서 다른 칸을 본 모순 -/
elab "arr_diff" : tactic => withMainContext do
  let mut eqs := #[]
  let mut nes := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, a, b) := t.eq? then
      if (a.isAppOfArity ``wds 4 && b.isAppOfArity ``wds 4) || (a.isAppOfArity ``txt 4 && b.isAppOfArity ``txt 4) then eqs := eqs.push (d.fvarId, a, b)
    if let some t := t.not? then
      if let some (_, a, b) := t.eq? then
        if isLd a && isLd b then nes := nes.push (d.fvarId, a, b)
  for (h, a, _) in eqs do
    for (h', x, y) in nes do
      let l := (← linOf x.appArg!).add ((← linOf (a.getArg! 2)).scale (-1))
      let u := ldSize x
      unless u == (if a.isAppOf ``txt then 1 else 4) do continue
      unless l.terms.all (·.2 % u == 0) && l.c % u == 0 && l.c ≥ 0 && l.terms.all (·.2 > 0) do continue
      let mut e : Expr := mkNatLit (l.c / u).toNat
      for (x, c) in l.terms do e ← Jeongbon.Elab.mkAdd (← Jeongbon.Elab.mkMul (mkNatLit (c / u).toNat) x) e
      let s ← saveState
      try
        let hs ← Term.exprToSyntax (mkFVar h)
        let hs' ← Term.exprToSyntax (mkFVar h')
        let es ← Term.exprToSyntax e
        let xs ← Term.exprToSyntax x
        let ys ← Term.exprToSyntax y
        evalTacStr (← `(tactic| (exfalso; refine $hs' ?_
                                 first
                                  | (have _hd := wds_at_eq $hs (i := $es) (by wpe_omega)
                                     refine Eq.trans (b := _) ?_ (Eq.trans _hd ?_) <;> (show sld32 _ _ _ _ = sld32 _ _ _ _; exact congrArg (sld32 _ _ _) (by wpe_omega)))
                                  | (have _hd := txt_at_eq $hs (i := $es) (by wpe_omega)
                                     refine Eq.trans (b := _) ?_ (Eq.trans _hd ?_) <;> (show sld _ _ _ _ _ = sld _ _ _ _ _; exact congrArg (sld _ _ _ _) (by wpe_omega))))))
        let _ := xs; let _ := ys
        return
      catch _ => restoreState s
  throwError "arr_diff"

/-- 결과 값: 처음 나오는 자리, 두 배열이 같은가, 그 밖의 누적값 -/
macro "arr_ret" : tactic => `(tactic| (
  first
    | with_reducible apply ret_i32
    | with_reducible apply ret_i64
    | skip
  first
    | with_reducible rfl
    | (arr_step; done)
    | (with_reducible refine findIdx_eq ?_ ?_ ?_
       (focus arr_all)
       (focus arr_side)
       first | exact Or.inl (by arr_side) | exact Or.inr (by arr_point))
    | (split
       · first | with_reducible rfl | arr_diff
       · rename_i _hn
         first
          | with_reducible rfl
          | (exfalso; (first | refine _hn (wds_congr ?_) | refine _hn (txt_congr' ?_)); arr_all))
    | arr_acc
    | fail "arr_ret"))

open Lean Meta Elab Tactic Jeongbon.Elab in
/-- 쓰기의 주소 `ea`를 `p + 4 * i`로 보고 `i`를 일차식으로 적어 `wds_set_ix`를 건다 -/
elab "arr_ix" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, l, _) := t.eq? | throwError "arr_ix"
  let some w := l.find? (·.isAppOf ``wds) | throwError "arr_ix"
  let some s := w.find? (·.isAppOf ``smemSet) | throwError "arr_ix"
  let as := s.getAppArgs
  let ea := as[as.size - 2]!
  let ws := w.getAppArgs
  let r := (← linOf ea).add ((← linOf ws[ws.size - 2]!).scale (-1))
  unless r.terms.all (fun (_, c) => c > 0 && c % 4 == 0) && r.c ≥ 0 && r.c % 4 == 0 do throwError "arr_ix"
  let mut e : Expr := mkNatLit 0
  for (x, c) in r.terms do e ← Jeongbon.Elab.mkAdd e (← Jeongbon.Elab.mkMul (mkNatLit (c / 4).toNat) x)
  e ← Jeongbon.Elab.mkAdd e (mkNatLit (r.c / 4).toNat)
  let es ← Term.exprToSyntax e
  evalTacStr (← `(tactic| with_reducible refine wds_set_ix $es ?_ ?_ ?_ ?_ ?_))

/-- 찾은 자리에 쓰기: `set`의 번호가 찾은 자리임을 결과 값처럼 보인다 -/
macro "arr_wset" : tactic => `(tactic| first
  | (arr_ix; (focus wpe_omega); (focus wpe_omega); (focus arr_mlen); (focus wpe_mrng); arr_ret)
  | (with_reducible refine wds_set_end ?_ ?_; (focus arr_wds); arr_ret))

open Lean Meta Elab Tactic in
/-- 목표에 배열 `wds`가 있을 때만 통과 -/
elab "arr_has_list" : tactic => withMainContext do
  unless ((← instantiateMVars (← getMainTarget)).find? (fun e => e.isAppOf ``wds || e.isAppOf ``txt)).isSome do throwError "arr_has_list"

open Lean Meta Elab Tactic in
/-- 목표 머리에 붙은 표식과 안 펴진 적용을 걷어 낸다 (가드들이 겉모양을 보므로) -/
elab "arr_clean" : tactic => do
  let g ← getMainGoal
  let t ← g.withContext do instantiateMVars (← g.getType)
  let t' := (t.replace fun e => match e with | .mdata _ b => some b | _ => none).headBeta.consumeMData
  unless t == t' do replaceMainGoal [← g.withContext do g.change t' (checkDefEq := false)]

open Lean Meta Elab Tactic in
/-- 함수표 등식: 저장소마다의 `FUNCS` 등식을 끝까지 따라간다 -/
elab "arr_funcs" : tactic => withMainContext do
  let isF (e : Expr) : Bool := e.isAppOfArity ``store.FUNCS 1
  let t ← instantiateMVars (← getMainTarget)
  let some (_, a, _) := t.eq? | throwError "arr_funcs"
  unless isF a do throwError "arr_funcs"
  let mut hs : Array Term := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, x, _) := (← instantiateMVars d.type).eq? | continue
    if isF x && x.appArg!.isFVar then hs := hs.push (← Term.exprToSyntax d.toExpr)
  evalTactic (← `(tactic| (simp only [smemSet_FUNCS, sgSet_FUNCS, $[$hs:term],*]; done)))

/-- 조각 하나 (다듬은 목표) -/
syntax "arr_leaf1" : tactic
macro_rules
  | `(tactic| arr_leaf1) => `(tactic| first
  | with_reducible exact True.intro
  | with_reducible assumption
  | wpe_safe (with_reducible rfl)
  | arr_funcs
  | (arr_is Upto; wpe_safe (arr_upto))
  | (arr_is UptoB; wpe_safe (arr_upto))
  | (arr_is Eff; wpe_safe (wpe_eff; done))
  | (arr_is MemOk; wpe_safe (wpe_memok; done))
  | (arr_is wds; wpe_safe (arr_wds))
  | (arr_is wds; wpe_safe (arr_wset))
  | (arr_is txt; wpe_safe (arr_wds))
  | (wpe_forall; wpe_safe (arr_all))
  | (arr_has_list; wpe_is_eq'; wpe_safe (arr_ret))
  | (wpe_arith; wpe_safe (wpe_mrng))
  | (wpe_is_eq'; wpe_safe (arr_ret))
  | (arr_has_list; wpe_safe (arr_lens; wpe_omega))
  | ((try simp only [wpe_keep]); first | with_reducible assumption | (with_reducible refine Eq.trans (by with_reducible assumption) ?_; (try simp only [wpe_keep]); first | with_reducible rfl | with_reducible assumption))
  | fail "arr_leaf")

macro "arr_leaf" : tactic => `(tactic| (arr_clean; arr_leaf1))

/-- 단순화가 `2^32`를 "정의상 같다"로 바꾸면 커널이 그 앞의 `x + 4294967199` 같은 셈을 하나씩 편다. 정리로 바꾸면 합동만 확인한다. -/
theorem pow32 : 2 ^ 32 = 4294967296 := by decide
theorem pow64 : 2 ^ 64 = 18446744073709551616 := by decide

macro "arr_fin" : tactic => `(tactic| wpe_deep (
  (try simp only [pow32, pow64, -Nat.reducePow])
  (try simp only [wpe_unfold, wsum_eq])
  arr_masks
  arr_mods
  all_goals (try wpe_safe (arr_base))
  all_goals repeat' with_reducible apply And.intro
  all_goals (try wpe_safe (arr_leaf))))

end Jeongbon.Lib
