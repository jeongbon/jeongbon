import Jeongbon.Decode.Det

/-! # 파서의 건전성: 바이트, LEB128, 되풀이 (design.md 8.2 "디코드와 검증 규칙")

`p f s = some (v, r) → AllB s → W v → ∃ b, s = b ++ r ∧ G b v`. 파서는 너그러우므로 결과 값의 적격 `W v`와
"모든 바이트가 256 미만" `AllB s`를 가정으로 받는다. -/

namespace Jeongbon.Decode
open Jeongbon.Wasm Lean Meta Elab Tactic

set_option hygiene false

/-- 생성된 건전성 증명용: 파서 결과 등식(`X = some _`, `h` 제외)에 맥락 순서대로 `e1, e2, …` 이름을 붙인다. -/
elab "name_eqs" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut k := 1
    let mut gn := g
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.userName == `h then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isAppOf ``Option.some then
        gn ← gn.rename d.fvarId (Name.mkSimple s!"e{k}")
        k := k + 1
    replaceMainGoal [gn]

/-- 파서가 숫자로 풀어 둔 패턴 변수(`t_x✝`)를 `t_x`로 부를 수 있게 한다 -/
elab "unhide" xs:(ppSpace colGt ident)* : tactic => do
  let want := xs.map (·.getId)
  let g ← getMainGoal
  g.withContext do
    let mut gn := g
    -- 원하는 이름의 숨은 변수들: 개수가 맞으면 선언 순서대로 이름을 붙인다(매치가 이름을 겹쳐 쓰는 일이 있다)
    let mut hid : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if d.userName.hasMacroScopes && want.contains d.userName.eraseMacroScopes then
        hid := hid.push d.fvarId
    let pos := hid.size == want.size
    if pos then
      for i in [0:hid.size] do
        gn ← gn.rename hid[i]! want[i]!
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if d.userName.hasMacroScopes then
        let n := d.userName.eraseMacroScopes
        if want.contains n then
          unless pos do gn ← gn.rename d.fvarId n
        else if n.toString.startsWith "t_" then
          gn ← gn.rename d.fvarId n
    replaceMainGoal [gn]

/-- `list`의 원소들 -/
def lelems {X : Type} : list X → List X
  | .«%» l => l

/-- `e : p … = some (PAT, _)`의 PAT에 나오는 숨은 변수들에 차례로 이름을 붙인다(개수가 맞을 때) -/
elab "unhide_at " e:ident xs:(ppSpace colGt ident)* : tactic => do
  let want := xs.map (·.getId)
  let g ← getMainGoal
  g.withContext do
    let d ← getLocalDeclFromUserName e.getId
    let t ← instantiateMVars d.type
    let some (_, _, rhs) := t.eq? | throwError "unhide_at: 등식이 아님"
    -- rhs = some (PAT, rest)
    let pat := if rhs.isAppOfArity ``Option.some 2 then
        let a := rhs.appArg!
        if a.isAppOfArity ``Prod.mk 4 then a.getArg! 2 else a
      else rhs
    -- 왼쪽부터 차례로
    let rec go (e : Expr) (acc : Array FVarId) : MetaM (Array FVarId) := do
      match e with
      | .fvar id => return if acc.contains id then acc else acc.push id
      | .app f a => do let acc ← go f acc; go a acc
      | .mdata _ b => go b acc
      | _ => return acc
    let fv ← go pat #[]
    let mut hid : Array FVarId := #[]
    for id in fv do
      let ld ← id.getDecl
      if ld.userName.hasMacroScopes then hid := hid.push id
    if hid.size == want.size then
      let mut gn := g
      for i in [0:hid.size] do
        gn ← gn.rename hid[i]! want[i]!
      replaceMainGoal [gn]

/-- 결과가 `some`인 갈래만 남긴다 -/
macro "split_ok" : tactic => `(tactic| repeat' ((try dsimp only at h); split at h <;> (try (simp at h; done))))

/-- 남은 입력의 바이트 조건 -/
macro "allb" : tactic => `(tactic| first | assumption | exact fun x hx => hs x (by simp [hx]))

/-- 고르기 함수의 잎: `h : pG.bK … = some _`이면 그 갈래의 건전성 정리를 쓴다(u32 부명령이면 그 유도를 먼저). -/
elab "snd_leaf" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "snd_leaf: h 없음"
    let ty ← instantiateMVars hd.type
    let lhs := ty.getArg! 1
    let c := lhs.getAppFn.constName!
    let cs := c.components
    let some i := cs.findIdx? (fun n => n.toString.startsWith "p") | throwError "snd_leaf: {c} {← ppGoal g}"
    let cs' := cs.set i (Name.mkSimple ("snd_" ++ cs[i]!.toString))
    let sn := cs'.foldl (fun a b => a ++ b) Name.anonymous
    let id := mkIdent sn
    -- u32 부명령
    let mut hasU := false
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``pu32 then
        hasU := true
        let e := mkIdent d.userName
        evalTactic (← `(tactic| obtain ⟨bu, rfl, du⟩ := snd_u32 $e (by allb)))
    if hasU then
      evalTactic (← `(tactic| first
        | exact $id du h (by allb) | exact $id ih du h (by allb) | exact $id ih h (by allb)))
    else if ((← getLCtx).findFromUserName? `du).isSome then
      evalTactic (← `(tactic| first
        | exact $id hpi du h (by allb) | exact $id du h (by allb) | exact $id h (by allb)))
    else
      evalTactic (← `(tactic| first
        | exact $id h (by allb) | exact $id ih h (by allb)))

/-- `h`의 왼쪽이 `if`면 조건으로 나누고(큰 식에서 `split`이 느리다), 아니면 `split` -/
elab "split_h" : tactic => withMainContext do
  let some hd := (← getLCtx).findFromUserName? `h | throwError "split_h: h 없음"
  let ty ← instantiateMVars hd.type
  let lhs := ty.getArg! 1
  if lhs.isAppOfArity ``ite 5 then
    let c ← Term.exprToSyntax (lhs.getArg! 1)
    evalTactic (← `(tactic| (by_cases hc : ($c); (rw [if_pos hc] at h); rotate_left; (rw [if_neg hc] at h); rotate_left)))
  else
    evalTactic (← `(tactic| split at h))

/-- `h : none = some _`면 닫는다 -/
elab "close_none" : tactic => withMainContext do
  let some hd := (← getLCtx).findFromUserName? `h | throwError "close_none: h 없음"
  let ty ← instantiateMVars hd.type
  if (ty.getArg! 1).isAppOf ``Option.none then
    evalTactic (← `(tactic| cases h))
  else throwError "close_none"

/-- 고르기 함수를 펼쳐 잎마다 `snd_leaf` -/
macro "snd_disp" : tactic => `(tactic| (
  try simp only [cond_eq_if] at h
  repeat' (split_h <;> (try close_none))
  all_goals (
    try simp only [Nat.beq_eq, beq_iff_eq] at *
    try subst_vars
    snd_leaf)))

partial def wfInvLoop (n : Nat) : TacticM Unit := do
  if n == 0 then return
  let g ← getMainGoal
  let cands ← g.withContext do
    let mut out : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if let .const c _ := t.getAppFn then
        if (match c with | .str _ "wf" => true | _ => false) && t.getAppNumArgs ≥ 1 then
          if (← isConstructorApp t.appArg!) then
            out := out.push d.fvarId
    pure out
  for fv in cands do
    let r ← try some <$> g.cases fv catch _ => pure none
    if let some r := r then
      if h1 : r.size = 1 then
        replaceMainGoal [(r[0]'(by omega)).mvarId]
        return (← wfInvLoop (n - 1))
  return

/-- 적격 가정 중 값이 생성자 적용인 것을 경우가 하나일 때 계속 펼친다 -/
elab "wf_inv" : tactic => wfInvLoop 30

/-- `uN` 적격: 가정의 `uN` 적격을 모두 수 범위로 바꿔 `omega` -/
elab "uwf_solve" : tactic => do
  evalTactic (← `(tactic| refine (uwf_iff _ _).mpr ?_))
  let g ← getMainGoal
  g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let st ← saveState
      try
        let x ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := (uwf_iff _ _).mp $x))
      catch _ => st.restore
  evalTactic (← `(tactic| ((try simp only [Nat.reducePow] at *); first | omega | (simp [intToNat] at *; omega))))

/-- 자식 값의 적격(부모 값의 적격을 펼친 것에서) -/
macro "wfa" : tactic => `(tactic| first | assumption | trivial | (intro _ _; trivial) | (intro _ hh; exact ‹∀ x ∈ lelems _, _› _ hh) | exact Each_byte_wf ‹_› | uwf_solve | (wf_inv; first | assumption | (intro _ _; simp_all) | simp_all))
/-- 길이 조건 -/
macro "lena" : tactic => `(tactic| first | assumption | (simp_all; done) | omega)
/-- 가정 중 목표와 (기본 투명도로) 같은 것 -/
elab "exact_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← g.getType
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if ← withTransparency .default (isDefEq d.type t) then
      g.assign d.toExpr
      replaceMainGoal []
      return
  throwError "exact_hyp: 없음"

/-- `X.ok?`를 계산되는 쌍둥이로 바꾼다(생성된 파일이 규칙을 덧붙인다) -/
syntax "ok_rw" : tactic
macro_rules | `(tactic| ok_rw) => `(tactic| fail "ok_rw")

/-- 값 계산 조건 -/
macro "compa" : tactic => `(tactic| first | assumption | rfl | exact_hyp | (ok_rw; exact_hyp) | (ok_rw; simp_all; done) | (simp_all; done) | (simp (disch := assumption) [uok']; done))


/-- 나머지 조건 -/
macro "conda" : tactic => `(tactic| first | rfl | decide | (simp_all; done) | (simp only [concat_eq, List.map_id'] at *; simp_all; done))

/-- 값 계산 등식(`… = some v`)을 복사해 풀어 `v`를 생성자 꼴로 바꾼다 -/
elab "comp_inv" : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.userName == `h then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOfArity ``Option.some 2 then
      let x := (t.getArg! 2).getArg! 1
      if x.isFVar then
       if (← x.fvarId!.getUserName) == `v then
        let e := mkIdent d.userName
        evalTactic (← `(tactic| (have ec := $e:ident
                                 simp only [Option.bind_eq_some_iff, bind_some_eq, Option.bind_eq_bind] at ec
                                 destr)))
        return

theorem ite_some_cond {α : Type} {c : Prop} {_ : Decidable c} {a : α} {x : α} (h : (if c then some a else none) = some x) :
    c := by
  by_cases hc : c
  · exact hc
  · rw [if_neg hc] at h; cases h

/-- 목표의 머리가 적격(또는 `∧`, `True`)일 때만 생성자를 쓴다 -/
elab "wf_ctor" : tactic => withMainContext do
  let t ← whnf (← getMainTarget)
  let ok := match t.getAppFn with
    | .const c _ => (match c with | .str _ "wf" => true | _ => false) || c == ``And || c == ``True
    | _ => false
  if ok then evalTactic (← `(tactic| constructor)) else throwError "wf_ctor"

theorem ok_uwf {N' i : Nat} {x : uN N'} (h : uN.«%».ok? N' i = some x) : uN.wf N' (.«%» i) := by
  unfold uN.«%».ok? at h
  split at h
  · rename_i hc; exact uN.wf.«%» hc
  · cases h

theorem invIB_wf {N : Nat} {bs : List byte} {w : iN N} (h : invIB N bs = some w) : uN.wf N w := by
  unfold invIB at h
  split at h
  · rename_i hc
    cases h
    refine (uwf_iff _ _).mpr ?_
    have := leNat_lt bs hc.2
    rw [← hc.1]; exact this
  · cases h

theorem Blist_lwf {X : Type} {G : List Nat → X → Prop} {b : List Nat} {xs : List X} (h : Blist X G b xs) :
    list.wf X (list.«%» xs) := by
  cases h with
  | prod0 hc _ _ hu du _ _ hl1 hl2 _ =>
    simp only [bind_some_eq] at hc hu
    destr
    have := (uwf_iff _ _).mp (ok_uwf ‹_›)
    exact list.wf.«%» (by simp only [decide_eq_true_eq]; omega)

/-- 가정 중 (펼치면) `∧`인 적격을 나눈다. 나눈 것이 없으면 실패 -/
elab "wf_split" : tactic => do
  let mut any := false
  for _ in [0:50] do
    let g ← getMainGoal
    let found ← g.withContext do
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        match t.getAppFn with
        | .const c _ =>
          if (match c with | .str _ "wf" => true | _ => false) then
            let t' ← whnf t
            if t'.isAppOfArity ``And 2 then
              return some d.fvarId
        | _ => pure ()
      return none
    match found with
    | some fv =>
      let gs ← g.cases fv
      replaceMainGoal (gs.toList.map (·.mvarId))
      any := true
    | none => break
  unless any do throwError "wf_split"

/-- `okc_… = some _` 가정마다 그 검사 조건을 꺼내 가정으로 둔다 -/
elab "okc_conds" : tactic => withMainContext do
  let mut any := false
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 then
      match (t.getArg! 1).getAppFn with
      | .const c _ =>
        if (match c with | .str _ s => s.startsWith "okc_" | _ => false) then
          let e ← Term.exprToSyntax (mkFVar d.fvarId)
          try
            evalTactic (← `(tactic| (have okh := $e; unfold $(mkIdent c):ident at okh; have := ite_some_cond okh; clear okh)))
            any := true
          catch _ => pure ()
      | _ => pure ()
  unless any do throwError "okc_conds"

/-- 목표의 `$` 명세 함수를 펼쳐 단순화한다(명세의 `decide`는 고전 인스턴스라 계산이 안 된다) -/
elab "dollar_simp" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let ds := t.getUsedConstants.filter (fun c => match c with
    | .str _ s => s.startsWith "$" || s.startsWith "to_" | _ => false)
  let args ← ds.mapM fun c => `(Lean.Parser.Tactic.simpLemma| $(mkIdent c):ident)
  evalTactic (← `(tactic| simp [$args,*]))

/-- 목표에 `T.to_U x`(x는 변수)가 있으면 x의 적격 가정(없으면 x 자체)으로 경우를 나눈다 -/
elab "to_cases" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some x := t.find? (fun e => match e.getAppFn with
      | .const (.str _ s) _ => s.startsWith "to_" && e.getAppNumArgs > 0 && e.appArg!.isFVar
      | _ => false) | throwError "to_cases"
  let xv := x.appArg!
  let mut hyp : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    match ty.getAppFn with
    | .const (.str _ "wf") _ =>
      if ty.getAppNumArgs > 0 && ty.appArg! == xv then hyp := some (mkFVar d.fvarId)
    | _ => pure ()
  let e ← Term.exprToSyntax (hyp.getD xv)
  evalTactic (← `(tactic| cases $e:term))

/-- 목표에 변수의 사영 `x.i`가 있으면 x를 경우로 나눈다 -/
elab "proj_cases" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some x := t.find? (fun e => match e with
      | .proj _ _ b => b.isFVar
      | _ => false) | throwError "proj_cases"
  let .proj _ _ xv := x | throwError "proj_cases"
  let e ← Term.exprToSyntax xv
  evalTactic (← `(tactic| cases $e:term))

/-- 목표의 `$` 명세 함수를 펼친다(진전이 없으면 실패) -/
elab "dollar_unfold" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let ds := t.getUsedConstants.filter (fun c => match c with
    | .str _ s => s.startsWith "$" | _ => false)
  if ds.isEmpty then throwError "dollar_unfold"
  let args ← ds.mapM fun c => `(Lean.Parser.Tactic.simpLemma| $(mkIdent c):ident)
  evalTactic (← `(tactic| simp only [$args,*]))

/-- 목표 `∃ x : T, P x`에서 T가 인자 없는 생성자들의 귀납형이면 생성자를 하나씩 넣어 본다 -/
elab "ex_enum" : tactic => withMainContext do
  let t ← whnfR (← getMainTarget)
  unless t.isAppOfArity ``Exists 2 do throwError "ex_enum"
  let ty ← whnf (t.getArg! 0)
  let .const tn _ := ty.getAppFn | throwError "ex_enum"
  let env ← getEnv
  let some (.inductInfo ii) := env.find? tn | throwError "ex_enum"
  for c in ii.ctors do
    let s ← saveState
    try
      evalTactic (← `(tactic| (refine ⟨$(mkIdent c):ident, ?_⟩; dollar_simp; done)))
      return
    catch _ => s.restore
  throwError "ex_enum"

/-- 값의 적격을 자식의 적격과 값 계산에서 조립한다 -/
syntax "wf_build" : tactic
macro_rules | `(tactic| wf_build) => `(tactic| first
  | assumption
  | trivial
  | (intro _ hh; cases hh; done)
  | (intro _ hh; cases hh <;> wf_build)
  | (intro _ _; solve_by_elim)
  | (intro _ hh; simp only [lelems] at hh; solve_by_elim)
  | (intro _ hh; simp only [List.mem_map] at hh; obtain ⟨_, hh, rfl⟩ := hh; wf_build)
  | (dollar_unfold; wf_build)
  | (intro _ hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; wf_build)
  | (cases ‹List.Mem _ []›)
  | (intro _ hh; simp only [List.map_id', List.mem_flatten] at hh; obtain ⟨_, hh1, hh2⟩ := hh; solve_by_elim)
  | (intro _ hh; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hh; wf_build)
  | solve_by_elim
  | uwf_solve
  | (wf_ctor <;> wf_build)
  | (wf_split; wf_build)
  | exact Blist_lwf ‹_›
  | (okc_conds; first | assumption | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at *; first | assumption | (simp_all; done)))
  | exact invIB_wf ‹_›
  | decide
  | (dollar_simp; done)
  | ex_enum
  | (to_cases <;> wf_build)
  | (proj_cases <;> (try wf_inv) <;> wf_build)
  | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at *; first | assumption | (simp_all; done))
  | (ok_rw; simp_all; done)
  | (simp_all; done)
  | exact_hyp)

/-- 경우가 하나로 끝날 때만 `cases` -/
elab "cases1 " h:ident : tactic => do
  let st ← saveState
  try
    evalTactic (← `(tactic| cases $h:ident))
    if (← getGoals).length != 1 then st.restore
  catch _ => st.restore

set_option hygiene true

def AllB (s : List Nat) : Prop := ∀ x ∈ s, x < 256

theorem AllB.right {a b : List Nat} (h : AllB (a ++ b)) : AllB b := fun x hx => h x (List.mem_append_right _ hx)
theorem AllB.left {a b : List Nat} (h : AllB (a ++ b)) : AllB a := fun x hx => h x (List.mem_append_left _ hx)
theorem AllB.tail {k : Nat} {t : List Nat} (h : AllB (k :: t)) : AllB t := fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem AllB.head {k : Nat} {t : List Nat} (h : AllB (k :: t)) : k < 256 := h k List.mem_cons_self

/-- 되풀이의 유도: 조각 목록과 값 목록이 원소마다 `G` -/
def Each {α : Type} (G : List Nat → α → Prop) (ws : List (List Nat)) (vs : List α) : Prop :=
  vs.length = ws.length ∧ ∀ i, i < ws.length → ∀ w v, ws[i]? = some w → vs[i]? = some v → G w v

theorem Each.nil {α : Type} {G : List Nat → α → Prop} : Each G [] [] := ⟨rfl, fun _ h => by simp at h⟩

theorem Each.cons {α : Type} {G : List Nat → α → Prop} {w : List Nat} {v : α} {ws : List (List Nat)} {vs : List α}
    (h : G w v) (t : Each G ws vs) : Each G (w :: ws) (v :: vs) := by
  refine ⟨by simp [t.1], fun i hi w' v' h1 h2 => ?_⟩
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; exact h
  | succ i => exact t.2 i (by simp at hi; omega) w' v' (by simpa using h1) (by simpa using h2)

theorem Each.append {α : Type} {G : List Nat → α → Prop} :
    ∀ {ws : List (List Nat)} {vs : List α} {ws' : List (List Nat)} {vs' : List α},
    Each G ws vs → Each G ws' vs' → Each G (ws ++ ws') (vs ++ vs')
  | [], vs, _, _, h, h' => by
    cases vs with
    | nil => simpa using h'
    | cons => simp [Each] at h
  | w :: ws, vs, _, _, h, h' => by
    cases vs with
    | nil => simp [Each] at h
    | cons v vs =>
      have t : Each G ws vs := ⟨by simpa using h.1, fun i hi w' v' h1 h2 =>
        h.2 (i + 1) (by simp; omega) w' v' (by simpa using h1) (by simpa using h2)⟩
      exact Each.cons (h.2 0 (by simp) w v rfl rfl) (Each.append t h')

/-! ## 바이트 -/

theorem byte_ok {k : Nat} (hk : k < 256) :
    ((@byte.«%».ok? k) >>= fun _ => some (@byte.«%» k)) = some (.«%» k) := by
  simp only [byte.«%».ok?]
  rw [if_pos (by simp; omega)]
  rfl

theorem snd_byte {s : List Nat} {v : byte} {r : List Nat} (h : pbyte s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bbyte b v := by
  match s, h with
  | k :: t, h =>
    simp only [pbyte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk := hs.head
    exact ⟨[k], rfl, Bbyte.prod0 (byte_ok hk) rfl (by omega) (by omega) rfl⟩

theorem snd_byteF {f : Nat} {s : List Nat} {v : byte} {r : List Nat} (h : pbyteF f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bbyte b v := snd_byte h hs

/-! ## 부호 없는 LEB128 -/

theorem uok {N' i : Nat} (h : i < 2 ^ N') :
    ((@uN.«%».ok? N' i) >>= fun _ => some (@uN.«%» N' i)) = some (.«%» i) := by
  have := (uwf_iff N' i).mpr h
  cases this with
  | «%» hc =>
    simp only [uN.«%».ok?]
    rw [if_pos hc]
    rfl

theorem n7 {N' : Nat} (h : 7 < N') : ((intToNat ((N' : Int) - ((7 : Nat) : Int)) >>= fun v => some v).getD 0) = N' - 7 := by
  simp only [intToNat]
  rw [if_pos (by omega)]
  simp
  omega

theorem n7' {N' : Nat} (h : 7 < N') : ((intToNat ((N' : Int) - (7 : Int)) >>= fun v => some v).getD 0) = N' - 7 :=
  n7 h

theorem snd_BuN : ∀ (f : Nat) (N' : Nat) (s : List Nat) (v : uN N') (r : List Nat),
    puN f N' s = some (v, r) → AllB s → uN.wf N' v → ∃ b, s = b ++ r ∧ BuN N' b v := by
  intro f
  induction f with
  | zero => intro N' s v r h; simp [puN] at h
  | succ f ih =>
    intro N' s v r h hs hw
    match s, h with
    | k :: t, h =>
      have hk := hs.head
      simp only [puN] at h
      split at h
      · rename_i hlt
        split at h
        case isFalse => cases h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hn := (uwf_iff _ _).mp hw
        exact ⟨[k], rfl, BuN.prod0 (uok hn) (byte_ok hk) (Bbyte.prod0 (byte_ok hk) rfl (by omega) (by omega) rfl)
          (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlt, hn⟩)⟩
      · rename_i hge
        by_cases hN7 : N' ≤ 7
        · rw [if_pos hN7] at h; cases h
        rw [if_neg hN7] at h
        have hN : 7 < N' := Nat.lt_of_not_le hN7
        split at h
        · rename_i m' r' hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hn := (uwf_iff _ _).mp hw
          have hP : 2 ^ N' = 2 ^ 7 * 2 ^ (N' - 7) := by rw [← Nat.pow_add]; congr 1; omega
          have hm : m' < 2 ^ (N' - 7) := by
            rw [hP] at hn
            have : 2 ^ 7 * m' < 2 ^ 7 * 2 ^ (N' - 7) := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          obtain ⟨b, rfl, hB⟩ := ih _ t _ r' hp hs.tail (by rw [n7 hN]; exact (uwf_iff _ _).mpr hm)
          refine ⟨[k] ++ b, rfl, ?_⟩
          refine BuN.prod1 (m' := m') (n' := k) ?_ ?_ ?_ ?_ ?_ rfl rfl (byte_ok hk)
            (Bbyte.prod0 (byte_ok hk) rfl (by omega) (by omega) rfl) rfl ?_ hB ?_
          · simp only [intToNat, Option.bind_eq_bind]
            rw [if_pos (by omega)]
            simp only [Option.bind_some]
            have : (((2 ^ 7 * m' : Nat) : Int) + ((k : Int) - ((2 ^ 7 : Nat) : Int))).toNat = 2 ^ 7 * m' + (k - 2 ^ 7) := by
              omega
            rw [this]
            have := uok hn
            simp only [Option.bind_eq_bind] at this
            rw [this]
            rfl
          all_goals first
            | (simp [intToNat]; omega)
            | exact uok (by rw [n7' hN]; exact hm)
            | (simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.le_of_not_lt hge, hN⟩)
        · cases h

/-! ## 부호 있는 LEB128 -/

theorem sok {N' : Nat} {i : Int} (h : sN.wf N' (sN.«%» i)) :
    ((@sN.«%».ok? N' i) >>= fun _ => some (@sN.«%» N' i)) = some (.«%» i) := by
  cases h with
  | «%» hc =>
    simp only [sN.«%».ok?]
    rw [if_pos hc]
    rfl

theorem snd_BsN : ∀ (f : Nat) (N' : Nat) (s : List Nat) (v : sN N') (r : List Nat),
    psN f N' s = some (v, r) → AllB s → sN.wf N' v → ∃ b, s = b ++ r ∧ BsN N' b v := by
  intro f
  induction f with
  | zero => intro N' s v r h; simp [psN] at h
  | succ f ih =>
    intro N' s v r h hs hw
    match s, h with
    | k :: t, h =>
      have hk := hs.head
      simp only [psN] at h
      split at h
      · rename_i hlt
        split at h
        case isFalse => cases h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := sN_pos hw
        have hn := (swf_iff _ _ h1).mp hw
        refine ⟨[k], rfl, BsN.prod0 (sok hw) (byte_ok hk) (Bbyte.prod0 (byte_ok hk) rfl (by omega) (by omega) rfl) ?_⟩
        simp only [intToNat]
        rw [if_pos (by omega)]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
        have e : ((N' : Int) - ((1 : Nat) : Int)).toNat = N' - 1 := by omega
        rw [e]
        refine ⟨hlt, ?_⟩
        revert hn; generalize 2 ^ (N' - 1) = P; intro hn
        exact Int.ofNat_lt.mp hn.2
      · rename_i hge6
        split at h
        · rename_i hlt
          split at h
          case isFalse => cases h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := sN_pos hw
          have hn := (swf_iff _ _ h1).mp hw
          refine ⟨[k], rfl, BsN.prod1 (sok hw) (byte_ok hk) (Bbyte.prod0 (byte_ok hk) rfl (by omega) (by omega) rfl) ?_⟩
          simp only [intToNat]
          rw [if_pos (by omega)]
          simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
          have e : ((N' : Int) - ((1 : Nat) : Int)).toNat = N' - 1 := by omega
          rw [e]
          dsimp only [n] at *
          revert hn; generalize 2 ^ (N' - 1) = P; intro hn
          omega
        · rename_i hge
          by_cases hN7 : N' ≤ 7
          · rw [if_pos hN7] at h; cases h
          rw [if_neg hN7] at h
          have hN : 7 < N' := Nat.lt_of_not_le hN7
          split at h
          · rename_i i r' hp
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hn := (swf_iff _ _ (by omega)).mp hw
            have hP : 2 ^ (N' - 1) = 2 ^ 7 * 2 ^ (N' - 7 - 1) := by rw [← Nat.pow_add]; congr 1; omega
            have hi : sN.wf (N' - 7) (sN.«%» i) := by
              refine (swf_iff _ _ (by omega)).mpr ?_
              rw [hP] at hn
              revert hn
              generalize 2 ^ (N' - 7 - 1) = Q
              intro hn
              push_cast at hn ⊢
              omega
            obtain ⟨b, rfl, hB⟩ := ih _ t _ r' hp hs.tail (by rw [n7 hN]; exact hi)
            refine ⟨[k] ++ b, rfl, ?_⟩
            refine BsN.prod2 (i := .«%» i) (n' := k) (sok hw) ?_ ?_ ?_ ?_ ?_ (by rw [n7 hN]; exact hi) rfl rfl (byte_ok hk)
              (Bbyte.prod0 (byte_ok hk) rfl (by omega) (by omega) rfl) rfl hB ?_
            all_goals first
              | (simp [intToNat]; omega)
              | (simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.le_of_not_lt hge, hN⟩)
          · cases h

/-! ## 엄격한 LEB128 파서의 결과는 적격 -/

theorem puN_wf : ∀ (f N' : Nat) (s : List Nat) (v : uN N') (r : List Nat), puN f N' s = some (v, r) → AllB s →
    uN.wf N' v := by
  intro f
  induction f with
  | zero => intro N' s v r h; simp [puN] at h
  | succ f ih =>
    intro N' s v r h hs
    match s, h with
    | k :: t, h =>
      have hk := hs.head
      simp only [puN] at h
      split at h
      · split at h
        · rename_i h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact (uwf_iff _ _).mpr h2
        · cases h
      · rename_i hge
        by_cases hN7 : N' ≤ 7
        · rw [if_pos hN7] at h; cases h
        rw [if_neg hN7] at h
        have hN : 7 < N' := Nat.lt_of_not_le hN7
        split at h
        · rename_i m' r' hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hm := ih _ t _ r' hp hs.tail
          rw [n7 hN] at hm
          have hm := (uwf_iff _ _).mp hm
          refine (uwf_iff _ _).mpr ?_
          have hP : 2 ^ N' = 2 ^ 7 * 2 ^ (N' - 7) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hP]
          revert hm; generalize 2 ^ (N' - 7) = Q; intro hm
          have : m' + 1 ≤ Q := hm
          have : 2 ^ 7 * (m' + 1) ≤ 2 ^ 7 * Q := Nat.mul_le_mul_left _ this
          omega
        · cases h

theorem psN_wf : ∀ (f N' : Nat) (s : List Nat) (v : sN N') (r : List Nat), psN f N' s = some (v, r) → AllB s →
    sN.wf N' v := by
  intro f
  induction f with
  | zero => intro N' s v r h; simp [psN] at h
  | succ f ih =>
    intro N' s v r h hs
    match s, h with
    | k :: t, h =>
      have hk := hs.head
      simp only [psN] at h
      split at h
      · split at h
        · rename_i h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact swfB_iff.mp h2
        · cases h
      · split at h
        · split at h
          · rename_i h2
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact swfB_iff.mp h2
          · cases h
        · rename_i hge
          by_cases hN7 : N' ≤ 7
          · rw [if_pos hN7] at h; cases h
          rw [if_neg hN7] at h
          have hN : 7 < N' := Nat.lt_of_not_le hN7
          split at h
          · rename_i i r' hp
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hi := ih _ t _ r' hp hs.tail
            rw [n7 hN] at hi
            have hi := (swf_iff _ _ (by omega)).mp hi
            refine (swf_iff _ _ (by omega)).mpr ?_
            have hP : 2 ^ (N' - 1) = 2 ^ 7 * 2 ^ (N' - 7 - 1) := by rw [← Nat.pow_add]; congr 1; omega
            rw [hP]
            revert hi; generalize 2 ^ (N' - 7 - 1) = Q; intro hi
            push_cast at hi ⊢
            omega
          · cases h

theorem snd_uN {f N' : Nat} {s : List Nat} {v : uN N'} {r : List Nat} (h : puN f N' s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ BuN N' b v := snd_BuN f N' s v r h hs (puN_wf f N' s v r h hs)

theorem snd_sN {f N' : Nat} {s : List Nat} {v : sN N'} {r : List Nat} (h : psN f N' s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ BsN N' b v := snd_BsN f N' s v r h hs (psN_wf f N' s v r h hs)

/-! ## 정수, 감싼 문법 -/

theorem snd_iN {f N' : Nat} {s : List Nat} {v : iN N'} {r : List Nat} (h : piN f N' s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ BiN N' b v := by
  unfold piN at h
  split at h
  · rename_i i s1 hp
    split at h
    · rename_i v' hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨b, rfl, hB⟩ := snd_sN hp hs
      exact ⟨b, rfl, BiN.prod0 hc (psN_wf _ _ _ _ _ hp hs) hB⟩
    · cases h
  · cases h

theorem snd_u32 {f : Nat} {s : List Nat} {v : u32} {r : List Nat} (h : pu32 f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bu32 b v := by
  obtain ⟨b, rfl, hB⟩ := snd_uN h hs
  exact ⟨b, rfl, Bu32.prod0 (puN_wf _ _ _ _ _ h hs) hB⟩

theorem snd_u64 {f : Nat} {s : List Nat} {v : u64} {r : List Nat} (h : pu64 f s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ Bu64 b v := by
  obtain ⟨b, rfl, hB⟩ := snd_uN h hs
  exact ⟨b, rfl, Bu64.prod0 (puN_wf _ _ _ _ _ h hs) hB⟩

theorem u32_wf {f : Nat} {s : List Nat} {v : u32} {r : List Nat} (h : pu32 f s = some (v, r)) (hs : AllB s) :
    uN.wf 32 v := puN_wf _ _ _ _ _ h hs

theorem snd_numtype {s : List Nat} {v : numtype} {r : List Nat} (h : pnumtype s = some (v, r)) :
    ∃ b, s = b ++ r ∧ Bnumtype b v := by
  unfold pnumtype at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨[124], rfl, .prod0 rfl⟩
  · exact ⟨[125], rfl, .prod1 rfl⟩
  · exact ⟨[126], rfl, .prod2 rfl⟩
  · exact ⟨[127], rfl, .prod3 rfl⟩

theorem uok' {N' : Nat} {i : Nat} (h : uN.wf N' (uN.«%» i)) : (@uN.«%».ok? N' i) = some (.«%» i) := by
  cases h with
  | «%» hc => simp only [uN.«%».ok?]; rw [if_pos hc]

theorem snd_limits {f : Nat} {s : List Nat} {v : addrtype × limits} {r : List Nat} (h : plimits f s = some (v, r))
    (hs : AllB s) : ∃ b, s = b ++ r ∧ Blimits b v := by
  unfold plimits at h
  split at h
  · split at h
    · rename_i t n' r1 hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hw := puN_wf _ _ _ _ _ hp hs.tail
      obtain ⟨b, rfl, hB⟩ := snd_u64 hp hs.tail
      exact ⟨[0] ++ b, rfl, Blimits.prod0 (n' := n') (by simp [uok' hw]) rfl rfl rfl rfl (by simp [uok' hw]) hB⟩
    · cases h
  · split at h
    · rename_i t n' r1 hp
      split at h
      · rename_i m' r2 hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hw := puN_wf _ _ _ _ _ hp hs.tail
        obtain ⟨b, rfl, hB⟩ := snd_u64 hp hs.tail
        have hw2 := puN_wf _ _ _ _ _ hq hs.tail.right
        obtain ⟨b2, rfl, hB2⟩ := snd_u64 hq hs.tail.right
        exact ⟨[1] ++ b ++ b2, by simp, Blimits.prod1 (n' := n') (m' := m') (by simp [uok' hw, uok' hw2]) rfl rfl rfl rfl
          (by simp [uok' hw]) hB rfl (by simp [uok' hw2]) hB2⟩
      · cases h
    · cases h
  · split at h
    · rename_i t n' r1 hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hw := puN_wf _ _ _ _ _ hp hs.tail
      obtain ⟨b, rfl, hB⟩ := snd_u64 hp hs.tail
      exact ⟨[4] ++ b, rfl, Blimits.prod2 (n' := n') (by simp [uok' hw]) rfl rfl rfl rfl (by simp [uok' hw]) hB⟩
    · cases h
  · split at h
    · rename_i t n' r1 hp
      split at h
      · rename_i m' r2 hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hw := puN_wf _ _ _ _ _ hp hs.tail
        obtain ⟨b, rfl, hB⟩ := snd_u64 hp hs.tail
        have hw2 := puN_wf _ _ _ _ _ hq hs.tail.right
        obtain ⟨b2, rfl, hB2⟩ := snd_u64 hq hs.tail.right
        exact ⟨[5] ++ b ++ b2, by simp, Blimits.prod3 (n' := n') (m' := m') (by simp [uok' hw, uok' hw2]) rfl rfl rfl rfl
          (by simp [uok' hw]) hB rfl (by simp [uok' hw2]) hB2⟩
      · cases h
    · cases h
  · cases h

/-! ## 되풀이 -/

theorem snd_rep {α : Type} {G : List Nat → α → Prop} {W : α → Prop} {p : Nat → P α} {f : Nat}
    (hp : ∀ {s v r}, p f s = some (v, r) → AllB s → W v → ∃ b, s = b ++ r ∧ G b v) :
    ∀ (k : Nat) (s : List Nat) (vs : List α) (r : List Nat), prep p f k s = some (vs, r) → AllB s →
    (∀ v ∈ vs, W v) → ∃ ws, s = ws.flatten ++ r ∧ ws.length = k ∧ Each G ws vs := by
  intro k
  induction k with
  | zero =>
    intro s vs r h _ _
    simp only [prep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, Each.nil⟩
  | succ k ih =>
    intro s vs r h hs hw
    simp only [prep] at h
    split at h
    · rename_i x s1 hx
      split at h
      · rename_i xs s2 hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨b, rfl, hB⟩ := hp hx hs (hw x List.mem_cons_self)
        obtain ⟨ws, rfl, hl, hE⟩ := ih _ _ _ hxs hs.right (fun v hv => hw v (List.mem_cons_of_mem _ hv))
        exact ⟨b :: ws, by simp, by simp [hl], Each.cons hB hE⟩
      · cases h
    · cases h

theorem snd_star {α : Type} {G : List Nat → α → Prop} {W : α → Prop} {q : P α} {stop : Nat → Bool}
    (hq : ∀ {s v r}, q s = some (v, r) → AllB s → W v → ∃ b, s = b ++ r ∧ G b v) :
    ∀ (h : Nat) (s : List Nat) (vs : List α) (r : List Nat), pstar q stop h s = some (vs, r) → AllB s →
    (∀ v ∈ vs, W v) → ∃ ws, s = ws.flatten ++ r ∧ Each G ws vs ∧ ∃ k t, r = k :: t ∧ stop k = true := by
  intro h
  induction h with
  | zero => intro s vs r e; simp [pstar] at e
  | succ h ih =>
    intro s vs r e hs hw
    match s, e with
    | k :: t, e =>
      simp only [pstar] at e
      split at e
      · rename_i hk
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨[], rfl, Each.nil, k, t, rfl, hk⟩
      · split at e
        · rename_i x s1 hx
          split at e
          · rename_i xs s2 hxs
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨b, hb, hB⟩ := hq hx hs (hw x List.mem_cons_self)
            rw [hb] at hs
            obtain ⟨ws, rfl, hE, hst⟩ := ih _ _ _ hxs hs.right (fun v hv => hw v (List.mem_cons_of_mem _ hv))
            exact ⟨b :: ws, by rw [hb]; simp, Each.cons hB hE, hst⟩
          · cases e
        · cases e

theorem snd_list {α : Type} {G : List Nat → α → Prop} {W : α → Prop} {p : Nat → P α} {f : Nat}
    (hp : ∀ {s v r}, p f s = some (v, r) → AllB s → W v → ∃ b, s = b ++ r ∧ G b v)
    {s : List Nat} {vs : List α} {r : List Nat} (h : plist p f s = some (vs, r)) (hs : AllB s) (hw : ∀ v ∈ vs, W v) :
    ∃ b, s = b ++ r ∧ Blist α G b vs := by
  unfold plist at h
  split at h
  · rename_i n' s1 hn
    have hnw := puN_wf _ _ _ _ _ hn hs
    obtain ⟨b, rfl, hB⟩ := snd_u32 hn hs
    obtain ⟨ws, rfl, hl, hE⟩ := snd_rep hp _ _ _ _ h hs.right hw
    refine ⟨b ++ ws.flatten, by simp, Blist.prod0 (n' := n') (v7 := ws) ?_ rfl rfl (by simp [uok' hnw]) hB rfl rfl
      hE.1 hl hE.2⟩
    rw [hE.1, hl]
    simp
  · cases h

theorem Each.mem {α : Type} {G : List Nat → α → Prop} {ws : List (List Nat)} {vs : List α} (h : Each G ws vs) :
    ∀ v ∈ vs, ∃ w, G w v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨ws[i]'(by rw [← h.1]; exact hi), h.2 i (by rw [← h.1]; exact hi) _ _ (List.getElem?_eq_getElem _)
    (List.getElem?_eq_getElem _)⟩

theorem byte_wf_of {b : List Nat} {v : byte} (h : Bbyte b v) : byte.wf v := by
  obtain ⟨k, rfl, rfl, hk⟩ := Bbyte_inv h
  exact byte.wf.«%» (by simp; omega)

theorem snd_fN {f N' : Nat} {s : List Nat} {v : fN N'} {r : List Nat} (h : pfN f N' s = some (v, r)) (hs : AllB s) :
    ∃ b, s = b ++ r ∧ BfN N' b v := by
  unfold pfN at h
  split at h
  · rename_i c hc
    split at h
    · rename_i bs s1 hb
      split at h
      · rename_i v' hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ws, rfl, hl, hE⟩ := snd_rep (W := fun _ => True) (fun h hs _ => snd_byteF h hs) _ _ _ _ hb hs
          (fun _ _ => trivial)
        refine ⟨ws.flatten, rfl, BfN.prod0 (v3 := ws) (by rw [inv_fbytes_eq]; exact hv)
          (fun x hx => by obtain ⟨w, hw⟩ := hE.mem x hx; exact byte_wf_of hw) rfl rfl hE.1 (by rw [hl]; exact hc) hE.2⟩
      · cases h
    · cases h
  · cases h

/-- 원소 파서가 적격까지 주면 목록의 원소도 모두 적격이다 -/
theorem prep_wf {α : Type} {W : α → Prop} {p : Nat → P α} {f : Nat}
    (hp : ∀ {s v r}, p f s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r) :
    ∀ (k : Nat) (s : List Nat) (vs : List α) (r : List Nat), prep p f k s = some (vs, r) → AllB s → ∀ v ∈ vs, W v := by
  intro k
  induction k with
  | zero =>
    intro s vs r h _
    simp only [prep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ k ih =>
    intro s vs r h hs
    simp only [prep] at h
    split at h
    · rename_i x s1 hx
      split at h
      · rename_i xs s2 hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, b, rfl⟩ := hp hx hs
        intro v hv
        cases hv with
        | head => exact hw
        | tail _ hv => exact ih _ _ _ hxs hs.right v hv
      · cases h
    · cases h

/-- 원소의 적격을 파서가 주는 목록 -/
theorem snd_list' {α : Type} {G : List Nat → α → Prop} {W : α → Prop} {p : Nat → P α} {f : Nat}
    (hp : ∀ {s v r}, p f s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r ∧ G b v)
    {s : List Nat} {vs : List α} {r : List Nat} (h : plist p f s = some (vs, r)) (hs : AllB s) :
    (∀ v ∈ vs, W v) ∧ ∃ b, s = b ++ r ∧ Blist α G b vs := by
  have hw : ∀ v ∈ vs, W v := by
    unfold plist at h
    split at h
    · rename_i n' s1 hn
      obtain ⟨b, rfl, _⟩ := snd_u32 hn hs
      exact prep_wf (fun hx hs => let ⟨w, b, e, _⟩ := hp hx hs; ⟨w, b, e⟩) _ _ _ _ h hs.right
    · cases h
  exact ⟨hw, snd_list (fun hx hs _ => (hp hx hs).2) h hs hw⟩

/-- 바이트 되풀이의 원소는 적격이다 -/
theorem Each_byte_wf {ws : List (List Nat)} {vs : List byte} (h : Each (fun b v => Bbyte b v) ws vs) :
    ∀ v ∈ vs, byte.wf v := by
  intro v hv
  obtain ⟨w, hw⟩ := Each.mem h v hv
  exact byte_wf_of hw


/-! ## 적격을 내는 되풀이 -/

theorem snd_rep' {α : Type} {G : List Nat → α → Prop} {W : α → Prop} {p : Nat → P α} {f : Nat}
    (hp : ∀ {s v r}, p f s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r ∧ G b v)
    (k : Nat) (s : List Nat) (vs : List α) (r : List Nat) (h : prep p f k s = some (vs, r)) (hs : AllB s) :
    (∀ v ∈ vs, W v) ∧ ∃ ws, s = ws.flatten ++ r ∧ ws.length = k ∧ Each G ws vs := by
  have hw := prep_wf (fun hx hs => let ⟨w, b, e, _⟩ := hp hx hs; ⟨w, b, e⟩) _ _ _ _ h hs
  exact ⟨hw, snd_rep (fun hx hs _ => (hp hx hs).2) _ _ _ _ h hs hw⟩

theorem pstar_wf {α : Type} {W : α → Prop} {q : P α} {stop : Nat → Bool}
    (hq : ∀ {s v r}, q s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r) :
    ∀ (h : Nat) (s : List Nat) (vs : List α) (r : List Nat), pstar q stop h s = some (vs, r) → AllB s →
    ∀ v ∈ vs, W v := by
  intro h
  induction h with
  | zero => intro s vs r e; simp [pstar] at e
  | succ h ih =>
    intro s vs r e hs
    match s, e with
    | k :: t, e =>
      simp only [pstar] at e
      split at e
      · simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp
      · split at e
        · rename_i x s1 hx
          split at e
          · rename_i xs s2 hxs
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨hw, b, hb⟩ := hq hx hs
            rw [hb] at hs
            intro v hv
            cases hv with
            | head => exact hw
            | tail _ hv => exact ih _ _ _ hxs hs.right v hv
          · cases e
        · cases e

theorem snd_star' {α : Type} {G : List Nat → α → Prop} {W : α → Prop} {q : P α} {stop : Nat → Bool}
    (hq : ∀ {s v r}, q s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r ∧ G b v)
    (h : Nat) (s : List Nat) (vs : List α) (r : List Nat) (e : pstar q stop h s = some (vs, r)) (hs : AllB s) :
    (∀ v ∈ vs, W v) ∧ ∃ ws, s = ws.flatten ++ r ∧ Each G ws vs ∧ ∃ k t, r = k :: t ∧ stop k = true := by
  have hw := pstar_wf (fun hx hs => let ⟨w, b, e, _⟩ := hq hx hs; ⟨w, b, e⟩) _ _ _ _ e hs
  exact ⟨hw, snd_star (fun hx hs _ => (hq hx hs).2) _ _ _ _ e hs hw⟩

theorem u64_wf {f : Nat} {s : List Nat} {v : u64} {r : List Nat} (h : pu64 f s = some (v, r)) (hs : AllB s) :
    uN.wf 64 v := puN_wf _ _ _ _ _ h hs


theorem snd_u32' {f : Nat} {s : List Nat} {v : u32} {r : List Nat} (h : pu32 f s = some (v, r)) (hs : AllB s) :
    uN.wf 32 v ∧ ∃ b, s = b ++ r ∧ Bu32 b v := ⟨u32_wf h hs, snd_u32 h hs⟩

theorem snd_u64' {f : Nat} {s : List Nat} {v : u64} {r : List Nat} (h : pu64 f s = some (v, r)) (hs : AllB s) :
    uN.wf 64 v ∧ ∃ b, s = b ++ r ∧ Bu64 b v := ⟨u64_wf h hs, snd_u64 h hs⟩

theorem snd_uN' {f N' : Nat} {s : List Nat} {v : uN N'} {r : List Nat} (h : puN f N' s = some (v, r)) (hs : AllB s) :
    uN.wf N' v ∧ ∃ b, s = b ++ r ∧ BuN N' b v := ⟨puN_wf _ _ _ _ _ h hs, snd_uN h hs⟩

theorem snd_sN' {f N' : Nat} {s : List Nat} {v : sN N'} {r : List Nat} (h : psN f N' s = some (v, r)) (hs : AllB s) :
    sN.wf N' v ∧ ∃ b, s = b ++ r ∧ BsN N' b v := ⟨psN_wf _ _ _ _ _ h hs, snd_sN h hs⟩


theorem snd_iN' {f N' : Nat} {s : List Nat} {v : iN N'} {r : List Nat} (h : piN f N' s = some (v, r)) (hs : AllB s) :
    iN.wf N' v ∧ ∃ b, s = b ++ r ∧ BiN N' b v := by
  refine ⟨?_, snd_iN h hs⟩
  unfold piN at h
  split at h
  · split at h
    · rename_i v' hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [bind_some_eq] at hc
      destr
      exact ok_uwf ‹_›
    · cases h
  · cases h

theorem inv_fbytes_wf {N : Nat} {bs : List byte} {z : fN N} (h : «$inv_fbytes_» N bs = some z) : fN.wf N z := by
  unfold «$inv_fbytes_» at h
  split at h
  · rename_i hz
    cases h
    exact (Classical.choose_spec hz).1
  · cases h

theorem snd_fN' {f N' : Nat} {s : List Nat} {v : fN N'} {r : List Nat} (h : pfN f N' s = some (v, r)) (hs : AllB s) :
    fN.wf N' v ∧ ∃ b, s = b ++ r ∧ BfN N' b v := by
  refine ⟨?_, snd_fN h hs⟩
  unfold pfN at h
  split at h
  · split at h
    · split at h
      · rename_i v' hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [bind_some_eq] at hv
        destr
        rw [← inv_fbytes_eq] at *
        exact inv_fbytes_wf ‹_›
      · cases h
    · cases h
  · cases h

theorem snd_byteF' {f : Nat} {s : List Nat} {v : byte} {r : List Nat} (h : pbyteF f s = some (v, r)) (hs : AllB s) :
    byte.wf v ∧ ∃ b, s = b ++ r ∧ Bbyte b v := by
  obtain ⟨b, hb, d⟩ := snd_byteF h hs
  exact ⟨byte_wf_of d, b, hb, d⟩

theorem snd_limits' {f : Nat} {s : List Nat} {v : addrtype × limits} {r : List Nat} (h : plimits f s = some (v, r))
    (hs : AllB s) : limits.wf v.2 ∧ ∃ b, s = b ++ r ∧ Blimits b v := by
  refine ⟨?_, snd_limits h hs⟩
  unfold plimits at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try cases h)
  all_goals (try (rename_i hp _ _ hq
                  obtain ⟨b, rfl, -⟩ := snd_u64 hp hs.tail
                  have w1 := puN_wf _ _ _ _ _ hp hs.tail
                  have w2 := puN_wf _ _ _ _ _ hq (fun x hx => hs x (by simp [hx]))
                  exact limits.wf.«[%..%]» w1 (fun _ h => by cases h; exact w2)))
  all_goals exact limits.wf.«[%..%]» (puN_wf _ _ _ _ _ ‹_› hs.tail) (fun _ h => by cases h)

end Jeongbon.Decode
