import Jeongbon.Elab.Go

/-!
# 검증 조건 닫기 (`wpe_vc`)

엘라보레이터가 남긴 순수 조건을 닫는다. 순서:
1. 합류 사실(`JoinFact`)을 펴고, 가정의 ∧·∃·∨를 모두 헤친다(∨는 목표를 나눈다). 변수 등식은 대입한다.
2. 나머지 식을 정리한다(`(a + b % M) % M = (a + b) % M`).
3. 펼치기: 재귀 명세 함수 `f … a`와 `f … b`가 함께 나오고 `a = b + d`(d ≤ 8)가 `omega`로 서면
   `f … a`를 `f … b`에서 d번 펼친 식과 같다는 가정을 더한다.
4. 합동(Ackermann): 같은 함수의 두 항 `f … a`, `f … b`(마지막 인자만 다름)에서 `a = b`가 `omega`로 서면
   두 항이 같다는 가정을 더한다. 메모리 읽기 `sld32`의 주소가 모양만 다르고 값이 같은 경우가 여기서 풀린다.
5. `omega`.

함수 목록은 `wpe_vc [f, g]`로 준다. `sld32`는 늘 들어간다.
-/

namespace Jeongbon.Elab

open Lean Elab Tactic Meta
open Jeongbon.Wasm Jeongbon.Rules

/-- i32 값의 적격성은 범위 조건 -/
theorem val_wf_i32_iff {a : Nat} : val.wf (val.CONST .I32 (uN.«%» a)) ↔ a < 2 ^ 32 := by
  constructor
  · intro h
    cases h with
    | CONST h =>
      cases h with
      | «%» h => simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind] at h; omega
  · intro h; exact val.wf.CONST (u32wf a h)

theorem instr_wf_i32_iff {a : Nat} : instr.wf (instr.CONST .I32 (uN.«%» a)) ↔ a < 2 ^ 32 := by
  constructor
  · intro h
    cases h with
    | CONST h =>
      cases h with
      | «%» h => simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind] at h; omega
  · intro h
    have := Jeongbon.Logic.wfL_vals (vals := [val.CONST .I32 (uN.«%» a)]) (by simpa using val_wf_i32_iff.mpr h)
    exact this _ (by simp [val.to_instr])

theorem wfL_cons_iff {a : instr} {l : List instr} :
    Jeongbon.Logic.WfL (a :: l) ↔ instr.wf a ∧ Jeongbon.Logic.WfL l := by
  simp [Jeongbon.Logic.WfL]

theorem wfL_nil_iff : Jeongbon.Logic.WfL [] ↔ True := by simp [Jeongbon.Logic.WfL]

/-- 가정의 ∧·∃·∨를 헤친다. 목표 여럿을 돌려준다. -/
partial def destructHyps (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``Or 2 then
      let gs ← g.cases d.fvarId
      let mut out := []
      for s in gs do out := out ++ (← destructHyps s.mvarId)
      return out
  return [g]

/-- 산술 명제인가: 자연수 등식·부등식을 ∧∨¬∃로 묶은 것 -/
partial def isArithProp (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isConstOf ``True || t.isConstOf ``False then return true
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 || t.isAppOfArity ``Iff 2 then
    return (← isArithProp (t.getArg! 0)) && (← isArithProp (t.getArg! 1))
  if t.isAppOfArity ``Not 1 then return ← isArithProp t.appArg!
  if t.isAppOfArity ``Jeongbon.Rules.JoinFact 1 then return ← isArithProp t.appArg!
  if t.isAppOfArity ``Exists 2 then
    let ty := t.getArg! 0
    unless ty.isConstOf ``Nat do return false
    let .lam n ty b bi := t.getArg! 1 | return false
    return ← withLocalDecl n bi ty fun x => isArithProp (b.instantiate1 x)
  if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 then
    return (t.getArg! 0).isConstOf ``Nat
  if t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``GT.gt 4 || t.isAppOfArity ``GE.ge 4 then
    return (t.getArg! 0).isConstOf ``Nat
  return false

/-- 산술이 아닌 가정(상태, 계약, 힌트 …)을 지운다: 뒤의 `simp … at *`와 `omega`가 가볍게 -/
def clearNonArith (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← Meta.isProp t do continue
    unless ← isArithProp t do g ← g.tryClear d.fvarId; continue
    -- 항진 범위 `a % K < K`는 정보가 없고 omega를 무겁게 한다
    if t.isAppOfArity ``LT.lt 4 then
      let a := t.appFn!.appArg!
      if a.isAppOfArity ``HMod.hMod 6 && a.appArg! == t.appArg! then g ← g.tryClear d.fvarId
  return g

/-- `x = e`(x는 자연수 변수, e에 x 없음) 꼴 가정을 대입한다 -/
partial def substNatVars (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (ty, a, b) := t.eq? | continue
    unless ty.isConstOf ``Nat do continue
    let ok (x e : Expr) := x.isFVar && !(e.containsFVar x.fvarId!)
    if ok a b || ok b a then
      -- `subst`는 우변을 whnf해 큰 리터럴(`x + 4294967294`)에서 터진다: substCore를 바로 쓴다
      let r ← observing? (Lean.Meta.substCore g d.fvarId (symm := !(ok a b)))
      if let some (_, g') := r then return ← substNatVars g'
  return g

/-- 식 안의, 머리가 `fns` 중 하나인 적용들 -/
partial def collectApps (fns : Array Name) (e : Expr) : Array Expr :=
  go e #[]
where
  go (x : Expr) (acc : Array Expr) : Array Expr :=
    let acc := match x.getAppFn.constName? with
      | some n => if fns.contains n && x.getAppNumArgs > 0 && !acc.contains x then acc.push x else acc
      | none => acc
    match x with
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => acc

/-- 2의 거듭제곱이면 지수 -/
def log2Exact? (c : Nat) : Option Nat :=
  if c == 0 then none else
  let k := Nat.log2 c
  if 2 ^ k == c then some k else none

/-- 식 안의 `x &&& c`(c는 수 리터럴) -/
partial def collectAnds (e : Expr) : Array (Expr × Nat) :=
  go e #[]
where
  go (x : Expr) (acc : Array (Expr × Nat)) : Array (Expr × Nat) :=
    let acc := if x.isAppOfArity ``HAnd.hAnd 6 then
        match (x.getArg! 5).nat? <|> (x.getArg! 5).rawNatLit? with
        | some c => if acc.contains (x.getArg! 4, c) then acc else acc.push (x.getArg! 4, c)
        | none => acc
      else acc
    match x with
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .mdata _ b => go b acc
    | _ => acc

/-- 추적 출력 (바로 내보낸다: 메모리 초과로 죽어도 남게) -/
def vlog (msg0 : String) : IO Unit := do
  let msg := s!"[{← IO.monoMsNow}] " ++ msg0
  let e ← IO.getStderr
  e.putStrLn msg; e.flush
  -- 엘라보레이션 중 표준 오류는 메시지로 모였다가 끝에 나온다: 죽어도 남게 파일에도 쓴다
  if let some path ← IO.getEnv "WPE_TRACE_FILE" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn msg; h.flush

/-- 계산 예산(하트비트, 천 단위) 안에서만 돌린다 -/
def withBudget {α} (n : Nat) (x : TacticM α) : TacticM α := do
  let h ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000, initHeartbeats := h }) x

/-- 식에 든 자유 변수 -/
def fvarsOf (e : Expr) : Array FVarId :=
  (Lean.collectFVars {} e).fvarIds

/-- `omega`로 `p`를 증명해 본다. `p`의 변수와 (두 단계까지) 이어진 가정만 남긴 문맥에서 한다:
가정이 많으면 `omega`가 원자마다 경우를 나눠 느리다. -/
def omegaProves (p : Expr) : TacticM (Option Expr) := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    -- 관련 변수 닫기
    let mut rel : Std.HashSet FVarId := {}
    for v in fvarsOf p do rel := rel.insert v
    for _ in [0:2] do
      for d in lctx do
        if d.isImplementationDetail then continue
        unless ← Meta.isProp d.type do continue
        let vs := fvarsOf (← instantiateMVars d.type)
        if vs.any rel.contains then
          for v in vs do rel := rel.insert v
    let mut drop : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      unless ← Meta.isProp d.type do continue
      let vs := fvarsOf (← instantiateMVars d.type)
      unless vs.isEmpty || vs.any rel.contains do drop := drop.push d.fvarId
    let m ← mkFreshExprMVar p
    let saved ← saveState
    tryCatchRuntimeEx (do
      let mut gm := m.mvarId!
      for f in drop.reverse do
        gm ← gm.tryClear f
      let gs ← withBudget 30000 (Tactic.run gm (evalTactic (← `(tactic| omega))))
      if gs.isEmpty then
        -- 성공하면 상태를 그대로 둔다 (omega가 만든 보조 정리가 환경에 남아야 한다)
        return some (← instantiateMVars m)
      restoreState saved; return none)
      (fun _ => do restoreState saved; return none)

/-- 가정 `h : p`를 더한다 -/
def addHyp (p pf : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let g' ← g.assert `_vc p pf
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

/-- 원자 모으기: 목표와 명제 가정 -/
def atoms (fns : Array Name) : TacticM (Array Expr) := withMainContext do
  let mut acc := collectApps fns (← instantiateMVars (← getMainTarget))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do continue
    let t ← instantiateMVars d.type
    if t.isForall then continue
    for a in collectApps fns t do
      unless acc.contains a do acc := acc.push a
  -- 완전히 적용된 것(값이 자연수)만: `asm S m p n`의 부분 적용 `asm S m` 등은 뺀다
  acc.filterM fun a => do
    try return (← whnfR (← inferType a)).isConstOf ``Nat catch _ => return false

/-- 마지막 인자만 다른 두 항인가 -/
def sameButLast (a b : Expr) : Bool :=
  a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs && a.getAppNumArgs > 0 &&
    (List.range (a.getAppNumArgs - 1)).all fun i => a.getArg! i == b.getArg! i

/-- 펼치기: `f … a`, `f … b`, `a = b + d` → `f … a = (f … (b + d)을 d번 펼친 식)` -/
def unrollStep (recFns : Array Name) (fns : Array Name) (done : IO.Ref (Array (Expr × Expr))) :
    TacticM Bool := withMainContext do
  let ats ← atoms fns
  for t1 in ats do
    let some n := t1.getAppFn.constName? | continue
    unless recFns.contains n do continue
    for t2 in ats do
      unless t1 != t2 && sameButLast t1 t2 do continue
      if (← done.get).contains (t1, t2) then continue
      done.modify (·.push (t1, t2))
      let a := t1.appArg!
      let b := t2.appArg!
      for d in [1:9] do
        let bd ← mkAppM ``HAdd.hAdd #[b, mkNatLit d]
        let some pf ← omegaProves (← mkEq a bd) | continue
        -- f … a = f … (b + d), 그 뒤 펼친다
        let t1' := mkApp t1.appFn! bd
        let e1 ← mkCongrArg t1.appFn! pf
        let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold n])
          (congrTheorems := ← getSimpCongrTheorems)
        let (res, _) ← simp t1' ctx
        -- 펼쳐지지 않으면(패턴이 안 맞음) 더 큰 d를 본다
        if res.expr == t1' then continue
        let pf2 ← res.getProof
        let p ← mkEq t1 res.expr
        addHyp p (← mkEqTrans e1 pf2)
        return true
  return false

/-- 바닥: 재귀 함수 `f … a`에서 `a = c`(c < 4)가 서면 `f … a = (f … c를 펼친 식)` -/
def baseStep (recFns : Array Name) (fns : Array Name) : TacticM Unit := withMainContext do
  let ats ← atoms fns
  for t in ats do
    let some n := t.getAppFn.constName? | continue
    unless recFns.contains n do continue
    if ← getBoolOption `wpe.trace then vlog s!"vc: base atom {← ppExpr t}"
    for c in [0:4] do
      let lit := mkNatLit c
      if t.appArg! == lit then break
      let some pf ← omegaProves (← mkEq t.appArg! lit) | continue
      if ← getBoolOption `wpe.trace then vlog s!"vc: base = {c}"
      let t0 := mkApp t.appFn! lit
      let e1 ← mkCongrArg t.appFn! pf
      let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold n])
        (congrTheorems := ← getSimpCongrTheorems)
      let (res, _) ← simp t0 ctx
      addHyp (← mkEq t res.expr) (← mkEqTrans e1 (← res.getProof))
      break
    -- 인자가 리터럴이면 그 자리에서 펼친다
    if let some c := t.appArg!.nat? then
      if c < 4 then
        let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold n])
          (congrTheorems := ← getSimpCongrTheorems)
        let (res, _) ← simp t ctx
        if res.expr != t then addHyp (← mkEq t res.expr) (← res.getProof)

/-- `f … (y + d)`를 새 변수 `y`에 대해 펼친다: `(fun y => 펼친 식, fun y => 증명)`. 안 펼쳐지면 none.
증명에는 명제를 적어 둔다(`id`): 펼치기는 정의상 등식이라 증명이 `rfl`인데, `y`에 `w - 4294967253` 같은 식을 넣은 뒤에 커널이
확인하게 두면 큰 수를 한 칸씩 편다. 변수 `y`로 한 번만 확인하고 대입은 그대로 쓴다. -/
def unfoldAt (t : Expr) (n : Name) (d : Nat) : MetaM (Option (Expr × Expr)) :=
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let ty := mkApp t.appFn! (← mkAppM ``HAdd.hAdd #[y, mkNatLit d])
    let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold n])
      (congrTheorems := ← getSimpCongrTheorems)
    let (res, _) ← simp ty ctx
    if res.expr == ty then return none
    let pf ← mkExpectedTypeHint (← res.getProof) (← mkEq ty res.expr)
    return some (← mkLambdaFVars #[y] res.expr, ← mkLambdaFVars #[y] pf)

/-- 정의 펼치기(함수 공리 꺼내기). 짝 모드 뒤 홑 모드: 재귀 함수 원자 `f … a`마다, `a ≥ d`가 서는 가장 작은 `d`(≤ 8)로
`f … a = f … ((a - d) + d)`를 만든 뒤 정의를 한 번 펼친다(펼쳐질 때만). 새로 생긴 원자는 합동으로 기존 원자와 잇는다. -/
def instStep (recFns : Array Name) (fns : Array Name) (done : IO.Ref (Array Expr)) (single : Bool) : TacticM Bool := do
  let ats ← withMainContext (atoms fns)
  let mut progress := false
  -- 짝 모드: `f … a`, `f … b`, `a = b + d`(d ≤ 8)이면 `f … (b + d)`를 `f … b`까지 펼친다
  for t in ats do
    let some n := t.getAppFn.constName? | continue
    unless recFns.contains n do continue
    if (← done.get).contains t then continue
    for t2 in ats do
      unless t != t2 && sameButLast t t2 do continue
      let a := t.appArg!
      let b := t2.appArg!
      -- 아래 원자의 인자에 나머지(`%`)가 있으면 짝으로 펼치지 않는다: 새 원자 `f (b % M + d)`와
      -- 다른 원자를 잇는 데 omega가 나머지 추론을 해야 하고, M = 2^32에서 메모리가 터진다(홑 모드가 맡는다)
      if (b.find? (·.isAppOf ``HMod.hMod)).isSome then continue
      let mut hit := false
      for d in [1:9] do
        let some pf ← withMainContext (do omegaProves (← mkEq a (← mkAppM ``HAdd.hAdd #[b, mkNatLit d]))) | continue
        let some (rhs, prf) ← withMainContext (unfoldAt t n d) | break
        withMainContext do
          addHyp (← mkEq t (rhs.beta #[b]).headBeta) (← mkEqTrans (← mkCongrArg t.appFn! pf) (mkApp prf b))
        hit := true
        break
      if hit then
        done.modify (·.push t)
        progress := true
        break
  -- 홑 모드: 짝이 없는 원자는 한 번만 펼친다
  if !single then return progress
  for t in ats do
    let some n := t.getAppFn.constName? | continue
    unless recFns.contains n do continue
    if (← done.get).contains t then continue
    done.modify (·.push t)
    let a := t.appArg!
    if a.nat?.isSome || a.rawNatLit?.isSome then continue
    for d in [1:9] do
      let some _ ← withMainContext (do omegaProves (← mkAppM ``LE.le #[mkNatLit d, a])) | break
      -- 먼저 펼쳐지는지 새 변수로 본다 (인자 속 큰 리터럴을 whnf하지 않게)
      let unf? ← withMainContext <| unfoldAt t n d
      let some (rhs, prf) := unf? | continue
      -- `a = y + d`인 새 변수 `y`를 꺼낸다 (뺄셈 없이: omega가 경우를 나누지 않게)
      withMainContext do
        let as ← Term.exprToSyntax a
        let ds := Syntax.mkNumLit (toString d)
        evalTactic (← `(tactic| obtain ⟨_y, _hy⟩ : ∃ y, $as = y + $ds := ⟨$as - $ds, by omega⟩))
      withMainContext do
        let lctx ← getLCtx
        let some hy := lctx.lastDecl | throwError "wpe_vc: obtain 실패"
        let some (_, _, yplus) := (← instantiateMVars hy.type).eq? | throwError "wpe_vc: obtain 실패"
        let y := yplus.getArg! 4
        let rhs' := (rhs.beta #[y]).headBeta
        let prf' := mkApp prf y
        addHyp (← mkEq t rhs') (← mkEqTrans (← mkCongrArg t.appFn! (mkFVar hy.fvarId)) prf')
      progress := true
      break
  return progress

/-- 작은 범위 나누기: 재귀 함수의 인자 `a`가 `a < 4`이지만 값이 안 정해지면 `a = 0 ∨ … ∨ a = 3`으로 나눈다 -/
def splitSmall? (recFns : Array Name) (fns : Array Name) : TacticM (Option Expr) := withMainContext do
  let ats ← atoms fns
  for t in ats do
    let some n := t.getAppFn.constName? | continue
    unless recFns.contains n do continue
    let a := t.appArg!
    if a.nat?.isSome || a.rawNatLit?.isSome then continue
    let some _ ← omegaProves (← mkAppM ``LT.lt #[a, mkNatLit 4]) | continue
    -- 이미 정해졌으면 나누지 않는다
    let mut fixed := false
    for c in [0:4] do
      if (← omegaProves (← mkEq a (mkNatLit c))).isSome then fixed := true; break
    unless fixed do return some a
  return none

/-- 합동: `f … a`, `f … b`, `a = b` → `f … a = f … b` -/
def congrStep (fns : Array Name) (done : IO.Ref (Array (Expr × Expr))) : TacticM Bool := withMainContext do
  let ats ← atoms fns
  let mut added := false
  for i in [:ats.size] do
    for j in [i+1:ats.size] do
      let t1 := ats[i]!
      let t2 := ats[j]!
      unless sameButLast t1 t2 do continue
      if (← done.get).contains (t1, t2) then continue
      done.modify (·.push (t1, t2))
      let some pf ← omegaProves (← mkEq t1.appArg! t2.appArg!) | continue
      let eqpf ← mkCongrArg t1.appFn! pf
      -- 메모리 읽기는 아예 한 이름으로 바꾼다: `b01 (b = sld … a)`처럼 다른 원자 속에 든 것까지 같아져야 한다
      if t1.isAppOf ``sld || t1.isAppOf ``sld32 then
        let ps ← Term.exprToSyntax eqpf
        evalTactic (← `(tactic| (try simp only [$ps:term] at *)))
        return true
      addHyp (← mkEq t1 t2) eqpf
      added := true
  return added

/-- 곱의 순서: 변수끼리의 곱 `a * b`와 `b * a`가 함께 나오면 같다는 가정을 더한다 (`omega`에는 서로 다른 원자이다) -/
def mulStep : TacticM Unit := withMainContext do
  let mut ms : Array Expr := #[]
  let collect (e : Expr) (ms : Array Expr) : Array Expr :=
    (collectApps #[``HMul.hMul] e).foldl (init := ms) fun ms m =>
      if m.isAppOfArity ``HMul.hMul 6 && !m.hasLooseBVars && (m.getArg! 0).isConstOf ``Nat
        && !ms.contains m && (m.getArg! 4).nat?.isNone && (m.getArg! 5).nat?.isNone then ms.push m else ms
  ms := collect (← instantiateMVars (← getMainTarget)) ms
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do continue
    ms := collect (← instantiateMVars d.type) ms
  for i in [0:ms.size] do
    for j in [i+1:ms.size] do
      let (a, b) := (ms[i]!.getArg! 4, ms[i]!.getArg! 5)
      if a != b && ms[j]!.getArg! 4 == b && ms[j]!.getArg! 5 == a then
        withMainContext do addHyp (← mkEq ms[i]! ms[j]!) (mkApp2 (mkConst ``Nat.mul_comm) a b)

elab "wpe_is_exists" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOfArity ``Exists 2 do throwError "wpe: ∃ 아님"

/-- 마스크를 산술로: `x &&& (2^k-1) = x % 2^k`, `x &&& (2^32-2^k) = x / 2^k * 2^k`(x < 2^32일 때) -/
def maskStep : TacticM Unit := withMainContext do
  let mut es := collectAnds (← instantiateMVars (← getMainTarget))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    for a in collectAnds (← instantiateMVars d.type) do
      unless es.contains a do es := es.push a
  for (x, c) in es do
    let xs ← Term.exprToSyntax x
    let cs := Syntax.mkNumLit (toString c)
    if let some k := log2Exact? (c + 1) then
      let ks := Syntax.mkNumLit (toString k)
      evalTactic (← `(tactic| (try rw [show ($xs &&& $cs : Nat) = $xs % 2 ^ $ks from
        Nat.and_two_pow_sub_one_eq_mod $xs $ks] at *)))
    else if c < 2 ^ 32 then
      if let some k := log2Exact? (2 ^ 32 - c) then
        let ks := Syntax.mkNumLit (toString k)
        evalTactic (← `(tactic| (try rw [show ($xs &&& $cs : Nat) = $xs / 2 ^ $ks * 2 ^ $ks from
          land_align $ks (by omega) (by decide)] at *)))

syntax "wpe_vc" ("[" ident,* "]")? : tactic

/-- 순수 산술식인가: 사칙·나머지·거듭제곱·비교·논리 연결과 변수·수만 (함수 원자 없음) -/
def isPureArith (e : Expr) : Bool :=
  let ok : Name → Bool := fun n =>
    n ∈ [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``OfNat.ofNat,
      ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``Nat.succ, ``Nat] ||
    (match n with | .str _ s => s.startsWith "inst" | _ => false)
  (e.find? fun s => s.isApp && s.getAppFn.isConst && !ok s.getAppFn.constName!).isNone

/-- 메모리 읽기를 이름으로 바꾼 뒤 `omega`. `omega`는 원자끼리 정의상 같은지 견주는데, 읽기 둘의 주소에 큰 상수가 있으면
(`1048576 + 4*j`와 `(8*q + 1048580) % 2^32`) 그 셈을 하나씩 펴다가 재귀 상한에 걸린다. 겉모양이 같은 읽기만 같은 이름이 된다. -/
def omegaLd : TacticM Unit := do
  let isL (e : Expr) : Bool := !e.hasLooseBVars && (e.isAppOfArity ``sld32 4 || e.isAppOfArity ``sld 5)
  let g ← getMainGoal
  let g' ← g.withContext do
    let mut hs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← Meta.isProp d.type do continue
      let t ← instantiateMVars d.type
      if t.isForall && !t.isArrow then continue
      if (t.find? isL).isSome then hs := hs.push d.fvarId
    let (_, g) ← g.revert hs
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let rec find (e : Expr) (a : Array Expr) : Array Expr :=
        if isL e then (if a.contains e then a else a.push e) else
        match e with
        | .app f x => find x (find f a)
        | .forallE _ t b _ | .lam _ t b _ => find b (find t a)
        | .mdata _ b => find b a
        | _ => a
      let ls := find t #[]
      if ls.isEmpty then return g
      let ty ← withLocalDeclsD (ls.mapIdx fun i _ => (Name.mkSimple s!"_l{i}", fun _ => pure (mkConst ``Nat))) fun xs => do
        mkForallFVars xs (t.replace fun e => match ls.findIdx? (· == e) with | some i => some xs[i]! | none => none)
      let n ← mkFreshExprSyntheticOpaqueMVar ty
      g.assign (mkAppN n ls)
      return n.mvarId!
  replaceMainGoal [g']
  evalTactic (← `(tactic| (intros; with_reducible omega)))
elab "wpe_omega" : tactic => omegaLd

/-- 목표와 (두 단계까지) 이어진 가정만 남기고 예산 안에서 `omega`. 실패하면 상태를 되돌리고 false.
`pure`이면 함수 원자가 든 가정도 뺀다 (원자 비교가 정의를 펼쳐 비싸다). -/
def omegaGoal (budget : Nat) (pureOnly : Bool := false) : TacticM Bool := do
  let saved ← saveState
  tryCatchRuntimeEx (do
    let g ← getMainGoal
    let g' ← g.withContext do
      let lctx ← getLCtx
      let mut rel : Std.HashSet FVarId := {}
      for v in fvarsOf (← instantiateMVars (← g.getType)) do rel := rel.insert v
      for _ in [0:2] do
        for d in lctx do
          if d.isImplementationDetail then continue
          unless ← Meta.isProp d.type do continue
          let vs := fvarsOf (← instantiateMVars d.type)
          if vs.any rel.contains then
            for v in vs do rel := rel.insert v
      let mut gm := g
      for d in lctx.decls.toList.reverse do
        let some d := d | continue
        if d.isImplementationDetail then continue
        unless ← Meta.isProp d.type do continue
        let ty ← instantiateMVars d.type
        let vs := fvarsOf ty
        unless (vs.isEmpty || vs.any rel.contains) && (!pureOnly || isPureArith ty) do gm ← gm.tryClear d.fvarId
      pure gm
    setGoals [g']
    withBudget budget (evalTactic (← `(tactic| omega)))
    return true)
    (fun _ => do restoreState saved; return false)

/-- 검증 조건 예산(하트비트 천 단위): (처음 omega, 펼친 뒤 omega). 후보 검사는 작게 한다. -/
initialize vcBudget : DeclMap (Nat × Nat) ← IO.mkRef {}

/-- 목표 하나에 대한 산술 마무리: 펼치기, 바닥, 작은 범위 나누기, 합동, omega -/
partial def vcArith (recFns : Array Name) (depth : Nat := 0) : TacticM Unit := do
  let fns := recFns ++ #[``sld32, ``sld]
  let tr ← getBoolOption `wpe.trace
  -- 0. 그냥 omega로 되면 끝 (펼치기는 원자를 늘려 omega를 무겁게 한다)
  let (b0, b1) ← vcBudget.get' (30000, 200000)
  if isPureArith (← instantiateMVars (← getMainTarget)) then
    if ← omegaGoal b0 (pureOnly := true) then return
  if ← omegaGoal b0 then return
  -- 1. 짝 펼치기 → 2. 홑 펼치기: 단계마다 바닥·합동 뒤 omega. 필요한 만큼만 원자를 늘린다
  let idone ← IO.mkRef #[]
  let cdone ← IO.mkRef #[]
  for single in [false, true] do
    let _ ← instStep recFns fns idone single
    baseStep recFns fns
    for _ in [0:12] do
      unless ← congrStep fns cdone do break
    mulStep
    if tr then withMainContext do vlog s!"vc: omega (깊이 {depth}, 홑 {single})\n{← ppGoal (← getMainGoal)}"
    if ← omegaGoal b1 then return
  -- 3. 실패하면 작은 범위의 재귀 인자 하나로 경우를 나눠 다시
  unless depth < 2 do throwError "wpe_vc: omega 실패"
  let some a ← splitSmall? recFns fns | throwError "wpe_vc: omega 실패"
  if tr then withMainContext do vlog s!"vc: split {← ppExpr a}"
  withMainContext do
    let as ← Term.exprToSyntax a
    evalTactic (← `(tactic| rcases (by omega : $as = 0 ∨ $as = 1 ∨ $as = 2 ∨ $as = 3) with _h | _h | _h | _h))
  let gs ← getGoals
  for g in gs do
    setGoals [g]
    vcArith recFns (depth + 1)

/-! ## 나머지 지우기: 구간으로 `t % M`을 `t - k·M`으로 (omega는 큰 법의 나머지에서 느리다) -/

/-- 구간과 근거 가정 -/
structure Iv where
  lo : Nat := 0
  hi : Option Nat := none
  deps : Array FVarId := #[]

/-- 가정에서 읽은 한쪽 경계: (식, 상한인가, 값, 가정) -/
abbrev Facts := Array (Expr × Bool × Nat × FVarId)

def litOf? (e : Expr) : MetaM (Option Nat) := (evalNat e).run

def scanFacts : MetaM Facts := do
  let mut fs : Facts := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t0 ← instantiateMVars d.type
    let neg := t0.isAppOfArity ``Not 1
    let t := if neg then t0.appArg! else t0
    if t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 then
      unless (← inferType t.appFn!.appArg!).isConstOf ``Nat do continue
      let s0 := t.isAppOfArity ``LT.lt 4
      -- ¬ a < b ↔ b ≤ a, ¬ a ≤ b ↔ b < a
      let a := if neg then t.appArg! else t.appFn!.appArg!
      let b := if neg then t.appFn!.appArg! else t.appArg!
      let strict := if neg then !s0 else s0
      if let some c ← litOf? b then
        if strict then
          if c > 0 then fs := fs.push (a, true, c - 1, d.fvarId)
        else fs := fs.push (a, true, c, d.fvarId)
      if let some c ← litOf? a then
        fs := fs.push (b, false, if strict then c + 1 else c, d.fvarId)
    else if (t.isAppOfArity ``Eq 3 && neg) || t.isAppOfArity ``Ne 3 then
      if (← litOf? t.appArg!) == some 0 then fs := fs.push (t.appFn!.appArg!, false, 1, d.fvarId)
  return fs

def ivAdd (x y : Iv) : Iv :=
  { lo := x.lo + y.lo, hi := (match x.hi, y.hi with | some a, some b => some (a + b) | _, _ => none),
    deps := x.deps ++ y.deps }

partial def ivOf (fs : Facts) (e : Expr) : MetaM Iv := do
  let mut r : Iv := {}
  if let some c ← litOf? e then
    r := { lo := c, hi := some c }
  else
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => r := ivAdd (← ivOf fs a) (← ivOf fs b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if let some c ← litOf? a then
        let y ← ivOf fs b
        r := { lo := c * y.lo, hi := y.hi.map (c * ·), deps := y.deps }
      else if let some c ← litOf? b then
        let x ← ivOf fs a
        r := { lo := c * x.lo, hi := x.hi.map (c * ·), deps := x.deps }
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let x ← ivOf fs a
      let y ← ivOf fs b
      r := { lo := (match y.hi with | some h => x.lo - h | none => 0), hi := x.hi.map (· - y.lo),
             deps := x.deps ++ y.deps }
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      if let some c ← litOf? b then
        if c > 0 then
          let x ← ivOf fs a
          r := { lo := x.lo / c, hi := x.hi.map (· / c), deps := x.deps }
    | (``HMod.hMod, #[_, _, _, _, a, b]) =>
      if let some c ← litOf? b then
        if c > 0 then
          let x ← ivOf fs a
          r := { hi := some (c - 1) }
          if let some h := x.hi then
            if x.lo / c == h / c then
              r := { lo := x.lo - (x.lo / c) * c, hi := some (h - (x.lo / c) * c), deps := x.deps }
    | _ => pure ()
  -- 이 식 자체에 대한 가정
  for (e', up, c, f) in fs do
    if e' == e then
      if up then
        if r.hi.all (c < ·) then r := { r with hi := some c, deps := r.deps.push f }
      else if c > r.lo then r := { r with lo := c, deps := r.deps.push f }
  return r

/-- 식 안의 `t % M` (M은 2 이상의 수) -/
partial def collectMods (e : Expr) (acc : Array (Expr × Nat)) : MetaM (Array (Expr × Nat)) := do
  let mut acc := acc
  if e.isApp then
    for a in e.getAppArgs do acc ← collectMods a acc
  if e.isAppOfArity ``HMod.hMod 6 && !e.hasLooseBVars then
    if let some c ← litOf? e.appArg! then
      if c > 1 && !(acc.any (·.1 == e)) then acc := acc.push (e, c)
  return acc

/-- 주 목표에서 구간으로 정해지는 나머지를 지운다 -/
def modElim : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let fs ← scanFacts
  let mut mods : Array (Expr × Nat) := #[]
  mods ← collectMods (← instantiateMVars (← g.getType)) mods
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do continue
    mods ← collectMods (← instantiateMVars d.type) mods
  let mut eqs : Array Expr := #[]
  for (e, M) in mods do
    let t := e.appFn!.appArg!
    let iv ← ivOf fs t
    let some h := iv.hi | continue
    unless iv.lo / M == h / M do continue
    let k := iv.lo / M
    -- `a + c - k·M`은 `a + (c - k·M)` 또는 `a - (k·M - c)`로 (펼치기가 `a - d` 꼴을 알아본다)
    let rhs ← if k == 0 then pure t else do
      let km := k * M
      match t.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, a, c]) =>
        match ← litOf? c with
        | some c =>
          if c == km then pure a
          else if c > km then mkAppM ``HAdd.hAdd #[a, mkNatLit (c - km)]
          else mkAppM ``HSub.hSub #[a, mkNatLit (km - c)]
        | none => mkAppM ``HSub.hSub #[t, mkNatLit km]
      | _ => mkAppM ``HSub.hSub #[t, mkNatLit km]
    let ty ← mkEq e rhs
    -- 근거 가정만 남긴 작은 문맥에서 omega
    let m ← mkFreshExprMVar ty
    let mut gm := m.mvarId!
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      unless ← Meta.isProp d.type do continue
      unless iv.deps.contains d.fvarId do gm ← gm.tryClear d.fvarId
    let ok ← tryCatchRuntimeEx (do
        let gs ← withBudget 20000 (Tactic.run gm (evalTactic (← `(tactic| omega))))
        pure gs.isEmpty) (fun _ => pure false)
    if ok then eqs := eqs.push (← instantiateMVars m)
  if eqs.isEmpty then return
  let mut g := g
  let mut hs : Array Ident := #[]
  for pf in eqs do
    let n ← mkFreshUserName `_md
    let (fv, g') ← (← g.assert n (← inferType pf) pf).intro1P
    g := g'
    hs := hs.push (mkIdent (← g.withContext fv.getUserName))
  setGoals [g]
  let hs' : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← hs.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
  evalTactic (← `(tactic| (try simp only [$hs',*] at *)))

/-- 주 목표의 검증 조건을 닫는다. 못 닫은 조건은 정리된 꼴로 목표에 남긴다. -/
theorem gcd_step (x y : Nat) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]
theorem gcd_end {x y : Nat} (h : x % y = 0) : Nat.gcd x y = y := by rw [← gcd_step, h, Nat.gcd_zero_right]
theorem gcd_lt {a b M : Nat} (ha : a < M) (hb : b < M) : (Nat.gcd a b < M) = True := eq_true <| by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simpa using hb
  · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b h) ha
attribute [wpe_rec] gcd_step gcd_end gcd_lt Nat.gcd_zero_left Nat.gcd_zero_right Nat.gcd_self Nat.gcd_one_left Nat.gcd_one_right
  Nat.pow_zero Nat.one_pow

/-- 되부름 후보가 있는 루프를 푸는 중인가 -/
initialize recOn : IO.Ref Bool ← IO.mkRef false

/-- 나누는 수가 식인 나머지와 몫 (`omega`는 모른다) -/
def varMods (e : Expr) (acc : Array Expr) : Array Expr := Id.run do
  let mut acc := acc
  let some x := e.find? (fun x => (x.isAppOfArity ``HMod.hMod 6 || x.isAppOfArity ``HDiv.hDiv 6) && !x.hasLooseBVars && x.appArg!.nat?.isNone && x.appArg!.rawNatLit?.isNone && (x.getArg! 0).isConstOf ``Nat && !acc.contains x) | return acc
  acc := acc.push x
  return acc

/-- 그런 나머지마다 `x % y ≤ x`, `x % y < y`(`y`가 0이 아닐 때), 몫마다 `x / y ≤ x`를 더한다 -/
elab "wpe_varmods" : tactic => do
  let ms ← withMainContext do
    let mut acc := #[]
    let mut es := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← Meta.isProp d.type then es := es.push (← instantiateMVars d.type)
    for e in es do
      for _ in [0:4] do acc := varMods e acc
    return acc
  for m in ms do
    withMainContext do
      let x ← Term.exprToSyntax m.appFn!.appArg!
      let y ← Term.exprToSyntax m.appArg!
      if m.isAppOf ``HMod.hMod then
        evalTactic (← `(tactic| have _hm := Nat.mod_le $x $y))
        let s ← saveState
        try Tactic.withoutRecover (evalTactic (← `(tactic| have _hm := Nat.mod_lt $x (show $y > 0 by omega))))
        catch _ => restoreState s
      else evalTactic (← `(tactic| have _hm := Nat.div_le_self $x $y))

/-- 되부름 걸음(`wpe_rec`)으로 고쳐 써서 닫는다 -/
macro "wpe_recfin" : tactic => `(tactic| (
  (try subst_vars)
  (try simp (disch := first | with_reducible assumption | omega) only [wpe_rec, Nat.zero_add, Nat.one_mul, Nat.mul_one, Nat.add_zero] at *)
  first | done | with_reducible assumption | with_reducible exact Eq.symm (by with_reducible assumption) | (wpe_varmods; omega)))

/-- 산술로, 안 되면 되부름 걸음으로 -/
def vcArithR (recFns : Array Name) : TacticM Unit := do
  unless ← recOn.get do
    let has ← withMainContext do
      if !(varMods (← instantiateMVars (← getMainTarget)) #[]).isEmpty then return true
      (← getLCtx).anyM fun d => do return !d.isImplementationDetail && !(varMods (← instantiateMVars d.type) #[]).isEmpty
    unless has do return ← vcArith recFns
  let g ← getMainGoal
  let saved ← saveState
  try
    Tactic.withoutRecover (evalTactic (← `(tactic| (wpe_recfin; done))))
  catch _ =>
    restoreState saved
    setGoals [g]
    vcArith recFns

def vcRun (recFns : Array Name) : TacticM Unit := do
    let tr ← getBoolOption `wpe.trace
    if tr then vlog "vc: start"
    replaceMainGoal [← clearNonArith (← getMainGoal)]
    evalTactic (← `(tactic| (try simp only [JoinFact] at *)))
    if (← getGoals).isEmpty then return
    let gs ← destructHyps (← getMainGoal)
    if tr then vlog s!"vc: {gs.length} goals"
    let mut rest := []
    for g in gs do
      setGoals [g]
      if tr then withMainContext do vlog s!"{← ppGoal (← getMainGoal)}"
      replaceMainGoal [← substNatVars (← getMainGoal)]
      maskStep
      if (← getGoals).isEmpty then continue
      evalTactic (← `(tactic| (try simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd,
        Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at *)))
      if (← getGoals).isEmpty then continue
      evalTactic (← `(tactic| (try simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_zero,
        List.cons.injEq, instr_const_i32_inj, val_const_i32_inj, val_const_i64_inj, instr_const_i64_inj, val_wf_i32_iff, instr_wf_i32_iff, wfL_cons_iff, wfL_nil_iff, uN.«%».injEq, and_true,
        true_and] at *)))
      if (← getGoals).isEmpty then continue
      modElim
      if (← getGoals).isEmpty then continue
      -- 결과 꼴 `∃ c, l.head? = some … ∧ …`는 첫 값으로 채운다. 목표의 ∧는 나눠서 각각
      evalTactic (← `(tactic| (try (wpe_is_exists; refine ⟨_, rfl, ?_⟩))))
      evalTactic (← `(tactic| (repeat' (wpe_is_and; refine ⟨?_, ?_⟩))))
      for g' in ← getGoals do
        setGoals [g']
        if ← g'.isAssigned then continue
        if tr then withMainContext do vlog s!"vc: arith\n{← ppGoal (← getMainGoal)}"
        -- 실패하면 되돌린다: 도중에 `g'`가 이미 채워져 있으면 남은 목표가 말없이 사라진다
        let saved ← saveState
        let ok ← tryCatchRuntimeEx (do vcArithR recFns; pure true) (fun e => do
          let m ← e.toMessageData.toString
          restoreState saved
          if tr then vlog s!"vc: failed: {m}"
          pure false)
        unless ok do rest := rest ++ [g']
    setGoals rest

/-- 후보 표지: `Tag i P`는 `P`. 묶음 검사에서 연언 성분의 번호를 지킨다 -/
def Tag (_ : Nat) (P : Prop) : Prop := P

/-- 묶음 검사: 주 목표가 `Tag 0 P₀ ∧ Tag 1 P₁ ∧ …`(n개)일 때 성분마다 닫히는지. 가정 정리는 한 번만 한다. -/
def vcRunTagged (recFns : Array Name) (n : Nat) : TacticM (Array Bool) := do
    let mut ok := Array.replicate n true
    replaceMainGoal [← clearNonArith (← getMainGoal)]
    evalTactic (← `(tactic| (try simp only [JoinFact] at *)))
    if (← getGoals).isEmpty then return ok
    let gs ← destructHyps (← getMainGoal)
    for g in gs do
      setGoals [g]
      replaceMainGoal [← substNatVars (← getMainGoal)]
      maskStep
      if (← getGoals).isEmpty then continue
      evalTactic (← `(tactic| (try simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd,
        Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at *)))
      if (← getGoals).isEmpty then continue
      evalTactic (← `(tactic| (try simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_zero,
        List.cons.injEq, instr_const_i32_inj, val_const_i32_inj, val_const_i64_inj, instr_const_i64_inj, val_wf_i32_iff, instr_wf_i32_iff, wfL_cons_iff,
        wfL_nil_iff, uN.«%».injEq, and_true, true_and] at *)))
      if (← getGoals).isEmpty then continue
      modElim
      if (← getGoals).isEmpty then continue
      evalTactic (← `(tactic| (repeat' (wpe_is_and; refine ⟨?_, ?_⟩))))
      let mut seen : Array Nat := #[]
      for g' in ← getGoals do
        if ← g'.isAssigned then continue
        let t ← instantiateMVars (← g'.getType)
        let some i := (if t.isAppOfArity ``Tag 2 then (t.getArg! 0).rawNatLit? <|> (t.getArg! 0).nat? else none)
          | return Array.replicate n false
        seen := seen.push i
        if (t.getArg! 1).isConstOf ``True then g'.assign (mkConst ``True.intro); continue
        let g'' ← g'.replaceTargetDefEq (t.getArg! 1)
        setGoals [g'']
        -- 명세 함수가 든 후보는 펼치기가 필요하므로 본래 예산으로
        let heavy := ((t.getArg! 1).find? fun e => e.isConst && recFns.contains e.constName!).isSome
        let saved ← vcBudget.get' (30000, 200000)
        if heavy then vcBudget.set' (30000, 200000)
        let (_, b1) ← vcBudget.get' (30000, 200000)
        let r ← tryCatchRuntimeEx (do withBudget (if heavy then 8 * b1 else 3 * b1) (vcArithR recFns); pure true) (fun e => do
          if ← getBoolOption `wpe.trace then vlog s!"tag-exc {i}: {(← e.toMessageData.toString).take 300}"
          pure false)
        vcBudget.set' saved
        unless r do
          ok := ok.set! i false
          if ← getBoolOption `wpe.trace then
            vlog s!"tag-fail {i}:\n{(toString (← g''.withContext (ppGoal g''))).take 6000}"
    setGoals []
    return ok

elab_rules : tactic
  | `(tactic| wpe_vc $[[ $fs,* ]]?) => do
    let recFns ← match fs with
      | some fs => fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
      | none => pure #[]
    vcRun recFns

end Jeongbon.Elab
