import Jeongbon.Num.Rem
import Lean

/-!
# 계산 가능한 쌍둥이 (무신뢰, design.md 8.4)

신뢰 대상 함수 `f`가 고전 선택 때문에 계산되지 않을 때, `#jb_twin f`는 잎만 바꾼 쌍둥이 `Jeongbon.Num.T.f`와
등식 `Jeongbon.Num.T.f_eq : @f = @T.f`를 만든다. 잎은 두 가지다.
- `num_leaf c c' eq`로 등록한 상수
- 고전 비교 `Classical.propDecidable p`: 진짜 결정 절차로 바꾼다 (결정 절차는 하나뿐이다)

증명은 커널이 확인하므로 이 도구는 믿지 않아도 된다. 새 연산이 늘면 잎만 증명해서 등록하면 된다.
-/

namespace Jeongbon.Num
open Lean Meta Elab Command

/-- `c ↦ (c', 증명 : @c = @c')` -/
initialize leafExt : SimplePersistentEnvExtension (Name × Name × Name) (NameMap (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (a, b, c) => m.insert a (b, c)
    addImportedFn := fun ess => ess.foldl (init := {}) fun m es => es.foldl (init := m) fun m (a, b, c) => m.insert a (b, c) }

/-- 잎 등록: `num_leaf c c' eq` (`eq : @c = @c'`) -/
elab "num_leaf " c:ident c':ident eq:ident : command => liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let c' ← realizeGlobalConstNoOverloadWithInfo c'
  let eq ← realizeGlobalConstNoOverloadWithInfo eq
  unless ← isDefEq (← inferType (mkConst eq)) (← mkEq (mkConst c) (mkConst c')) do throwError "num_leaf: 등식의 모양이 다르다"
  modifyEnv (leafExt.addEntry · (c, c', eq))

theorem dec_unique {p : Prop} (i : Decidable p) : Classical.propDecidable p = i := Subsingleton.elim _ _

/-- 우리 상수 가운데 계산되지 않는 것 -/
def needs (env : Environment) (c : Name) : Bool := (`Jeongbon).isPrefixOf c && isNoncomputable env c

/-- `e`에 나타나는 지역 변수와 그 타입에 나타나는 변수들 (문맥 순서) -/
def closeFVars (e : Expr) : MetaM (Array Expr) := do
  let mut s := collectFVars {} e
  let mut i := 0
  while i < s.fvarIds.size do
    s := collectFVars s (← instantiateMVars (← s.fvarIds[i]!.getType))
    i := i + 1
  return (← getLCtx).foldl (init := #[]) fun acc d => if s.fvarSet.contains d.fvarId then acc.push d.toExpr else acc

def addDef (n : Name) (type value : Expr) (compile : Bool) : MetaM Unit := do
  let d := Declaration.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDecl d
  if compile then compileDecl d else modifyEnv (addNoncomputable · n)

def addThm (n : Name) (type value : Expr) : MetaM Unit :=
  addDecl <| .thmDecl { name := n, levelParams := [], type, value }

/-- `c`의 쌍둥이와 등식의 이름. 없으면 만든다. -/
partial def twin (c : Name) : MetaM (Name × Name) := do
  if let some r := (leafExt.getState (← getEnv)).find? c then return r
  let some (.defnInfo d) := (← getEnv).find? c | throwError "쌍둥이를 만들 수 없다: {c}"
  unless d.levelParams.isEmpty do throwError "우주 매개변수가 있는 함수: {c}"
  let nm := `Jeongbon.Num.T ++ c.replacePrefix `Jeongbon .anonymous
  let mut reps : Array (Name × Name × Name) := #[]
  for u in d.value.getUsedConstants do
    unless needs (← getEnv) u do continue
    if u == c then throwError "재귀 함수의 쌍둥이는 만들지 않는다: {c}"
    let (u', e) ← twin u
    reps := reps.push (u, u', e)
  -- 고전 비교를 닫힌 상수로 떼어 낸다
  let decs ← IO.mkRef (#[] : Array (Name × Name × Name))
  let v ← Meta.transform d.value (pre := fun e => do
    unless e.isAppOfArity ``Classical.propDecidable 1 do return .continue
    let p := e.getArg! 0
    let xs ← closeFVars p
    let inst ← try synthInstance (mkApp (mkConst ``Decidable) p)
      catch _ => throwError "결정 절차가 없는 고전 비교 ({c}): {p}"
    if inst.getUsedConstants.any (fun u => u == ``Classical.propDecidable) then
      throwError "결정 절차가 고전이다 ({c}): {p}"
    let k := (← decs.get).size
    let (a, b, t) := (nm.str s!"cdec{k}", nm.str s!"dec{k}", nm.str s!"dec{k}_eq")
    let ty ← mkForallFVars xs (mkApp (mkConst ``Decidable) p)
    addDef a ty (← mkLambdaFVars xs e) false
    addDef b ty (← mkLambdaFVars xs inst) true
    let mut pf := mkApp2 (mkConst ``dec_unique) p inst
    for x in xs.reverse do pf ← mkFunExt (← mkLambdaFVars #[x] pf)
    addThm t (← mkEq (mkConst a) (mkConst b)) pf
    decs.modify (·.push (a, b, t))
    return .done (mkAppN (mkConst a) xs))
  reps := reps ++ (← decs.get)
  -- 잎을 변수로 떼고 하나씩 바꾼다
  let mut cur := v
  let mut pf ← mkEqRefl v
  for (u, u', e) in reps do
    let uty ← inferType (mkConst u)
    let F ← withLocalDeclD `x uty fun x =>
      mkLambdaFVars #[x] (cur.replace fun t => if t.isConstOf u then some x else none)
    pf ← mkEqTrans pf (← mkCongrArg F (mkConst e))
    cur := cur.replace fun t => if t.isConstOf u then some (mkConst u') else none
  addDef nm d.type cur true
  let en := nm.appendAfter "_eq"
  addThm en (← mkEq (mkConst c) (mkConst nm)) pf
  modifyEnv (leafExt.addEntry · (c, nm, en))
  return (nm, en)

/-- 쌍둥이와 등식을 만든다 -/
elab "#jb_twin " cs:ident+ : command => liftTermElabM do
  for c in cs do discard <| twin (← realizeGlobalConstNoOverloadWithInfo c)

end Jeongbon.Num
