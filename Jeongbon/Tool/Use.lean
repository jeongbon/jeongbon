import Jeongbon.Tool.Fn

/-!
# 증명된 라이브러리의 함수를 그대로 쓰기 (무신뢰, design.md §8.12의 6)

`jb_use <Ns>.Fn.f from <Lib>.Fn.g [calls a …]`: `f`의 본문이 (모듈 수준 번호만 빼고) 라이브러리 함수 `g`와 같으면,
`g`의 계약 `pre`·`post`·`thr`·`Con`을 `f`의 이름으로 옮기고 `f.ok`를 `g.ok`로 증명한다. 전술은 하나도 돌지 않는다.

- `g.ok`는 모듈 수준 번호(`Ix`)와 부르는 함수의 계약에 대해 이미 일반적이므로, 링크 뒤 번호가 달라도 그대로 맞는다.
- 계약이 할당자의 정적 자리(`<Lib>.H`, `<Lib>.G`)를 말하면 이 모듈의 것으로 바꾼다. 자리가 다르면 `g.ok`를 그대로 쓸 수 없으므로
  **증명 항**에서 그 자리만 바꿔 커널에 다시 보인다(전술은 역시 돌지 않는다).
- 본문이 정말 같은지, 계약이 맞는지는 커널이 확인한다. `#jb_gen`이 짝을 찾아 이 명령을 써 준다.
-/

namespace Jeongbon.Tool
open Lean Elab Command Meta

/-- 옮길 이름표와, 이미 옮긴 상수들 -/
structure UseSt where
  map : NameMap Name
  dep : NameMap Bool := {}

abbrev UseM := StateT UseSt MetaM

/-- 상수 `n`이 라이브러리 `lib`의 모듈에서 왔는가 -/
def ofLib (env : Environment) (lib n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => lib.isPrefixOf env.header.moduleNames[i.toNat]!

/-- 라이브러리 상수 `n`이 바꿀 상수에 기대는가 -/
partial def depends (lib n : Name) : UseM Bool := do
  let st ← get
  if st.map.contains n then return true
  if let some b := st.dep.find? n then return b
  let env ← getEnv
  unless ofLib env lib n do return false
  modify fun s => { s with dep := s.dep.insert n false }
  let some ci := env.find? n | return false
  let us := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let mut r := false
  for u in us do
    if ← depends lib u then r := true; break
  modify fun s => { s with dep := s.dep.insert n r }
  return r

def unfoldAttr (n : Name) : MetaM Bool := do
  let some ext ← getSimpExtension? `wpe_unfold | return false
  return (← ext.getTheorems).isDeclToUnfold n

mutual
/-- 항의 상수를 이름표대로 바꾼다. 이름표에 없지만 바꿀 것에 기대는 라이브러리 상수는 `pre` 아래로 옮겨 적는다. -/
partial def moveExpr (lib pre : Name) (e : Expr) : UseM Expr := do
  for n in e.getUsedConstants do
    if !(← get).map.contains n then
      if ← depends lib n then
        let n' := pre ++ `use ++ privateToUserName n
        moveConst lib pre n n'
  let map := (← get).map
  return e.replace fun
    | .const n us => (map.find? n).map (.const · us)
    | _ => none

/-- 라이브러리 상수 `n`을 `n'`으로 옮겨 적는다 -/
partial def moveConst (lib pre n n' : Name) : UseM Unit := do
  let ci ← getConstInfo n
  let ty ← moveExpr lib pre ci.type
  match ci with
  | .thmInfo v => addDecl (.thmDecl { v with name := n', type := ty, value := ← moveExpr lib pre v.value })
  | .defnInfo v =>
    addDecl (.defnDecl { v with name := n', type := ty, value := ← moveExpr lib pre v.value, all := [n'] })
    if ← unfoldAttr n then
      let some ext ← getSimpExtension? `wpe_unfold | return
      modifyEnv (ext.addEntry · (.toUnfold n'))
  | _ => throwError "jb_use: {n}은 이 모듈의 자리에 기대는데 옮길 수 없는 선언이다"
  modify fun s => { s with map := s.map.insert n n' }
end

syntax (name := jbUse) "jb_use " ident " from " ident (&" calls" (ppSpace colGt ident)+)? : command

elab_rules : command
  | `(jbUse| jb_use $x:ident from $y:ident $[calls $ls*]?) => do
    let X := x.getId; let Y := y.getId
    let nx := nsOf X; let ny := nsOf Y
    let env ← getEnv
    let some info := conOf? env Y | throwErrorAt y "{Y}의 계약이 없다"
    let sx ← evalSig (X ++ `sig); let sy ← evalSig (Y ++ `sig)
    unless sx.callees.length == sy.callees.length do throwErrorAt x "{X}와 {Y}의 본문이 다르다"
    let links := ((ls.getD #[]).map fun l => nx ++ `Fn ++ l.getId).toList
    unless links.length == info.links.length do throwErrorAt x "calls에 함수 {info.links}의 짝을 적어야 한다"
    let callees := sx.callees.map fun c => nx ++ `Fn ++ .mkSimple c.1
    let pairs := (info.callees.map (·.1)).zip callees ++ info.links.zip links
    -- 이름표
    let mut map : NameMap Name := {}
    for s in [`body, `ty, `locals, `sig, `func, `no] do
      for (a, b) in (Y, X) :: pairs do
        if env.contains (a ++ s) && env.contains (b ++ s) then map := map.insert (a ++ s) (b ++ s)
    for (a, b) in pairs do
      if a == Y then continue
      for s in [`pre, `post, `thr, `Con] do
        if env.contains (a ++ s) && env.contains (b ++ s) then map := map.insert (a ++ s) (b ++ s)
    for s in [`H, `G] do
      if env.contains (ny ++ s) && ny != nx then
        unless env.contains (nx ++ s) do continue
        map := map.insert (ny ++ s) (nx ++ s)
    let map0 := map
    liftTermElabM do
      let mut same := true
      -- 자리가 같은 값인가
      for s in [`H, `G] do
        if map0.contains (ny ++ s) then
          unless ← isDefEq (.const (ny ++ s) []) (.const (nx ++ s) []) do
            let (used, _) ← (depends ny (Y ++ `ok)).run { map := ({} : NameMap Name).insert (ny ++ s) (nx ++ s) }
            if used then same := false
      let direct := same
      let go : UseM Unit := do
        for s in [`pre, `post, `thr, `Con] do
          if env.contains (Y ++ s) then moveConst ny X (Y ++ s) (X ++ s)
        if direct then
          let ci ← getConstInfo (Y ++ `ok)
          let ty ← moveExpr ny X ci.type
          addDecl (.thmDecl { name := X ++ `ok, levelParams := ci.levelParams, type := ty,
                              value := .const (Y ++ `ok) (ci.levelParams.map .param) })
        else moveConst ny X (Y ++ `ok) (X ++ `ok)
      discard <| go.run { map := map0 }
    let uses := info.callees.map (·.2)
    register X { info with name := X, callees := callees.zip uses, links }

end Jeongbon.Tool
