import Jeongbon.Elab.Tactic
import Jeongbon.Rules.Call
import Jeongbon.Rules.I32
import Jeongbon.Rules.Cut
import Jeongbon.Rules.Ops
import Jeongbon.Rules.Contract
import Jeongbon.Rules.Indirect
import Jeongbon.Rules.MemN
import Jeongbon.Rules.Shift
import Jeongbon.Rules.Grow
import Jeongbon.Rules.Copy
import Jeongbon.Rules.Fill
import Jeongbon.Rules.Out

/-!
# 엘라보레이터 본체: 명령 생성자로 규칙을 바로 고르는 기호 실행 (무신뢰, design.md 8.8)

`wp_go`(규칙 표를 차례로 시도)와 달리 `wpe`는 첫 값 아닌 명령의 생성자를 보고 규칙 하나를 고른다.
되돌아가기가 없어서 명령당 일이 일정하다.

- 상태: 틀의 지역 변수는 리터럴 목록으로 유지한다(`wpe_norm`이 `List.set`·`callFrame`을 펼친다).
  지역 변수의 값은 기호 식(`uN.% e`)이다. 값을 이름이 아니라 식으로 추적하므로 로컬 재사용과 무관하다.
- 수 연산: 의미론 함수의 결과를 연산별 계산 보조정리(`Rules/I32.lean`)로 바로 얻는다(`simp only`, 판별 트리
  색인이라 검색 비용이 연산 수와 무관). 범위 조건은 `wpe_bound`(omega + 조건식 나누기)가 닫는다.
- `select`: 갈래를 나누지 않고 값 안의 조건식 `if p then a else b`로 둔다(SSA의 φ). 그래서 연속된
  `select`가 경로를 지수로 늘리지 않는다.
- 제어 흐름(블록, 루프, 레이블, br, br_if)은 `Elab/Rules.lean`의 규칙을 쓴다.

새 명령 족을 더하는 일 = 규칙 하나(`Rules/Gen.lean` 꼴) + `wpe_dispatch`의 한 줄.
-/

namespace Jeongbon.Elab
open Lean Elab Tactic Meta
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

/-- 값을 생성자가 보일 때까지 편다. 기호 값(`ref.to_val r` 등)은 열리다 만 `match`로 만들지 않고 그대로 둔다. -/
def valNf (e : Expr) : MetaM Expr := do
  let e' ← whnf e
  if let some n := e'.getAppFn.constName? then
    if (← getEnv).find? n matches some (.ctorInfo _) then return e'
  whnfR e

/-- 상태 `S; F`의 틀 지역 변수 목록을 리터럴로 편 꼴 (정의상 같음). 펼 수 없으면 `none`. -/
def normState? (z : Expr) : MetaM (Option Expr) := do
  let z ← whnf z
  unless z.isAppOfArity ``state.«%;%» 2 do return none
  let f ← whnf z.appArg!
  unless f.isAppOfArity ``frame.mk 2 do return none
  let some ls ← listElems f.appFn!.appArg! | return none
  let ls ← ls.mapM fun e => do
    let e ← whnf e
    if e.isAppOfArity ``Option.some 2 then
      return mkApp (e.appFn!) (← valNf e.appArg!)
    else return e
  let lty ← inferType f.appFn!.appArg!
  let lty ← whnf lty
  let ls' ← mkListLit lty.appArg! ls
  let f' := mkApp2 (mkConst ``frame.mk) ls' f.appArg!
  return some (mkApp2 z.appFn!.appFn! z.appFn!.appArg! f')

/-- 목표 `WPK R Φ (S; F) l`의 틀 `F`의 지역 변수 목록을 리터럴로 펼친다 (정의상 같음). -/
elab "wpe_norm" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t ← whnfR t
  unless t.getAppFn.isConstOf ``WPK || t.getAppFn.isConstOf ``WP do return
  let args := t.getAppArgs
  let zi := args.size - 2
  let some z' ← g.withContext (normState? args[zi]!) | return
  let t' := mkAppN t.getAppFn (args.set! zi z')
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- 목표 `state.wf z`의 상태를 리터럴 꼴로 바꾼다 -/
elab "wpe_norm_wf_goal" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``state.wf 1 do return
  let some z' ← normState? ty.appArg! | return
  replaceMainGoal [← g.replaceTargetDefEq (mkApp (mkConst ``state.wf) z')]

/-- 새 저장소(변수)의 적격성 `h`에서 바이트의 범위 `BW`를 남긴다. 적격성 가정은 갈래를 합칠 때 버려지지만 이것은 남는다. -/
def addBW (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← h.getType)
  unless ty.isAppOfArity ``state.wf 1 do return g
  let z := ty.appArg!
  unless z.isAppOfArity ``state.«%;%» 2 do return g
  let S := z.getArg! 0
  unless S.isFVar && (z.getArg! 1).isAppOfArity ``frame.mk 2 do return g
  let pf ← try mkAppM ``BW.of #[mkApp2 (mkConst ``uN.«%») (mkNatLit 32) (mkNatLit 0), mkFVar h] catch _ => return g
  let t ← inferType pf
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == t then return g
  let (_, g) ← (← g.assert `_bw t pf).intro1
  return g

/-- 모든 `state.wf` 가정의 상태를 리터럴 꼴로 -/
elab "wpe_norm_wf_all" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``state.wf 1 do continue
    let some z' ← normState? ty.appArg! | continue
    g ← g.replaceLocalDeclDefEq d.fvarId (mkApp (mkConst ``state.wf) z')
  let hs ← g.withContext (do return (← getLCtx).getFVarIds)
  for h in hs do g ← addBW g h
  replaceMainGoal [g]

/-- 가정 `h : state.wf z`의 상태를 리터럴 꼴로 바꾼다 -/
elab "wpe_norm_wf " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  unless ty.isAppOfArity ``state.wf 1 do return
  let some z' ← normState? ty.appArg! | return
  let g ← g.replaceLocalDeclDefEq d.fvarId (mkApp (mkConst ``state.wf) z')
  let some d ← g.withContext do return (← getLCtx).findFromUserName? h.getId | return
  replaceMainGoal [← addBW g d.fvarId]

/-- 상태 가정의 지역 변수 i32 값마다 `a < 2^32`를 가정으로 더한다 (리터럴과 `_ % _`는 뺀다) -/
elab "wpe_local_bounds" : tactic => withMainContext do
  let mut todo : Array (Expr × Expr × Bool) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``state.wf 1 do continue
    let z := ty.appArg!
    unless z.isAppOfArity ``state.«%;%» 2 do continue
    let f ← whnfR (z.getArg! 1)
    unless f.isAppOfArity ``frame.mk 2 do continue
    let some es ← listElems (f.getArg! 0) | continue
    for e in es do
      unless e.isAppOfArity ``Option.some 2 do continue
      let v := e.appArg!
      unless v.isAppOfArity ``val.CONST 2 do continue
      let n := v.appArg!
      unless n.isAppOfArity ``uN.«%» 2 do continue
      let a := n.appArg!
      if a.nat?.isSome || a.rawNatLit?.isSome || a.isAppOf ``HMod.hMod || a.hasMVar then continue
      if todo.any (fun (b, _) => b == a) then continue
      let nt ← whnfR (v.getArg! 0)
      let w64 := nt.isConstOf ``numtype.I64
      unless w64 || nt.isConstOf ``numtype.I32 do continue
      todo := todo.push (a, mkFVar d.fvarId, w64)
  for (a, h, w64) in todo do
    let as ← Term.exprToSyntax a
    let hs ← Term.exprToSyntax h
    if w64 then
      evalTactic (← `(tactic| have : $as < 2 ^ 64 := local_i64_lt $hs (by simp only [List.mem_cons, true_or, or_true])))
    else
      evalTactic (← `(tactic| have : $as < 2 ^ 32 := local_i32_lt $hs (by simp only [List.mem_cons, true_or, or_true])))

/-- `state.wf (S; ⟨ls', m⟩)`: 같은 `S`, `m`의 상태 가정에서 지역 변수만 새로 증명할 목표로 바꾼다 -/
elab "wpe_relocal" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``state.wf 1 do throwError "wpe_relocal: 아님"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``state.wf 1 do continue
    let saved ← saveState
    try
      let hs ← Term.exprToSyntax (mkFVar d.fvarId)
      evalTactic (← `(tactic| refine state_wf_locals $hs ?_))
      return
    catch _ => restoreState saved
  throwError "wpe_relocal: 맞는 상태 가정 없음"

/-- 자유 변수·메타변수 없는 목표만 통과 -/
elab "wpe_is_closed" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.hasFVar || t.hasMVar then throwError "wpe: 닫힌 목표 아님"

/-- 추적 기록: `JB_LOG` 파일에 한 줄 -/
def jbLog (s : String) : TacticM Unit := do
  if let some f ← IO.getEnv "JB_LOG" then (← IO.FS.Handle.mk f .append).putStrLn s

/-- 시간 재기 (`JB_LOG`가 있을 때만): `wpe_tm "이름" tac` -/
elab "wpe_tm " n:str t:tacticSeq : tactic => do
  let some f ← IO.getEnv "JB_LOG" | evalTactic t
  let t0 ← IO.monoMsNow
  try evalTactic t
  finally
    let dt := (← IO.monoMsNow) - t0
    if dt ≥ 200 then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"  - {n.getString} {dt}ms"

/-- 가정에서 찾기. 먼저 겉모양으로 견주고, 없으면 정의를 펴 견주되 자연수의 크기 비교와 같음은 펴지 않는다
(`2 ^ 32` 같은 수를 하나씩 펴다 재귀 상한에 걸린다). 가정 하나가 상한에 걸려도 다음 가정으로 넘어간다. -/
elab "wpe_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let arith (e : Expr) : Bool := match e.consumeMData.getAppFn.constName? with
    | some c => c == ``LT.lt || c == ``LE.le || c == ``GT.gt || c == ``GE.ge ||
      ((c == ``Eq || c == ``Ne) && (e.consumeMData.getArg! 0).isConstOf ``Nat)
    | none => false
  let try1 (d : LocalDecl) (tr : Meta.TransparencyMode) : TacticM Bool := do
    let sv ← saveState
    tryCatchRuntimeEx (do
      if ← Meta.withTransparency tr (Meta.isDefEq t d.type) then g.assign d.toExpr; return true
      sv.restore; return false) (fun _ => do sv.restore; return false)
  let ds := (← getLCtx).foldr (fun d l => if d.isImplementationDetail then l else d :: l) [] |>.reverse
  for d in ds do
    if ← try1 d .reducible then replaceMainGoal []; return
  unless arith t do
    for d in ds do
      unless arith d.type do
        if ← try1 d .default then replaceMainGoal []; return
  throwError "wpe_hyp: 가정에 없다"

theorem mod_lt_pow {a b M : Nat} (h : a < M) : a % b < M := Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
theorem div_lt_pow {a k c : Nat} (h : a < c) : a / k < c := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- 범위 조건: omega, 조건식은 나눈 뒤 omega -/
theorem mul_lt64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by decide)

/-- 식에 나오는, 머리가 `hs` 중 하나인 부분식들 (안쪽부터) -/
partial def headAtoms (hs : Array Name) (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app .. =>
    let acc := e.getAppArgs.foldl (fun acc a => headAtoms hs a acc) acc
    match e.getAppFn.constName? with
    | some h => if hs.contains h && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
    | none => acc
  | .mdata _ b => headAtoms hs b acc
  | _ => acc

/-- `@[wpe_bnd]` 보조정리로 목표에 나오는 식들의 범위를 가정에 더한다 (안쪽 식부터). 하나도 없으면 실패 -/
elab "wpe_bnds" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.hasExprMVar then throwError "wpe_bnds"
  let mut pats : Array (Name × Name) := #[]
  for n in ← Lean.labelled `wpe_bnd do
    let (_, _, b) ← forallMetaTelescope (← getConstInfo n).type
    if b.getAppNumArgs == 4 then
      if let some h := (b.getArg! 2).getAppFn.constName? then pats := pats.push (h, n)
  let mut n := 0
  for a in headAtoms (pats.map (·.1)) t #[] do
    for (h, lem) in pats do
      unless a.isAppOf h do continue
      let saved ← saveState
      try
        let main :: others ← getGoals | throwError "wpe_bnds"
        let pf ← main.withContext do
          let e ← mkConstWithFreshMVarLevels lem
          let (ms, _, b) ← forallMetaTelescope (← inferType e)
          let p := b.getArg! 2
          -- 안쪽 함수까지 같을 때만 견준다: 타입(`num_ .F32`와 `fN 32`)을 맞추느라 보통 투명도가 필요하다
          if let (some c, some c') := (p.appArg!.getAppFn.constName?, a.appArg!.getAppFn.constName?) then
            if c != c' then throwError "wpe_bnds"
          unless ← isDefEq p a do throwError "wpe_bnds"
          for m in ms do
            unless ← m.mvarId!.isAssigned do
              setGoals [m.mvarId!]
              evalTactic (← `(tactic| first | wpe_hyp | omega | decide | ((with_reducible apply sld_ltM); assumption; decide) | (refine (?_ : _ < 2 ^ 32); with_reducible apply sld32_lt; assumption)))
          instantiateMVars (mkAppN e ms)
        let (_, g) ← (← main.assert `_hbnd (← main.withContext (inferType pf)) pf).intro1P
        setGoals (g :: others)
        n := n + 1
      catch _ => restoreState saved
  if n = 0 then throwError "wpe_bnds: 아는 범위 없음"

theorem mod_lt_of {a M N : Nat} (h0 : 0 < M) (h : M ≤ N) : a % M < N := Nat.lt_of_lt_of_le (Nat.mod_lt a h0) h

/-- 뻔한 범위 `a < N`(N은 수): `a`가 `_ % M`이거나, 가정에 `a < M`·`a ≤ M`이 그대로 있을 때. `omega`는 모든 가정을 다시 읽으므로 그 앞에 둔다. -/
elab "wpe_bfast" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``LT.lt 4 && (t.getArg! 0).isConstOf ``Nat do throwError "wpe_bfast"
  let a := t.getArg! 2
  let some N ← (evalNat t.appArg!).run | throwError "wpe_bfast"
  let le (x y : Expr) : MetaM Expr := do mkDecideProof (← mkAppM ``LE.le #[x, y])
  if a.isAppOfArity ``HMod.hMod 6 && (a.getArg! 0).isConstOf ``Nat then
    if let some M ← (evalNat a.appArg!).run then
      if 0 < M && M ≤ N then
        g.assign (mkAppN (mkConst ``mod_lt_of) #[a.getArg! 4, a.appArg!, t.appArg!,
          ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, a.appArg!]), ← le a.appArg! t.appArg!])
        replaceMainGoal []; return
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let u := (← instantiateMVars d.type).consumeMData
    if u.isAppOfArity ``LT.lt 4 && u.getArg! 2 == a then
      let some M ← (evalNat u.appArg!).run | continue
      unless M ≤ N do continue
      g.assign (mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a u.appArg! t.appArg! (mkFVar d.fvarId) (← le u.appArg! t.appArg!))
      replaceMainGoal []; return
    if u.isAppOfArity ``LE.le 4 && u.getArg! 2 == a then
      let some M ← (evalNat u.appArg!).run | continue
      unless M < N do continue
      g.assign (mkApp5 (mkConst ``Nat.lt_of_le_of_lt) a u.appArg! t.appArg! (mkFVar d.fvarId)
        (← mkDecideProof (← mkAppM ``LT.lt #[u.appArg!, t.appArg!])))
      replaceMainGoal []; return
  throwError "wpe_bfast"

/-- 산술 명제인가: 자연수·정수의 비교와 그 논리 연결뿐이고, 견주는 쪽이 빈칸(`?m`)이 아니다 -/
partial def isArith (t : Expr) : Bool :=
  let t := t.consumeMData
  let num (e : Expr) : Bool := e.isConstOf ``Nat || e.isConstOf ``Int
  let hole (e : Expr) : Bool := e.getAppFn.isMVar
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``LT.lt, #[α, _, x, y] | some ``LE.le, #[α, _, x, y] | some ``GT.gt, #[α, _, x, y] | some ``GE.ge, #[α, _, x, y] => num α && !hole x && !hole y
  | some ``Eq, #[α, x, y] | some ``Ne, #[α, x, y] => num α && !hole x && !hole y
  | some ``And, #[p, q] | some ``Or, #[p, q] | some ``Iff, #[p, q] => isArith p && isArith q
  | some ``Not, #[p] => isArith p
  | some ``False, _ => true
  | _, _ => match t with
    | .forallE _ p q _ => !q.hasLooseBVars && isArith p && isArith q
    | _ => false

/-- 목표가 산술 명제일 때만 통과: 아닌 목표에 `omega`를 부르면 모든 가정을 읽고 나서야 실패한다 -/
elab "wpe_arith" : tactic => withMainContext do
  unless isArith (← instantiateMVars (← getMainTarget)) do throwError "wpe: 산술 아님"

/-- 목표에 비교의 결과(`b01`)가 있을 때만 통과 -/
elab "wpe_has_b01" : tactic => withMainContext do
  unless ((← instantiateMVars (← getMainTarget)).find? (·.isConstOf ``b01)).isSome do throwError "wpe: b01 없음"

/-- 빈칸이 있는 목표에서 오지 않는 갈래: 다른 길이 빈칸을 엉뚱하게 채우기 전에 본다 -/
elab "wpe_dead_m" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if isArith t || !t.hasExprMVar then throwError "wpe_dead_m"
  evalTactic (← `(tactic| (exfalso; omega)))

/-- 빈칸 없는 목표가 가정에 그대로 있을 때 (`omega`는 산술이 아니어도 이것을 닫아 주었다) -/
elab "wpe_asm" : tactic => withMainContext do
  if (← instantiateMVars (← getMainTarget)).hasExprMVar then throwError "wpe_asm"
  evalTactic (← `(tactic| with_reducible assumption))

/-- 산술이 아닌 목표: 오지 않는 갈래(가정이 서로 어긋남)일 때만 닫힌다. 다른 길이 다 막힌 뒤에 부른다. -/
elab "wpe_dead" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  -- 빈칸이 남은 목표를 모순으로 닫으면 빈칸을 정할 길이 없어진다
  if isArith t || t.hasExprMVar then throwError "wpe_dead"
  evalTactic (← `(tactic| (exfalso; omega)))

macro "wpe_bound0" : tactic => `(tactic| first
  | wpe_bfast
  | (wpe_arith; first
    | (wpe_is_closed; decide)
    | (with_reducible exact b01_lt _)
    | (with_reducible exact clz32_lt _)
    | (with_reducible apply sld32_lt; assumption)
    | (with_reducible apply sld32_lt64; assumption)
    | ((with_reducible apply sld_ltM); assumption; decide)
    | omega
    | (simp only [List.length_nil, List.length_cons, Option.toList]; omega)
    | ((repeat' split) <;> omega)
    | (simp only [b01]; split <;> omega)
    | (wpe_bnds; omega)
    | (with_reducible apply div_lt_pow; omega)
    | (with_reducible apply mod_lt_pow; omega))
  | (wpe_has_b01; simp only [b01]; split <;> omega)
  | fail "wpe_bound")

theorem max_lt'' {a b c : Nat} (h : a < c) (h' : b < c) : max a b < c := Nat.max_lt.mpr ⟨h, h'⟩

/-- 목표가 `max a b < c`일 때만 통과 -/
elab "wpe_is_max" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``LT.lt 4 && (t.getArg! 2).isAppOf ``Max.max do throwError "wpe: max 아님"

syntax "wpe_bound" : tactic
macro_rules
  | `(tactic| wpe_bound) => `(tactic| first
  | (wpe_is_max; with_reducible apply max_lt''; (focus wpe_bound); wpe_bound)
  | wpe_bound0
  | (with_reducible apply mul_lt64 <;> wpe_bound0))

/-- 재귀 깊이 상한을 올려 실행한다(`set_option maxRecDepth … in`은 이미 시작한 명령의 상한을 바꾸지 못한다) -/
elab "wpe_deep " t:tactic : tactic =>
  withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) (evalTactic t)

theorem isValI_to_instr (v : val) : isValI (val.to_instr v) = true := by cases v <;> rfl
theorem to_instr_wf {v : val} (h : val.wf v) : instr.wf (val.to_instr v) :=
  wfL_vals (vals := [v]) (by simpa using h) _ (by simp)

/-! 참조는 스택에서도 지역 변수에서도 `ref.to_val r`로 적는다: 규칙이 `ref.to_instr r`로 말해도 여기로 모인다. -/
theorem ref_instr_val (r : ref) : ref.to_instr r = val.to_instr (ref.to_val r) := by cases r <;> rfl
/-- 만들어진 값의 `val.to_instr`은 계산하고, 기호 값의 것은 그대로 둔다 -/
theorem vti_const (t) (x : num_ t) : val.to_instr (.«CONST» t x) = .«CONST» t x := rfl
theorem vti_vconst (t) (x : vec_ (vectype.to_Vnn t)) : val.to_instr (.«VCONST» t x) = .«VCONST» t x := rfl
theorem vti_i31 (x) : val.to_instr (.«REF.I31_NUM» x) = .«REF.I31_NUM» x := rfl
theorem vti_null : val.to_instr (.«REF.NULL_ADDR») = .«REF.NULL_ADDR» := rfl
theorem vti_struct (x) : val.to_instr (.«REF.STRUCT_ADDR» x) = .«REF.STRUCT_ADDR» x := rfl
theorem vti_array (x) : val.to_instr (.«REF.ARRAY_ADDR» x) = .«REF.ARRAY_ADDR» x := rfl
theorem vti_func (x) : val.to_instr (.«REF.FUNC_ADDR» x) = .«REF.FUNC_ADDR» x := rfl
theorem vti_exn (x) : val.to_instr (.«REF.EXN_ADDR» x) = .«REF.EXN_ADDR» x := rfl
theorem vti_host (x) : val.to_instr (.«REF.HOST_ADDR» x) = .«REF.HOST_ADDR» x := rfl
theorem vti_extern (x) : val.to_instr (.«REF.EXTERN» x) = .«REF.EXTERN» x := rfl
/-- 만들어진 참조의 `ref.to_val`은 계산하고, 기호 참조의 것은 그대로 둔다 -/
theorem rtv_i31 (x) : ref.to_val (.«REF.I31_NUM» x) = .«REF.I31_NUM» x := rfl
theorem rtv_null : ref.to_val (.«REF.NULL_ADDR») = .«REF.NULL_ADDR» := rfl
theorem rtv_struct (x) : ref.to_val (.«REF.STRUCT_ADDR» x) = .«REF.STRUCT_ADDR» x := rfl
theorem rtv_array (x) : ref.to_val (.«REF.ARRAY_ADDR» x) = .«REF.ARRAY_ADDR» x := rfl
theorem rtv_func (x) : ref.to_val (.«REF.FUNC_ADDR» x) = .«REF.FUNC_ADDR» x := rfl
theorem rtv_exn (x) : ref.to_val (.«REF.EXN_ADDR» x) = .«REF.EXN_ADDR» x := rfl
theorem rtv_host (x) : ref.to_val (.«REF.HOST_ADDR» x) = .«REF.HOST_ADDR» x := rfl
theorem rtv_extern (x) : ref.to_val (.«REF.EXTERN» x) = .«REF.EXTERN» x := rfl

theorem i31_inv {i : u31} (h : ref.wf (.«REF.I31_NUM» i)) : u31.wf i := by cases h; assumption
theorem extern_inv {r : ref} (h : ref.wf (.«REF.EXTERN» r)) : ref.wf r := by cases h; assumption
theorem reint_f32_wf [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»] [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»]
    [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
    {v : Nat} (h : v < 2 ^ 32) : num_.wf .F32 («$reinterpret__» .I32 .F32 (uN.«%» v)) := load_f32.wf v (by simpa using h)
theorem reint_f64_wf [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»] [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»]
    [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
    {v : Nat} (h : v < 2 ^ 64) : num_.wf .F64 («$reinterpret__» .I64 .F64 (uN.«%» v)) := load_f64.wf v (by simpa using h)

theorem iv_of_v {c : vec_ .V128} (h : val.wf (.VCONST .V128 c)) : instr.wf (.VCONST .V128 c) := to_instr_wf h
theorem ic_of_v {t : numtype} {c : num_ t} (h : val.wf (.CONST t c)) : instr.wf (.CONST t c) := to_instr_wf h
theorem i32_of_n {c : u32} (h : num_.wf .I32 c) : instr.wf (.CONST .I32 c) := .CONST h
theorem i64_of_n {c : u64} (h : num_.wf .I64 c) : instr.wf (.CONST .I64 c) := .CONST h
theorem i32v_of_n {c : u32} (h : num_.wf .I32 c) : val.wf (.CONST .I32 c) := .CONST h
theorem i64v_of_n {c : u64} (h : num_.wf .I64 c) : val.wf (.CONST .I64 c) := .CONST h
theorem v_of_v {c : vec_ .V128} (h : val.wf (.VCONST .V128 c)) : vec_.wf .V128 c := by cases h; assumption
theorem n_of_v {t : numtype} {c : num_ t} (h : val.wf (.CONST t c)) : num_.wf t c := by cases h; assumption

/-- 값 목록·명령 목록의 잘 형성됨: 원소별로 나눠 상수는 범위로, 나머지는 생성자로 -/
macro "wpe_wf" : tactic => `(tactic| wpe_deep (
  try simp only [AllVal, WfL, List.forall_mem_cons, List.forall_mem_nil, and_true, isValI]
  repeat' (first
    | done
    | exact wf_const_i32 (by wpe_bound)
    | exact val.wf.CONST (u32wf _ (by wpe_bound))
    | exact u32wf _ (by wpe_bound)
    | exact wf_const_i64 (by wpe_bound)
    | exact val.wf.CONST (u64wf _ (by wpe_bound))
    | exact u64wf _ (by wpe_bound)
    | (constructor; done)
    | (refine ⟨?_, ?_⟩)
    | with_reducible exact to_instr_wf (by assumption)
    | with_reducible exact instr.wf.RETURN_CALL_REF (by assumption)
    | with_reducible exact to_instr_wf (ref_val_wf (by assumption))
    | with_reducible exact ref_val_wf (by assumption)
    | with_reducible exact ref_instr_wf (by assumption)
    | with_reducible exact instr.wf.VCONST (by assumption)
    | with_reducible exact val.wf.VCONST (by assumption)
    | with_reducible exact instr.wf.CONST (by assumption)
    | with_reducible exact val.wf.CONST (by assumption)
    | with_reducible exact i32_of_n (by assumption)
    | with_reducible exact i32v_of_n (by assumption)
    | with_reducible exact i64_of_n (by assumption)
    | with_reducible exact i64v_of_n (by assumption)
    | with_reducible exact iv_of_v (by assumption)
    | with_reducible exact ic_of_v (by assumption)
    | with_reducible exact v_of_v (by assumption)
    | with_reducible exact n_of_v (by assumption)
    | exact memarg_wf _ _ (by omega) (by omega)
    | exact instr.wf.«REF.I31_NUM» (uNwf (N := 31) (by wpe_bound))
    | exact val.wf.«REF.I31_NUM» (uNwf (N := 31) (by wpe_bound))
    | exact instr.wf.«REF.I31_NUM» (i31_inv (by with_reducible assumption))
    | exact val.wf.«REF.I31_NUM» (i31_inv (by with_reducible assumption))
    | exact instr.wf.«REF.EXTERN» (by with_reducible first | assumption | exact extern_inv (by assumption))
    | exact val.wf.«REF.EXTERN» (by with_reducible first | assumption | exact extern_inv (by assumption))
    | exact instr.wf.CONST (reint_f32_wf (by wpe_bound))
    | exact val.wf.CONST (reint_f32_wf (by wpe_bound))
    | exact instr.wf.CONST (reint_f64_wf (by wpe_bound))
    | exact val.wf.CONST (reint_f64_wf (by wpe_bound))
    | rfl
    | (wpe_is_closed; wp_wf; done)
    -- 닫히지 않은 복합 명령(안에 변수 번호 등)은 통째로 풀면 재귀가 깊어진다: 생성자로 쪼개 부분마다
    | (constructor <;> (try simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, true_and]))
    | (wp_wf; done))))

/-- 첫 값 아닌 명령의 생성자 이름 -/
def firstNVName? : TacticM (Option Name) := do
  let some l ← wpList? | return none
  let some es ← listElems l | return none
  for e in es do
    unless ← isValExpr e do
      return (← whnf e).getAppFn.constName?
  return none

/-- 순차 실행이 멈추는 명령: 다른 스레드와 만나는 자리. 여기서 스레드 규칙(`Elab/Par.lean`)이 이어받는다. -/
def stopCtors : List Name :=
  [``instr.«ATOMIC.LOAD», ``instr.«ATOMIC.STORE», ``instr.«ATOMIC.RMW», ``instr.«ATOMIC.CMPXCHG»,
   ``instr.«MEMORY.ATOMIC.NOTIFY», ``instr.«MEMORY.ATOMIC.WAIT»]

/-- 바깥 함수에 닿는 `call`과 그런 루프에서도 멈춘다 (`Elab/Host.lean`이 켠다) -/
structure Stops where
  /-- 멈추는 `call`의 함수 번호 식 -/
  calls : Array Expr := #[]
  /-- 다음에 만나는 루프 머리 하나는 지나간다 -/
  skip : Bool := false
  /-- 루프 머리에서는 멈추지 않는다 (스레드 증명) -/
  enter : Bool := false
  deriving Inhabited

initialize stopsRef : IO.Ref Stops ← IO.mkRef {}

def hasStopW (st : Stops) (e : Expr) : Bool := (e.find? fun x => (x.isConst && stopCtors.contains x.constName!) ||
  (x.isAppOfArity ``instr.CALL 1 && st.calls.contains x.appArg!)).isSome

def hasStop (e : Expr) : BaseIO Bool := return hasStopW (← stopsRef.get) e

/-- 멈추는 루프 머리인가 -/
def loopStop (e : Expr) : BaseIO Bool := do
  let st ← stopsRef.get
  return !st.enter && !st.calls.isEmpty && !st.skip && hasStopW { st with skip := false } e

/-- 목록의 다음 redex가 멈추는 명령인가 -/
partial def atStop (l : Expr) : MetaM Bool := do
  unless ← hasStop l do return false
  let some es ← listElems l | return false
  for e in es do
    unless ← isValExpr e do
      let e ← whnf e
      match e.getAppFn.constName? with
      | some n =>
        if stopCtors.contains n then return true
        if n == ``instr.CALL then return ← hasStop e
        if n == ``instr.LOOP then return ← loopStop e
        if n == ``instr.«LABEL_%{%}%» || n == ``instr.«FRAME_%{%}%» || n == ``instr.«HANDLER_%{%}%» then return ← atStop e.appArg!
        return false
      | none => return false
  return false

/-- 첫 값 아닌 명령 -/
def firstNV? : TacticM (Option Expr) := do
  let some l ← wpList? | return none
  let some es ← listElems l | return none
  for e in es do
    unless ← isValExpr e do return some (← whnf e)
  return none

/-- 목표가 등식일 때만 통과 -/
elab "wpe_is_eq" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOfArity ``Eq 3 do throwError "wpe: 등식 아님"

/-- 적격성 목표만 통과 (`… .wf`, `WfL`, `AllVal`, 그리고 그것들의 ∧·∀). 산술 목표에 생성자를 대면
`whnf`가 수 리터럴을 끝없이 펼친다. -/
partial def isWfGoal (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``And 2 then return (← isWfGoal t.appFn!.appArg!) && (← isWfGoal t.appArg!)
  if t.isForall then return ← forallTelescope t fun _ b => isWfGoal b
  match t.getAppFn.constName? with
  | some n => return n.toString.endsWith ".wf" || n == ``WfL || n == ``AllVal
  | none => return false

elab "wpe_is_wf" : tactic => withMainContext do
  let t ← (← getMainGoal).getType
  unless ← isWfGoal t do throwError "wpe: 적격성 목표 아님"

/-- 목표가 `∧`일 때만 통과 -/
elab "wpe_is_and" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOfArity ``And 2 do throwError "wpe: ∧ 아님"

/-- 목표가 명제일 때만 통과 (자료 구멍은 통합으로 채워지게 둔다) -/
elab "wpe_prop" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless ← Meta.isProp t do throwError "wpe: 명제가 아님"

/-! `Nat.add_zero`는 정의상 등식(`rfl`)이라 `simp`가 증명 없이 바꾸고 나중에 정의상 비교를 맡긴다. 그 비교가 `x % 2^32` 같은 식의
나머지 계산을 끝없이 펴는 일이 있어, 증명 항을 남기는 쪽을 쓴다. -/
theorem addZ (a : Nat) : a + 0 = a := by omega
theorem zeroAdd (a : Nat) : 0 + a = a := by omega

theorem addLit (a j k n : Nat) (h : Nat.beq (j + k) n = true) : a + j + k = a + n := by rw [Nat.add_assoc, Nat.eq_of_beq_eq_true h]

/-- 주소의 상수 모으기: `(a + 4) + 4` → `a + 8`. 증명 항을 남긴다: 정의상 비교에 맡기면 커널이 큰 상수를 하나씩 센다. -/
simproc_decl wpeAddLit ((_ + _ : Nat) + _) := fun e => do
  unless e.isAppOfArity ``HAdd.hAdd 6 do return .continue
  let some k := e.appArg!.nat? | return .continue
  let l := e.appFn!.appArg!
  unless l.isAppOfArity ``HAdd.hAdd 6 do return .continue
  let some j := l.appArg!.nat? | return .continue
  let a := l.appFn!.appArg!
  let r ← mkAppM ``HAdd.hAdd #[a, mkNatLit (j + k)]
  let pf := mkApp5 (mkConst ``addLit) a l.appArg! e.appArg! (mkNatLit (j + k)) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint pf (← mkEq e r)) }

/-! 정의를 펼 때마다 주소도 `바닥 + 상수` 꼴로 맞춘다 -/
attribute [wpe_unfold_proc] wpeAddLit

/-- `ref.to_instr ?r` 또는 `val.to_instr (ref.to_val ?r)`의 구멍 -/
def refHole? (r : Expr) : Option MVarId :=
  let r := if r.isAppOfArity ``val.to_instr 1 then r.appArg! else r
  if (r.isAppOfArity ``ref.to_instr 1 || r.isAppOfArity ``ref.to_val 1) && r.appArg!.isMVar then some r.appArg!.mvarId! else none

/-- 스택의 명령에서 참조를 꺼낸다 -/
def instrToRef? (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfR (← instantiateMVars e)
  if e.isAppOfArity ``ref.to_instr 1 then return some e.appArg!
  if e.isAppOfArity ``val.to_instr 1 then
    let v ← whnfR e.appArg!
    if v.isAppOfArity ``ref.to_val 1 then return some v.appArg!
    let some n := v.getAppFn.constName? | return none
    let c := n.replacePrefix ``val ``ref
    return if (← getEnv).contains c then some (mkAppN (mkConst c) v.getAppArgs) else none
  let some n := e.getAppFn.constName? | return none
  let c := n.replacePrefix ``instr ``ref
  return if (← getEnv).contains c then some (mkAppN (mkConst c) e.getAppArgs) else none

/-- 피연산자 맞추기, 모든 값에 대해: 오른쪽이 `val.to_instr ?v`이면 왼쪽 값을 값으로 바꿔 넣는다 -/
elab "wpe_ops_any" : tactic => withMainContext do
  let some (_, l, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | throwError "wpe_ops: 등식 아님"
  let some es ← listElems l | throwError "wpe_ops: 목록 아님"
  let some rs ← listElems r | throwError "wpe_ops: 목록 아님"
  unless es.length = rs.length do throwError "wpe_ops: 길이"
  for (e, r) in es.zip rs do
    let r ← instantiateMVars r
    if r.isAppOfArity ``val.to_instr 1 && r.appArg!.isMVar then
      let some v ← instrToVal? e | throwError "wpe_ops: 값 아님"
      r.appArg!.mvarId!.assign v
    else if let some h := refHole? r then
      let some v ← instrToRef? e | throwError "wpe_ops: 참조 아님"
      h.assign v
    else unless ← withAssignableSyntheticOpaque (isDefEq e r) do throwError "wpe_ops: 안 맞음"
  evalTactic (← `(tactic| first | rfl | (simp only [ref_instr_val] <;> rfl)))

/-- 피연산자 맞추기: 값 구멍 `?v`는 상수 모양으로 먼저 정한다. -/
macro "wpe_ops" : tactic => `(tactic| first
  | rfl
  | (refine (?_ : _ = [val.to_instr (.CONST _ _)]); rfl)
  | (refine (?_ : _ = [val.to_instr (.CONST _ _), val.to_instr (.CONST _ _)]); rfl)
  | (refine (?_ : _ = [val.to_instr (.CONST _ _), val.to_instr (.CONST _ _), val.to_instr (.CONST _ _)]); rfl)
  | wpe_ops_any
  | fail "wpe_ops")

/-- 겉모양이 ∀·→일 때만 도입 (`WPK` 같은 정의를 펼쳐 들어가지 않는다) -/
elab "wpe_forall" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isForall do throwError "wpe: ∀ 아님"

syntax "wpe" : tactic
syntax "wpe_dispatch" : tactic
/-- 라이브러리가 넓히는 부수 조건 풀이: `macro_rules | `(tactic| wpe_hook) => …`로 더한다 -/
syntax "wpe_hook" : tactic
macro_rules
  | `(tactic| wpe_hook) => `(tactic| fail "wpe_hook")

/-- 메모리 꼴 조건 `MemOk`: 쓰기를 지나 가정으로 -/
syntax "wpe_memok_r" : tactic
macro_rules
  | `(tactic| wpe_memok_r) => `(tactic| first
      | with_reducible assumption
      | (with_reducible refine (memOk_smemSet _ _ ?_).mpr trivial; wpe_memok_r)
      | (rw [memOk_sgSet]; wpe_memok_r)
      | wpe_hook)
macro "wpe_memok" : tactic => `(tactic| (try wpe_memok_r))

/-- `wpe_mem`이 고쳐 쓸 것이 목표나 가정에 하나라도 있는가 (없으면 모든 가정을 `simp`하지 않는다) -/
elab "wpe_mem_dirty" : tactic => withMainContext do
  let dirty (e : Expr) : Bool := (e.find? fun s =>
    s.isAppOf ``mbytes || s.isAppOf ``uval || s.isAppOf ``splice || s.isAppOf ``smemSet || s.isAppOf ``sgSet || s.isAppOf ``sgrow || s.isAppOf ``leb ||
    (s.isAppOfArity ``HAdd.hAdd 6 && s.appArg!.nat? == some 0)).isSome
  if dirty (← instantiateMVars (← getMainTarget)) then return
  for d in ← getLCtx do
    if !d.isImplementationDetail && dirty (← instantiateMVars d.type) then return
  throwError "wpe_mem: 고쳐 쓸 것 없음"

/-- 메모리 범위 조건: 쓰기 뒤 길이는 그대로, 늘리면 늘린 만큼 -/
macro "wpe_mem" : tactic => `(tactic| first | wpe_asm | (wpe_arith; first | ((fail_if_success wpe_mem_dirty); omega) | (
  (try simp only [mbytes_mk, uval_mk, smbytes_set, smbytes_sgSet, splice_length, leb_length] at *)
  (try simp only [addZ] at *)
  (try simp (disch := (wpe_memok; done)) only [smbytes_sgrow_len])
  omega)))

/-- 자유 변수 없는 적격성 목표는 빈 문맥에서 푼다 (가설이 많으면 `assumption`·`simp [*]`가 느려진다). -/
elab "wpe_closed_wf" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasFVar || ty.hasMVar then throwError "wpe: 닫힌 목표 아님"
  let g' ← mkFreshExprMVarAt {} {} ty
  let saved ← getGoals
  setGoals [g'.mvarId!]
  evalTactic (← `(tactic| (wpe_wf; done)))
  setGoals saved
  g.assign (← instantiateMVars g')
  replaceMainGoal []

/-- 추적 표시 (`wpe.trace`일 때만) -/
elab "wpe_log " s:str : tactic => do
  if (← getBoolOption `wpe.trace) then logInfo s.getString

elab "wpe_logg " s:str : tactic => withMainContext do
  if (← getBoolOption `wpe.trace) then logInfo m!"[{← IO.monoMsNow}] {s.getString}: {← instantiateMVars (← getMainTarget)}"


elab "wpe_is_exists'" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOfArity ``Exists 2 do throwError "wpe: ∃ 아님"

elab "wpe_is_eq'" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOfArity ``Eq 3 do throwError "wpe: 등식 아님"

/-- 쉬운 순수 조건: ∧를 나누고 각각 가정·omega·닫힌 계산·구조 등식으로. 실패하면 그대로 둔다. -/
syntax "wpe_easy" : tactic
/-- 목표가 발자국의 `trap`일 때만 통과 -/
elab "wpe_is_trap" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``Foot.trap do throwError "wpe: trap 허락 아님"

macro_rules
  | `(tactic| wpe_easy) => `(tactic| first
      | (with_reducible assumption)
      | (wpe_is_eq'; with_reducible rfl)
      | (wpe_arith; omega)
      | (wpe_is_closed; decide)
      | (wpe_is_and; constructor <;> wpe_easy)
      | (wpe_is_exists'; first | wpe_dead | (refine ⟨_, ?_⟩; wpe_easy))
      | wpe_dead)

/-- trap이 허락되는가: 목표 `T`(발자국의 `trap`)를 가정에서, 모순에서, 또는 가정 `조건 → T`에서 푼다 -/
macro "wpe_trap_ok" : tactic => `(tactic| (
  wpe_is_trap; (try dsimp only); first
    | wpe_hyp
    | omega
    | (exfalso; wpe_hyp)
    | (apply_assumption <;> wpe_easy)))

/-! 전술의 바깥 상태는 선언마다 따로 둔다: 한 파일의 정리들은 병렬로 엘라보레이션된다. -/

/-- 선언별 상태 -/
abbrev DeclMap (α : Type) := IO.Ref (Std.HashMap Name α)

def declKey : TacticM Name := return (← Term.getDeclName?).getD `_anonymous

def DeclMap.get' {α} (r : DeclMap α) (d : α) : TacticM α := do return (← r.get).getD (← declKey) d
def DeclMap.set' {α} (r : DeclMap α) (v : α) : TacticM Unit := do
  let k ← declKey
  r.modify (·.insert k v)
def DeclMap.modify' {α} (r : DeclMap α) (d : α) (f : α → α) : TacticM Unit := do
  let k ← declKey
  r.modify fun m => m.insert k (f (m.getD k d))

/-! ## 본문 적격성의 재사용

함수 본문이 적격하다는 것은 `FnFacts.hbody`에 이미 있다. 걸음마다 남은 명령 목록을 처음부터 다시 증명하면 본문 길이의
제곱이 든다. 대신 본문과 그 안의 블록 목록마다 증명을 한 번 만들어 두고, 남은 목록이 그 꼬리이면 `drop`으로 바로 꺼낸다. -/

theorem wfL_drop {L : List instr} (h : WfL L) (k : Nat) : WfL (L.drop k) := fun v hv => h v (List.mem_of_mem_drop hv)
theorem wfL_head {i : instr} {l : List instr} (h : WfL (i :: l)) : instr.wf i := h i (List.mem_cons_self ..)
theorem wfL_cons {i : instr} {l : List instr} (h : instr.wf i) (hl : WfL l) : WfL (i :: l) :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ h) (hl v)
theorem wfL_nil : WfL [] := fun _ h => absurd h List.not_mem_nil
theorem wf_block_inv {bt : blocktype} {b : List instr} (h : instr.wf (.BLOCK bt b)) : WfL b := by cases h; assumption
theorem wf_loop_inv {bt : blocktype} {b : List instr} (h : instr.wf (.LOOP bt b)) : WfL b := by cases h; assumption
theorem wf_if_inv1 {bt : blocktype} {b c : List instr} (h : instr.wf (.«IF%%ELSE%» bt b c)) : WfL b := by
  cases h; assumption
theorem wf_if_inv2 {bt : blocktype} {b c : List instr} (h : instr.wf (.«IF%%ELSE%» bt b c)) : WfL c := by
  cases h; assumption

theorem wf_label_inv {n : Nat} {c b : List instr} (h : instr.wf (.«LABEL_%{%}%» n c b)) : WfL b := by cases h; assumption
theorem wf_label_inv0 {n : Nat} {c b : List instr} (h : instr.wf (.«LABEL_%{%}%» n c b)) : WfL c := by cases h; assumption

/-- 적격하다고 아는 목록과 그 증명 -/
initialize wfCache : DeclMap (Array (Array Expr × Expr)) ← IO.mkRef {}

partial def collectWf (l pf : Expr) (acc : Array (Array Expr × Expr)) : MetaM (Array (Array Expr × Expr)) := do
  let some es ← listElems l | return acc
  let es ← es.toArray.mapM instantiateMVars
  let mut acc := acc.push (es, pf)
  for i in [:es.size] do
    let e ← whnfR es[i]!
    let rest ← mkListLit (mkConst ``instr) (es.extract (i+1) es.size).toList
    let hd := mkApp3 (mkConst ``wfL_head) e rest (mkApp3 (mkConst ``wfL_drop) l pf (mkRawNatLit i))
    if e.isAppOfArity ``instr.BLOCK 2 then
      acc ← collectWf (e.getArg! 1) (mkApp3 (mkConst ``wf_block_inv) (e.getArg! 0) (e.getArg! 1) hd) acc
    else if e.isAppOfArity ``instr.LOOP 2 then
      acc ← collectWf (e.getArg! 1) (mkApp3 (mkConst ``wf_loop_inv) (e.getArg! 0) (e.getArg! 1) hd) acc
    else if e.isAppOfArity ``instr.«IF%%ELSE%» 3 then
      acc ← collectWf (e.getArg! 1) (mkApp4 (mkConst ``wf_if_inv1) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) hd) acc
      acc ← collectWf (e.getArg! 2) (mkApp4 (mkConst ``wf_if_inv2) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) hd) acc
    else if e.isAppOfArity ``instr.«LABEL_%{%}%» 3 then
      -- 스레드 증명은 본문이 이미 `LABEL` 안에 든 채로 시작한다
      acc ← collectWf (e.getArg! 1) (mkApp4 (mkConst ``wf_label_inv0) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) hd) acc
      acc ← collectWf (e.getArg! 2) (mkApp4 (mkConst ``wf_label_inv) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) hd) acc
  return acc

/-- `FnFacts` 가정에서 본문 목록들의 적격성을 모은다 -/
elab "wpe_wf_init" : tactic => withMainContext do
  wfCache.set' #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``FnFacts 7 do continue
    let body := ty.getArg! 3
    let pf ← mkAppM ``FnFacts.hbody #[mkFVar d.fvarId]
    let acc ← collectWf body pf #[]
    wfCache.set' acc
    return
  -- 본문 사실이 없으면(명령 목록만 있는 목표) 한 번만 증명해 둔다
  let some l ← wpList? | return
  if l.hasFVar || l.hasMVar then return
  let saved ← getGoals
  try
    let ty := mkApp (mkConst ``WfL) l
    let m ← mkFreshExprMVarAt {} {} ty
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| (wpe_wf; done)))
    let pf ← mkAuxTheorem ty (← instantiateMVars m)
    wfCache.set' (← collectWf l pf #[])
  catch _ => pure ()
  setGoals saved

/-- 목록 `es`(식 `l`)의 적격성: 아는 목록의 꼬리이면 꺼내고, 아니면 첫 원소를 떼어 새 목표로 -/
partial def wfTail (cache : Array (Array Expr × Expr)) (es : Array Expr) : StateRefT (Array MVarId) MetaM Expr := do
  if es.isEmpty then return mkConst ``wfL_nil
  for (L, pf) in cache do
    if es.size ≤ L.size then
      let k := L.size - es.size
      -- 겉모양이 다를 수 있어(`mdata`, 안 펼친 약어) 글자 그대로가 아니면 정의상 같음으로 견준다
      let same ← (List.range es.size).allM fun i => do
        if es[i]! == L[k + i]! then return true
        unless es[i]!.getAppFn == L[k + i]!.getAppFn do return false
        withNewMCtxDepth (withReducible (isDefEq es[i]! L[k + i]!))
      if same then
        let some l := (← instantiateMVars (← inferType pf)).getAppArgs.back? | continue
        return mkApp3 (mkConst ``wfL_drop) l pf (mkRawNatLit k)
  let rest := es.extract 1 es.size
  let pr ← wfTail cache rest
  -- 원소 하나: 아는 목록의 원소이면 꺼낸다
  let e := es[0]!
  let lit ← mkListLit (mkConst ``instr) rest.toList
  let mut he? : Option Expr := none
  for (L, pf) in cache do
    if he?.isSome then break
    if let some i := L.findIdx? (· == e) then
      let some l := (← instantiateMVars (← inferType pf)).getAppArgs.back? | continue
      let r ← mkListLit (mkConst ``instr) (L.extract (i+1) L.size).toList
      he? := some (mkApp3 (mkConst ``wfL_head) e r (mkApp3 (mkConst ``wfL_drop) l pf (mkRawNatLit i)))
  let he ← match he? with
    | some h => pure h
    | none => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``instr.wf #[e])
      modify (·.push m.mvarId!)
      pure m
  return mkApp4 (mkConst ``wfL_cons) e lit he pr

elab "wpe_wfl" : tactic => withMainContext do
  let g ← getMainGoal
  let cache ← wfCache.get' #[]
  if cache.isEmpty then jbLog "wfl: 비었음"; throwError "wpe_wfl: 아는 목록 없음"
  let lctx ← getLCtx
  if cache.any fun (_, pf) => pf.hasAnyFVar (!lctx.contains ·) then throwError "wpe_wfl: 본문 사실이 사라짐"
  let ty ← instantiateMVars (← g.getType)
  let ty ← if ty.isAppOf ``WfL || ty.isAppOf ``instr.wf then pure ty else whnfR ty
  if ty.isAppOfArity ``WfL 1 then
    let some es ← listElems ty.appArg! | throwError "wpe_wfl: 목록 아님"
    let es ← es.toArray.mapM instantiateMVars
    let (pf, gs) ← (wfTail cache es).run #[]
    g.assign (← mkExpectedTypeHint pf ty)
    replaceMainGoal gs.toList
  else if ty.isAppOfArity ``instr.wf 1 then
    let (pf, gs) ← (wfTail cache #[ty.appArg!]).run #[]
    unless gs.isEmpty do throwError "wpe_wfl: 모르는 명령"
    g.assign (← mkAppM ``wfL_head #[pf])
    replaceMainGoal []
  else throwError "wpe_wfl: 아님"

/-- 목표가 상태의 적격성일 때만 통과 -/
elab "wpe_is_state" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOfArity ``state.wf 1 do throwError "wpe: 상태 적격성 아님"

theorem allVal_nil : AllVal [] := fun _ h => absurd h List.not_mem_nil
theorem allVal_cons {i : instr} {l : List instr} (h : isValI i = true) (hl : AllVal l) : AllVal (i :: l) :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ h) (hl v)

/-- 값 목록 조건 `AllVal`: 원소가 값 생성자인지는 계산이다 -/
elab "wpe_allval" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``AllVal 1 do throwError "wpe: AllVal 아님"
  let some es ← listElems t.appArg! | throwError "wpe: 목록 아님"
  let mut pf := mkConst ``allVal_nil
  let mut l ← mkListLit (mkConst ``instr) []
  for e in es.reverse do
    unless ← isValExpr e do throwError "wpe: 값 아님"
    let e' ← whnfR e
    let h ← if e'.isAppOfArity ``val.to_instr 1 then pure (mkApp (mkConst ``isValI_to_instr) e'.appArg!) else mkEqRefl (mkConst ``Bool.true)
    pf := mkApp4 (mkConst ``allVal_cons) e l h pf
    l ← mkAppM ``List.cons #[e, l]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

/-- 합류 사실만 헤친다: ∧·∃는 언제나, ∨는 `JoinFact` 안의 것만. 사용자의 ∨ 가정은 그대로 둔다. -/
partial def splitJoins (g : MVarId) (joins := true) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if joins && ty.isAppOfArity ``JoinFact 1 then
      let g ← g.replaceLocalDeclDefEq d.fvarId ty.appArg!
      -- 바꾼 가정을 다시 찾는다
      let some fv ← g.withContext do
        return (← getLCtx).findDecl? fun d' => if d'.userName == d.userName && d'.type == ty.appArg! then some d'.fvarId else none
        | return [g]
      let gs ← g.cases fv
      let mut out := []
      for s in gs do
        -- 셋 이상의 갈래: 남은 ∨에 다시 표지를 붙인다
        let mut g' := s.mvarId
        for f in s.fields do
          if f.isFVar then
            let t ← g'.withContext do instantiateMVars (← f.fvarId!.getType)
            if t.isAppOfArity ``Or 2 then
              g' ← g'.replaceLocalDeclDefEq f.fvarId! (mkApp (mkConst ``JoinFact) t)
        out := out ++ (← splitJoins g')
      return out
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
      let gs ← g.cases d.fvarId
      let mut out := []
      for s in gs do out := out ++ (← splitJoins s.mvarId joins)
      return out
  return [g]

/-- 등식 `a = b`에서 없앨 변수: 전술이 만든 변수(이름이 가려졌거나 `_`로 시작)만. 사용자가 이름 붙인 변수(정리의 인자 등)는
바깥 메타변수의 문맥이고 사람이 읽을 이름이므로 없애지 않는다. 둘 다 되면 나중에 생긴 쪽. -/
def elimVar? (a b : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let idx (e : Expr) : Nat := (lctx.find? e.fvarId!).map (·.index) |>.getD 0
  let made (e : Expr) : Bool := match lctx.find? e.fvarId! with
    | some d => d.userName.hasMacroScopes || d.userName.isInternal || (d.userName.toString.startsWith "_")
    | none => false
  let ok (x e : Expr) : Bool := x.isFVar && made x && !e.containsFVar x.fvarId!
  match ok a b, ok b a with
  | true, true => return some (if idx a > idx b then a else b)
  | true, false => return some a
  | false, true => return some b
  | _, _ => return none

/-- `변수 = 식` 가정을 모두 대입한다 (자연수든 저장소든) -/
partial def substAll (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    if let some x ← elimVar? a b then
      if let some (_, g') ← observing? (Lean.Meta.substCore g d.fvarId (symm := x != a)) then return ← substAll g'
  return g

/-- 호출 결과 사실을 ∧·∃로 헤친다. 나온 가정들의 이름을 돌려준다(대입 뒤에도 찾을 수 있게). -/
partial def postSplit (g : MVarId) (fv : FVarId) (ctr : IO.Ref Nat) : MetaM (MVarId × Array Name) := do
  let ty ← g.withContext do whnfR (← instantiateMVars (← fv.getType))
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
    let gs ← g.cases fv
    let some s := gs[0]? | return (g, #[])
    let mut g := s.mvarId
    let mut names := #[]
    for f in s.fields do
      if f.isFVar then
        let (g', ns) ← postSplit g f.fvarId! ctr
        g := g'; names := names ++ ns
    return (g, names)
  let k ← ctr.modifyGet fun k => (k, k + 1)
  let nm := Name.mkSimple s!"_post{k}"
  let g ← g.rename fv nm
  return (g, #[nm])

/-- 분기 조건을 안 뒤: `A → B` 가정 가운데 `A`가 가정에 있는 것을 `B`로 바꾸고 헤친다 -/
partial def mpHyps (g : MVarId) (ctr : IO.Ref Nat) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isArrow do continue
    unless ← Meta.isProp ty do continue
    let A := ty.bindingDomain!
    -- 결론의 첫 조각이 이미 가정에 있으면 전에 푼 것이다
    let mut b := ty.bindingBody!
    while b.isAppOfArity ``And 2 do b := b.appFn!.appArg!
    if ← hasHyp b then continue
    let some pA ← findProof A | continue
    let (fv, g0) ← (← g.assert d.userName ty.bindingBody! (mkApp (mkFVar d.fvarId) pA)).intro1P
    -- 목표의 빈칸(합류의 `?J`)이 이 가정에 매여 있으면 지울 수 없다: 그때는 두고 결론만 더한다
    let g1 ← g0.tryClear d.fvarId
    let (g', _) ← postSplit g1 fv ctr
    return ← mpHyps g' ctr
  return g
where
  hasHyp (p : Expr) : MetaM Bool := do
    for e in ← getLCtx do
      if e.isImplementationDetail then continue
      if (← instantiateMVars e.type) == p then return true
    return false
  /-- 조건의 증명: 가정에서, 셈 조건은 omega로 -/
  findProof (A : Expr) : MetaM (Option Expr) := do
    for e in ← getLCtx do
      if e.isImplementationDetail then continue
      unless ← Meta.isProp e.type do continue
      if ← withNewMCtxDepth (withReducible (isDefEq e.type A)) then return some (mkFVar e.fvarId)
    let arith := (A.isAppOfArity ``Not 1 && A.appArg!.isAppOfArity ``Eq 3) || A.isAppOfArity ``Eq 3 || A.isAppOfArity ``Ne 3
      || A.isAppOfArity ``LT.lt 4 || A.isAppOfArity ``LE.le 4
    unless arith && !A.hasExprMVar do return none
    let m ← mkFreshExprMVar A
    unless (← observing? (do
        let some g ← m.mvarId!.falseOrByContra | return
        g.withContext do Lean.Elab.Tactic.Omega.omega (← omegaFacts) g)).isSome do return none
    return some (← instantiateMVars m)
  /-- omega에 줄 가정들 -/
  omegaFacts : MetaM (List Expr) := do
    let mut out := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← Meta.isProp d.type then out := out ++ [mkFVar d.fvarId]
    return out

/-- 식 속의 메모리 읽기(`sld32 S' …`) 가운데 지금 저장소가 아닌 옛 저장소의 것. 지금 저장소의 것은 적격성에서 범위가 나오지만,
옛 저장소의 적격성은 합류를 넘지 못하므로 범위를 사실로 실어야 한다. -/
partial def oldLoads (cur : Expr) (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.getAppFn.isConstOf ``sld32 && e.getAppNumArgs ≥ 4 then
    if (e.find? (· == cur)).isSome || acc.contains e || e.hasLooseBVars then acc else acc.push e
  else match e with
    | .app f a => oldLoads cur a (oldLoads cur f acc)
    | .mdata _ e => oldLoads cur e acc
    | _ => acc

/-- 자동 증명이 남긴 조건을 사람이(에이전트가) 볼 꼴로: 합류 사실을 나누고, 변수를 대입하고, 상태 적격성 가정을 지운다.
갈래마다 목표 하나가 된다. -/
elab "wpe_cases" : tactic => do
  let mut out := []
  for g in ← splitJoins (← getMainGoal) do
    let mut g ← substAll g
    -- 목표가 말하는 읽은 값의 범위: 적격성 가정을 지우기 전에 사실로 남긴다
    let ts ← g.withContext do return oldLoads (mkConst ``True) (← instantiateMVars (← g.getType)) #[]
    for t in ts do
      let saved ← saveState
      try
        let ty ← g.withContext <| mkAppM ``LT.lt #[t, mkNatLit (2^32)]
        let pf ← g.withContext <| mkFreshExprMVar ty
        let gs ← Tactic.run pf.mvarId! (evalTactic (← `(tactic| wpe_bound)))
        unless gs.isEmpty do throwError "범위"
        let (_, g') ← (← g.assert `_ld ty (← instantiateMVars pf)).intro1
        g := g'
      catch _ => restoreState saved
    let ds ← g.withContext do return (← getLCtx).decls.toList.reverse
    for d in ds do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let t ← g.withContext do instantiateMVars d.type
      if t.isAppOfArity ``state.wf 1 then g ← g.tryClear d.fvarId
    -- 목표에 정해진 구멍이 남아 있으면 `refine ⟨…⟩`가 모양을 못 읽는다
    g ← g.withContext do g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta
    out := out ++ [g]
  replaceMainGoal (← out.mapM fun g => do mpHyps g (← IO.mkRef 0))

/-- 문맥에 합류 사실이 있을 때만 통과 -/
elab "wpe_has_join" : tactic => withMainContext do
  for d in ← getLCtx do
    if (← instantiateMVars d.type).isAppOfArity ``JoinFact 1 then return
  throwError "wpe: 합류 사실 없음"

/-- `rfl`. 다만 양쪽이 다 정해진 값(`Nat`, `val`, 그 목록)의 등식은 정의를 펴지 않고 견준다: 사용자가 되풀이로 정의한 함수
(`cnt … (n - 4294967253)`)를 펴기 시작하면 끝나지 않는다. 안 닫힌 것은 검증 조건으로 남는다. -/
elab "wpe_rfl" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (ty, _, _) := t.eq? | throwError "wpe: 등식 아님"
  let ty := if ty.isAppOfArity ``List 1 then ty.appArg! else ty
  if !t.hasExprMVar && t.hasFVar && (ty.isConstOf ``Nat || ty.isConstOf ``val || ty.isConstOf ``instr) then
    evalTactic (← `(tactic| with_reducible_and_instances rfl))
  else evalTactic (← `(tactic| rfl))

syntax "wpe_side" : tactic

/-- 규칙의 부수 조건 -/
macro_rules
  | `(tactic| wpe_side) => `(tactic| first
      | (wpe_tm "isstate" wpe_is_state; first
          | (wpe_norm_wf_goal; with_reducible assumption)
          | (wpe_relocal; wpe_wf; done))
      | (wpe_tm "allval" wpe_allval)
      | (wpe_tm "iswf" wpe_is_wf; wpe_logg "side wf"; first | (wpe_tm "wfl" (wpe_wfl <;> (wpe_wf; done))) | (wpe_tm "closed" wpe_closed_wf) | (wpe_tm "wf" (wpe_wf; done)) | (wpe_relocal; wpe_wf; done))
      | wpe_trap_ok
      | (wpe_is_eq; wpe_rfl)
      | (wpe_log "side: bound"; wpe_bound)
      | wpe_dead_m
      | (wpe_log "side: keep"; exact Or.inr trivial)
      | (wpe_log "side: acc"; first | exact trivial | exact (show ∀ y, Foot.acc _ y by assumption) _)
      | (wpe_log "side: mem"; wpe_mem)
      | (wpe_has_join; first
          | (wpe_is_wf; wpe_cases; all_goals first | ((wpe_wfl <;> (wpe_wf; done)); done) | (wpe_wf; done))
          | (wpe_cases; all_goals (first | wpe_mem | omega)))
      | (wpe_is_and; wpe_easy; done)
      | wpe_hook
      | wpe_asm
      | wpe_dead
      | fail "wpe_side")

/-- 명령 목록을 리터럴로 편다 (`[] ++ [v] ++ rest` 등). -/
macro "wpe_flat" : tactic => `(tactic| (try simp only [List.nil_append, List.append_nil, List.cons_append,
  List.singleton_append, List.append_assoc, ref_instr_val, rtv_i31, rtv_null, rtv_struct, rtv_array, rtv_func, rtv_exn, rtv_host, rtv_extern, vti_const, vti_vconst, vti_i31, vti_null, vti_struct, vti_array, vti_func, vti_exn, vti_host, vti_extern, List.take, List.length_cons, List.length_nil,
  Nat.add_sub_cancel, Nat.sub_self, List.take_zero, List.take_succ_cons, zeroAdd, List.map_cons,
  List.map_nil, Nat.sub_zero, List.take_nil, Nat.reduceAdd, Nat.reduceSub]))


/-- `wp_split`의 다른 길: 값 중에 기호 값(`val.to_instr v`)이 있어 `rfl`로 못 나눌 때. 나눈 꼴은 정의상 같다. -/
elab "wpe_split_any" : tactic => withMainContext do
  let some l ← wpList? | throwError "WP 목표가 아님"
  let some es ← listElems l | throwError "wpe_split: 목록 아님"
  let mut k := 0
  for e in es do
    if ← isValExpr e then k := k + 1 else break
  let some i := es[k]? | throwError "wpe_split: 전부 값"
  let t := mkConst ``instr
  let l' ← mkAppM ``HAppend.hAppend #[← mkAppM ``HAppend.hAppend #[← mkListLit t (es.take k), ← mkListLit t [i]], ← mkListLit t (es.drop (k + 1))]
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  replaceMainGoal [← g.replaceTargetDefEq (mkApp ty.appFn! l')]

macro "wpe_split" : tactic => `(tactic| (wpe_log "split: norm"; (try wpe_norm); wpe_log "split: wp_norm"; (try wp_norm); wpe_log "split: apply"; first | (apply wp_split; rfl) | wpe_split_any; wpe_log "split: dsimp"; (try dsimp only)))

macro "wpe_local_get" : tactic => `(tactic| (
  refine wp_local_get_e (v := ?v) ?_ ?_ ?_ ?_ ?_ ?_ ?hl ?_
  case hl => rfl))

macro "wpe_local_set" : tactic => `(tactic| (
  refine wp_local_set_l (v := ?v) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case hops => wpe_ops))

macro "wpe_local_tee" : tactic => `(tactic| (
  refine wp_local_tee_e (v := ?v) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case hops => wpe_ops))

theorem mask_mod (x k M c : Nat) (hc : c = 2 ^ k - 1) (hM : 2 ^ k ≤ M) : (x &&& c) % M = x % 2 ^ k := by
  subst hc
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) hM)]

/-- 낮은 비트 마스크는 나머지로: `(x &&& 15) % 2^32` → `x % 16` -/
simproc_decl wpeMask ((_ &&& _ : Nat) % _) := fun e => do
  let some M ← (evalNat e.appArg!).run | return .continue
  let a := e.appFn!.appArg!
  let some c := a.appArg!.nat? | return .continue
  let k := Nat.log2 (c + 1)
  if k == 0 || 2 ^ k != c + 1 || 2 ^ k > M then return .continue
  let x := a.appFn!.appArg!
  let r ← mkAppM ``HMod.hMod #[x, mkNatLit (2 ^ k)]
  let pf := mkAppN (mkConst ``mask_mod) #[x, mkNatLit k, e.appArg!, a.appArg!,
    ← mkEqRefl a.appArg!, ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k], e.appArg!])]
  return .done { expr := r, proof? := ← mkExpectedTypeHint pf (← mkEq e r) }
attribute [wpe_sem_proc] wpeMask

/-- 연산의 뜻 계산: `@[wpe_sem]` 묶음. 이동 연산은 상수 이동량을 미리 셈한다. -/
macro "wpe_sem" : tactic => `(tactic| first
  | (simp (disch := wpe_bound) only [wpe_peep]; first | done | exact Eq.refl _)
  | (simp (disch := wpe_bound) only [i32_add, i32_mul, i32_sub, i32_and, i32_shl, wpeMask]; done)
  | (simp (disch := wpe_bound) only [wpe_sem]; done)
  | (simp (disch := wpe_bound) only [wpe_sem]; exact Eq.refl _))

/-- `리터럴 식 = ?c`: 셈해서 `?c`를 리터럴로 정한다 -/
elab "wpe_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, a, c) := (← instantiateMVars (← g.getType)).eq? | throwError "wpe_lit: 등식 아님"
  let some v ← (evalNat a).run | throwError "wpe_lit: 수 아님"
  -- `?c`는 이름 붙인 구멍이라 통합으로는 안 정해진다
  if c.isMVar then c.mvarId!.assign (mkNatLit v)
  else unless ← isDefEq c (mkNatLit v) do throwError "wpe_lit: 다른 수"
  g.assign (← mkEqRefl (mkNatLit v))
  replaceMainGoal []

/-- 결과 집합이 비지 않고 잘 형성됨: `@[wpe_okl]` 보조정리 하나로 -/
elab "wpe_oklt" : tactic => withMainContext do
  let g ← getMainGoal
  -- 머리 함수로 먼저 거른다 (타입을 맞추려면 보통 투명도가 필요하므로 아무 데나 대 보지 않는다)
  let key (e : Expr) : Option Name := Id.run do
    let l := e.appArg!
    if l.isAppOfArity ``List.cons 3 then return (l.getArg! 1).getAppFn.constName?
    return l.getAppFn.constName?
  let k := key (← instantiateMVars (← g.getType))
  for n in ← Lean.labelled `wpe_okl do
    unless key (← getConstInfo n).type.getForallBody == k do continue
    let saved ← saveState
    try
      let gs ← g.apply (mkConst n)
      setGoals gs
      evalTactic (← `(tactic| all_goals first | wpe_hyp | (wpe_wf; done)))
      if (← getUnsolvedGoals).isEmpty then return
      restoreState saved
    catch _ => restoreState saved
  throwError "wpe_oklt: 맞는 @[wpe_okl] 없음"

macro "wpe_binop_p" : tactic => `(tactic| (
  refine wp_binop_p (c1 := ?c1) (c2 := ?c2) (p := ?p) (inst := ?inst) (c := ?c) ?hops ?_ ?_ ?_ ?_ ?hr ?_ ?_ ?_
  case hops => wpe_ops
  case hr => (simp (disch := wpe_bound) only [wpe_part]; exact Eq.refl _)))
macro "wpe_binop_s" : tactic => `(tactic| (
  refine wp_binop_s (c1 := ?c1) (c2 := ?c2) (rs := ?rs) ?hops ?_ ?_ ?_ ?_ ?hr ?hok ?_
  case hops => wpe_ops
  case hr => (simp only [wpe_set]; exact Eq.refl _)
  case hok => wpe_oklt))
macro "wpe_unop_s" : tactic => `(tactic| (
  refine wp_unop_s (c1 := ?c1) (rs := ?rs) ?hops ?_ ?_ ?_ ?_ ?_ ?hr ?hok ?_
  case hops => wpe_ops
  case hr => (simp only [wpe_set]; exact Eq.refl _)
  case hok => wpe_oklt))
macro "wpe_cvtop_p" : tactic => `(tactic| (
  refine wp_cvtop_p (c1 := ?c1) (p := ?p) (inst := ?inst) (c := ?c) ?hops ?_ ?_ ?_ ?_ ?_ ?hr ?_ ?_ ?_
  case hops => wpe_ops
  case hr => (simp (disch := wpe_bound) only [wpe_part]; exact Eq.refl _)))
macro "wpe_cvtop_s" : tactic => `(tactic| (
  refine wp_cvtop_s (c1 := ?c1) (rs := ?rs) ?hops ?_ ?_ ?_ ?_ ?_ ?hr ?hok ?_
  case hops => wpe_ops
  case hr => (simp only [wpe_set]; exact Eq.refl _)
  case hok => wpe_oklt))

/-- 2^32를 한 번 넘는 덧셈 (음수에서 시작하는 카운터가 만드는 주소) -/
theorem i32_add_wrap [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»] [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»]
    [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a + b = c + 4294967296) (h1 : c < 4294967296) :
    «$binop_» .I32 binop_.inst0.ADD (uN.«%» a) (uN.«%» b) = some [uN.«%» c] := by
  rw [i32_add ha hb, show (a + b) % 2 ^ 32 = c by omega]

/-- 뺐던 것을 도로 더한다 -/
theorem i32_add_cancel [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»] [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»]
    [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {a k : Nat} (h : k ≤ a) (ha : a < 4294967296) :
    «$binop_» .I32 binop_.inst0.ADD (uN.«%» (a - k)) (uN.«%» k) = some [uN.«%» a] := by
  rw [i32_add (by omega) (by omega), show (a - k + k) % 2 ^ 32 = a by omega]

/-- 덧셈의 항들과 리터럴의 합 -/
partial def addParts (e : Expr) : MetaM (Array Expr × Nat) := do
  if let some n ← (evalNat e).run then return (#[], n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
    let (x, m) ← addParts a
    let (y, n) ← addParts b
    return (x ++ y, m + n)
  | _ => return (#[e], 0)

/-- 리터럴의 합이 2^32 이상인 덧셈: 넘친 만큼을 바로 뺀다. 나머지로 남겨 두면 `omega`가 풀지 못한다. -/
elab "wpe_wrap" : tactic => withMainContext do
  let some (_, l, _) := (← instantiateMVars (← getMainTarget)).eq? | throwError "wpe_wrap"
  let as := l.getAppArgs
  unless as.size ≥ 2 && as[as.size - 1]!.isAppOf ``uN.«%» && as[as.size - 2]!.isAppOf ``uN.«%» do throwError "wpe_wrap"
  let (x, m) ← addParts as[as.size - 2]!.appArg!
  let (y, n) ← addParts as[as.size - 1]!.appArg!
  unless 4294967296 ≤ m + n && m + n < 8589934592 do throwError "wpe_wrap"
  let mut c := none
  for t in x ++ y do
    c := some (← match c with | none => pure t | some c' => mkAppM ``HAdd.hAdd #[c', t])
  let k := mkNatLit (m + n - 4294967296)
  let r ← match c with | none => pure k | some c' => if m + n == 4294967296 then pure c' else mkAppM ``HAdd.hAdd #[c', k]
  let cs ← Term.exprToSyntax r
  evalTactic (← `(tactic| (with_reducible refine i32_add_wrap (c := $cs) ?_ ?_ ?_ ?_) <;> omega))

macro "wpe_binop_1" : tactic => `(tactic| (
  refine wp_binop_e (c1 := ?c1) (c2 := ?c2) (rs := ?rs) ?hops ?_ ?_ ?_ ?_ ?hr ?_ ?_ ?_
  case hops => wpe_ops
  case hr => first
    | (with_reducible refine i32_sub_lit (c := ?c) ?hc ?hk ?h; (case hc => wpe_lit); (case hk => decide); (case h => omega))
    | (simp (disch := wpe_bound) only [wpe_peep]; first | done | exact Eq.refl _)
    | ((with_reducible refine i32_sub_le ?_ ?_) <;> wpe_bound)
    | ((with_reducible refine i32_add_cancel ?_ ?_) <;> omega)
    | (with_reducible refine i32_add_lit (c := ?c) ?hc ?h; (case hc => wpe_lit); (case h => omega))
    | ((with_reducible refine i32_add_lt ?_); omega)
    | wpe_wrap
    | wpe_sem))

macro "wpe_testop" : tactic => `(tactic| (
  refine wp_testop_n (c1 := ?c1) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?hr ?_ ?_
  case hops => wpe_ops
  case hr => wpe_sem))

macro "wpe_unop_1" : tactic => `(tactic| (
  refine wp_unop_e (c1 := ?c1) (c := ?c) ?hops ?_ ?_ ?_ ?_ ?_ ?hr ?_ ?_
  case hops => wpe_ops
  case hr => wpe_sem))

macro "wpe_cvtop_1" : tactic => `(tactic| (
  refine wp_cvtop_e (c1 := ?c1) (c := ?c) ?hops ?_ ?_ ?_ ?_ ?_ ?hr ?_ ?_
  case hops => wpe_ops
  case hr => wpe_sem))

macro "wpe_binop" : tactic => `(tactic| first | wpe_binop_1 | wpe_binop_p | wpe_binop_s)
macro "wpe_unop" : tactic => `(tactic| first | wpe_unop_1 | wpe_unop_s)
macro "wpe_cvtop" : tactic => `(tactic| first | wpe_cvtop_1 | wpe_cvtop_p | wpe_cvtop_s)

/-- 어느 폭의 읽기인가 -/
macro "wpe_loadsem" : tactic => `(tactic| first
  | exact load_i64 | exact load_p32 1 _ (by decide) | exact load_p32 2 _ (by decide)
  | exact load_p64 1 _ (by decide) | exact load_p64 2 _ (by decide) | exact load_p64 4 _ (by decide)
  | exact load_f32 | exact load_f64)

/-- 어느 폭의 쓰기인가 -/
macro "wpe_storesem" : tactic => `(tactic| first
  | exact store_i64 | exact store_p32 1 (by decide) | exact store_p32 2 (by decide)
  | exact store_p64 1 (by decide) | exact store_p64 2 (by decide) | exact store_p64 4 (by decide)
  | exact store_f32 | exact store_f64)

/-- 읽은 값을 아는 이름으로: `sld32 S m x a = v` 꼴 가정(계약의 사전·사후조건)으로 목표를 고쳐 쓴다 -/
elab "wpe_ldhyps" : tactic => withMainContext do
  let mut hs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isAppOf ``sld32 || a.isAppOf ``sld do continue
    if b.isAppOf ``sld32 || b.isAppOf ``sld then continue
    let e ← Term.exprToSyntax (mkFVar d.fvarId)
    hs := hs.push (← `(Lean.Parser.Tactic.simpLemma| $e:term))
  if hs.isEmpty then return
  evalTactic (← `(tactic| (try simp only [$hs,*])))

/-- `wpe_ldhyps`를 모든 가정에도: 같은 값이 한 가지 이름으로만 나오게 한다 -/
elab "wpe_ldnorm" : tactic => withMainContext do
  let mut hs : Array Ident := #[]
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isAppOf ``sld32 || a.isAppOf ``sld do continue
    if b.isAppOf ``sld32 || b.isAppOf ``sld then continue
    let nm := Name.mkSimple s!"_ldh{hs.size}"
    g ← g.rename d.fvarId nm
    hs := hs.push (mkIdent nm)
  if hs.isEmpty then return
  replaceMainGoal [g]
  evalTactic (← `(tactic| (try simp only [$[$hs:ident],*] at *)))

macro "wpe_load_n" : tactic => `(tactic| (
  refine wp_loadn_e (n := ?n) (by wpe_loadsem) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case hops => wpe_ops
  all_goals (try dsimp only [extv])
  all_goals (try simp only [ldn_mk, mbytes_mk, uval_mk])
  -- 한꺼번에 하면 `x % M + uval 0 =?= x % M`를 견주다 나머지 계산을 끝없이 편다
  all_goals (try simp only [addZ, zeroAdd, wpeAddLit])
  all_goals (try simp (disch := wpe_mem) only [wpe_ld])
  all_goals wpe_ldhyps))

/-- 쓰는 값의 `uval`은 등식으로 벗긴다. 정의상 같음(`rfl`)에 맡기면 커널이 값 속의 셈(`xor`, `%`)을 끝없이 펼 수 있다. -/
theorem leb_uval {w k v : Nat} : leb k (uval (uN.«%» v : uN w)) = leb k v := by
  generalize h : (uN.«%» v : uN w) = c; cases h; exact congrArg (leb k) (Eq.refl v)

macro "wpe_store_n" : tactic => `(tactic| (
  refine wp_storen_e (n := ?n) (c := ?c) (by wpe_storesem) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case hops => wpe_ops
  all_goals (try simp only [leb_uval])
  all_goals (try simp only [memSet_mk, mbytes_mk, uval_mk])
  all_goals (try simp only [addZ, zeroAdd, wpeAddLit])))

macro "wpe_load" : tactic => `(tactic| (
  refine wp_load32_e (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case hops => wpe_ops
  all_goals (try simp only [ld32_mk, mbytes_mk, uval_mk])
  all_goals (try simp only [addZ, zeroAdd, wpeAddLit])
  all_goals (try simp (disch := wpe_mem) only [wpe_ld])
  all_goals wpe_ldhyps))

macro "wpe_store" : tactic => `(tactic| (
  refine wp_store32_e (n := ?n) (v := ?v) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case hops => wpe_ops
  all_goals (try simp only [leb_uval])
  all_goals (try simp only [memSet_mk, mbytes_mk, uval_mk])
  all_goals (try simp only [addZ, zeroAdd, wpeAddLit])))

macro "wpe_relop" : tactic => `(tactic| (
  refine wp_relop_n (c1 := ?c1) (c2 := ?c2) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?hr ?_ ?_
  case hops => wpe_ops
  case hr => wpe_sem))

theorem sel_max {a b : Nat} {inst : Decidable (a > b)} : @ite Nat (a > b) inst a b = max a b := by split <;> omega
theorem sel_max' {a b : Nat} {inst : Decidable (a < b)} : @ite Nat (a < b) inst b a = max a b := by split <;> omega
theorem sel_min {a b : Nat} {inst : Decidable (a < b)} : @ite Nat (a < b) inst a b = min a b := by split <;> omega
theorem sel_min' {a b : Nat} {inst : Decidable (a > b)} : @ite Nat (a > b) inst b a = min a b := by split <;> omega

theorem sel_dec {a : Nat} (h : 1 ≤ a) (h1 : a < 4294967296) : (a + 4294967295) % 2 ^ 32 = a - 1 := by omega
theorem sel_dec' {a : Nat} (h : 1 ≤ a) (h1 : a < 4294967296) : (a + 4294967295) % 4294967296 = a - 1 := by omega

macro "wpe_select" : tactic => `(tactic| (
  first
    | (refine wp_select_i32_e (p := ?p) (q := ?q) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops))
    | (refine wp_select_i64_e (p := ?p) (q := ?q) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops))
    | (refine wp_select_n_e (t := ?t) (p := ?p) (q := ?q) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk; (case hops => wpe_ops); (case' hk => intro _hw))
    | (refine wp_select_v_e (p := ?p) (q := ?q) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk; (case hops => wpe_ops); (case' hk => intro _hw))
    | (refine wp_select_r_e (p := ?p) (q := ?q) (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk; (case hops => wpe_ops); (case' hk => intro _hw))
  all_goals (try simp only [b01_ne_zero, sel_max, sel_max', sel_min, sel_min'])
  -- 어느 쪽인지 문맥이 정하면 고른다 (`min (n - 1) 63 + 1`은 `n`이 된다)
  all_goals (try simp (disch := omega) only [sel_dec, sel_dec', Nat.min_eq_left, Nat.min_eq_right, Nat.max_eq_left, Nat.max_eq_right])))

syntax "wpe_label_live" : tactic

/-- 목표의 명령 목록에 기호 값 `val.to_instr v`가 있는가 (그러면 나누기가 `rfl`로 안 된다) -/
elab "wpe_has_sym" : tactic => withMainContext do
  let some l ← wpList? | throwError "WP 목표가 아님"
  unless ((← instantiateMVars l).find? (·.isAppOf ``val.to_instr)).isSome do throwError "기호 값 없음"
/-- 기호 값이 섞인 목록의 나누기·검사(`splitNV`, `liveB`, `all isValI`)를 계산한다 -/
macro "wpe_snv" : tactic => `(tactic| (
  (try simp only [liveB, splitNV, isValI_to_instr, List.all_cons, List.all_nil, Bool.and_self, Bool.and_true, Bool.true_and, ite_true, Option.map_some])
  all_goals (try simp only [isValI, isEsc, Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none])
  all_goals rfl))

/-- 레이블 규칙을 더하는 자리 (예외와 꼬리 호출, `Elab/Exn.lean`) -/
syntax "wpe_label_ext" : tactic
macro_rules | `(tactic| wpe_label_ext) => Macro.throwError "wpe: 없음"

/-- 레이블: 몸체 상태에 따라 규칙이 정해진다 (끝남·br·return·trap·진행). -/
macro "wpe_label" : tactic => `(tactic| first
  | (wpe_log "label: vals"; apply wp_label_vals_e (hB := rfl))
  | (wpe_log "label: map"; apply wp_label_map_e)
  | (wpe_log "label: br0"; apply wp_br_zero_e (hs := rfl))
  | (wpe_log "label: br+"; apply wp_br_succ_e (hs := rfl))
  | (wpe_log "label: ret"; apply wp_return_label_e (hs := rfl))
  | (wpe_log "label: trap"; apply wp_trap_label_e (hs := rfl))
  | wpe_label_ext
  | (wpe_has_sym; first
      | (apply wp_label_vals_e; case hB => wpe_snv)
      | (apply wp_br_zero_e; case hs => wpe_snv)
      | (apply wp_br_succ_e; case hs => wpe_snv)
      | (apply wp_return_label_e; case hs => wpe_snv)
      | (apply wp_trap_label_e; case hs => wpe_snv))
  | (wpe_log "label: live"; wpe_label_live))

/-- 곱 타입의 기호 값 자리 `(?a, ?b, …)`: 통합이 성분별로 되게 한다. -/
partial def mkTupleMVar (α : Expr) : MetaM Expr := do
  let α ← whnfR α
  if α.isAppOfArity ``Prod 2 then
    let a ← mkTupleMVar α.appFn!.appArg!
    let b ← mkTupleMVar α.appArg!
    mkAppM ``Prod.mk #[a, b]
  else mkFreshExprMVar α

/-- 곱 타입 변수를 성분으로 나눈다. -/
partial def splitProds (g : MVarId) (fv : FVarId) : MetaM MVarId := g.withContext do
  let ty ← whnfR (← fv.getType)
  unless ty.isAppOfArity ``Prod 2 do return g
  let #[sg] ← g.cases fv | throwError "wpe: 곱 나누기 실패"
  let g := sg.mvarId
  let g ← splitProds g sg.fields[1]!.fvarId!
  splitProds g sg.fields[0]!.fvarId!

/-- 루프 머리: 귀납 가정(되돌아옴) → 힌트(절단점) → 펼침 -/
syntax "wpe_hint_request" : tactic

/-- 힌트 요청서 모음 (전술의 되돌리기와 상관없이 남는다) -/
initialize hintRequests : DeclMap (Array String) ← IO.mkRef {}
/-- `wpe` 중첩 깊이 (요청서는 맨 바깥에서만 낸다) -/
initialize wpeDepth : DeclMap Nat ← IO.mkRef {}

/-- 함수 본문의 루프 몸체들 (전위 순서). 맨 바깥 `wpe`가 시작할 때 채운다. -/
initialize loopBodies : DeclMap (Array Expr) ← IO.mkRef {}

/-- 명령 목록에서 루프 몸체를 전위 순서로 모은다 -/
partial def collectLoops (l : Expr) : MetaM (Array Expr) := do
  let some es ← listElems l | return #[]
  let mut acc := #[]
  for e in es do
    let e ← whnf e
    if e.isAppOfArity ``instr.LOOP 2 then
      acc := acc.push (← instantiateMVars (e.getArg! 1))
    for a in e.getAppArgs do
      if (← whnf (← inferType a)).isAppOf ``List then
        acc := acc ++ (← collectLoops a)
  return acc

/-- 루프 몸체의 번호 -/
def loopIndex? (body : Expr) : TacticM (Option Nat) := do
  let body ← instantiateMVars body
  let bs ← loopBodies.get' #[]
  for i in [0:bs.size] do
    if bs[i]! == body then return some i
  for i in [0:bs.size] do
    if ← withNewMCtxDepth (isDefEq bs[i]! body) then return some i
  return none

/-- 목표의 첫 값 아닌 명령이 루프이면 그 명령 -/
def loopInstr? : TacticM (Option Expr) := withMainContext do
  let some l ← wpList? | return none
  let some es ← listElems l | return none
  for e in es do
    let e ← whnf e
    if e.isAppOfArity ``instr.LOOP 2 then return some e
  return none

register_option wpe.trace : Bool := { defValue := false, descr := "wpe 추적" }

/-! ## 합류점: 레이블 출구들을 반통합으로 한 상태로 합친다 -/

/-- 상태의 틀을 리터럴 꼴로 (지역 변수 목록 펼침) -/
def normZ (z : Expr) : MetaM Expr := do
  let z ← whnf z
  unless z.isAppOfArity ``state.«%;%» 2 do return z
  let f ← whnf z.appArg!
  unless f.isAppOfArity ``frame.mk 2 do return z
  let some ls ← listElems f.appFn!.appArg! | return z
  let ls ← ls.mapM fun e => do
    let e ← whnf e
    if e.isAppOfArity ``Option.some 2 then return mkApp e.appFn! (← valNf e.appArg!) else return e
  let lty ← whnf (← inferType f.appFn!.appArg!)
  let ls' ← mkListLit lty.appArg! ls
  return mkApp z.appFn! (mkApp2 (mkConst ``frame.mk) ls' f.appArg!)

/-- 명령 목록을 리터럴 원소로 -/
def normL (l : Expr) : MetaM (Option (List Expr)) := do
  let some es ← listElems l | return none
  return some (← es.mapM valNf)

/-- 반통합: 모두 같으면 그대로, 머리 상수와 인자 수가 같으면 내려가고, 아니면 구멍(메타변수). -/
partial def antiUnify (holeCtx : LocalContext) (es : Array Expr) :
    StateRefT (Array (Expr × Array Expr)) MetaM Expr := do
  let e0 := es[0]!
  -- 출구에서 새로 생긴 변수가 없을 때만 그대로 둔다 (입구 문맥에 없는 변수는 구멍으로)
  let local_ := e0.hasFVar && (e0.find? fun x => x.isFVar && !holeCtx.contains x.fvarId!).isSome
  if es.all (· == e0) && !local_ then return e0
  let f0 := e0.getAppFn
  let n := e0.getAppNumArgs
  if f0.isConst && !f0.isConstOf ``OfNat.ofNat &&
      es.all (fun e => e.getAppFn == f0 && e.getAppNumArgs == n) then
    let mut args := #[]
    for k in [:n] do
      args := args.push (← antiUnify holeCtx (es.map (·.getArg! k)))
    return mkAppN f0 args
  -- 같은 값 묶음에는 구멍 하나 (출구마다 같은 값이면 같은 구멍)
  for (h, es') in ← get do
    if es'.size == es.size && (es'.zip es).all (fun (a, b) => a == b) then return h
  let ty ← inferType e0
  let m ← withLCtx holeCtx {} (mkFreshExprMVar ty)
  modify (·.push (m, es))
  return m

/-- 두 출구 목록이 같은 모양인가: 길이가 같고, 원소가 같거나 둘 다 같은 타입의 상수 -/
def sameShape (a b : List Expr) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) =>
    x == y || (x.isAppOfArity ``instr.CONST 2 && y.isAppOfArity ``instr.CONST 2 && x.getArg! 0 == y.getArg! 0)

/-- 저장소 식이 같은가. 저장소가 다른 출구는 합치지 않고 따로 이어 간다: 기호 저장소로 합치면 그 뒤의 읽기를 계산할 수 없다. -/
def sameStore (a b : Expr) : Bool :=
  a.isAppOfArity ``state.«%;%» 2 && b.isAppOfArity ``state.«%;%» 2 && a.getArg! 0 == b.getArg! 0

def mkAndList (ps : List Expr) : MetaM Expr :=
  match ps with
  | [] => return mkConst ``True
  | [p] => return p
  | p :: ps => do return mkAnd p (← mkAndList ps)

def mkOrList (ps : List Expr) : MetaM Expr :=
  match ps with
  | [] => return mkConst ``False
  | [p] => return p
  | p :: ps => do return mkOr p (← mkOrList ps)

/-- ∃ fv, body (fv를 묶는다) -/
def mkExistsFVars (fvs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut b := body
  for fv in fvs.reverse do
    let lam ← mkLambdaFVars #[fv] b
    b ← mkAppM ``Exists #[lam]
  return b

/-! 합류 출구의 증명 항 (모양은 `mkOrList`·`mkExistsFVars`·`mkAndList`가 만든 그대로) -/

/-- `n`갈래 ∨의 `k`번째 -/
def proveOr (k n : Nat) (t : Expr) (f : Expr → TacticM Expr) : TacticM Expr := do
  match n, k with
  | 0, _ | 1, _ => f t
  | _ + 2, 0 => return mkApp3 (mkConst ``Or.inl) (t.getArg! 0) (t.getArg! 1) (← f (t.getArg! 0))
  | n + 2, k + 1 => return mkApp3 (mkConst ``Or.inr) (t.getArg! 0) (t.getArg! 1) (← proveOr k (n + 1) (t.getArg! 1) f)

/-- ∃를 값으로 채운다 -/
def proveEx (ws : List Expr) (t : Expr) (f : Expr → TacticM Expr) : TacticM Expr := do
  match ws with
  | [] => f t
  | w :: ws =>
    unless t.isAppOfArity ``Exists 2 do throwError "wpe_join: ∃ 아님 {t}"
    return mkApp4 (mkConst ``Exists.intro t.getAppFn.constLevels!) (t.getArg! 0) (t.getArg! 1) w
      (← proveEx ws ((t.getArg! 1).beta #[w]) f)

/-- ∧ 목록 -/
def proveAnds (fs : List (Expr → TacticM Expr)) (t : Expr) : TacticM Expr := do
  match fs with
  | [] => return mkConst ``True.intro
  | [f] => f t
  | f :: fs =>
    unless t.isAppOfArity ``And 2 do throwError "wpe_join: ∧ 아님 {t}"
    return mkApp4 (mkConst ``And.intro) (t.getArg! 0) (t.getArg! 1) (← f (t.getArg! 0)) (← proveAnds fs (t.getArg! 1))

/-- 출구의 사실로 실을 가정인가: 명제이고, 실행·힌트·적격성·귀납 가정이 아님 -/
def isFact (J : Expr) (ty : Expr) : MetaM Bool := do
  unless ← Meta.isProp ty do return false
  -- 조건부 사실 `A → B`는 싣는다 (`cap ≠ 0 → …`). ∀는 뺀다
  if ty.isForall then
    unless ty.isArrow do return false
    unless ← Meta.isProp ty.bindingDomain! do return false
  if (ty.find? fun e => e == J || e.isConstOf ``WPK || e.isConstOf ``Hint || e.isConstOf ``state.wf
      || e.isConstOf ``WfL || e.isConstOf ``AllVal).isSome then return false
  return true

/-- 출구 하나 -/
structure Exit where
  g : MVarId
  z : Expr
  l : List Expr
deriving Inhabited

/-- 합류: 레이블까지를 `?J`로 실행하고 출구들을 합친 뒤, 나머지를 한 번만 실행한다. -/
elab "wpe_join" : tactic => do
  -- 묶인 가정(∧·∃)은 이음의 구멍 `?J`가 생기기 전에 푼다: 생긴 뒤에 풀면 `?J`가 다른 메타변수로 바뀐다
  let [g] ← splitJoins (← getMainGoal) (joins := false) | throwError "wpe_join: 가정 풀기"
  replaceMainGoal [g]
  let (es, idx) ← g.withContext do
    let some l ← wpList? | throwError "wpe_join: WPK 아님"
    let some es ← listElems l | throwError "wpe_join: 목록 아님"
    -- 첫 값 아닌 명령(레이블)의 위치
    let mut idx := 0
    for e in es do
      unless ← isValExpr e do break
      idx := idx + 1
    pure (es, idx)
  if idx + 1 ≥ es.length then throwError "wpe_join: 뒤에 이어지는 명령 없음"
  jbLog s!"[{← IO.monoMsNow}] join: 시작 ({es.length}, {idx})"
  let entryCtx ← g.withContext getLCtx
  let (J, gA, gk, ghB) ← g.withContext do
    let ity := mkConst ``instr
    let A ← mkListLit ity (es.take (idx + 1))
    let B ← mkListLit ity (es.drop (idx + 1))
    let As ← Term.exprToSyntax A
    let Bs ← Term.exprToSyntax B
    evalTactic (← `(tactic| refine WPK.seq (Φ := ?J) (A := $As) (B := $Bs) ?hB ?hk ?hA))
    let gs ← getGoals
    let byTag (t : Name) : TacticM MVarId := do
      for m in gs do
        let tag := (← m.getTag).eraseMacroScopes
        if tag == t || tag.components.getLast? == some t then return m
      throwError "wpe_join: 목표 {t} 없음: {← gs.mapM (·.getTag)}"
    pure (mkMVar (← byTag `J), ← byTag `hA, ← byTag `hk, ← byTag `hB)
  -- 앞부분 실행
  jbLog s!"[{← IO.monoMsNow}] join: 앞부분"
  setGoals [gA]
  evalTactic (← `(tactic| wpe))
  let rem ← getGoals
  let mut exits : Array Exit := #[]
  let mut others : Array MVarId := #[]
  for m in rem do
    if ← m.isAssigned then continue
    let t ← instantiateMVars (← m.getType)
    if t.getAppFn == J && t.getAppNumArgs == 2 then
      let (z, ls) ← m.withContext do
        let z ← normZ (t.getArg! 0)
        let ls ← normL (t.getArg! 1)
        pure (z, ls)
      let some ls := ls | throwError "wpe_join: 출구 목록을 펼 수 없음"
      exits := exits.push ⟨m, z, ls⟩
    else if m != J.mvarId! then others := others.push m
  if (← getBoolOption `wpe.trace) then
    logInfo m!"join: J {J} exits {exits.size}, others {others.size}, rem {← rem.mapM fun m => do return (← instantiateMVars (← m.getType))}"
  if exits.isEmpty then
    -- 출구가 없다(모든 길이 trap 등): ?J := False
    let lty0 ← mkAppM ``List #[mkConst ``instr]
    J.mvarId!.assign (← g.withContext do
      withLocalDeclD `z (mkConst ``state) fun z => withLocalDeclD `l lty0 fun l =>
        mkLambdaFVars #[z, l] (mkConst ``False))
    setGoals ([ghB, gk] ++ others.toList)
    evalTactic (← `(tactic| all_goals (try (intro _ _ _h; exact _h.elim))))
    return
  jbLog s!"[{← IO.monoMsNow}] join 단계: 묶기"
  -- 모양별로 묶기
  let mut groups : Array (Array Exit) := #[]
  for ex in exits do
    match groups.findIdx? (fun (gr : Array Exit) => sameShape gr[0]!.l ex.l && sameStore gr[0]!.z ex.z) with
    | some i => groups := groups.modify i (·.push ex)
    | none => groups := groups.push #[ex]
  -- 묶음마다 반통합, 구멍, 출구마다 사실
  let ity := mkConst ``instr
  let lty ← mkAppM ``List #[ity]
  let mut Ds : Array (Expr → Expr → MetaM Expr) := #[]
  let mut closers : Array (Nat × Nat × Array Expr × Array Expr × Array Expr × Array Nat) := #[]
  let mut groupInfo : Array (Array (Expr × Array Expr) × Expr × Expr × Array Nat × Array Expr) := #[]
  let mut witInfo : Array (Array (Array Expr × Array Expr)) := #[]
  for gi in [:groups.size] do
    let gr := groups[gi]!
    let ((zP, lP), holes) ← gr[0]!.g.withContext <| (do
        let zP ← antiUnify entryCtx (gr.map (fun (e : Exit) => e.z))
        let n := gr[0]!.l.length
        let mut lps := #[]
        for k in [:n] do
          lps := lps.push (← antiUnify entryCtx (gr.map (fun (e : Exit) => e.l[k]!)))
        let lP ← mkListLit ity lps.toList
        pure (zP, lP)).run #[]
    -- 범위: Nat 구멍마다 모든 출구에서 `< 2^32`가 증명되면 싣는다
    let mut bnd : Array Nat := #[]
    for hi in [:holes.size] do
      let (h, insts) := holes[hi]!
      unless (← inferType h).isConstOf ``Nat do continue
      let mut ok := true
      for ei in [:gr.size] do
        let r ← gr[ei]!.g.withContext do
          let goal ← mkFreshExprMVar (← mkAppM ``LT.lt #[insts[ei]!, mkNatLit (2^32)])
          let saved ← saveState
          try
            let gs ← Tactic.run goal.mvarId! (evalTactic (← `(tactic| wpe_bound)))
            restoreState saved
            pure gs.isEmpty
          catch _ => restoreState saved; pure false
        unless r do ok := false
      if ok then bnd := bnd.push hi
    -- 출구마다 사실(구멍 = 값 ∧ 새 가정들), 새 변수는 ∃로 묶는다
    let mut Is : Array Expr := #[]
    let mut wit : Array (Array Expr × Array Expr) := #[]
    for ei in [:gr.size] do
      let ex := gr[ei]!
      let (I, w) ← ex.g.withContext do
        let lctx ← getLCtx
        let mut nv : Array Expr := #[]
        let mut facts : Array Expr := #[]
        let mut factFVs : Array Expr := #[]
        for d in lctx do
          if d.isImplementationDetail || entryCtx.contains d.fvarId then continue
          if ← isFact J d.type then
            let ty ← instantiateMVars d.type
            -- 같은 사실은 한 번만 (합류마다 겹으로 쌓이지 않게)
            unless ty.isConstOf ``True || facts.contains ty do
              facts := facts.push ty
              factFVs := factFVs.push (mkFVar d.fvarId)
          else if !(← Meta.isProp d.type) then nv := nv.push (mkFVar d.fvarId)
        -- 옛 저장소에서 읽은 값의 범위 (사실의 끝에 붙인다: 증명도 같은 차례)
        let mut ldPrfs : Array Expr := #[]
        if ex.z.isAppOfArity ``state.«%;%» 2 then
          for t in ex.l.foldl (fun acc e => oldLoads (ex.z.getArg! 0) e acc) (oldLoads (ex.z.getArg! 0) (ex.z.getArg! 1) #[]) do
            let ty ← mkAppM ``LT.lt #[t, mkNatLit (2^32)]
            let goal ← mkFreshExprMVar ty
            let saved ← saveState
            let ok ← try
                let gs ← Tactic.run goal.mvarId! (evalTactic (← `(tactic| wpe_bound)))
                pure gs.isEmpty
              catch _ => pure false
            if ok then
              ldPrfs := ldPrfs.push (← instantiateMVars goal)
              facts := facts.push ty
            else restoreState saved
        let eqs ← holes.toList.mapM fun (h, insts) => mkEq h insts[ei]!
        let body ← instantiateMVars (← mkAndList (eqs ++ facts.toList))
        -- 쓰이는 새 변수만 묶는다
        let used := nv.filter fun v => (body.find? (· == v)).isSome
        factFVs := factFVs ++ ldPrfs
        return (← mkExistsFVars used body, (used, factFVs))
      Is := Is.push I
      wit := wit.push w
    groupInfo := groupInfo.push (holes, zP, lP, bnd, Is)
    witInfo := witInfo.push wit
  jbLog s!"[{← IO.monoMsNow}] join 단계: J 만들기"
  -- ?J 만들기 (입구 문맥)
  let Jv ← g.withContext do
    withLocalDeclD `z (mkConst ``state) fun z => withLocalDeclD `l lty fun l => do
      let mut dis : Array Expr := #[]
      for (holes, zP, lP, bnd, Is) in groupInfo do
        let tys ← holes.mapM fun (h, _) => inferType h
        let names := (List.range holes.size).map fun i => Name.mkSimple s!"h{i}"
        let d ← withLocalDeclsDND (names.zip tys.toList).toArray fun hfv => do
          let sub (e : Expr) : Expr := e.replace fun x =>
            match holes.findIdx? (fun (h, _) => h == x) with
            | some i => some hfv[i]!
            | none => none
          let bs ← bnd.toList.mapM fun i => mkAppM ``LT.lt #[hfv[i]!, mkNatLit (2^32)]
          let facts := sub (← mkOrList Is.toList)
          let facts := if Is.size > 1 then mkApp (mkConst ``JoinFact) facts else facts
          let body ← mkAndList [← mkEq z (sub zP), ← mkEq l (sub lP), ← mkAndList bs, facts]
          mkExistsFVars hfv body
        dis := dis.push d
      let wf ← mkAppM ``state.wf #[z]
      mkLambdaFVars #[z, l] (mkAnd wf (← mkOrList dis.toList))
  jbLog s!"[{← IO.monoMsNow}] join 단계: J 대입"
  J.mvarId!.assign Jv
  jbLog s!"[{← IO.monoMsNow}] join 단계: 출구 닫기"
  -- 출구 닫기: 증명 항을 바로 만든다
  for gi in [:groups.size] do
    let gr := groups[gi]!
    let (holes, _, _, bnd, _) := groupInfo[gi]!
    for ei in [:gr.size] do
      let ex := gr[ei]!
      setGoals [ex.g]
      ex.g.withContext do
        let ty := (← instantiateMVars (← ex.g.getType)).headBeta
        let (nvE, fE) := witInfo[gi]![ei]!
        let solve (t : Expr) (tac : Syntax.Tactic) : TacticM Expr := do
          let m ← mkFreshExprSyntheticOpaqueMVar t
          setGoals [m.mvarId!]
          try evalTactic tac catch e => do
            jbLog s!"  출구 조건 실패: {← ppGoal m.mvarId!}"
            throw e
          unless (← getGoals).isEmpty do throwError "wpe_join: 출구 조건을 닫지 못함: {t}"
          instantiateMVars m
        let refl (t : Expr) : TacticM Expr := do
          let some (_, a, _) := t.eq? | throwError "wpe_join: 등식 아님 {t}"
          mkExpectedTypeHint (← mkEqRefl a) t
        let pwf ← solve (ty.getArg! 0) (← `(tactic| (first | wpe_hyp | (wpe_wf; done))))
        let bnds : List (Expr → TacticM Expr) := bnd.toList.map fun _ t => do solve t (← `(tactic| wpe_bound))
        let pd ← proveOr gi groups.size (ty.getArg! 1) fun t => do
          proveEx (holes.toList.map fun (_, insts) => insts[ei]!) t fun t => do
            proveAnds [refl, refl,
              proveAnds bnds,
              fun t => do
                let core (t : Expr) : TacticM Expr :=
                  let prfs : List (Expr → TacticM Expr) :=
                    holes.toList.map (fun _ => refl) ++ fE.toList.map (fun f _ => pure f)
                  proveEx nvE.toList t (proveAnds prfs)
                if gr.size > 1 then
                  let t' := t.appArg!
                  mkExpectedTypeHint (← proveOr ei gr.size t' core) t
                else core t] t
        ex.g.assign (mkApp4 (mkConst ``And.intro) (ty.getArg! 0) (ty.getArg! 1) pwf pd)
  jbLog s!"[{← IO.monoMsNow}] join 단계: 이어 가기"
  -- 이어 가기: 묶음마다 한 목표
  let (fv3, m0) ← gk.introN 3 [`_jz, `_jl, `_hJ]
  let jz := fv3[0]!
  let jl := fv3[1]!
  let cs ← m0.cases fv3[2]!
  let some c0 := cs[0]? | throwError "wpe_join: ∧"
  let mut cur := c0.mvarId
  let mut hcur := c0.fields[1]!.fvarId!
  let mut conts : Array (MVarId × FVarId) := #[]
  for gi in [:groups.size] do
    if gi + 1 < groups.size then
      let cs ← cur.cases hcur
      let (some a, some b) := (cs[0]?, cs[1]?) | throwError "wpe_join: ∨"
      conts := conts.push (a.mvarId, a.fields[0]!.fvarId!)
      cur := b.mvarId; hcur := b.fields[0]!.fvarId!
    else conts := conts.push (cur, hcur)
  let mut outs : Array MVarId := #[]
  for gi in [:conts.size] do
    let (m, h) := conts[gi]!
    let nh := groupInfo[gi]!.1.size
    let mut m := m
    let mut h := h
    for _ in [:nh] do
      let cs ← m.cases h
      let some c := cs[0]? | throwError "wpe_join: ∃"
      m := c.mvarId; h := c.fields[1]!.fvarId!
    let cs ← m.cases h
    let some c1 := cs[0]? | throwError "wpe_join: ∧1"
    let hz := c1.fields[0]!.fvarId!
    let cs ← c1.mvarId.cases c1.fields[1]!.fvarId!
    let some c2 := cs[0]? | throwError "wpe_join: ∧2"
    let hl := c2.fields[0]!.fvarId!
    if (← getBoolOption `wpe.trace) then logInfo m!"[{← IO.monoMsNow}] 이어 가기 {gi}: subst l"
    -- 범위와 사실을 따로 둔다: 한 가정에 묶어 두면 범위의 증명에 사실 속 구멍(추론 중인 불변식)이 딸려 간다
    let cs ← c2.mvarId.cases c2.fields[1]!.fvarId!
    let some c3 := cs[0]? | throwError "wpe_join: ∧3"
    let m2 ← subst c3.mvarId hl
    -- hz는 _jl에 기대지 않으므로 그대로 남는다; 타입으로 다시 찾는다
    let m3 ← m2.withContext do
      let mut found : Option FVarId := none
      for d in (← getLCtx) do
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``Eq 3 && t.getArg! 1 == mkFVar jz then found := some d.fvarId
      match found with
      | some f => subst m2 f
      | none => pure m2
    if (← getBoolOption `wpe.trace) then logInfo m!"[{← IO.monoMsNow}] 이어 가기 {gi}: 끝"
    -- 출구가 하나뿐인 묶음은 합류가 아니다: 사실을 헤쳐 원래 값으로 되돌린다
    if groups[gi]!.size == 1 then
      for m' in ← splitJoins m3 (joins := false) do outs := outs.push (← substAll m')
    else outs := outs.push m3
  setGoals (outs.toList ++ [ghB] ++ others.toList)
  if (← getBoolOption `wpe.trace) then logInfo m!"[{← IO.monoMsNow}] 이어 가기: dsimp"
  evalTactic (← `(tactic| all_goals (try dsimp only at *)))
  if (← getBoolOption `wpe.trace) then
    for m in ← getGoals do
      try m.withContext do Meta.check (← instantiateMVars (← m.getType))
      catch e => logInfo m!"나쁜 목표 {← m.getTag}: {e.toMessageData}"
    logInfo m!"이어 가기: 완료"

/-- 진행 중인 레이블: 뒤에 명령이 있으면 합류, 없으면 몸체로 들어간다. -/
elab_rules : tactic
  | `(tactic| wpe_label_live) => do
    -- 몸체에 멈추는 명령이 있으면 합류하지 않는다: 스레드 증명은 명령 목록 전체에서 이어진다
    if ← (do match ← withMainContext firstNV? with | some e => hasStop e.appArg! | none => pure false) then
      evalTactic (← `(tactic| try simp only [List.length_nil, List.length_cons, Nat.sub_self, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, List.drop_nil, List.drop_zero,
        List.drop_succ_cons, List.take_nil, List.take_zero, List.take_succ_cons, List.nil_append, List.cons_append]))
      evalTactic (← `(tactic| try wpe_split))
    if let some e ← withMainContext firstNV? then
      if ← withMainContext (atStop e.appArg!) then
        evalTactic (← `(tactic| (refine WPK.done ?_; (try dsimp only))))
        return
      if ← hasStop e.appArg! then
        evalTactic (← `(tactic| first | apply wp_label_e (_hlive := rfl) | (apply wp_label_e; case _hlive => wpe_snv)))
        return
    if (← getBoolOption `wpe.trace) then
      withMainContext do logInfo m!"live 목표: {← instantiateMVars (← getMainTarget)}"
    let saved ← saveState
    try evalTactic (← `(tactic| wpe_join))
    catch e =>
      let msg ← e.toMessageData.toString
      restoreState saved
      if (← getBoolOption `wpe.trace) && !(msg.startsWith "wpe_join: 뒤에") then
        logInfo m!"join 실패: {msg.take 6000}"
      if !(msg.startsWith "wpe_join: 뒤에") then
        if let some f ← IO.getEnv "JB_LOG" then (← IO.FS.Handle.mk f .append).putStrLn s!"  ! 합류 실패: {msg.take 12000}"
      evalTactic (← `(tactic| first | apply wp_label_e (_hlive := rfl) | (apply wp_label_e; case _hlive => wpe_snv)))
      if (← getBoolOption `wpe.trace) then logInfo m!"[{← IO.monoMsNow}] label_e 끝: {(← getGoals).length}"

/-- 목표의 머리가 메타변수(합류 출구 `?J z l`)면 실패: 건드리지 않는다. -/
elab "wpe_rigid" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.getAppFn.isMVar then throwError "wpe: 출구"

/-- 루프 몸체(중첩 포함)가 쓰는 지역 변수 번호 -/
partial def loopModifies (body : Expr) : MetaM (List Nat) := do
  let some es ← listElems body | return []
  let mut acc : List Nat := []
  for e in es do
    let e ← whnf e
    if e.isAppOfArity ``instr.«LOCAL.SET» 1 || e.isAppOfArity ``instr.«LOCAL.TEE» 1 then
      let x ← whnf (e.getArg! 0)
      if x.isAppOf ``uN.«%» then
        if let some k := (← instantiateMVars (← whnf x.appArg!)).rawNatLit? then
          unless acc.contains k do acc := acc ++ [k]
    for a in e.getAppArgs do
      if (← whnf (← inferType a)).isAppOf ``List then
        for k in ← loopModifies a do
          unless acc.contains k do acc := acc ++ [k]
  return acc

/-- 힌트 없는 루프: 요청서를 낸다. 몸체가 바꾸는 지역 변수가 매개변수 자리다. -/
elab_rules : tactic
  | `(tactic| wpe_hint_request) => withMainContext do
    let g ← getMainGoal
    let some l ← wpList? | throwError "wpe: 루프 목표 아님"
    let some es ← listElems l | throwError "wpe: 루프 목표 아님"
    let mut loopI : Option Expr := none
    for e in es do
      let e ← whnf e
      if e.isAppOfArity ``instr.LOOP 2 then loopI := some e; break
    let some li := loopI | throwError "wpe: 루프 없음"
    let modified ← loopModifies (li.getArg! 1)
    let t ← instantiateMVars (← g.getType)
    let z ← normZ (t.getArg! (t.getAppNumArgs - 2))
    let zs ← ppExpr z
    let k ← loopIndex? (li.getArg! 1)
    let ks := match k with | some k => toString k | none => "?"
    let msg ← (m!"힌트 요청: 루프 #{ks} 머리\n  상태: {zs}\n  몸체가 바꾸는 지역 변수: {modified}\n  이 자리들을 매개변수로 하는 `Cut`(조건 `inv`, 감소량 `μ`)을 주세요: `have : Hint {ks} c := ⟨⟩`").toString
    hintRequests.modify' #[] fun a => if a.contains msg then a else a.push msg
    throwError "wpe: 힌트 요청을 냈음"

/-- 자동 절단점: 불변식·감소량이 미지수(합성 불투명 메타변수)인 루프. `wpe_solve`가 푼다. -/
structure AutoLoop where
  inv : MVarId
  mu : MVarId
  /-- 매개변수 수 -/
  n : Nat
  /-- 루프 번호 -/
  k : Nat
  /-- 처음 값 목표 -/
  h0 : MVarId
  /-- 메모리 루프(`Lib/ArrInfer.lean`): 불변식이 `보이는 부분 ∧ ?inv`이고, 미지수의 첫 성분이 저장소인가 -/
  mem : Bool := false
  hasX : Bool := false
deriving Inhabited

initialize autoLoops : DeclMap (Array AutoLoop) ← IO.mkRef {}

/-- `Nat × Nat × …` (n개) -/
def natProdTy : Nat → Expr
  | 0 | 1 => mkConst ``Nat
  | n + 1 => mkApp2 (mkConst ``Prod [levelZero, levelZero]) (mkConst ``Nat) (natProdTy n)

/-- 오른쪽으로 겹친 튜플 -/
def mkNatTuple : List Expr → MetaM Expr
  | [] => pure (mkConst ``Nat.zero)
  | [e] => pure e
  | e :: es => do mkAppM ``Prod.mk #[e, ← mkNatTuple es]

/-- 튜플 변수의 성분 식 `x.1`, `x.2.1`, … -/
def natProjs (x : Expr) : Nat → MetaM (List Expr)
  | 0 => pure []
  | 1 => pure [x]
  | n + 1 => do
    let a ← mkAppM ``Prod.fst #[x]
    let b ← mkAppM ``Prod.snd #[x]
    return a :: (← natProjs b n)

/-- 튜플 식의 성분 (n개) -/
def tupleComps (e : Expr) : Nat → MetaM (Option (List Expr))
  | 0 => pure (some [])
  | 1 => pure (some [e])
  | n + 1 => do
    let e ← whnfR e
    unless e.isAppOfArity ``Prod.mk 4 do return none
    let some r ← tupleComps e.appArg! n | return none
    return some (e.appFn!.appArg! :: r)

/-- 이름으로 찾은 등식 가정이 `변수 = 식`이면 대입 -/
def postSubst (g : MVarId) (nm : Name) : MetaM MVarId := g.withContext do
  let some d := (← getLCtx).findFromUserName? nm | return g
  let ty ← instantiateMVars d.type
  let some (_, a, b) := ty.eq? | return g
  let x? ← elimVar? a b
  if let some x := x? then
    if let some (_, g') ← observing? (Lean.Meta.substCore g d.fvarId (symm := x != a)) then return g'
  return g

/-- 새 가정(사후조건, 불변식)이 들어온 뒤 라이브러리가 덧붙이는 사실 (예: `World`에서 메모리 길이의 범위) -/
syntax "wpe_facts" : tactic
macro_rules
  | `(tactic| wpe_facts) => `(tactic| skip)

/-- 이름 붙은 가정을 조각으로 헤치고 대입한다 -/
def postHyp0 (nm : Name) : TacticM Unit := withMainContext do
  let d ← getLocalDeclFromUserName nm
  let ctr ← IO.mkRef 0
  let (g, names) ← postSplit (← getMainGoal) d.fvarId ctr
  let mut g := g
  for nm in names do g ← postSubst g nm
  replaceMainGoal [g]

/-- 아직 모르는 불변식을 가정으로 둘 때의 가리개: `omega`나 `assumption`이 미지수 `?I x`를 제 목표로 정해 버리지 못하게 한다.
불변식이 정해진 뒤 `cleanExpr`가 벗긴다. -/
@[irreducible] def Hid (P : Prop) : Prop := P

/-- 상태에서 정해지지 않은 `Nat` 성분을 `v`로 채운다 -/
def fillGhost (x v : Expr) : MetaM Unit := do
  for m in ← getMVars x do
    if (← whnfR (← inferType (mkMVar m))).isConstOf ``Nat then m.assign v

/-- 절단점 `c : Cut α`로 루프 머리를 자른다. 맞지 않으면 false. -/
def applyCut (c α : Expr) (auto : Option (MVarId × MVarId × Nat × Nat)) (mem : Option Bool := none) : TacticM Bool := do
  let saved ← saveState
  let ok ← try
      let x0 ← mkTupleMVar α
      -- 매개변수 값은 목표의 상태에서 겉모양 그대로 읽는다 (`rfl`에 맡기면 `sld32` 같은 이름이 펴진 채 들어온다)
      let t ← instantiateMVars (← getMainTarget)
      if t.getAppNumArgs ≥ 2 then
        let _ ← observing? do
          let z ← normZ (t.getArg! (t.getAppNumArgs - 2))
          let z' ← normZ (← mkAppM ``Cut.Z #[c, x0])
          unless ← withReducible (isDefEq z' z) do throwError "모양"
      -- 메모리 루프의 유령 성분(돈 횟수)은 상태에 없다: 0에서 시작한다
      if mem.isSome then fillGhost x0 (mkNatLit 0)
      let c ← instantiateMVars c
      if auto.isNone && c.hasExprMVar then throwError "wpe: 힌트의 바깥 변수를 정하지 못함"
      let cs ← Term.exprToSyntax c
      let xs ← Term.exprToSyntax x0
      evalTactic (← `(tactic| refine wp_loop_cut $cs ?step $xs ?h0 rfl ?hw))
      pure true
    catch e =>
      let msg ← e.toMessageData.toString
      restoreState saved
      jbLog s!"  절단점 맞추기 실패: {msg.take 6000}"
      pure false
  unless ok do return false
  try
    let gs ← getGoals
    let some gstep := gs.head? | throwError "wpe: step 없음"
    setGoals [gstep]
    let (fvs, g') ← gstep.introN 4 [← mkFreshUserName `x, `_cinv]
    let g'' ← splitProds g' fvs[0]!
    setGoals [g'']
    evalTactic (← `(tactic| dsimp only [Cut.inv, Cut.μ, Cut.Z] at *))
    -- 힌트의 불변식은 조각으로 헤쳐, 몸체를 돌리는 동안 가정으로 쓰이게 한다
    if auto.isNone then
      evalTactic (← `(tactic| (try simp only [wpe_unfold] at $(mkIdent `_cinv):ident)))
      postHyp0 `_cinv
      evalTactic (← `(tactic| all_goals (try wpe_facts)))
    if mem.isSome then
      -- `보이는 부분 ∧ ?inv`: 보이는 부분은 바로 쓰고, 미지수는 가린다
      let g ← getMainGoal
      replaceMainGoal [← g.withContext do
        let d ← getLocalDeclFromUserName `_cinv
        let some (a, b) := (← instantiateMVars d.type).and? | throwError "wpe: 보이는 부분 없음"
        let h := mkFVar d.fvarId
        let g ← g.assert `_cunk (mkApp (mkConst ``Hid) b) (mkApp3 (mkConst ``And.right) a b h)
        let (_, g) ← g.intro `_cunk
        let g ← g.assert `_cvis a (mkApp3 (mkConst ``And.left) a b h)
        let (_, g) ← g.intro `_cvis
        g.clear d.fvarId]
      evalTactic (← `(tactic| (try simp only [wpe_unfold] at $(mkIdent `_cvis):ident)))
      postHyp0 `_cvis
      evalTactic (← `(tactic| all_goals (try wpe_facts)))
    else if auto.isSome then
      let g ← getMainGoal
      replaceMainGoal [← g.withContext do
        let d ← getLocalDeclFromUserName `_cinv
        g.replaceLocalDeclDefEq d.fvarId (mkApp (mkConst ``Hid) (← instantiateMVars d.type))]
    evalTactic (← `(tactic| (wpe_norm_wf_all; (try wpe_local_bounds); apply wp_loop_e)))
    let body ← getGoals
    let mut rest := gs.drop 1
    -- 처음 값·적격성 목표의 `Cut.inv c x0`를 편다
    let mut rest' := []
    for r in rest do
      setGoals [r]
      evalTactic (← `(tactic| (try dsimp only [Cut.inv, Cut.μ, Cut.Z])))
      rest' := rest' ++ (← getGoals)
    rest := rest'
    if let some (iv, mu, n, k) := auto then
      let some h0 := rest.head? | throwError "wpe: h0 없음"
      autoLoops.modify' #[] (·.push { inv := iv, mu := mu, n := n, k := k, h0 := h0, mem := mem.isSome, hasX := mem == some true })
    setGoals (body ++ rest)
    return true
  catch e =>
    let msg ← e.toMessageData.toString
    restoreState saved
    jbLog s!"  절단점 단계 실패: {msg.take 6000}"
    throw e

/-- 힌트 없는 루프의 자동 절단점: 몸체가 바꾸는 지역 변수 자리를 매개변수로, 불변식과 감소량은 미지수로 -/
def autoCut (k : Nat) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let some l ← wpList? | return false
  let some es ← listElems l | return false
  let mut loopI : Option Expr := none
  for e in es do
    let e ← whnf e
    if e.isAppOfArity ``instr.LOOP 2 then loopI := some e; break
  let some li := loopI | return false
  let mods := ((← loopModifies (li.getArg! 1)).toArray.qsort (· < ·)).toList
  if mods.isEmpty then return false
  let t ← instantiateMVars (← g.getType)
  let z ← normZ (t.getArg! (t.getAppNumArgs - 2))
  unless z.isAppOfArity ``state.«%;%» 2 do return false
  let f := z.appArg!
  unless f.isAppOfArity ``frame.mk 2 do return false
  let lsE := f.appFn!.appArg!
  let some ls ← listElems lsE | return false
  let ls := ls.toArray
  -- 바뀌는 자리는 모두 `some (CONST nt (uN.% v))` 꼴이어야 한다
  for j in mods do
    let some e := ls[j]? | return false
    unless e.isAppOfArity ``Option.some 2 do return false
    let c := e.appArg!
    unless c.isAppOfArity ``val.CONST 2 do return false
    unless c.appArg!.getAppFn.isConstOf ``uN.«%» do return false
  let n := mods.length
  let α := natProdTy n
  let elemTy := (← whnf (← inferType lsE)).appArg!
  let zf ← withLocalDeclD `x α fun x => do
    let ps ← natProjs x n
    let mut ls' := ls
    for (j, p) in mods.zip ps do
      let e := ls[j]!
      let c := e.appArg!
      let u := c.appArg!
      ls' := ls'.set! j (mkApp e.appFn! (mkApp c.appFn! (mkApp u.appFn! p)))
    let lsl ← mkListLit elemTy ls'.toList
    mkLambdaFVars #[x] (mkApp z.appFn! (mkApp2 (mkConst ``frame.mk) lsl f.appArg!))
  -- 미지수의 문맥에는 증명을 넣지 않는다: 뒤에 합류가 이 미지수를 담은 사실을 `∃`로 묶을 때 값 변수만 묶으므로,
  -- 증명 변수가 있으면 묶이지 않은 채 바깥으로 샌다
  let mut lctx ← getLCtx
  let mut keep : Lean.FVarIdSet := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do
      for f in (collectFVars (collectFVars {} (← instantiateMVars d.type)) (← instantiateMVars (d.value?.getD (mkNatLit 0)))).fvarIds do
        keep := keep.insert f
  for d in ← getLCtx do
    if d.isImplementationDetail || keep.contains d.fvarId then continue
    if ← Meta.isProp d.type then lctx := lctx.erase d.fvarId
  let insts ← getLocalInstances
  let iv ← mkFreshExprMVarAt lctx insts (← mkArrow α (mkSort 0)) .syntheticOpaque `inv
  let mu ← mkFreshExprMVarAt lctx insts (← mkArrow α (mkConst ``Nat)) .syntheticOpaque `mu
  let c ← mkAppM ``Cut.mk #[zf, iv, mu]
  applyCut c α (some (iv.mvarId!, mu.mvarId!, n, k))

/-- 메모리를 읽고 쓰는 루프의 자동 절단점 (`Lib/ArrInfer.lean`이 정한다) -/
syntax "wpe_memcut" : tactic
macro_rules
  | `(tactic| wpe_memcut) => `(tactic| fail "wpe_memcut")

register_option wpe.memcut : Bool := { defValue := true, descr := "메모리를 다루는 루프는 배열 추론에 맡긴다" }
register_option wpe.infer : Bool := { defValue := true, descr := "힌트 없는 루프의 불변식을 추론" }

elab "wpe_loop" : tactic => do
  let g ← getMainGoal
  let li? ← loopInstr?
  let k? ← match li? with
    | some li => loopIndex? (li.getArg! 1)
    | none => pure none
  g.withContext do
  -- 되돌아옴: 결론이 WPK인 ∀ 가정
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall do continue
    let concl ← forallTelescope ty fun _ b => pure b
    unless concl.getAppFn.isConstOf ``WPK do continue
    let saved ← saveState
    try
      let y ← mkTupleMVar ty.bindingDomain!
      -- 매개변수 값은 목표의 상태에서 겉모양 그대로 읽는다 (`applyCut`과 같은 까닭)
      let t ← instantiateMVars (← getMainTarget)
      let _ ← observing? do
        let z ← normZ (t.getArg! (t.getAppNumArgs - 2))
        let c ← forallTelescope (← instantiateForall ty #[y]) fun _ b => pure b
        let z' ← normZ (← Core.betaReduce (c.getArg! (c.getAppNumArgs - 2)))
        unless ← withReducible (isDefEq z' z) do throwError "모양"
      -- 유령 성분은 하나 늘린다. 지금 값은 감소 조건 `μ y < T - q`의 `q`
      if (← instantiateMVars y).hasExprMVar then
        let q? ← forallTelescope (← instantiateForall ty #[y]) fun xs _ => do
          for x in xs do
            let t ← whnfR (← instantiateMVars (← inferType x))
            if t.isAppOfArity ``LT.lt 4 && t.appArg!.isAppOfArity ``HSub.hSub 6 then return some t.appArg!.appArg!
          return none
        if let some q := q? then fillGhost y (← mkAppM ``HAdd.hAdd #[q, mkNatLit 1])
      let gs ← g.apply (mkApp (mkFVar d.fvarId) (← instantiateMVars y))
      setGoals gs
      evalTactic (← `(tactic| all_goals (try dsimp only [Cut.inv, Cut.μ, Cut.Z])))
      return
    catch e =>
      let msg ← e.toMessageData.toString
      restoreState saved
      jbLog s!"  되돌아옴 맞추기 실패: {msg.take 6000}"
  -- 절단점: Hint c 가정
  for d in (← getLCtx) do
    let ty ← instantiateMVars d.type
    -- `∀ i, Hint k (cut i)`: 안쪽 루프의 힌트가 바깥 루프의 변수에 기댄다. `i`는 목표의 상태에서 읽는다
    let (_, _, ty) ← forallMetaTelescope ty
    unless ty.getAppFn.isConstOf ``Hint do continue
    let kh ← instantiateMVars (← whnf ty.getAppArgs[1]!)
    if let some k := k? then
      if kh.rawNatLit? != some k && kh.nat? != some k then continue
    let c ← whnfD ty.appArg!
    let α := ty.getAppArgs[0]!
    if ← applyCut c α none then return
  -- 자동 절단점
  if (← getBoolOption `wpe.infer true) then
    if (← getBoolOption `wpe.memcut true) then
      let saved ← saveState
      try
        evalTactic (← `(tactic| wpe_memcut))
        return
      catch _ => restoreState saved
    if ← autoCut (k?.getD 0) then return
  evalTactic (← `(tactic| wpe_hint_request))

/-- 몸체에서 머리(깊이 `d`의 레이블)로 되돌아오는 분기가 있을 수 있는가 -/
partial def backEdge (body : Expr) (d : Nat) : MetaM Bool := do
  let some es ← listElems body | return true
  for e in es do
    let e ← whnf e
    let some n := e.getAppFn.constName? | return true
    let as := e.getAppArgs
    if n == ``instr.BLOCK || n == ``instr.LOOP then
      if ← backEdge as.back! (d + 1) then return true
    else if n == ``instr.«IF%%ELSE%» then
      if ← backEdge as[1]! (d + 1) <||> backEdge as[2]! (d + 1) then return true
    else if n == ``instr.BR || n == ``instr.BR_IF || n == ``instr.BR_ON_NULL || n == ``instr.BR_ON_NON_NULL then
      if ← hit as[0]! d then return true
    else if n == ``instr.BR_TABLE then
      let some ls ← listElems as[0]! | return true
      if ← (ls ++ [as[1]!]).anyM (hit · d) then return true
    else if n == ``instr.BR_ON_CAST || n == ``instr.BR_ON_CAST_FAIL || n == ``instr.TRY_TABLE then return true
  return false
where
  hit (l : Expr) (d : Nat) : MetaM Bool := do
    let l ← whnf l
    unless l.isAppOf ``uN.«%» do return true
    let some k := (← instantiateMVars (← whnf l.appArg!)).rawNatLit? | return true
    return k == d

/-- 루프 머리. 뒤에 명령이 더 있으면 먼저 떼어 낸다(합류): 그래야 자를 때와 되돌아올 때의 목표가 같은 꼴이라
몸체를 한 번만 실행한다. -/
elab "wpe_loop_head" : tactic => do
  if let some e ← withMainContext firstNV? then
    if ← hasStop e.appArg! then
      if ← loopStop e then
        evalTactic (← `(tactic| (refine WPK.done ?_; (try dsimp only))))
      else
        stopsRef.modify ({ · with skip := false })
        evalTactic (← `(tactic| apply wp_loop_e))
      return
    -- 되돌아오지 않는 루프는 블록과 같다
    unless ← withMainContext (backEdge e.appArg! 0) do
      evalTactic (← `(tactic| apply wp_loop_e))
      return
  let saved ← saveState
  try evalTactic (← `(tactic| wpe_join))
  catch e =>
    let msg ← e.toMessageData.toString
    restoreState saved
    unless msg.startsWith "wpe_join: 뒤에" do jbLog s!"  ! 루프 합류 실패: {msg.take 12000}"
    evalTactic (← `(tactic| wpe_loop))

/-- `L = ?args.map val.to_instr`: 리터럴 명령 목록 `L`(값들)에서 `?args`를 정한다 -/
elab "wpe_args" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, l, r) := t.eq? | throwError "wpe_args: 등식 아님"
  let some es ← listElems l | throwError "wpe_args: 목록 아님"
  -- `args.map val.to_instr ++ [뒤 값들]` 꼴: 뒤 값들을 먼저 맞춘다 (간접 호출의 테이블 색인)
  let (r, es) ← do
    if r.isAppOfArity ``HAppend.hAppend 6 then
      let some tl ← listElems r.appArg! | throwError "wpe_args: 뒤가 목록 아님"
      unless tl.length ≤ es.length do throwError "wpe_args: 길이"
      let k := es.length - tl.length
      for (e, t) in (es.drop k).zip tl do
        unless ← isDefEq e t do throwError "wpe_args: 뒤 값 통합 실패"
      pure (r.appFn!.appArg!, es.take k)
    else pure (r, es)
  unless r.isAppOfArity ``List.map 4 do throwError "wpe_args: map 아님"
  let mut vs := #[]
  for e in es do
    let e ← whnfR e
    let some v ← instrToVal? e | throwError "wpe_args: 상수가 아닌 값 {e}"
    vs := vs.push v
  let lit ← mkListLit (mkConst ``val) vs.toList
  unless ← isDefEq r.appArg! lit do throwError "wpe_args: 인자 통합 실패"
  evalTactic (← `(tactic| rfl))

elab "wpe_mp" : tactic => do
  replaceMainGoal [← mpHyps (← getMainGoal) (← IO.mkRef 0)]

elab "wpe_post " h:ident : tactic => do
  postHyp0 h.getId
  evalTactic (← `(tactic| all_goals (try wpe_facts)))

/-- 예외를 던질 수 있는 계약(`ContractX`)이 가정에 있는가 -/
elab "wpe_has_cx" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← forallTelescope (← instantiateMVars d.type) fun _ b => pure (b.isAppOf ``ContractX) then return
  throwError "wpe: 던지는 계약 없음"

/-- 계약 가정 찾기: `Contract …`이거나 `∀ v, Contract …`인 가정을 `apply`해 본다 -/
elab "wpe_contract" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let (concl, nargs) ← forallTelescope ty fun xs b => pure (b, xs.size)
    unless concl.isAppOf ``Contract || concl.isAppOf ``ContractX do continue
    let saved ← saveState
    try
      -- 가정의 ∀ 자리를 메타변수로 채워 계약 꼴을 맞춘다
      let (ms, _, c) ← forallMetaTelescope ty
      let _ := nargs
      if ← isDefEq c (← g.getType) then
        -- ∀ 자리(인자 값 등)는 뒤의 사전조건 통합으로 정해진다. 명제 자리(감소 조건 등)는 새 목표로 남긴다.
        g.assign (mkAppN (mkFVar d.fvarId) ms)
        let mut props := []
        for m in ms do
          if ← Meta.isProp (← inferType m) then props := props ++ [m.mvarId!]
        replaceMainGoal props
        return
      restoreState saved
    catch _ => restoreState saved
  throwError "wpe: 맞는 계약 가정이 없음"

/-- 사전조건: ∧를 나누고, 등식은 통합(인자 값이 정해진다), 가정·omega로 닫히는 것은 닫는다 -/
syntax "wpe_pre" : tactic
macro_rules
  | `(tactic| wpe_pre) => `(tactic| (
    -- 먼저 등식으로 인자 값을 정한다 (범위 조건을 가정으로 먼저 닫으면 메타변수가 엉뚱하게 정해진다)
    (try simp only [wpe_unfold])
    repeat' (first
      | (wpe_is_and; constructor)
      | (wpe_is_exists'; constructor)
      | (wpe_is_eq'; with_reducible rfl))
    all_goals repeat' (first
      | (wpe_is_and; constructor)
      | (wpe_is_exists'; constructor)
      | (wpe_is_eq'; with_reducible rfl)
      | (with_reducible assumption)
      | omega
      | (simp only [wpe_unfold, table_mk, stable_smemSet, stable_sgSet, castOk_smemSet, castOk_sgSet,
          wpe_keep, smbytes_sgSet, sld32_sgSet, sgval_smemSet])
      | wpe_hook
      | wpe_mem
      | (wpe_is_eq'; wpe_rfl))))

theorem instr_const_i32_inj {a b : Nat} :
    (Jeongbon.Wasm.instr.CONST .I32 (Jeongbon.Wasm.uN.«%» a) = .CONST .I32 (Jeongbon.Wasm.uN.«%» b)) ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

theorem val_const_i64_inj {a b : Nat} :
    (Jeongbon.Wasm.val.CONST .I64 (Jeongbon.Wasm.uN.«%» a) = .CONST .I64 (Jeongbon.Wasm.uN.«%» b)) ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

theorem instr_const_i64_inj {a b : Nat} :
    (Jeongbon.Wasm.instr.CONST .I64 (Jeongbon.Wasm.uN.«%» a) = .CONST .I64 (Jeongbon.Wasm.uN.«%» b)) ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

theorem val_const_i32_inj {a b : Nat} :
    (Jeongbon.Wasm.val.CONST .I32 (Jeongbon.Wasm.uN.«%» a) = .CONST .I32 (Jeongbon.Wasm.uN.«%» b)) ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

/-- 끝난 뒤 사후조건의 저장소 이름 정리: 전역 값을 쓰기 너머로 읽는다 -/
macro "wpe_snorm" : tactic => `(tactic| (try simp (disch := (simp only [sgval_smemSet, isSome_sgval_sgSet, Option.isSome_iff_exists]; exact ⟨_, by with_reducible assumption⟩)) only [sof_mk, wpe_keep, sgval_smemSet, sgval_sgSet_same, sld32_sgSet, smbytes_sgSet, Option.some.injEq, val_const_i32_inj, val_const_i64_inj, instr_const_i64_inj, true_and, and_true]))

/-- 전역 값 조건: 쓰기를 지나 가정으로 -/
macro "wpe_glob" : tactic => `(tactic| (
  (try simp only [sgval_smemSet, isSome_sgval_sgSet, Option.isSome_iff_exists])
  first
    | (with_reducible assumption)
    | (exact ⟨_, by with_reducible assumption⟩)
    | wpe_hook
    | (rw [sgval_sgSet_same (by simp only [sgval_smemSet, isSome_sgval_sgSet, Option.isSome_iff_exists]; exact ⟨_, by with_reducible assumption⟩)])))

/-- 새로 안 값의 잘 형성됨을 쓸모 있는 꼴로: 정수는 범위, 실수는 `num_.wf` -/
theorem val_wf_const {t : numtype} {c : num_ t} : val.wf (.CONST t c) ↔ num_.wf t c :=
  ⟨fun h => by cases h; assumption, .CONST⟩
theorem val_wf_vconst {c : vec_ .V128} : val.wf (.VCONST .V128 c) ↔ vec_.wf .V128 c :=
  ⟨fun h => by cases h; assumption, .VCONST⟩
theorem num_wf_i32 {n : Nat} : num_.wf .I32 (uN.«%» n) ↔ n < 2 ^ 32 := ⟨fun h => uval_lt (N := 32) h, u32wf n⟩
theorem num_wf_i64 {n : Nat} : num_.wf .I64 (uN.«%» n) ↔ n < 2 ^ 64 := ⟨fun h => uval_lt (N := 64) h, uNwf (N := 64)⟩
macro "wpe_vwf " h:ident : tactic =>
  `(tactic| (try simp only [val_wf_const, val_wf_vconst, num_wf_i32, num_wf_i64] at $h:ident))

macro "wpe_global_get" : tactic => `(tactic| (
  refine wp_global_get_w (v := ?v) ?_ ?_ ?_ ?_ ?_ ?hg ?hk
  case hg => wpe_glob
  case' hk => (intro _hvw; wpe_vwf _hvw)))

macro "wpe_global_set_1" : tactic => `(tactic| (
  refine wp_global_set_s (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?hex ?_ ?_
  case hops => wpe_ops
  case hex => wpe_glob))
/-- 다른 타입의 전역 변수 -/
macro "wpe_global_set_v" : tactic => `(tactic| (
  refine wp_global_set_v (v := ?v) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?hex ?_ ?_
  case hops => wpe_ops
  case hex => wpe_glob))
macro "wpe_global_set" : tactic => `(tactic| first | wpe_global_set_1 | wpe_global_set_v)

macro "wpe_memsize" : tactic => `(tactic| (
  refine wp_memsize_e ?_ ?_ ?_ ?_ ?_ ?hm ?hk
  case hm => wpe_memok
  case' hk => (intro _pg _hlen _hle; (try dsimp only at _hlen))))

macro "wpe_memgrow" : tactic => `(tactic| (
  refine wp_memgrow_e (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?hm ?_ ?_ ?hfail ?hk
  case hops => wpe_ops
  case hm => wpe_memok
  case' hk => (intro _pg _hlen _hle _hz; (try dsimp only at _hlen _hz))))

macro "wpe_memfill" : tactic => `(tactic| (
  refine wp_fill_e (d := ?d) (v := ?v) (n := ?n) ?hops (by first | exact mayWrite_ft | wpe_hook) ?hP ?hA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk
  case hops => wpe_ops
  case hP => first | trivial | ((try dsimp only); wpe_hook)
  case hA => first | exact fun _ _ => trivial | wpe_hook
  case' hk => (intro _hz; (try dsimp only at _hz))))

macro "wpe_br_table" : tactic => `(tactic| (
  refine wp_br_table_e (c := ?c) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk
  case hops => wpe_ops
  case' hk => (simp only [BrT]; (repeat' (refine ⟨?_, ?_⟩)))))

macro "wpe_memcopy" : tactic => `(tactic| (
  refine wp_memcopy_e (d := ?d) (s := ?s) (n := ?n) ?hR ?hA ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk
  case hR => exact fun _ _ => trivial
  case hA => exact fun _ => trivial
  case hops => wpe_ops
  case' hk => (intro _hz; (try dsimp only at _hz))))

/-- 간접 호출: 테이블 칸(→ 주소), 형 변환, 그 주소의 계약, 인자, 결과 사실 -/
macro "wpe_call_indirect_c" : tactic => `(tactic| focus (
  apply wp_call_indirect_e
  case' ht => ((try simp only [stable_smemSet, stable_sgSet]); with_reducible assumption)
  case' hr => with_reducible assumption
  case' hok => ((try simp only [castOk_smemSet, castOk_sgSet]); with_reducible assumption)
  case' hC => wpe_contract
  case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
  case hk_len => rfl
  case' hpre => wpe_pre
  case' hk => (intro _S' _vs _hP _hz' _hvs _hl; (try simp only [wpe_unfold] at _hP); (try simp only [wpeAddLit] at _hP); wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))
macro "wpe_call_indirect_x" : tactic => `(tactic| focus (
  apply wp_call_indirect_x_e
  case' ht => ((try simp only [stable_smemSet, stable_sgSet]); with_reducible assumption)
  case' hr => with_reducible assumption
  case' hok => ((try simp only [castOk_smemSet, castOk_sgSet]); with_reducible assumption)
  case' hC => first | wpe_contract | (apply Contract.toX; wpe_contract)
  case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
  case hk_len => rfl
  case' hpre => wpe_pre
  case' hk => (intro _S' _vs _hP _hz' _hvs _hl; (try simp only [wpe_unfold] at _hP); (try simp only [wpeAddLit] at _hP); wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)
  case' hth => first | exact fun _ _ h => h.elim | (intro _S' _x _hP _hz'; (try simp only [wpe_unfold] at _hP); (try simp only [wpeAddLit] at _hP); wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))
macro "wpe_call_indirect" : tactic => `(tactic| first | (wpe_has_cx; wpe_call_indirect_x) | wpe_call_indirect_c)

/-- 표에서 찾기: 겉모양을 펴고 가정과 겉으로 견준다. 그냥 `assumption`은 산술 가정까지 정의를 펴 견주다 재귀 상한에 걸린다. -/
macro "wpe_look0" : tactic => `(tactic| ((try dsimp only); (try simp only [uval_mk]); with_reducible assumption))
macro "wpe_look" : tactic => `(tactic| first | wpe_look0 | wpe_hyp)

/-- 함수 호출: 모듈 표에서 주소, 그 주소의 계약 가정, 인자 수만큼 값, 결과 사실 풀기 -/
macro "wpe_call_c" : tactic => `(tactic| focus (
  apply wp_call_e
  case hx => wpe_look
  case hfi => first | ((try simp only [wpe_keep]); wpe_look0) | wpe_hook | wpe_hyp
  case' hC => wpe_contract
  case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop]); wpe_args)
  case hk_len => rfl
  case' hpre => wpe_pre
  case' hk => (intro _S' _vs _hP _hz' _hvs _hl; (try simp only [wpe_unfold] at _hP); all_goals ((try simp only [wpeAddLit] at _hP); (wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))))
macro "wpe_call_x" : tactic => `(tactic| focus (
  apply wp_call_x_e
  case hx => wpe_look
  case hfi => first | ((try simp only [wpe_keep]); wpe_look0) | wpe_hook | wpe_hyp
  case' hC => first | wpe_contract | (apply Contract.toX; wpe_contract)
  case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop]); wpe_args)
  case hk_len => rfl
  case' hpre => wpe_pre
  case' hk => (intro _S' _vs _hP _hz' _hvs _hl; (try simp only [wpe_unfold] at _hP); all_goals ((try simp only [wpeAddLit] at _hP); (wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))
  case' hth => first | exact fun _ _ h => h.elim | (intro _S' _x _hP _hz'; (try simp only [wpe_unfold] at _hP); all_goals ((try simp only [wpeAddLit] at _hP); (wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))))
macro "wpe_call" : tactic => `(tactic| first | (wpe_has_cx; wpe_call_x) | wpe_call_c)

/-- WP 목표의 목록이 계약 결과 `vs.map val.to_instr` 그대로인가 (전부 값) -/
elab "wpe_mapvals" : tactic => withMainContext do
  let some l ← wpList? | throwError "WP 목표가 아님"
  let l ← instantiateMVars l
  unless l.isAppOfArity ``List.map 4 && (l.getArg! 2).isConstOf ``val.to_instr do
    throwError "wpe: 값 목록 아님"

/-- 함수 본문의 끝 `FnEnd n Q z l`(l은 값들) -/
elab "wpe_fnend" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``FnEnd do throwError "wpe: FnEnd 아님"
  let l ← instantiateMVars t.appArg!
  -- 계약 결과 그대로 `vs.map val.to_instr`
  if l.isAppOfArity ``List.map 4 && (l.getArg! 2).isConstOf ``val.to_instr then
    let ls ← Term.exprToSyntax (l.getArg! 3)
    evalTactic (← `(tactic| (refine fnEnd_vals $ls ?_ ?_ ?_ ?_; all_goals (try simp only [sof_mk]); all_goals wpe_snorm)))
    return
  let some es ← listElems l | throwError "wpe_fnend: 목록 아님"
  let mut vs := #[]
  let mut ret : Option (List Expr) := none
  for i in [:es.length] do
    let e ← whnfR es[i]!
    if let some v ← instrToVal? e then vs := vs.push v
    else if e.isConstOf ``instr.RETURN then ret := some (es.drop (i + 1)); break
    else throwError "wpe_fnend: 값이 아님"
  if let some is := ret then
    let some n := (← whnfR (t.getArg! 0)).nat? <|> (← whnf (t.getArg! 0)).rawNatLit? | throwError "wpe_fnend: 결과 수"
    let k := vs.size - n
    let ws ← Term.exprToSyntax (← mkListLit (mkConst ``val) (vs.extract 0 k).toList)
    let rs ← Term.exprToSyntax (← mkListLit (mkConst ``val) (vs.extract k vs.size).toList)
    let is ← Term.exprToSyntax (← mkListLit (mkConst ``instr) is)
    evalTactic (← `(tactic| (refine fnEnd_ret (is := $is) $ws $rs ?_ ?_ ?_ rfl ?_; all_goals (try simp only [sof_mk, List.nil_append, List.cons_append]); all_goals wpe_snorm)))
    return
  let lit ← mkListLit (mkConst ``val) vs.toList
  let ls ← Term.exprToSyntax lit
  evalTactic (← `(tactic| (refine fnEnd_vals $ls ?_ ?_ rfl ?_; all_goals (try simp only [sof_mk]); all_goals wpe_snorm)))

/-- 본문의 끝을 더하는 자리 (예외와 꼬리 호출로 끝나는 `FnEndX`, `Elab/Exn.lean`) -/
syntax "wpe_end_ext" : tactic
macro_rules | `(tactic| wpe_end_ext) => Macro.throwError "wpe: 없음"

/-- 명령 규칙을 더하는 자리: `macro_rules | `(tactic| wpe_ext VSPLAT) => `(tactic| …)`.
엔진(`wpe_dispatch`)을 고치지 않고 다른 파일에서 명령의 규칙을 더한다. 이름은 생성자의 마지막 조각이다. -/
syntax "wpe_ext " ident : tactic
macro_rules
  | `(tactic| wpe_ext $i:ident) => Macro.throwError s!"wpe: 규칙이 없는 명령 {i.getId}"

/-- 생성자로 규칙 하나를 고른다 (되돌아가기 없음). -/
elab_rules : tactic
  | `(tactic| wpe_dispatch) => withMainContext do
    let some n ← firstNVName? | throwError "wpe: 첫 값 아닌 명령이 없음"
    if (← getBoolOption `wpe.trace) then logInfo m!"[{← IO.monoMsNow}] wpe: {n}"
    let tac ← match n with
      | ``instr.«LOCAL.GET» => `(tactic| wpe_local_get)
      | ``instr.«LOCAL.SET» => `(tactic| wpe_local_set)
      | ``instr.«LOCAL.TEE» => `(tactic| wpe_local_tee)
      | ``instr.BINOP => `(tactic| wpe_binop)
      | ``instr.RELOP => `(tactic| wpe_relop)
      | ``instr.TESTOP => `(tactic| wpe_testop)
      | ``instr.UNOP => `(tactic| wpe_unop)
      | ``instr.CVTOP => `(tactic| wpe_cvtop)
      | ``instr.LOAD => `(tactic| first | wpe_load | wpe_load_n)
      | ``instr.STORE => `(tactic| first | wpe_store | wpe_store_n)
      | ``instr.«MEMORY.SIZE» => `(tactic| wpe_memsize)
      | ``instr.«MEMORY.GROW» => `(tactic| wpe_memgrow)
      | ``instr.«MEMORY.COPY» => `(tactic| wpe_memcopy)
      | ``instr.«MEMORY.FILL» => `(tactic| wpe_memfill)
      | ``instr.BR_TABLE => `(tactic| wpe_br_table)
      | ``instr.CALL =>
        let some e ← firstNV? | throwError "wpe"
        if ← hasStop e then `(tactic| (refine WPK.done ?_; (try dsimp only))) else `(tactic| wpe_call)
      | ``instr.CALL_INDIRECT => `(tactic| wpe_call_indirect)
      | ``instr.«GLOBAL.GET» => `(tactic| wpe_global_get)
      | ``instr.«GLOBAL.SET» => `(tactic| wpe_global_set)
      | ``instr.SELECT => `(tactic| wpe_select)
      | ``instr.BLOCK => `(tactic| apply wp_block_e)
      | ``instr.LOOP => `(tactic| wpe_loop_head)
      | ``instr.BR => `(tactic| (refine WPK.done ?_; (try dsimp only)))
      | ``instr.RETURN => `(tactic| (refine WPK.done ?_; (try dsimp only)))
      | ``instr.TRAP => `(tactic| apply wp_trapped)
      | ``instr.BR_IF => `(tactic| apply wp_br_if_e)
      | ``instr.«LABEL_%{%}%» => `(tactic| wpe_label)
      | ``instr.«IF%%ELSE%» => `(tactic| (refine wp_if_e (n := ?n) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_; case hops => wpe_ops))
      | ``instr.NOP => `(tactic| apply wp_nop_e)
      | ``instr.DROP => `(tactic| apply wp_drop_e)
      | ``instr.UNREACHABLE => `(tactic| apply wp_unreachable_e)
      | n => if stopCtors.contains n then `(tactic| (refine WPK.done ?_; (try dsimp only))) else
        let i := mkIdent (n.replacePrefix ``instr .anonymous)
        `(tactic| wpe_ext $i)
    evalTactic tac

register_option wpe.time : Nat := { defValue := 0, descr := "이 밀리초보다 오래 걸린 걸음을 알림" }

/-- 나눈 자리의 다음 명령이 trap인가. trap은 어디서든 그 자리에서 끝난다 (`WPK.trap`): 사후조건으로 넘기지 않는다. -/
elab "wpe_is_trap" : tactic => withMainContext do
  let some l ← wpList? | throwError "WP 목표가 아님"
  let l ← instantiateMVars l
  -- `V ++ [i] ++ rest`
  unless l.isAppOfArity ``HAppend.hAppend 6 do throwError "wpe: 나눈 꼴 아님"
  let vi := l.getArg! 4
  unless vi.isAppOfArity ``HAppend.hAppend 6 do throwError "wpe: 나눈 꼴 아님"
  let is := vi.getArg! 5
  unless is.isAppOfArity ``List.cons 3 && ((← whnfR (is.getArg! 1)).isConstOf ``instr.TRAP) do throwError "wpe: trap 아님"

/-- 시간 재는 걸음 -/
syntax "wpe_step_t" : tactic

/-- 한 걸음: 부수 조건, 가정 도입, 끝남, 명령 하나. 실패하면 목표를 그대로 남긴다. -/
syntax "wpe_step" : tactic
macro_rules
  | `(tactic| wpe_step) => `(tactic| (wpe_tm "rigid" wpe_rigid; first
      | (wpe_tm "side" (wpe_prop; wp_not_wp; wpe_side))
      | (wpe_prop; wpe_forall; intro _c _hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hm;
         first | done | subst _c)
      | (wpe_prop; wpe_forall; intro _hc; wpe_norm_wf _hc; (try simp only [b01_eq_zero, b01_ne_zero, ne_eq, Classical.not_not] at _hc);
         first | (simp at _hc; done) | (try wpe_mp))
      | (wpe_fnend)
      | wpe_end_ext
      | (wpe_flat; wpe_split; wpe_is_trap; apply wp_trapped)
      | (wp_all_vals; refine WPK.done ?_; (try dsimp only); wpe_flat; wpe_snorm)
      | (wpe_flat; wpe_mapvals; refine WPK.done ?_; (try dsimp only))
      | (wpe_flat; wpe_split; wpe_dispatch)))

elab_rules : tactic
  | `(tactic| wpe_step_t) => do
    -- `exact`는 끝날 때마다 쌓인 구멍 정보(오류 안내용) 전부를 펼쳐 본다. 걸음마다 비워야 비용이 걸음 수의 제곱이 되지 않는다.
    modifyThe Term.State fun s => { s with mvarErrorInfos := [], levelMVarErrorInfos := [] }
    let lim := wpe.time.get (← getOptions)
    -- 걸음 안의 실패는 삼키지 않고 걸음 전체를 되돌린다
    if ← getBoolOption `wpe.trace then
      let (n, t) ← withMainContext do pure (← firstNVName?, (toString (← ppExpr (← instantiateMVars (← getMainTarget)))).take 300)
      let opens := fun () => do
        (← autoLoops.get' #[]).filterM fun al => do
          return ((← getMCtx).findDecl? al.inv).isSome && (← instantiateMVars (mkMVar al.inv)).getAppFn.isMVar
      let a ← opens ()
      Tactic.withoutRecover (evalTactic (← `(tactic| wpe_step)))
      let b ← opens ()
      for al in a do
        unless b.any (·.inv == al.inv) do
          logInfo m!"불변식 미지수가 정해져 버림: 걸음 {n}, 목표 {t}\n{← instantiateMVars (mkMVar al.inv)}"
      return
    if lim == 0 then Tactic.withoutRecover (evalTactic (← `(tactic| wpe_step))) else
    let desc ← withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      let n ← firstNVName?
      pure m!"{n} / {(toString (← ppExpr t)).take 300}"
    let t0 ← IO.monoMsNow
    try Tactic.withoutRecover (evalTactic (← `(tactic| wpe_step)))
    finally
      let dt := (← IO.monoMsNow) - t0
      if dt ≥ lim then
        let m ← desc.toString
        -- 오래 걸리는 증명을 밖에서 지켜볼 수 있게 파일로 (환경 변수 `JB_LOG`)
        if let some f ← IO.getEnv "JB_LOG" then
          let h ← IO.FS.Handle.mk f .append
          h.putStrLn s!"걸음 {dt}ms: {m}"
        else logInfo m!"걸음 {dt}ms: {m}"

elab_rules : tactic
  | `(tactic| wpe) => do
    if (← wpeDepth.get' 0) == 0 then
      autoLoops.set' #[]
      evalTactic (← `(tactic| (try wpe_norm_wf_all)))
      evalTactic (← `(tactic| wpe_wf_init))
      let ls ← withMainContext do
        match ← wpList? with
        | some l => collectLoops l
        | none => pure #[]
      loopBodies.set' ls
    wpeDepth.modify' 0 (· + 1)
    try evalTactic (← `(tactic| repeat' wpe_step_t))
    finally wpeDepth.modify' 0 (· - 1)
    if (← wpeDepth.get' 0) == 0 then
      let reqs ← hintRequests.get' #[]
      hintRequests.set' #[]
      for r in reqs do logError r

end Jeongbon.Elab
