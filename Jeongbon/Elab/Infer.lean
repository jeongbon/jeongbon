import Jeongbon.Elab.VC

/-!
# 루프 불변식 추론 (design.md 단계 4)

`wpe`는 힌트 없는 루프 머리에서 불변식 `?I`·감소량 `?M`을 미지수로 둔 채 본문을 끝까지 돌린다(`autoCut`).
남는 목표는 제약 혼 절이다: 처음 `?I x0`, 되돌아옴 `?I y`(가정에 `?I x`), 감소 `?M y < ?M x`, 나머지 검증 조건.
`wpe_solve`가 후보를 만들고(귀납 변수, 경계, 명세 일반화) 후디니로 가장 강한 귀납적 연언을 고른 뒤,
미지수에 대입하고 남은 목표를 검증 조건 풀이기로 닫는다.
-/

namespace Jeongbon.Elab
open Lean Elab Tactic Meta
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

/-! ## 식 정리 -/

/-- 대입된 미지수를 펴고, 베타와 튜플 사영을 줄인다 (정의상 같음) -/
def cleanExpr (e : Expr) (untag : Bool := false) : MetaM Expr := do
  let e ← instantiateMVars e
  Meta.transform e (post := fun e => do
    let e := e.headBeta
    if untag && (e.isAppOfArity ``Tag 2 || e.isAppOfArity ``Hid 1) then return .visit e.appArg!
    if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      let p := e.appArg!.headBeta
      if p.isAppOfArity ``Prod.mk 4 then
        return .visit (if e.isAppOfArity ``Prod.fst 3 then p.appFn!.appArg! else p.appArg!)
    return .done e)

/-- 목표의 가정과 결론을 정리한다 -/
def cleanGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.hasMVar || (t.find? (fun e => e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd || e.isAppOf ``Tag || e.isAppOf ``Hid)).isSome then
      g ← g.replaceLocalDeclDefEq d.fvarId (← cleanExpr t (untag := true))
  g.replaceTargetDefEq (← cleanExpr (← g.getType))

/-! ## 선형식 읽기 (후보 만들기용: 넘침은 무시) -/

/-- 선형식: 원자별 계수와 상수 -/
structure Lin where
  terms : List (Expr × Int) := []
  c : Int := 0

def Lin.add (a b : Lin) : Lin := Id.run do
  let mut ts := a.terms
  for (e, k) in b.terms do
    match ts.findIdx? (fun (e', _) => e' == e) with
    | some i => ts := ts.set i (e, ts[i]!.2 + k)
    | none => ts := ts ++ [(e, k)]
  return { terms := ts.filter (·.2 != 0), c := a.c + b.c }

def Lin.scale (a : Lin) (k : Int) : Lin :=
  { terms := (a.terms.map fun (e, j) => (e, j * k)).filter (·.2 != 0), c := a.c * k }

def Lin.coeff (a : Lin) (e : Expr) : Int :=
  match a.terms.find? (·.1 == e) with
  | some (_, k) => k
  | none => 0

/-- `2^32`를 법으로 상수를 (−2^31, 2^31]로 -/
def symMod (c : Int) : Int :=
  let m : Int := 4294967296
  let r := c % m
  if r > 2147483648 then r - m else r

partial def linOf (e : Expr) : MetaM Lin := do
  let e ← instantiateMVars e
  if let some n ← evalNat e |>.run then return { c := n }
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← linOf a).add (← linOf b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← linOf a).add ((← linOf b).scale (-1))
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some k ← evalNat a |>.run then return (← linOf b).scale k
    if let some k ← evalNat b |>.run then return (← linOf a).scale k
    return { terms := [(e, 1)] }
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    if (← evalNat b |>.run) == some 4294967296 then
      let l ← linOf a
      return { l with c := symMod l.c }
    return { terms := [(e, 1)] }
  | _ => return { terms := [(e, 1)] }

/-! ## 미지수 목표 분류 -/

/-- 루프 하나의 절 -/
structure Clause where
  goal : MVarId
  /-- 결론의 인자 (성분) -/
  args : List Expr
deriving Inhabited

structure LoopInfo where
  al : AutoLoop
  init : Option Clause := none
  cons : Array Clause := #[]
  dec : Array MVarId := #[]
  params : List FVarId := []
  inits : List Expr := []
  /-- 귀납 변수의 걸음 (`none`: 걸음이 일정하지 않음) -/
  steps : List (Option Int) := []
  bounds : List (List Expr) := []
  cands : Array Expr := #[]
  mus : Array Expr := #[]
deriving Inhabited

/-- 식의 자유 변수가 모두 `lctx`에 있는가 -/
def fvarsIn (lctx : LocalContext) (e : Expr) : Bool :=
  (fvarsOf e).all lctx.contains

/-! ## 후보 -/

def natLit (n : Nat) : Expr := mkNatLit n

def isLit (e : Expr) (n : Nat) : Bool := e.nat? == some n || e.rawNatLit? == some n
def mkAdd (a b : Expr) : MetaM Expr :=
  if isLit b 0 then pure a else if isLit a 0 then pure b else mkAppM ``HAdd.hAdd #[a, b]
def mkSub (a b : Expr) : MetaM Expr := if isLit b 0 then pure a else mkAppM ``HSub.hSub #[a, b]
def mkMul (a b : Expr) : MetaM Expr :=
  if isLit a 1 then pure b else if isLit b 1 then pure a else mkAppM ``HMul.hMul #[a, b]
def mkMod (a b : Expr) : MetaM Expr := mkAppM ``HMod.hMod #[a, b]
def mkDiv (a b : Expr) : MetaM Expr := mkAppM ``HDiv.hDiv #[a, b]
def mkLe (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
def mkLt (a b : Expr) : MetaM Expr := mkAppM ``LT.lt #[a, b]
def mkNe (a b : Expr) : MetaM Expr := mkAppM ``Ne #[a, b]

/-- 재귀로 정의된 함수인가 (명세 함수 후보) -/
def isRecFn (n : Name) : MetaM Bool := do
  let env ← getEnv
  -- 기본 라이브러리와 의미론의 함수는 명세 함수가 아니다
  if let some i := env.getModuleIdxFor? n then
    let mn := env.header.moduleNames[i.toNat]!
    if [`Init, `Lean, `Std, `Jeongbon.Wasm].any (·.isPrefixOf mn) then return false
  let some ci := env.find? n | return false
  let some v := ci.value? | return false
  return (v.find? fun e => e.isConst &&
    (e.constName!.isStr && (e.constName!.getString! == "brecOn" || e.constName! == ``WellFounded.fix))).isSome

/-- 재귀 함수의 줄어드는 인자 자리 (구조적 재귀: `brecOn`의 주 인자). 모르면 none -/
def recArgIdx? (n : Name) : MetaM (Option Nat) := do
  let some ci := (← getEnv).find? n | return none
  let some v := ci.value? | return none
  lambdaTelescope v fun xs b => do
    let some e := b.find? (fun e => e.isApp && e.getAppFn.isConst && e.getAppFn.constName!.isStr &&
      e.getAppFn.constName!.getString! == "brecOn") | return none
    -- brecOn의 인자 가운데 매개변수인 첫 자유 변수
    for a in e.getAppArgs do
      if let some i := xs.findIdx? (· == a) then return some i
    return none

/-- 식 안의 명세 함수 적용 (루프 변수 없음) -/
partial def specTerms (fns : Array Name) (e : Expr) : MetaM (Array Expr) := do
  let mut acc := #[]
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let acc ← match e with
      | .app .. => e.getAppArgs.foldlM (fun a x => go x a) acc
      | .lam _ t b _ | .forallE _ t b _ => do go b (← go t acc)
      | .letE _ t v b _ => do go b (← go v (← go t acc))
      | .mdata _ b => go b acc
      | _ => pure acc
    let f := e.getAppFn
    if f.isConst && !e.hasLooseBVars && !e.hasMVar then
      if fns.contains f.constName! || (← isRecFn f.constName!) then
        if (← inferType e).isConstOf ``Nat && !acc.contains e then return acc.push e
    return acc
  acc ← go e acc
  return acc

/-- 후보 검사: 목표 `g`의 문맥에서 `p`가 서는가 (현재 대입 아래, 작은 예산) -/
def checkIn (g : MVarId) (p : Expr) (fns : Array Name) (assign : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  let savedB ← vcBudget.get' (30000, 200000)
  tryCatchRuntimeEx (do
    assign
    let m ← g.withContext do mkFreshExprSyntheticOpaqueMVar p
    let mg ← cleanGoal m.mvarId!
    vcBudget.set' (15000, 60000)
    setGoals [mg]
    vcRun fns
    let ok := (← getGoals).isEmpty
    vcBudget.set' savedB
    restoreState saved
    return ok)
    (fun _ => do
      vcBudget.set' savedB
      restoreState saved
      return false)

/-- 미지수의 현재 꼴: 합류가 가정을 되돌리며 `?I`를 `?I' h₁ … hₖ`로 바꿔 놓았을 수 있다 -/
def resolveUnknown (m : MVarId) : MetaM (MVarId × Array Expr) := do
  let e ← instantiateMVars (mkMVar m)
  let h := e.getAppFn
  unless h.isMVar do throwError "wpe_solve: 미지수가 이미 정해짐"
  return (h.mvarId!, e.getAppArgs)

/-- 미지수에 `fun x => body`를 넣는다 (덧붙은 가정 인자는 추상화) -/
def assignUnknown (m : MVarId) (v : Expr) : MetaM Unit := do
  let (h, xs) ← resolveUnknown m
  let decl ← m.getDecl
  let v' ← withLCtx decl.lctx decl.localInstances do
    -- 덧붙은 인자는 m의 문맥에 있는 자유 변수다
    mkLambdaFVars xs v
  h.assign v'

/-- 묶음 후보 검사: 목표 `g`의 문맥에서 후보마다 서는가 -/
def checkBatch (g : MVarId) (ps : Array Expr) (fns : Array Name) (assign : TacticM Unit) : TacticM (Array Bool) := do
  if ps.isEmpty then return #[]
  let saved ← saveState
  let savedB ← vcBudget.get' (30000, 200000)
  tryCatchRuntimeEx (do
    assign
    let tagged ← ps.mapIdxM fun i p => return mkApp2 (mkConst ``Tag) (mkRawNatLit i) p
    let tgt := tagged.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) tagged.back!
    let m ← g.withContext do mkFreshExprSyntheticOpaqueMVar tgt
    let mg ← cleanGoal m.mvarId!
    vcBudget.set' (15000, 60000)
    setGoals [mg]
    let r ← vcRunTagged fns ps.size
    vcBudget.set' savedB
    restoreState saved
    return r)
    (fun _ => do
      vcBudget.set' savedB
      restoreState saved
      return Array.replicate ps.size false)

/-- 튜플 미지수 대입: `?I := fun x => ⋀ P[params := x.i]` -/
def isOpen (m : MVarId) : MetaM Bool := do
  return (← instantiateMVars (mkMVar m)).getAppFn.isMVar

def assignInv (li : LoopInfo) (ps : Array Expr) (tagged : Bool := false) : MetaM Unit := do
  unless ← isOpen li.al.inv do return
  let ps := if tagged then ps.mapIdx fun i p => mkApp2 (mkConst ``Tag) (mkRawNatLit i) p else ps
  let decl ← li.al.inv.getDecl
  let α := (← whnf decl.type).bindingDomain!
  let v ← withLCtx decl.lctx decl.localInstances do
    withLocalDeclD `x α fun x => do
      let prj ← natProjs x li.al.n
      let body ← match ps.toList with
        | [] => pure (mkConst ``True)
        | p :: rest => rest.foldlM (fun a b => mkAppM ``And #[a, b]) p
      let body := body.replaceFVars (li.params.map mkFVar).toArray prj.toArray
      mkLambdaFVars #[x] body
  assignUnknown li.al.inv v

def assignMu (li : LoopInfo) (m : Expr) : MetaM Unit := do
  unless ← isOpen li.al.mu do return
  let decl ← li.al.mu.getDecl
  let α := (← whnf decl.type).bindingDomain!
  let v ← withLCtx decl.lctx decl.localInstances do
    withLocalDeclD `x α fun x => do
      let prj ← natProjs x li.al.n
      mkLambdaFVars #[x] (m.replaceFVars (li.params.map mkFVar).toArray prj.toArray)
  assignUnknown li.al.mu v

/-- 되돌아옴 목표들에서 귀납 변수, 경계를 읽는다 -/
def analyze (li : LoopInfo) : MetaM LoopInfo := do
  let ps := li.params.map mkFVar
  -- 걸음
  let mut steps : List (Option Int) := []
  for (p, i) in ps.zipIdx do
    let mut st : Option (Option Int) := none
    for c in li.cons do
      let some y := c.args[i]? | continue
      let l ← c.goal.withContext do linOf y
      let d := l.add ({ terms := [(p, -1)] })
      let s' : Option Int := if d.terms.isEmpty then some d.c else none
      st := match st with
        | none => some s'
        | some s => if s == s' then some s else some none
    steps := steps ++ [st.getD none]
  -- 경계: 되돌아옴 문맥의 비교 가정에서, 귀납 변수가 든 쪽의 반대편 (루프 변수 없음)
  let decl ← li.al.inv.getDecl
  let mut bounds : List (List Expr) := ps.map fun _ => []
  for c in li.cons do
    let bs ← c.goal.withContext do
      let mut acc : Array (Nat × Expr) := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        let t := if t.isAppOfArity ``Not 1 then t.appArg! else t
        let sides? : Option (Expr × Expr) :=
          if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``Eq 3
            || t.isAppOfArity ``Ne 3 then some (t.appFn!.appArg!, t.appArg!) else none
        let some (a, b) := sides? | continue
        unless (← inferType a).isConstOf ``Nat do continue
        for (side, other) in [(a, b), (b, a)] do
          let fs := fvarsOf side
          for (p, i) in ps.zipIdx do
            if fs.contains p.fvarId! && !(fvarsOf other).any (fun f => li.params.contains f)
                && fvarsIn decl.lctx other && (← (evalNat other).run) != some 4294967296 then
              acc := acc.push (i, other)
      pure acc
    for (i, b) in bs do
      let cur := bounds[i]!
      unless cur.contains b do bounds := bounds.set i (cur ++ [b])
  return { li with steps := steps, bounds := bounds }

/-- 후보 만들기 -/
def mkCands (li : LoopInfo) (specs : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let ps := li.params.map mkFVar
  -- 변수의 폭: 문맥의 `p < 2^64` 가정이 있으면 64비트
  let modOf (p : Expr) : MetaM Expr := do
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``LT.lt 4 && t.appFn!.appArg! == p then
        if (← (evalNat t.appArg!).run) == some 18446744073709551616 then return natLit 18446744073709551616
    return natLit 4294967296
  let mut cs : Array Expr := #[]
  let mut mus : Array Expr := #[]
  let ivs := (ps.zip (li.inits.zip (li.steps.zip li.bounds))).toArray
  for (p, I, st, bs) in ivs do
    match st with
    | some 0 => cs := cs.push (← mkEq p I)
    | some c =>
      let a := natLit c.natAbs
      cs := cs.push (← if c > 0 then mkLe I p else mkLe p I)
      if c.natAbs > 1 then cs := cs.push (← mkEq (← mkMod p a) (← mkMod I a))
      for B in bs do
        cs := cs ++ #[← mkLe p B, ← mkLt p B, ← mkLe (← mkAdd p a) B, ← mkLe B p, ← mkLt B p,
          ← mkLe (← mkAdd B a) p, ← mkNe p B]
        if c > 0 then
          mus := mus ++ #[← mkSub B p, ← mkSub (← mkAdd B (natLit 1)) p, ← mkSub (← mkAdd B a) p]
        else mus := mus.push (← mkSub p B)
      if c < 0 then mus := mus.push p
      -- 위로만 세는 변수: 폭의 끝까지 남은 양
      if c > 0 then mus := mus.push (← mkSub (← modOf p) p)
    | none => pure ()
  -- 귀납 변수 둘의 아핀 관계
  for i in [0:ivs.size] do
    for j in [i+1:ivs.size] do
      let (pi, Ii, si, _) := ivs[i]!
      let (pj, Ij, sj, _) := ivs[j]!
      let (some ci, some cj) := (si, sj) | continue
      if ci == 0 || cj == 0 then continue
      let g := Nat.gcd ci.natAbs cj.natAbs
      let a := natLit (cj.natAbs / g)
      let b := natLit (ci.natAbs / g)
      if (ci > 0) == (cj > 0) then
        cs := cs.push (← mkEq (← mkAdd (← mkMul a pi) (← mkMul b Ij)) (← mkAdd (← mkMul b pj) (← mkMul a Ii)))
      else
        cs := cs.push (← mkEq (← mkAdd (← mkMul a pi) (← mkMul b pj)) (← mkAdd (← mkMul a Ii) (← mkMul b Ij)))
  -- 명세 일반화: 누적 변수 = T[t := 진행량]
  for (pa, _, sa, _) in ivs do
    if sa.isSome then continue
    let m32 ← modOf pa
    for T in specs do
      let args := T.getAppArgs
      let ri ← recArgIdx? T.getAppFn.constName!
      for k in [0:args.size] do
        if let some r := ri then
          unless r == k do continue
        let t := args[k]!
        unless (← inferType t).isConstOf ``Nat do continue
        let subst (e : Expr) : Expr := mkAppN T.getAppFn (args.set! k e)
        for (pi, Ii, si, bs) in ivs do
          let some c := si | continue
          if c == 0 then continue
          let a := natLit c.natAbs
          let mut es : Array Expr := #[pi]
          if c > 0 then
            es := es.push (← mkSub pi Ii)
            if c.natAbs > 1 then es := es.push (← mkDiv (← mkSub pi Ii) a)
            for B in bs do
              es := es.push (← mkSub t (← mkSub B pi))
              es := es.push (← mkSub t (← mkSub (← mkAdd B (natLit 1)) pi))
          else
            es := es.push (← mkSub Ii pi)
            if c.natAbs > 1 then es := es.push (← mkDiv (← mkSub Ii pi) a)
            for B in bs do es := es.push (← mkSub t (← mkSub pi B))
          for e in es do
            let Te := subst e
            cs := cs ++ #[← mkEq pa (← mkMod Te m32), ← mkEq pa Te,
              ← mkEq (← mkMod (← mkAdd pa Te) m32) (← mkMod T m32)]
  return (cs, mus)

/-- 산술 연산자의 머리 -/
private def arithHeads : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``OfNat.ofNat, ``ite, ``dite, ``Nat.succ, ``List.length, ``Prod.fst, ``Prod.snd]

/-- 되부름 후보: 검증 조건의 `f(처음 값들)`에서, 처음 값을 지금 값으로 바꾼 것이 같다 (`gcd x y = gcd a b`),
또는 누적 변수와 더하거나 곱해 같다. 지금 값만 쓰는 감소량도 함께 낸다. -/
def tailCands (li : LoopInfo) (terms : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let ps := (li.params.map mkFVar).toArray
  let ivs := ps.zip li.inits.toArray
  let mut cs : Array Expr := #[]
  for G in terms do
    let G' := mkAppN G.getAppFn (G.getAppArgs.map fun a =>
      if a.nat?.isSome || a.rawNatLit?.isSome then a else match ivs.find? (·.2 == a) with | some (p, _) => p | none => a)
    if G' == G then continue
    let used := fvarsOf G'
    cs := cs.push (← mkEq G' G)
    for (p, I) in ivs do
      if used.contains p.fvarId! then continue
      let z ← (evalNat I).run
      if z == some 0 then cs := cs ++ #[← mkEq (← mkAdd p G') G, ← mkEq (← mkMod (← mkAdd p G') (natLit 4294967296)) (← mkMod G (natLit 4294967296))]
      if z == some 1 then
        let pr ← mkAppM ``HMul.hMul #[p, G']
        cs := cs ++ #[← mkEq pr G, ← mkEq (← mkMod pr (natLit 4294967296)) (← mkMod G (natLit 4294967296))]
  let mut mus : Array Expr := #[]
  unless cs.isEmpty do
    for (p, _) in ivs do
      cs := cs ++ #[← mkNe p (natLit 0), ← mkLt p (natLit 4294967296)]
      mus := mus.push p
    for (p, _) in ivs do for (r, _) in ivs do
      if p != r then mus := mus.push (← mkAdd p r)
  return (cs, mus)

/-- 검증 조건에 나오는, 산술이 아닌 `Nat` 값의 적용 -/
def tailTerms (e : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr e fun x => do
    let .const n _ := x.getAppFn | return
    if x.hasLooseBVars || x.hasExprMVar || !x.isApp || arithHeads.contains n || (fvarsOf x).isEmpty then return
    if (← getEnv).isProjectionFn n then return
    unless ← (do return (← whnfR (← inferType x)).isConstOf ``Nat) do return
    r.modify fun a => if a.contains x then a else a.push x
  r.get

/-! ## 풀기 -/

/-- 후보에서 시작해 후디니(빠른 검사, `quick`일 때만) → 실제 증명 라운드 → 감소량 → 남은 목표. 남은 목표와 최종 후보를 돌려준다. -/
def solveFrom (lis0 : Array LoopInfo) (goals : List MVarId) (fns : Array Name) (tr quick : Bool) :
    TacticM (List MVarId × Array LoopInfo) := do
  let mut lis := lis0
  -- 후디니
  let assignAll (lis : Array LoopInfo) : TacticM Unit := do
    for li in lis do
      unless li.params.isEmpty do assignInv li li.cands
  let mut changed := true
  let mut rounds := 0
  -- 빠른 검사 라운드는 하나: 확인은 아래의 실제 증명 라운드가 한다
  while changed && rounds < (if quick then 1 else 0) do
    changed := false
    rounds := rounds + 1
    for i in [0:lis.size] do
      let li := lis[i]!
      if li.params.isEmpty then continue
      let clauses := (li.init.toArray) ++ li.cons
      let mut keep := li.cands
      for cl in clauses do
        let ps' := keep.map (·.replaceFVars (li.params.map mkFVar).toArray cl.args.toArray)
        -- 명세 함수가 든 후보는 하나씩, 가벼운 후보와 자기만 가정하고 본다: 다른 것까지 실으면 펼칠 항이 늘어
        -- 서지 않는 후보마다 `omega`가 예산을 다 쓴다. (처음 절에는 가정이 없으므로 한꺼번에)
        let heavy (p : Expr) : Bool := (p.find? fun e => e.isConst && fns.contains e.constName!).isSome
        let isInit := some cl.goal == li.init.map (·.goal)
        let light := keep.filter (!heavy ·)
        let rs ← if isInit || light.size == keep.size then
            checkBatch cl.goal ps' fns (assignAll (lis.set! i { li with cands := keep }))
          else do
            let lr ← checkBatch cl.goal ((keep.zip ps').filter (!heavy ·.1) |>.map (·.2)) fns
              (assignAll (lis.set! i { li with cands := light }))
            let light := (light.zip lr).filter (·.2) |>.map (·.1)
            let mut rs := #[]
            let mut k := 0
            for j in [0:keep.size] do
              if heavy keep[j]! then
                let r ← checkBatch cl.goal #[ps'[j]!] fns (assignAll (lis.set! i { li with cands := light.push keep[j]! }))
                rs := rs.push (r[0]?.getD false)
              else
                rs := rs.push (lr[k]?.getD false); k := k + 1
            pure rs
        let mut keep' := #[]
        for j in [0:keep.size] do
          if rs[j]! then keep' := keep'.push keep[j]!
          else
            changed := true
            if tr then
              let d ← cl.goal.withContext do return toString (← ppExpr ps'[j]!)
              vlog s!"solve: 버림 ({if some cl.goal == li.init.map (·.goal) then "처음" else "되돌아옴"}) {d}"
        keep := keep'
      lis := lis.set! i { li with cands := keep }
      if tr then
        let ss ← li.cons[0]!.goal.withContext do keep.mapM fun p => do return toString (← ppExpr p)
        vlog s!"solve: 루프 {li.al.k} 라운드 {rounds}: {ss}"
  -- 확인 라운드 = 실제 증명: 태그 단 연언을 넣고 처음·되돌아옴 목표를 증명한다. 실패한 후보가 있으면 되돌리고 버린다
  let mut real := 0
  let mut proved := false
  while !proved && real < 10 do
    real := real + 1
    let saved ← saveState
    for li in lis do
      unless li.params.isEmpty do assignInv li li.cands (tagged := true)
    let mut fails : Array (Nat × Nat) := #[]
    for i in [0:lis.size] do
      let li := lis[i]!
      if li.params.isEmpty then continue
      for cl in (li.init.toArray) ++ li.cons do
        let g' ← cleanGoal cl.goal
        setGoals [g']
        if li.cands.isEmpty then
          evalTactic (← `(tactic| trivial))
        else
          let rs ← vcRunTagged fns li.cands.size
          for j in [0:rs.size] do
            unless rs[j]! do fails := fails.push (i, j)
    if fails.isEmpty then
      proved := true
    else
      restoreState saved
      for i in [0:lis.size] do
        let li := lis[i]!
        let keep := (li.cands.zipIdx.filter fun (_, j) => !fails.contains (i, j)).map (·.1)
        lis := lis.set! i { li with cands := keep }
      if tr then vlog s!"solve: 실제 증명 라운드 {real}: 버림 {fails.size}"
  -- 감소량
  for i in [0:lis.size] do
    let li := lis[i]!
    if li.params.isEmpty then continue
    let mut found := false
    for m in li.mus do
      let saved ← saveState
      let ok ← tryCatchRuntimeEx (do
          assignAll lis
          assignMu li m
          let mut ok := true
          for g in li.dec do
            let g' ← cleanGoal g
            setGoals [g']
            vcRun fns
            unless (← getGoals).isEmpty do ok := false; break
          pure ok)
        (fun _ => pure false)
      restoreState saved
      if ok then
        lis := lis.set! i { li with mus := #[m] }
        found := true
        break
    unless found do lis := lis.set! i { li with mus := #[] }
  -- 대입하고 남은 목표를 닫는다
  assignAll lis
  for li in lis do
    if let some m := li.mus[0]? then assignMu li m
  let mut rest := []
  for g in goals do
    if ← g.isAssigned then continue
    let g' ← cleanGoal g
    setGoals [g']
    evalTactic (← `(tactic| (try (wpe_prop; wp_not_wp; wpe_side))))
    for g'' in ← getGoals do
      setGoals [g'']
      vcRun fns
      rest := rest ++ (← getGoals)
  return (rest, lis)

syntax "wpe_solve" ("[" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| wpe_solve $[[ $fs,* ]]?) => do
    let userFns ← match fs with
      | some fs => fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
      | none => pure #[]
    let tr ← getBoolOption `wpe.trace
    let als ← autoLoops.get' #[]
    autoLoops.set' #[]
    -- 되돌려진 시도의 기록은 버린다
    let mctx ← getMCtx
    let als := als.filter fun al => !al.mem && (mctx.findDecl? al.inv).isSome && (mctx.findDecl? al.h0).isSome
    if tr then vlog s!"solve: 기록 {als.size}"
    let goals ← getGoals
    -- 분류
    let mut lis : Array LoopInfo := als.map ({ al := · })
    let heads ← als.mapM fun al => do
      return (mkMVar (← resolveUnknown al.inv).1, mkMVar (← resolveUnknown al.mu).1)
    let mut vcs : Array MVarId := #[]
    for g in goals do
      if ← g.isAssigned then continue
      let t ← instantiateMVars (← g.getType)
      let f := t.getAppFn
      if let some i := heads.findIdx? (fun h => f == h.1) then
        let li := lis[i]!
        let some args ← g.withContext (tupleComps t.appArg! li.al.n) | vcs := vcs.push g; continue
        if g == li.al.h0 then lis := lis.set! i { li with init := some ⟨g, args⟩ }
        else lis := lis.set! i { li with cons := li.cons.push ⟨g, args⟩ }
        continue
      if t.isAppOfArity ``LT.lt 4 then
        if let some i := heads.findIdx? (fun h => t.appArg!.getAppFn == h.2) then
          lis := lis.set! i { lis[i]! with dec := lis[i]!.dec.push g }
          continue
      vcs := vcs.push g
    -- 매개변수와 처음 값
    for i in [0:lis.size] do
      let li := lis[i]!
      let some c := li.cons[0]? | continue
      let some init := li.init | continue
      let ps? ← c.goal.withContext do
        for d in (← getLCtx) do
          let t ← instantiateMVars d.type
          let t := if t.isAppOfArity ``Hid 1 then t.appArg! else t
          if t.getAppFn == heads[i]!.1 then
            if let some xs ← tupleComps t.appArg! li.al.n then
              if xs.all Expr.isFVar then return some (xs.map Expr.fvarId!)
        return none
      let some ps := ps? | continue
      if tr then vlog s!"solve: 분석 {li.al.k}"
      lis := lis.set! i (← analyze { li with params := ps, inits := init.args })
    -- 명세 함수: 검증 조건의 결론에 든 재귀 함수 적용
    let mut specs : Array Expr := #[]
    for g in vcs do
      let t ← instantiateMVars (← g.getType)
      for e in ← g.withContext (specTerms userFns t) do
        unless specs.contains e do specs := specs.push e
    let fns := (specs.map (·.getAppFn.constName!)).foldl (fun a n => if a.contains n then a else a.push n) userFns
    let mut tails : Array Expr := #[]
    for g in vcs do
      for e in ← g.withContext (do tailTerms (← instantiateMVars (← g.getType))) do
        unless tails.contains e do tails := tails.push e
    recOn.set false
    if tr then vlog s!"solve: 루프 {lis.size}, 명세 {← specs.mapM (fun e => do return toString (← ppExpr e))}"
    -- 후보
    for i in [0:lis.size] do
      let li := lis[i]!
      if li.params.isEmpty then continue
      if tr then vlog s!"solve: 후보 만들기 {li.al.k}"
      let decl ← li.al.inv.getDecl
      let specs' := specs.filter (fvarsIn decl.lctx)
      let (cs, mus) ← li.cons[0]!.goal.withContext (mkCands li specs')
      let (cs', mus') ← li.cons[0]!.goal.withContext (tailCands li (tails.filter (fvarsIn decl.lctx)))
      unless cs'.isEmpty do recOn.set true
      let (cs, mus) := (cs ++ cs', mus ++ mus')
      lis := lis.set! i { li with cands := cs, mus := mus }
      if tr then vlog s!"solve: 루프 {li.al.k} 걸음 {li.steps} 후보 {cs.size}"
    -- 캐시: 지난번에 살아남은 후보(인쇄형)를 먼저 써 본다(무신뢰: 실패하면 처음부터)
    let key ← declKey
    let path : System.FilePath := System.FilePath.mk ".jeongbon" / "inv" / s!"{key}.txt"
    let ppOf (li : LoopInfo) : TacticM (Array String) := do
      let some c := li.cons[0]? | return #[]
      c.goal.withContext do li.cands.mapM fun p => do return (toString (← ppExpr p)).replace "\n" " "
    let stored : Array (Nat × String) ← do
      if ← path.pathExists then
        let ls ← IO.FS.lines path
        pure (ls.filterMap fun l => match l.splitOn "\t" with
          | [i, t] => i.toNat?.map (·, t) | _ => none)
      else pure #[]
    if !stored.isEmpty then
      let saved ← saveState
      let mut warm := lis
      for i in [0:lis.size] do
        let ss ← ppOf lis[i]!
        let keep := (lis[i]!.cands.zip ss).filter (fun (_, t) => stored.contains (i, t)) |>.map (·.1)
        warm := warm.set! i { lis[i]! with cands := keep }
      if tr then vlog s!"solve: 캐시 후보 {warm.map (·.cands.size)}"
      let (rest, _) ← solveFrom warm goals fns tr false
      if rest.isEmpty then
        setGoals []
        return
      restoreState saved
      if tr then vlog "solve: 캐시 실패, 처음부터"
    let (rest, fin) ← solveFrom lis goals fns tr true
    if rest.isEmpty then
      let mut out := ""
      for i in [0:fin.size] do
        for t in ← ppOf fin[i]! do out := out ++ s!"{i}\t{t}\n"
      try
        IO.FS.createDirAll (System.FilePath.mk ".jeongbon" / "inv")
        IO.FS.writeFile path out
      catch _ => pure ()
    setGoals rest

/-- 본문 실행 + 불변식 추론 + 검증 조건 -/
syntax "wpe_auto" ("[" ident,* "]")? : tactic
macro_rules
  | `(tactic| wpe_auto [$fs,*]) => `(tactic| set_option wpe.memcut false in (wpe; wpe_solve [$fs,*]))
  | `(tactic| wpe_auto) => `(tactic| set_option wpe.memcut false in (wpe; wpe_solve))

end Jeongbon.Elab
