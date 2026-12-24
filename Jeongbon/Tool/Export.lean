import Jeongbon.Tool.Link
import Jeongbon.Lib.Inv

/-!
# 함수 계약에서 최종 정리까지 (무신뢰, design.md §8.12의 4)

사용자는 모듈 불변식 `<Ns>.J`(명세의 상태와 메모리의 관계)와 표현 함수의 고쳐쓰기(`@[jb_norm]`)만 쓴다.
`jb_module <Ns>`이 export마다 `ExportOk`를, 처음 상태에서 `J`를, 끝으로 `<Ns>.verified`를 만든다.
사람이 따로 `<Ns>.<export>_ok`나 `<Ns>.init_ok`를 적어 두면 그것을 쓴다.
-/

namespace Jeongbon.Tool
open Lean Elab Command Meta Term Tactic Jeongbon Jeongbon.Wasm Jeongbon.Assemble Jeongbon.Lib Jeongbon.Rules Jeongbon.Logic

/-- 가정 속의 ∧·∃·변수의 등식을 끝까지 편다 (`VecS`, `World` 같은 이름 붙은 술어는 남긴다) -/
partial def splitHyps (g : MVarId) : MetaM MVarId := do
  let r ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
        let #[c] ← g.cases d.fvarId | continue
        return some c.mvarId
      if t.isConstOf ``True then return some (← g.clear d.fvarId)
      if let some (_, a, b) := t.eq? then
        if a.isFVar || b.isFVar then
          if let some g' ← observing? (subst g d.fvarId) then return some g'
    return none
  match r with
  | some g => splitHyps g
  | none => return g

/-- 변수의 등식을 모두 없앤다. `subst_vars`와 달리 양쪽을 셈하지 않는다 (긴 배열의 읽기를 펴지 않는다). -/
elab "jb_substs" : tactic => do replaceMainGoal [← splitHyps (← getMainGoal)]

/-- 정의를 펴서 ∧나 등식이 나올 때까지 머리만 줄인다 -/
def headForm (t : Expr) : MetaM Expr := do
  let mut t ← instantiateMVars t
  for _ in [:32] do
    t := t.headBeta
    if t.isAppOf ``And || t.isAppOf ``Eq || t.isAppOf ``Exists || t.isAppOf ``Or || t.isConstOf ``True then return t
    let t' ← whnfCore t
    if t' != t then t := t'; continue
    let some t' ← unfoldDefinition? t | return t
    t := t'
  return t

/-- 명세 모듈(`….Spec`)이 정한 수 상수를 편다 (`omega`가 볼 수 있게) -/
def specNats (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (pre := fun e => do
    let .const n us := e | return .continue
    let some i := env.getModuleIdxFor? n | return .continue
    unless env.header.moduleNames[i.toNat]!.getString! == "Spec" do return .continue
    let some (.defnInfo v) := env.find? n | return .continue
    unless v.type.isConstOf ``Nat do return .continue
    return .visit (v.value.instantiateLevelParams v.levelParams us))

open Lean Elab Tactic Meta in
/-- 조건이 붙은 가정 `A → B`마다 `A`인 갈래와 아닌 갈래로 나눈다. 안 되는 갈래는 `omega`가 지운다. -/
elab "jb_guards" : tactic => do
  let rec go (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := do
    let fuel + 1 := fuel | return [g]
    let found ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let .forallE _ A B _ ← instantiateMVars d.type | continue
        if B.hasLooseBVars then continue
        unless (← isProp A) && (← isProp B) do continue
        return some (d.fvarId, A)
      return none
    let some (h, A) := found | return [g]
    let (p, n) ← g.byCases A `_guard
    let gp ← p.mvarId.withContext do
      let pf := mkApp (mkFVar h) (mkFVar p.fvarId)
      let (_, g1) ← (← p.mvarId.assert `hx (← instantiateMVars (← inferType pf)) pf).intro1P
      splitHyps (← g1.tryClear h)
    let gn ← n.mvarId.tryClear h
    let mut out := []
    for g in [gp, gn] do
      setGoals [g]
      evalTactic (← `(tactic| try (exfalso; omega)))
      for g in ← getGoals do out := out ++ (← go fuel g)
    return out
  let gs ← go 8 (← getMainGoal)
  setGoals gs

/-- 명세의 다음 상태를 셈한다: 명세 모듈의 정의와 갈래만 편다 (`if`, `++` 같은 라이브러리 함수에서 멈춘다) -/
def stateForm (t : Expr) : MetaM Expr := do
  let env ← getEnv
  let mut t ← instantiateMVars t
  for _ in [:32] do
    t := t.headBeta
    if let .const n _ := t.getAppFn then
      let spec := (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i.toNat]!.getString! == "Spec"
      unless spec || (env.getProjectionFnInfo? n).isSome || (← isMatcher n) do return t
    let t' ← whnfCore t
    if t' != t then t := t'; continue
    let some t' ← unfoldDefinition? t | return t
    t := t'
  return t

/-- `ArgsOk s args ts`에서 인자들을 수로 -/
partial def splitArgs (g : MVarId) (h : FVarId) : TacticM MVarId := do
  let g' := g
  g'.withContext do
    let t ← instantiateMVars (← h.getType)
    let ts ← whnf t.appArg!
    let use := fun (n : Name) => do
      let pf ← mkAppM n #[mkFVar h]
      let (f, g1) ← (← g'.assert `ha (← inferType pf) pf).intro1P
      let g1 ← g1.tryClear h
      return (f, g1)
    if ts.isAppOf ``List.nil then
      let (f, g1) ← use ``argsOk_nil
      return ← subst g1 f
    let t0 := (← whnf (ts.getArg! 1)).getAppFn
    let nm := match t0.constName? with
      | some ``valtype.I32 => ``args_i32 | some ``valtype.I64 => ``args_i64
      | some ``valtype.F32 => ``args_f32 | some ``valtype.F64 => ``args_f64
      | some ``valtype.V128 => ``args_v128 | _ => ``argsOk_cons
    let (f, g1) ← use nm
    -- ∃ a vs, a < 2^32 ∧ args = … ∧ ArgsOk
    let rec go (g : MVarId) (f : FVarId) : TacticM MVarId := g.withContext do
      let t ← instantiateMVars (← f.getType)
      if t.isAppOf ``Exists || t.isAppOf ``And then
        let #[c] ← g.cases f | throwError "splitArgs"
        let last := c.fields.back!.fvarId!
        -- 등식은 마지막 자리 앞에 있다
        let mut g := c.mvarId
        let mut last := last
        for f in c.fields.pop do
          let (l, g1) ← g.withContext do
            let ty ← instantiateMVars (← inferType f)
            if ty.isEq then
              let (_, g1) ← g.revert #[last]
              let g1 ← subst g1 f.fvarId!
              let (l, g1) ← g1.intro1P
              return (l, g1)
            return (last, g)
          g := g1; last := l
        go g last
      else if t.isAppOf ``ArgsOk then splitArgs g f
      else return g
    go g1 f

/-- `have h : <머리를 편 꼴> := pf`를 더하고 편다 -/
def addFact (g : MVarId) (pf : Expr) : MetaM MVarId := g.withContext do
  let t ← headForm (← inferType pf)
  let (_, g) ← (← g.assert `hx t pf).intro1P
  return g

/-- 술어 `t`의 증명에서 이름 붙은 `J`를 끝까지 편 사실들 -/
partial def flatAnd (t : Expr) (pf : Expr) : MetaM (Array Expr) := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``And 2 then
    return (← flatAnd t.appFn!.appArg! (← mkAppM ``And.left #[pf])) ++ (← flatAnd t.appArg! (← mkAppM ``And.right #[pf]))
  return #[pf]

/-- 목표 `J a' s'`에서 `a'`을 계산하고 `J`를 편다. `S.ok …`도 머리를 편다. -/
elab "jb_goal" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← specNats (← headForm (← g.getType))
    replaceMainGoal [← g.change t]
  evalTactic (← `(tactic| all_goals (try dsimp only)))
  evalTactic (← `(tactic| all_goals (try simp (disch := omega) only [ite_eq_left, ite_eq_right])))

/-- `J a' s'`: 상태를 계산해 두고 편다 -/
elab "jb_goalJ" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let args := t.getAppArgs
    let n := args.size
    if n < 2 then throwError "jb_goalJ: J가 아니다{indentExpr t}"
    -- 명세의 다음 상태: 조건을 먼저 없애고, 구조체이면 자리마다 편다
    let a0 ← specNats (← stateForm args[n-2]!)
    let g ← g.change (mkAppN t.getAppFn (args.set! (n-2) a0))
    let g ← if (a0.find? fun e => e.isConstOf ``ite).isSome then do
        setGoals [g]
        evalTactic (← `(tactic| try simp (disch := omega) only [ite_eq_left, ite_eq_right]))
        getMainGoal
      else pure g
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let args := t.getAppArgs
    if args.size != n then throwError "jb_goalJ: J가 아니다{indentExpr t}"
    let st ← match (← whnf (← inferType args[n-2]!)).getAppFn.constName? with
      | some c => if isStructure (← getEnv) c then whnf args[n-2]! else pure args[n-2]!
      | none => pure args[n-2]!
    let t2 ← headForm (mkAppN t.getAppFn (args.set! (n-2) st))
    replaceMainGoal [← g.change t2]
  evalTactic (← `(tactic| try dsimp only))

/-- export 하나: `J`에서 부른 함수 계약 `c`로 -/
syntax "jb_export " ident : tactic

elab_rules : tactic
  | `(tactic| jb_export $c) => do
    let hw := mkIdent `hw; let hinv := mkIdent `hinv; let hreq := mkIdent `hreq; let hargs := mkIdent `hargs
    let I := mkIdent `I
    evalTactic (← `(tactic| (intro s $(mkIdent `a) args $hw $hinv $hreq $hargs; useI $I, noHost)))
    let g ← getMainGoal
    -- 상태의 타입 `seq.A`를 편다 (고쳐쓰기 규칙의 타입과 겉모양이 같게)
    let g ← g.withContext do
      let a := (← getLocalDeclFromUserName `a)
      g.changeLocalDecl a.fvarId (← whnf a.type)
    let find (g : MVarId) (n : Name) : MetaM FVarId := g.withContext do
      return (← getLocalDeclFromUserName n).fvarId
    -- 계약을 고른다 (빈칸은 전제가 채운다)
    let g ← splitArgs g (← find g `hargs)
    replaceMainGoal [g]
    evalTactic (← `(tactic| obtain ⟨$(mkIdent `hS), $(mkIdent `hJ)⟩ := $hinv))
    let g ← getMainGoal
    let g ← g.withContext do
      let r ← find g `hreq
      let g ← addFact g (mkFVar r)
      g.tryClear r
    let g ← g.withContext do
      let j ← find g `hJ
      let g ← addFact g (mkFVar j)
      splitHyps (← g.tryClear j)
    replaceMainGoal [g]
    evalTactic (← `(tactic| jb_frame))
    evalTactic (← `(tactic| refine ⟨?n, ?Pre, ?Post, ?hc, ?hp, ?hq⟩))
    let gs ← getUnsolvedGoals
    let byTag (n : Name) : TacticM MVarId := do
      for g in gs do
        if (← g.getTag).eraseMacroScopes.components.getLast? == some n then return g
      throwError "jb_export: {n}"
    let (gc, gp, gq) := (← byTag `hc, ← byTag `hp, ← byTag `hq)
    -- 계약
    setGoals [gc]
    jbLog "단계 1"
    let e ← gc.withContext <| Tactic.elabTermEnsuringType (← `($c $(mkIdent `hS) $hw)) none (mayPostpone := true)
    let hds ← gc.withContext do
      let e ← instantiateMVars e
      let mut ms : Array Expr := #[]
      let mut pf := e
      let mut ty ← instantiateMVars (← inferType e)
      for _ in [:64] do
        if ty.isForall then
          let (xs, _, t) ← forallMetaTelescope ty
          ms := ms ++ xs; pf := mkAppN pf xs; ty := t.headBeta
        else if ty.getAppFn.isConstOf ``Jeongbon.Rules.Contract then break
        else
          let some t ← unfoldDefinition? ty | throwError "jb_export: 계약이 아니다{indentExpr ty}"
          ty := t.headBeta
      let tgt ← gc.getType
      unless ← withAssignableSyntheticOpaque (isDefEq ty tgt) do throwError "jb_export: 계약의 꼴이 다르다{indentExpr ty}\n{tgt}"
      gc.assign pf
      ms := ms ++ (← getMVars e).map mkMVar
      ms := ms.foldl (init := #[]) fun a m => if a.contains m then a else a.push m
      ms.filterM fun m => do return !(← m.mvarId!.isAssigned) && (← isProp (← inferType m))
    setGoals (hds.toList.map (·.mvarId!))
    jbLog "단계 2"
    evalTactic (← `(tactic| all_goals first
      | with_reducible assumption
      | with_reducible exact Or.inl (by decide)
      | (jb_goal <;> first | with_reducible exact True.intro | decide | (simp; done) | omega)
      | (refine .inr ?_; jb_goal <;> first | with_reducible exact True.intro | decide | (simp; done) | omega)))
    -- 전제: 빈칸을 `J`의 조각과 맞춰 채운다
    setGoals [gp]
    jbLog "단계 3"
    evalTactic (← `(tactic| (jb_goal; all_goals (repeat' (with_reducible apply And.intro))
                             -- 인자 목록이 빈칸을 정한다: 그 다음에야 가정으로 채운다
                             all_goals (try ((with_reducible refine (?_ : @Eq (List val) _ _)); with_reducible rfl))
                             all_goals (try (with_reducible assumption))
                             all_goals (try (with_reducible rfl))
                             all_goals (try rfl)
                             all_goals (try (with_reducible assumption))
                             all_goals (try (with_reducible exact VecS.world (by assumption)))
                             all_goals first | omega | jb_piece)))
    -- 결과
    setGoals [gq]
    jbLog "단계 4"
    evalTactic (← `(tactic| intro s' vs $(mkIdent `hq)))
    jbLog "단계 5"
    let g ← getMainGoal
    let g ← g.withContext do
      let q ← find g `hq
      let g ← addFact g (mkFVar q)
      splitHyps (← g.tryClear q)
    replaceMainGoal [g]
    evalTactic (← `(tactic| (
      jb_guards
      all_goals (try jb_substs)
      all_goals focus
      jb_frame
      refine ⟨?_, ?_⟩
      (focus (jb_goal; all_goals (repeat' (with_reducible apply And.intro))
              all_goals jb_piece))
      (refine And.intro ?_ ?_)
      (focus (first | (with_reducible assumption) | jb_piece))
      (jb_goalJ; all_goals (repeat' (with_reducible apply And.intro))
       all_goals jb_piece))))

/-! ## 처음 상태 -/

/-- 목표 속의 부팅 직후 읽기(`sld32 (bootS M) m x0 e`, `sld k …`, `txt …`, `VecS`의 머리)를 커널로 계산해 가정으로 더한다 -/
elab "jb_boot_reads " hs:term:max hb:term:max Mi:ident : tactic => do
  let g ← getMainGoal
  let M ← g.withContext <| Tactic.elabTerm Mi none
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  let words ← IO.mkRef (#[] : Array Nat)
  let blocks ← IO.mkRef (#[] : Array (Nat × Nat))
  let txts ← IO.mkRef (#[] : Array (Nat × Nat))
  let arrs ← IO.mkRef (#[] : Array (Nat × Nat))
  let add {α} [BEq α] (r : IO.Ref (Array α)) (a : α) : IO Unit := r.modify fun l => if l.contains a then l else l.push a
  Meta.forEachExpr tgt fun e => do
    let ar := e.getAppArgs
    let n := ar.size
    let num := fun (i : Nat) => do
      if n < i + 3 then return none
      let x := ar[n-1-i]!
      if x.hasLooseBVars then return none
      (evalNat x).run
    if e.isAppOf ``Jeongbon.Rules.sld32 then
      if let some a ← num 0 then add words a
    else if e.isAppOf ``VecS then
      if let some a ← num 4 then add words a; add words (a + 8)
    else if e.isAppOf ``Jeongbon.Rules.sld && n ≥ 5 then
      if let (some a, some k) := (← num 0, ← (evalNat ar[0]!).run) then add blocks (k, a)
    else if e.isAppOf ``Jeongbon.Lib.txt then
      if let (some k, some a) := (← num 0, ← num 1) then add txts (a, k)
    else if e.isAppOf ``Jeongbon.Lib.wds then
      if let (some k, some a) := (← num 0, ← num 1) then add arrs (a, k)
  let val (k a : Nat) : TacticM Nat := do
    let v ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp3 (mkConst ``bootLd) M (mkRawNatLit a) (mkRawNatLit k)))
    let some v := v.rawNatLit? <|> v.nat? | throwError "jb_boot_reads: 값이 수가 아니다{indentExpr v}"
    return v
  for a in ← words.get do
    let v ← val 4 a
    evalTactic (← `(tactic| have := boot_ld32 $hs $hb (e := $(quote a)) (v := $(quote v)) (by kernel_rfl) (by kernel_rfl)))
  for (k, a) in ← blocks.get do
    let v ← val k a
    evalTactic (← `(tactic| have := boot_ldk $hs $hb (k := $(quote k)) (e := $(quote a)) (v := $(quote v)) (by kernel_rfl) (by kernel_rfl)))
  for (a, k) in ← txts.get do
    evalTactic (← `(tactic| have := boot_txt $hs $hb (p := $(quote a)) (n := $(quote k)) (by kernel_rfl)))
  for (a, k) in ← arrs.get do
    let vs ← (List.range k).mapM fun i => val 4 (a + 4 * i)
    let l ← vs.toArray.mapM fun v => `(term| $(quote v))
    evalTactic (← `(tactic| have := boot_wds $hs $hb (p := $(quote a)) (n := $(quote k)) (l := [$l,*]) (by kernel_rfl) (by kernel_rfl)))

/-- 부팅 직후 `J`의 조각 하나 -/
macro "jb_boot_piece" : tactic => `(tactic| first
  | with_reducible exact True.intro
  | with_reducible assumption
  | (with_reducible exact boot_memS (by assumption) (by kernel_rfl) (by kernel_rfl))
  | (with_reducible (refine Eq.trans (b := ?b) ?h1 ?h2; case h1 => assumption); kernel_rfl)
  | ((try jb_simp); first
      | done
      | with_reducible assumption
      | (exact VecS.init (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption))
      | kernel_rfl
      | omega
      | exact rfl)
  | ((try jb_simp); fail "jb_boot: 처음 상태에서 서지 않는 조각"))

/-- `J S.init (부팅 직후 저장소)`: 할당자가 있는 모듈 -/
macro "jb_boot " H:ident G:ident M:ident sq:ident : tactic => `(tactic| (
  have hs := cshape $(mkIdent `inst)
  have hG : sgval (cS $M) (cM $M) x0 = $G := by kernel_rfl
  have hw := boot_world (H := $H) hs $(mkIdent `bootOk) (by kernel_rfl)
  rw [hG] at hw
  jb_goalJ
  (try dsimp only [$sq:ident])
  jb_boot_reads hs $(mkIdent `bootOk) $M
  all_goals (repeat' (with_reducible apply And.intro))
  all_goals jb_boot_piece))

/-- `J S.init (부팅 직후 저장소)`: 할당자가 없는 모듈 -/
macro "jb_boot0 " M:ident sq:ident : tactic => `(tactic| (
  have hs := cshape $(mkIdent `inst)
  jb_goalJ
  (try dsimp only [$sq:ident])
  jb_boot_reads hs $(mkIdent `bootOk) $M
  all_goals (repeat' (with_reducible apply And.intro))
  all_goals jb_boot_piece))

/-! ## 모듈 전체 -/

unsafe def evalExportsImp (n : Name) : CommandElabM (List (String × Nat)) := do
  ofExcept <| (← getEnv).evalConst (List (String × Nat)) (← getOptions) n
@[implemented_by evalExportsImp] opaque evalExports (n : Name) : CommandElabM (List (String × Nat))

/-- 닫힌 문자열 목록 -/
partial def evalStrings (e : Expr) : MetaM (List String) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  if e.isAppOfArity ``List.cons 3 then
    let .lit (.strVal s) ← whnf (e.getArg! 1) | throwError "jb_module: export 이름이 문자열이 아니다"
    return s :: (← evalStrings (e.getArg! 2))
  throwError "jb_module: export 이름 목록{indentExpr e}"

/-- 목록 속 이름마다의 갈래 -/
theorem forall_names_cons {p : String → Prop} {a : String} {l : List String} (h : p a) (h' : ∀ nm ∈ l, p nm) : ∀ nm ∈ a :: l, p nm :=
  fun _ hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h) (h' _)
theorem forall_names_nil {p : String → Prop} : ∀ nm ∈ ([] : List String), p nm := fun _ h => nomatch h

/-- `jb_module <Ns>`: `<Ns>.J`와 함수 계약에서 `<Ns>.verified`까지 -/
elab "jb_module " ns:ident : command => do
  let nsN := ns.getId
  let id := fun (n : Name) => mkIdent (nsN ++ n)
  let rid := fun (n : Name) => mkIdent (`_root_ ++ nsN ++ n)
  let exs ← evalExports (nsN ++ `Asm ++ `exports)
  let fnames ← evalNames (nsN ++ `Asm ++ `fnames)
  let names ← liftTermElabM do evalStrings (← mkAppM ``SeqSpec.names #[mkConst (nsN ++ `seq)])
  let M := id (`Asm ++ `M); let seq := id `seq; let J := id `J
  let hasH := (← getEnv).contains (nsN ++ `H)
  if hasH then
    unless (← getEnv).contains (nsN ++ `hLit) do
      let #[fb, ta, lo] ← liftTermElabM do
        #[``HL.fb, ``HL.ta, ``HL.lo].mapM fun f => do
          let some n := (← whnf (mkApp (mkConst f) (mkConst (nsN ++ `H)))).rawNatLit? | throwError "jb_module: H"
          return n
        | throwError "jb_module: H"
      elabCommand (← `(command| /-- 할당자 자리의 수 -/ theorem $(rid `hLit) :
        ($(id `H)).fb = $(quote fb) ∧ ($(id `H)).ta = $(quote ta) ∧ ($(id `H)).lo = $(quote lo) := ⟨rfl, rfl, rfl⟩))
  let mut alts : Array (Name × Nat) := #[]
  for nm in names do
    let some (_, k) := exs.find? (·.1 == nm) | throwError "jb_module: export {nm}가 바이너리에 없다"
    let thm := Name.mkSimple s!"{nm}_ok"
    alts := alts.push (thm, k)
    if (← getEnv).contains (nsN ++ thm) then continue
    let some (fnm, _) := fnames.find? (·.2 == k) | throwError "jb_module: {nm}의 함수"
    let c := id (.mkSimple s!"c_{fnm}")
    unless (← getEnv).contains c.getId do throwError "jb_module: {nm}의 계약({c})이 없다"
    let lits ← if hasH then `(tactic| have ⟨_, _, _⟩ := $(id `hLit)) else `(tactic| skip)
    let I := mkIdent `I
    elabCommand (← `(command|
      theorem $(rid thm) ($I : Impl) : ExportOk $I $M $seq $J $(quote nm) $(quote k) (($(id (`Asm ++ `tys))).getD $(quote k) ([], [])).1 := by
        $lits:tactic
        jb_export $c))
  unless (← getEnv).contains (nsN ++ `init_ok) do
    let I := mkIdent `I
    let tac ← if hasH then `(tactic| jb_boot $(id `H) $(id `G) $M $seq) else `(tactic| jb_boot0 $M $seq)
    elabCommand (← `(command|
      open $(id `Asm):ident in
      theorem $(rid `init_ok) ($I : Impl) : $J ($seq).init (bootS $M) := by
        useI $I, noHost
        $tac:tactic))
  let I := mkIdent `I
  let mut dis ← `(forall_names_nil)
  for (thm, k) in alts.reverse do
    dis ← `(forall_names_cons ⟨$(quote k), _, _, by kernel_rfl, rfl, $(id thm) $I⟩ $dis)
  let A := fun (n : Name) => id (`Asm ++ n)
  elabCommand (← `(command|
    noncomputable def $(rid `proof) ($I : Impl) : ModProof $I $M $seq where
      tys := $(A `tys)
      J := $J
      inst := $(A `inst)
      code := $(A `code)
      bootOk := $(A `bootOk)
      tysOk := $(A `tysOk)
      startWf := by rw [show startInstrs (startOf $M) = [] from rfl]; simp [WfL]
      start := start_none rfl ($(id `init_ok) $I)
      exports := $dis
      access := fun _ _ _ _ _ _ _ h _ => h.elim))
  elabCommand (← `(command|
    /-- **최종 정리** -/
    theorem $(rid `verified) : Wasm.Verified $(id (`Lock ++ `bytes)) $(id `spec) :=
      verified_of $(A `bytes_eq) $(mkIdent (nsN ++ `Asm ++ `bytes ++ `valid)) $(A `linkOk) fun I => ⟨$(id `proof) I⟩))

end Jeongbon.Tool
