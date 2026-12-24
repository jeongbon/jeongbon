import Jeongbon.Tool.FnExt
import Jeongbon.Tool.Ix
import Jeongbon.Lib.Vec
import Jeongbon.Lib.ArrInfer
import Jeongbon.Lib.Realloc
import Jeongbon.Elab.Infer
import Jeongbon.Elab.Vec
import Jeongbon.Elab.VecMem
import Jeongbon.Elab.Tab
import Jeongbon.Elab.Ref
import Jeongbon.Elab.Gc
import Jeongbon.Elab.Exn
import Jeongbon.Elab.GcObj

/-!
# 함수 하나의 계약 (무신뢰, design.md §8.12의 4)

사람은 계약만 쓴다. 시작 부분(함수 표, 번호, 부르는 함수의 계약, 할당자의 사실)은 모두 명령이 만든다.

- `jb_fn <Ns>.Fn.<이름> (매개변수 …) [may_trap] requires P ensures Q [by 전술]`:
  `P`는 `fs m S args`를, `Q`는 `S' vs`까지 쓴다. 만들어지는 것은 `pre`, `post`, `Con`(계약), `ok`(본문의 증명).
- 표나 참조로 부르는 함수는 `calls 이름 …`으로 적는다(`<이름>/No.lean`과 `Proof.lean`을 import한다).
  사전조건에 `m.FUNCS[Fn.<이름>.no]? = some b`를 두면 주소 `b`의 계약을 엔진이 안다.
- 예외를 던질 수 있는 함수는 `ensures Q throws E`로 적는다. `E`는 `S args S' x`를 쓰며 `x`는 던져진 예외 인스턴스의 주소다
  (`S'.EXNS[x]? = some ⟨태그 주소, 값들⟩`).
- `jb_lib <Ns>.Fn.<이름>`: 코드가 라이브러리 정리(`@[jb_recipe]`)와 같으면 계약과 증명을 그대로 만든다.
- `#jb_link <Ns>`(`Tool/Link.lean`): 실제 번호로 이은 `c_<이름>`을 만든다.
-/

namespace Jeongbon.Tool
open Lean Elab Command Meta Term Tactic
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib Jeongbon.Logic

/-- 주소 `a`의 함수 -/
structure IsFn (fs : List funcinst) (m : moduleinst) (a : addr) (x : idx) (ts : List valtype) (body : List instr)
    (t1 t2 : List valtype) (ds : List (Option val)) : Prop where
  ex : ∃ fi, fs[a]? = some fi ∧ fi.MODULE = m ∧ FnFacts fi x ts body t1 t2 ds

/-- 본문의 지역 번호 `j`가 가리키는 함수의 주소가 `a` -/
structure IsCallee (ι : Ix) (fs : List funcinst) (m : moduleinst) (j : Nat) (a : addr) : Prop where
  ex : ∃ k fi, ι.f j = .«%» k ∧ k < 2 ^ 32 ∧ m.FUNCS[k]? = some a ∧ fs[a]? = some fi

theorem IsFn.of {S : store} {fs : List funcinst} {m : moduleinst} {a : addr} {x : idx} {ts : List valtype} {body : List instr}
    {t1 t2 : List valtype} {ds : List (Option val)} (hS : S.FUNCS = fs)
    (h : ∃ fi, S.FUNCS[a]? = some fi ∧ fi.MODULE = m ∧ FnFacts fi x ts body t1 t2 ds) : IsFn fs m a x ts body t1 t2 ds :=
  ⟨hS ▸ h⟩

theorem IsCallee.of {S : store} {ι : Ix} {fs : List funcinst} {m : moduleinst} {j k : Nat} {a : addr} {P : funcinst → Prop}
    (hS : S.FUNCS = fs) (h : ∃ fi, S.FUNCS[a]? = some fi ∧ P fi) (h1 : ι.f j = .«%» k) (h2 : k < 2 ^ 32)
    (h3 : m.FUNCS[k]? = some a) : IsCallee ι fs m j a := by
  obtain ⟨fi, h, -⟩ := h; exact ⟨k, fi, h1, h2, h3, hS ▸ h⟩

/-- 모듈의 `k`번 함수의 주소가 `a` (표나 참조로 부르는 함수) -/
structure IsNo (fs : List funcinst) (m : moduleinst) (k : Nat) (a : addr) : Prop where
  ex : ∃ fi, k < 2 ^ 32 ∧ m.FUNCS[k]? = some a ∧ fs[a]? = some fi

theorem IsNo.of {S : store} {fs : List funcinst} {m : moduleinst} {k : Nat} {a : addr} {P : funcinst → Prop}
    (hS : S.FUNCS = fs) (h : ∃ fi, S.FUNCS[a]? = some fi ∧ P fi) (h2 : k < 2 ^ 32)
    (h3 : m.FUNCS[k]? = some a) : IsNo fs m k a := by
  obtain ⟨fi, h, -⟩ := h; exact ⟨fi, h2, h3, hS ▸ h⟩

theorem fun_eq {o : Option addr} {a b : addr} (h : o = some a) (h' : o = some b) : b = a := by
  rw [h] at h'; exact (Option.some.inj h').symm

unsafe def evalSigImp (n : Name) : CommandElabM Sig := do
  let some _ := (← getEnv).find? n | throwError "{n}가 없다: 본문 모듈(Body.lean)을 import했는가?"
  ofExcept <| (← getEnv).evalConstCheck Sig (← getOptions) ``Sig n
@[implemented_by evalSigImp] opaque evalSig (n : Name) : CommandElabM Sig

/-! ## 시작 전술 -/

macro_rules
  | `(tactic| wpe_hook) => `(tactic| ((with_reducible show Reg _ _ _ _); first
      | exact Or.inl (by omega)
      | exact Or.inr (Or.inl (by omega))
      | exact Or.inr (Or.inr (Or.inl (by omega)))))

/-- 가정의 ∧·∃를 모두 헤친다 -/
elab "jb_split" : tactic => do
  replaceMainGoal (← Jeongbon.Elab.splitJoins (← getMainGoal) (joins := false))

/-- 함수 표에서 이 함수를 찾는다 -/
macro "jb_funcs" h:ident fa:ident : tactic => `(tactic| (
  (try simp only [wpe_unfold] at $h:ident)
  jb_split
  first
    | exact get_funcs' (by with_reducible assumption) $fa
    | exact get_funcs (by with_reducible assumption) $fa))

/-- 정적 자료의 주소일 수 있는 수 (첫 페이지의 앞 1 KiB는 비워 두고, 64 MiB를 넘는 정적 자료는 없다고 본다) -/
def isStaticNum (n : Nat) : Bool := 1024 ≤ n && n < 2 ^ 26

/-- 식이나 그 식이 쓰는 (정본 밖) 정의에 정적 주소일 수 있는 수가 나오는가. 나오지 않으면 할당자 자리의 수를 증명에 들이지 않는다:
그러면 증명이 주소와 무관해져 자리가 다른 모듈에서도 그대로 쓰인다 (`jb_use`). -/
partial def staticNum (env : Environment) (e : Expr) : StateM NameSet Bool := do
  if let some _ := e.find? fun | .lit (.natVal n) => isStaticNum n | _ => false then return true
  for c in e.getUsedConstants do
    if (← get).contains c then continue
    modify (·.insert c)
    if c.getString! == "H" then continue
    if let some i := env.getModuleIdxFor? c then
      if [`Jeongbon, `Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot then continue
    if let some (.defnInfo v) := env.find? c then
      if ← staticNum env v.value then return true
  return false

/-- 사전조건을 헤치고, 인자를 대입하고, `World`마다 할당자의 사실을 편다 -/
elab "jb_open" args:ident : tactic => do
  evalTactic (← `(tactic| jb_split))
  withMainContext do
    let a ← getFVarId args
    for d in ← getLCtx do
      if let some (_, l, _) := (← instantiateMVars d.type).eq? then
        if l == mkFVar a then
          let (_, g) ← substCore (← getMainGoal) d.fvarId (symm := false) (tryToSkip := true)
          replaceMainGoal [g]
          break
  -- 참조 인자가 무엇을 가리키는지 적은 등식은 그대로 대입한다
  let mut more := true
  while more do
    more := false
    let next? ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if let some (α, l, _) := (← instantiateMVars d.type).eq? then
          if l.isFVar && α.isConstOf ``ref then
            if let some r ← (try some <$> substCore (← getMainGoal) d.fvarId (symm := false) (tryToSkip := true) catch _ => pure none) then
              return some r.2
      return none
    if let some g := next? then
      replaceMainGoal [g]
      more := true
  withMainContext do
    let mut hs : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.isAppOf ``Jeongbon.Lib.World do continue
      let hw ← Term.exprToSyntax (mkFVar d.fvarId)
      evalTactic (← `(tactic| (have := World.lo $hw; have := World.cap $hw; have := World.mem $hw; have := World.glob $hw; have := World.funcs $hw)))
      for x in t.getAppArgs do
        if (← whnfR (← inferType x)).isConstOf ``HL && !hs.contains x then hs := hs.push x
    let addr := hs.any fun h => h.isConst
    let mut seen : NameSet := {}
    let mut num := false
    if addr then
      let mut es := #[← instantiateMVars (← (← getMainGoal).getType)]
      for d in ← getLCtx do
        unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
      for e in es do
        let (b, s') := (staticNum (← getEnv) e).run seen
        seen := s'; num := num || b
    for H in hs do
      let hh ← Term.exprToSyntax H
      evalTactic (← `(tactic| (have := HL.h1 $hh; have := HL.h2 $hh)))
      unless num do continue
      for p in [``HL.fb, ``HL.ta, ``HL.lo] do
        let e ← mkAppM p #[H]
        if let some n := (← whnf e).rawNatLit? <|> (← whnf e).nat? then
          let e ← Term.exprToSyntax e
          evalTactic (← `(tactic| (have : $e = $(quote n) := rfl)))

/-- 라이브러리 정리를 이 함수에 쓴다 -/
elab "jb_apply" thm:ident : tactic => withMainContext do
  let g ← getMainGoal
  let c ← mkConstWithFreshMVarLevels thm.getId
  let ty ← inferType c
  let (ms, bis, concl) ← forallMetaTelescope ty
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit then m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m)))
  unless ← isDefEq concl (← g.getType) do throwError "jb_apply: 결론이 다름\n{concl}"
  let names ← forallTelescope ty fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let lctx ← getLCtx
  for (m, n) in ms.zip names do
    let h := match n with
      | `hfa => `_hfa | `hmod => `_hmod | `hF => `_hF | _ => .anonymous
    if let some d := lctx.findFromUserName? h then
      unless ← isDefEq (← inferType m) d.type do throwError "jb_apply: {n}의 꼴이 다름\n{← inferType m}\n{d.type}"
      m.mvarId!.assign (mkFVar d.fvarId)
  g.assign (mkAppN c ms)
  for (m, n) in ms.zip names do
    if ← m.mvarId!.isAssigned then continue
    if ← isProp (← inferType m) then
      setGoals [m.mvarId!]
      try evalTactic (← `(tactic| first
        | with_reducible assumption
        | rfl
        | decide
        | omega
        | exact $(mkIdent `_hd)
        | exact Or.inr $(mkIdent `_hd)
        | exact Or.imp_left (fun h => by omega) $(mkIdent `_hd)
        | assumption))
      catch _ => throwError "jb_apply: {n}을 닫지 못함: {← instantiateMVars (← inferType m)}"
  setGoals []

/-! ## 루프 힌트

`jb_loop k [바깥 변수 …] (변수 : 타입) … locals [지역 변수의 값 …] invariant 불변식 decreasing 감소량`: 루프 `k`의 머리에서의 상태.
첫 변수가 `store`이면 메모리도 바뀌는 루프이고, 아니면 메모리는 처음(`S`) 그대로다. 지역 변수의 값은 `val`이다.
안쪽 루프의 힌트가 바깥 루프의 값에 기대면 그 변수(`Nat`)를 대괄호 안에 적는다. -/

syntax (name := jbLoop) "jb_loop " num (" [" ident* "]")? (ppSpace bracketedBinder)+ ppLine &"locals " term ppLine "invariant " term ppLine "decreasing " term : tactic

elab_rules : tactic
  | `(tactic| jb_loop $k:num $[[ $os* ]]? $bs* locals $ls invariant $p decreasing $mu) => withMainContext do
    let os := os.getD #[]
    let nat := Lean.mkConst ``Nat
    let g ← getMainGoal
    let ty ← withLocalDeclsD (os.map fun o => (o.getId, fun _ => pure nat)) fun ofs => do
      let c ← Term.elabBinders bs fun xs => do
        let tys ← xs.mapM fun x => inferType x
        let store := Lean.mkConst ``store
        let mem ← if tys[0]? == some store then pure xs[0]! else Term.elabTermEnsuringType (mkIdent `S) store
        let lsv ← Term.elabTermEnsuringType ls (mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``val))
        Term.synthesizeSyntheticMVarsNoPostponing
        let some es ← Jeongbon.Elab.listElems (← instantiateMVars lsv) | throwErrorAt ls "지역 변수 값의 목록을 그대로 적는다"
        let vt := Lean.mkConst ``val
        let lcs ← mkListLit (mkApp (Lean.mkConst ``Option [0]) vt) (← es.mapM fun e => mkAppM ``Option.some #[e])
        let md ← Term.elabTermEnsuringType (mkIdent `m) (Lean.mkConst ``moduleinst)
        let z ← mkAppM ``state.«%;%» #[mem, mkApp2 (Lean.mkConst ``frame.mk) lcs md]
        let iv ← Term.elabTermEnsuringType p (mkSort 0)
        let me ← Term.elabTermEnsuringType mu nat
        Term.synthesizeSyntheticMVarsNoPostponing
        -- 변수들을 튜플 하나의 성분으로
        let mut α := tys.back!
        for t in tys.pop.reverse do α := mkApp2 (Lean.mkConst ``Prod [0, 0]) t α
        let α' := α
        let mk (e : Expr) : MetaM Expr := do
          let e ← instantiateMVars e
          withLocalDeclD `x α' fun x => do
            let mut prj := #[]
            let mut cur := x
            for i in [0:xs.size] do
              if i + 1 == xs.size then prj := prj.push cur
              else
                prj := prj.push (← mkAppM ``Prod.fst #[cur])
                cur ← mkAppM ``Prod.snd #[cur]
            mkLambdaFVars #[x] (e.replaceFVars xs prj)
        mkAppM ``Cut.mk #[← mk z, ← mk iv, ← mk me]
      mkForallFVars ofs (← mkAppM ``Hint #[mkNatLit k.getNat, c])
    let pf ← forallTelescope ty fun ofs t => do
      mkLambdaFVars ofs (← mkAppOptM ``Hint.mk (t.getAppArgs.map some))
    let (_, g') ← (← g.assert (← mkFreshUserName `_hint) ty pf).intro1P
    replaceMainGoal [g']

/-! ## 명령의 공통 부분 -/

/-- 이름공간 `<Ns>.Fn.<이름>`의 `<Ns>` -/
def nsOf (x : Name) : Name := x.getPrefix.getPrefix

/-- 구현 매개변수 선언 -/
def implVars : CommandElabM (TSyntax `command) :=
  `(variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
    [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»])

def binderNames (bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) : CommandElabM (Array Ident) := do
  let mut out := #[]
  for b in bs do
    match b with
    | `(bracketedBinder| ($xs* : $_)) => for x in xs do out := out.push ⟨x.raw⟩
    | _ => throwErrorAt b "(이름 … : 타입) 꼴로 쓴다"
  return out

/-- 본문에 꼬리 호출이 있는가 -/
def hasTail (x : Name) : CommandElabM Bool := do
  let some (.defnInfo d) := (← getEnv).find? (x ++ `body) | return false
  return (d.value.find? fun e => e.isConstOf ``instr.RETURN_CALL || e.isConstOf ``instr.RETURN_CALL_REF ||
    e.isConstOf ``instr.RETURN_CALL_INDIRECT).isSome

/-- `ok`의 가정: 번호, 깊이, 함수, 부르는 함수의 계약. 그리고 그 가정을 푸는 첫 전술들. -/
def mkOk (x : Name) (trap : Bool) (links : List Name) (mkBody : Array Ident → Array (TSyntax `tactic) → CommandElabM (TSyntaxArray `tactic)) :
    CommandElabM (TSyntax `command × ConInfo) := do
  let sig ← evalSig (x ++ `sig)
  let env ← getEnv
  let ns := nsOf x
  let tail ← hasTail x
  let ι := mkIdent `ι
  let fs := mkIdent `fs; let m := mkIdent `m; let T := mkIdent `T; let d := mkIdent `d
  let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  let mut eqs : Array Ident := #[]
  for (sp, ks) in sig.nums do
    for (k, j) in ks.zipIdx do
      let h := mkIdent (.mkSimple s!"_h{sp}{j}")
      let p := mkIdent (`Jeongbon.Tool.Ix ++ .mkSimple sp)
      let v ← if k == 0 && (sp == "mem" || sp == "g") then `(x0) else `(.«%» $(quote k))
      bs := bs.push (← `(bracketedBinder| ($h : $p $ι $(quote j) = $v)))
      eqs := eqs.push h
  let nums := eqs.size
  let mut infos : List (Name × Bool) := []
  let mut height := 0
  let mut cbs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  let mut pre : Array (TSyntax `tactic) := #[]
  for ((nm, kn, kr), j) in sig.callees.zipIdx do
    let y := ns ++ `Fn ++ .mkSimple nm
    let a := mkIdent (.mkSimple s!"a{j}")
    let hc := mkIdent (.mkSimple s!"_c{j}")
    let C := mkIdent (.mkSimple s!"C{j}")
    let hf := mkIdent (.mkSimple s!"_hf{j}")
    let k := mkIdent (.mkSimple s!"k{j}")
    cbs := cbs.push (← `(bracketedBinder| ($hc : IsCallee $ι $fs $m $(quote j) $a)))
    if tail then cbs := cbs.push (← `(bracketedBinder| ($(mkIdent (.mkSimple s!"_ar{j}")) : Arity $fs $a $(quote kn))))
    pre := pre.push (← `(tactic| obtain ⟨$k, _, $hf, _, _, _⟩ := $hc))
    eqs := eqs.push hf
    let use := match conOf? env y with
      | some c => !c.trap || trap
      | none => false
    infos := infos ++ [(y, use)]
    if use then
      let some c := conOf? env y | unreachable!
      height := max height c.height
      let con := mkIdent (`_root_ ++ y ++ `Con)
      cbs := cbs.push (← `(bracketedBinder| ($C : $con $fs $m $T ($d - 1) $a)))
      pre := pre.push (← `(tactic| unfold $(mkIdent (y ++ `Con)) at $C:ident))
    else
      -- 계약이 없는 함수는 부르지 않음을 보여야 한다
      pre := pre.push (← `(tactic| have $C : Contract (Ft $T ($d - 1)) $a $(quote kn) $(quote kr) (fun _ _ => False)
        (fun _ _ _ _ => False) := fun _ _ _ h => h.elim))
  let mut same : Array (TSyntax `tactic) := #[]
  for (y, i) in links.zipIdx do
    let j := sig.callees.length + i
    let a := mkIdent (.mkSimple s!"a{j}")
    let hc := mkIdent (.mkSimple s!"_c{j}")
    let C := mkIdent (.mkSimple s!"C{j}")
    let hf := mkIdent (.mkSimple s!"_hf{j}")
    let some c := conOf? env y | throwError "calls: {y}의 계약이 없다 (Proof.lean을 import했는가?)"
    unless !c.trap || trap do throwError "calls: {y}는 trap할 수 있으므로 may_trap이 필요하다"
    height := max height c.height
    cbs := cbs.push (← `(bracketedBinder| ($hc : IsNo $fs $m $(mkIdent (y ++ `no)) $a)))
    if tail then
      let sy ← evalSig (y ++ `sig)
      cbs := cbs.push (← `(bracketedBinder| ($(mkIdent (.mkSimple s!"_ar{j}")) : Arity $fs $a $(quote sy.params.length))))
    cbs := cbs.push (← `(bracketedBinder| ($C : $(mkIdent (`_root_ ++ y ++ `Con)) $fs $m $T ($d - 1) $a)))
    pre := pre.push (← `(tactic| obtain ⟨_, _, $hf, _⟩ := $hc))
    pre := pre.push (← `(tactic| unfold $(mkIdent (y ++ `Con)) at $C:ident))
    same := same.push (← `(tactic| (try (have _e := fun_eq $hf (by with_reducible assumption); subst _e))))
  let nCal := sig.callees.length + links.length
  let K := height + 1
  let hd ← if trap then `(bracketedBinder| ($(mkIdent `_hd) : $T))
    else `(bracketedBinder| ($(mkIdent `_hd) : $(quote K) ≤ $d ∨ $T))
  let a := mkIdent `a
  let i := fun (n : Name) => mkIdent (`_root_ ++ x ++ n)
  let body ← mkBody eqs same
  let hF := mkIdent `_hF
  let thm ← `(command|
    set_option maxHeartbeats 0 in
    set_option linter.unusedVariables false in
    theorem $(i `ok):ident ($ι : Ix) $bs* {$fs : List funcinst} {$m : moduleinst} {$T : Prop} {$d : Nat} {$a : addr}
      {$((Array.range nCal).map fun j => mkIdent (.mkSimple s!"a{j}"))* : addr} $hd
      ($hF : IsFn $fs $m $a ($(i `ty) $ι) $(i `sig).extra ($(i `body) $ι) $(i `sig).params $(i `sig).results $(i `sig).defaults)
      $cbs* : $(i `Con) $fs $m $T $d $a := by
      obtain ⟨$(mkIdent `fi), $(mkIdent `_hfa), $(mkIdent `_hmod), $hF⟩ := $hF
      dsimp only [$(mkIdent (x ++ `sig)):ident] at $hF:ident
      $[$pre]*
      $[$body]*)
  let thm ← if nCal == 0 then
      `(command|
    set_option maxHeartbeats 0 in
    set_option linter.unusedVariables false in
    theorem $(i `ok):ident ($ι : Ix) $bs* {$fs : List funcinst} {$m : moduleinst} {$T : Prop} {$d : Nat} {$a : addr} $hd
      ($hF : IsFn $fs $m $a ($(i `ty) $ι) $(i `sig).extra ($(i `body) $ι) $(i `sig).params $(i `sig).results $(i `sig).defaults)
      : $(i `Con) $fs $m $T $d $a := by
      obtain ⟨$(mkIdent `fi), $(mkIdent `_hfa), $(mkIdent `_hmod), $hF⟩ := $hF
      dsimp only [$(mkIdent (x ++ `sig)):ident] at $hF:ident
      $[$body]*)
    else pure thm
  return (thm, { name := x, trap, height := K, nums, callees := infos, links, tail })

/-- 정리가 오류 없이 섰을 때만 등록한다 -/
def register (x : Name) (info : ConInfo) : CommandElabM Unit := do
  if (← getEnv).contains (x ++ `ok) then modifyEnv (conExt.addEntry · info)

/-! ## `jb_fn` -/

syntax (name := jbFn) "jb_fn " ident (ppSpace bracketedBinder)*  (&" may_trap")? (&" calls" (ppSpace colGt ident)+)? ppLine
  "requires " term ppLine "ensures " term (ppLine "throws " term)? (ppLine "by " tacticSeq)? : command

/-- 전제가 `False`이거나 `False ∧ …`인가 -/
partial def headFalse (s : Syntax) : Bool :=
  if s.isIdent then s.getId == `False
  else match s with
    | `(($t:term)) => headFalse t
    | `($a:term ∧ $_) => headFalse a
    | _ => false

elab_rules : command
  | `(jbFn| jb_fn $x:ident $bs* $[may_trap%$t]? $[calls $ls*]? requires $p ensures $q $[throws $e?]? $[by $tac?]?) => do
    let n := x.getId
    let trap := t.isSome
    let links := ((ls.getD #[]).map fun l => nsOf n ++ `Fn ++ l.getId).toList
    let sig ← evalSig (n ++ `sig)
    let xs ← binderNames bs
    let i := fun (k : Name) => mkIdentFrom x (`_root_ ++ n ++ k)
    let fs := mkIdent `fs; let m := mkIdent `m; let S := mkIdent `S; let args := mkIdent `args
    let S' := mkIdent `S'; let vs := mkIdent `vs
    elabCommand (← `(command| set_option linter.unusedVariables false in
      @[wpe_unfold] def $(i `pre) ($fs : List funcinst) ($m : moduleinst) $bs* ($S : store) ($args : List val) : Prop := $p))
    elabCommand (← `(command| set_option linter.unusedVariables false in
      @[wpe_unfold] def $(i `post) ($fs : List funcinst) ($m : moduleinst) $bs* ($S : store) ($args : List val)
        ($S' : store) ($vs : List val) : Prop := $q))
    if let some e := e? then
      elabCommand (← `(command| set_option linter.unusedVariables false in
        @[wpe_unfold] def $(i `thr) ($fs : List funcinst) ($m : moduleinst) $bs* ($S : store) ($args : List val)
          ($S' : store) ($(mkIdent `x) : addr) : Prop := $e))
    let tail ← hasTail n
    withScope id do
    elabCommand (← `(command| section))
    elabCommand (← implVars)
    let con ← if e?.isSome then `(ContractX (Ft T d) a $(quote sig.params.length) $(quote sig.results.length)
        ($(i `pre) $fs $m $xs*) ($(i `post) $fs $m $xs*) ($(i `thr) $fs $m $xs*))
      else `(Contract (Ft T d) a $(quote sig.params.length) $(quote sig.results.length)
        ($(i `pre) $fs $m $xs*) ($(i `post) $fs $m $xs*))
    let con ← if bs.isEmpty then pure con else `(∀ $bs*, $con)
    elabCommand (← `(command| def $(i `Con) ($fs : List funcinst) ($m : moduleinst) (T : Prop) (d : Nat) (a : addr) : Prop := $con))
    let hpre := mkIdent `_hpre
    let hmod := mkIdent `_hmod; let hd := mkIdent `_hd
    let (thm, info) ← mkOk n trap links fun eqs same => do
      let intr ← if xs.isEmpty then `(tactic| skip) else `(tactic| intro $[$xs]*)
      let hd ← if trap then `(Or.inr $hd) else `(Or.imp_left (fun h => Nat.le_trans (by decide) h) $hd)
      let user ← match tac? with
        | some t => `(tactic| ($t))
        | none => `(tactic| wpe_run)
      -- `requires False …`: 불리지 않는 함수 (패닉 등)
      if tac?.isNone && headFalse p then
        return #[← `(tactic| unfold $(i `Con)), intr,
          ← `(tactic| refine $(mkCIdent (if e?.isSome then ``contractX_of_body else if tail then ``contract_of_body_t else ``contract_of_body')) $(mkIdent `_hF) rfl rfl $hd (fun S args _h => by first | (simp only [wpe_unfold, false_and] at _h; done) | exact False.elim _h) ?_),
          ← `(tactic| intro $S $args $hpre $(mkIdent `hz)),
          ← `(tactic| first | (simp only [wpe_unfold, false_and] at $hpre:ident; done) | (simp only [wpe_unfold, false_and] at $hpre:ident; exact False.elim $hpre))]
      return #[← `(tactic| unfold $(i `Con)), intr,
        ← `(tactic| refine $(mkCIdent (if e?.isSome then ``contractX_of_body else if tail then ``contract_of_body_t else ``contract_of_body')) $(mkIdent `_hF) rfl rfl $hd (fun S args _h => by jb_funcs _h $(mkIdent `_hfa)) ?_),
        ← `(tactic| intro $S $args $hpre $(mkIdent `hz)),
        ← `(tactic| (try simp only [wpe_unfold] at $hpre:ident)),
        ← `(tactic| jb_open $args),
        ← `(tactic| unfold callFrame $(mkIdent (n ++ `body)) $(mkIdent (n ++ `post)) at *),
        ← (if e?.isSome then `(tactic| (try unfold $(mkIdent (n ++ `thr)) at *)) else `(tactic| skip)),
        ← `(tactic| (try unfold i32c at *)),
        ← `(tactic| simp only [$hmod:ident] at *),
        ← `(tactic| (try simp only [wpe_unfold] at *)),
        ← `(tactic| (try simp only [$[$eqs:ident],*] at *)),
        ← `(tactic| (try clear $hmod)), ← `(tactic| (try clear $[$eqs]*))] ++ same ++ #[user]
    elabCommand thm
    elabCommand (← `(command| end))
    register n info

/-! ## `jb_lib` -/

/-- 코드가 맞는 라이브러리 정리를 찾아 `k`를 그 정리와, 채운 결론과 남은 매개변수로 부른다.
`known`: 결론의 `T d a fs m H`. -/
def matchRecipe (rname : Name)
    (known : List (Name × Expr)) (code ts ds t1 t2 : Expr) : MetaM (Option (Expr × Bool × Array (Name × Expr))) := do
  let c ← mkConstWithFreshMVarLevels rname
  let ty ← inferType c
  let (ms, bis, concl) ← forallMetaTelescope ty
  let names ← forallTelescope ty fun xs _ => xs.mapM (·.fvarId!.getUserName)
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit then
      let some i ← synthInstance? (← instantiateMVars (← inferType m)) | return none
      m.mvarId!.assign i
  let mut trap := false
  for (m, n) in ms.zip names do
    if let some (_, e) := known.find? (·.1 == n) then
      if ← isDefEq (← inferType m) (← inferType e) then m.mvarId!.assign e
  for m in ms do
    let t ← instantiateMVars (← inferType m)
    if t.isAppOfArity ``FnFacts 7 then
      let a := t.getAppArgs
      unless ← isDefEq a[4]! t1 do return none
      unless ← isDefEq a[5]! t2 do return none
      unless ← isDefEq a[2]! ts do return none
      unless ← isDefEq a[6]! ds do return none
      unless ← isDefEq a[3]! code do return none
    if let some (_, l, r) := t.eq? then
      if l.isAppOfArity ``List.length 2 then
        unless ← isDefEq l r do return none
    if let some (_, T) := known.find? (·.1 == `T) then if t == T then trap := true
  -- 남은 매개변수: 결론에 나오는 것만
  let concl ← instantiateMVars concl
  let mut ps := #[]
  for (m, n) in ms.zip names do
    if ← m.mvarId!.isAssigned then continue
    if (concl.find? (· == m)).isSome then ps := ps.push (n, m)
  return some (concl, trap, ps)

/-- 구현 매개변수를 지역 인스턴스로 두고 -/
def withImpls {α} (k : Array Expr → MetaM α) : MetaM α := do
  forallBoundedTelescope (← getConstInfo ``Contract).type (some 13) fun is _ => k is

def allRecipes : CoreM (Array Name) := labelled `jb_recipe

/-- 함수의 코드에 맞는 라이브러리 정리로 `Con`을 만든다. 없으면 none -/
def libCon? (x : Name) (sig : Sig) : CommandElabM (Option (Name × Bool)) := liftTermElabM do
  let ns := nsOf x
  let env ← getEnv
  let u := fun (n : Nat) => mkApp2 (mkConst ``uN.«%») (mkNatLit 32) (mkNatLit n)
  let mut H? := none
  if env.contains (ns ++ `H) then H? := some (Lean.mkConst (ns ++ `H))
  let code := mkApp (mkConst (x ++ `body)) (← do
    let sp := fun (s : String) => do
      let ks := ((sig.nums.find? (·.1 == s)).map (·.2)).getD []
      mkLambdaFVars #[] (← mkSp ks)
    let _ := u
    mkAppM ``Ix.mk #[← mkF, ← sp "g", ← sp "t", ← sp "tab", ← sp "mem", ← sp "elem", ← sp "data", ← sp "tag"])
  let code ← unfoldDefinition code
  let code ← Core.betaReduce code
  let fld := fun (f : Name) => whnfR (mkApp (mkConst f) (mkConst (x ++ `sig)))
  let red := fun (e : Expr) => do let e ← unfoldDefinition? e; return e.getD (← whnf (mkConst ``True))
  let _ := red
  let get := fun (f : Name) => do whnf (← fld f)
  let ts ← get ``Sig.extra; let ds ← get ``Sig.defaults; let t1 ← get ``Sig.params; let t2 ← get ``Sig.results
  withImpls fun is => do
    withLocalDeclD `fs (mkApp (mkConst ``List [0]) (mkConst ``funcinst)) fun fs =>
    withLocalDeclD `m (mkConst ``moduleinst) fun m =>
    withLocalDeclD `T (mkSort 0) fun T =>
    withLocalDeclD `d (mkConst ``Nat) fun d =>
    withLocalDeclD `a (mkConst ``addr) fun a => do
      let known := [(`fs, fs), (`m, m), (`T, T), (`d, d), (`a, a)] ++ (match H? with | some H => [(`H, H)] | none => [])
      for r in ← allRecipes do
        let saved ← saveState
        if let some (concl, trap, ps) ← matchRecipe r known code ts ds t1 t2 then
          -- 남은 자리를 변수로
          let rec go (l : List (Name × Expr)) (fvs : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
            match l with
            | [] => k fvs
            | (n, p) :: l =>
              withLocalDeclD n (← instantiateMVars (← inferType p)) fun v => do
                p.mvarId!.assign v
                go l (fvs.push v) k
          let body ← go ps.toList #[] fun vs => do mkForallFVars vs (← instantiateMVars concl)
          let val ← mkLambdaFVars (is ++ #[fs, m, T, d, a]) body
          let val ← instantiateMVars val
          if val.hasMVar then restoreState saved; continue
          let ty ← inferType val
          addDecl (.defnDecl { name := x ++ `Con, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe })
          return some (r, trap)
        restoreState saved
      return none
where
  mkF : MetaM Expr := do
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      mkLambdaFVars #[j] (← mkAppOptM ``uN.«%» #[some (mkNatLit 32), some (← mkAppM ``Nat.add #[mkNatLit 1000000, j])])
  mkSp (ks : List Nat) : MetaM Expr := do
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      mkLambdaFVars #[j] (← mkAppOptM ``uN.«%» #[some (mkNatLit 32), some (← mkAppM ``List.getD #[toExpr ks, j, mkNatLit 0])])

elab "jb_lib " x:ident : command => do
  let n := x.getId
  let sig ← evalSig (n ++ `sig)
  let some (r, trap) ← libCon? n sig | throwErrorAt x "맞는 라이브러리 정리가 없다"
  elabCommand (← `(command| section))
  elabCommand (← implVars)
  let hF := mkIdent `_hF
  let (thm, info) ← mkOk n trap [] fun eqs _ => do
    return #[← `(tactic| unfold $(mkIdent (n ++ `Con))), ← `(tactic| intros),
      ← `(tactic| unfold $(mkIdent (n ++ `body)) at $hF:ident),
      ← `(tactic| (try simp only [$[$eqs:ident],*] at $hF:ident)),
      ← `(tactic| jb_apply $(mkIdent r))]
  elabCommand thm
  elabCommand (← `(command| end))
  register n info

attribute [jb_recipe] alloc_ok dealloc_ok unreachable_ok panicCall0_ok panicCall2_ok handleError_ok finish_ok amort_ok growOne_ok growOneSt_ok realloc_ok

end Jeongbon.Tool
