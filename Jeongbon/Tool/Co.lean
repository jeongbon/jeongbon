import Jeongbon.Tool.Io
import Jeongbon.Assemble.ReactX
import Jeongbon.Assemble.ReactNA

/-!
# 상태와 import가 있는 성분의 코어 함수 (무신뢰, design.md 8.12.1)

`jb_io`의 짝이다. 바깥이 `HostT` 하나가 아니라 표준 불변식(`stdS`)의 호스트라는 것만 다르다.

사람이 두는 것 (`<Ns>` 안):
- `prog : RSpec`(명세), `Gh : Type`(기다리는 호출마다의 메모), `Inv : moduleinst → CW prog (WT Gh) → store → Prop`(쉬는 동안의 불변식),
  `Kt : List funcinst → moduleinst → Contracts`(바깥을 부르지 않는 코어 export들의 계약).
- `jb_co <Ns>.Fn.<이름> (매개변수 …) requires P ensures Q by 전술`: `P`는 `fs m T r W S args`를, `Q`는 `r' W' S' vs`까지 쓴다.
  `r`은 이 호출의 상태, `W`는 세상(명세의 상태, 핸들 그림, 기다리는 호출들)이다.

증명 안에서:
- `co_step (c_<이름> 인자 …)`: 이 성분의 함수 `call`. `co_imp c_<이름>`: import `call`. 남는 목표는 그 import의 의무(`ImpOk`)이고, 이어지는 증명은 그 안에 있다.
- `co_back`: import의 답을 받아 코드로 돌아온다. `co_end`: 함수 끝.
- `jb_co_link <Ns>`: 함수마다의 정리 `c_<이름>`과 타입 `ty_<이름>`을 실제 번호로. `co_run ty_<이름> c_<이름> 인자…`: 주소로 부르는 함수(스레드의 몸). `jb_co_module <Ns>`: `kok`, `rinv`, `init_ok`에서 `verified`까지.
-/

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Abi Jeongbon.Assemble Jeongbon.Lib
open Lean Meta Elab Tactic

theorem valtype_i32 : valtype.wf .I32 := by constructor
theorem valtype_i64 : valtype.wf .I64 := by constructor
theorem valtype_f32 : valtype.wf .F32 := by constructor
theorem valtype_f64 : valtype.wf .F64 := by constructor

macro "co_same" : tactic => `(tactic| first | rfl | assumption | (simp only [*]; done))

/-- 문맥의 `On`에서 지금의 `r W d` -/
def findOn : TacticM (Expr × Expr × Expr × Expr) := withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOf ``HW do throwError "HW 목표가 아님"
  let n := t.getAppNumArgs
  let wd := t.getArg! (n - 3)
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``On then
      let k := ty.getAppNumArgs
      if ty.getArg! (k - 1) == wd then return (ty.getArg! (k - 4), ty.getArg! (k - 3), ty.getArg! (k - 2), d.toExpr)
  throwError "지금 세상의 On이 문맥에 없다"

elab "co_step " h:ident xs:(ppSpace colGt term:max)* : tactic => do
  let (r, W, d, _) ← findOn
  withMainContext do
    let r ← Term.exprToSyntax r; let W ← Term.exprToSyntax W; let d ← Term.exprToSyntax d
    evalTactic (← `(tactic| hw_step ($h _ $r (by co_same) (by co_same) (by co_same) $W $d $xs*)))

/-- 돌아온 뒤의 증명을 import의 의무 안으로 넣는다 -/
macro "co_k" : tactic => `(tactic| (
  rintro wd1 s1 vs1 ⟨hF1, r1, W1, d1, hd1, hOn1, ht1, he1, hm1, hQ1⟩ hz1 - -
  revert hF1 hd1 hOn1 ht1 he1 hm1 hz1
  revert d1 wd1
  exact hQ1))

elab "co_imp " h:ident : tactic => do
  let (r, W, d, on) ← findOn
  withMainContext do
    let r ← Term.exprToSyntax r; let W ← Term.exprToSyntax W; let d ← Term.exprToSyntax d; let on ← Term.exprToSyntax on
    evalTactic (← `(tactic| hw_stepk (co_k) ($h _ $r (by co_same) (by co_same) (by co_same) $W $d ?_)))
    evalTactic (← `(tactic| (try refine ⟨by first | assumption | io_mem, $on, _, rfl, ?_⟩)))
    evalTactic (← `(tactic| intro hSt))
    evalTactic (← `(tactic| dsimp only [ImpOk, impCanon, uval, List.reverse_nil, List.reverse_cons, List.nil_append, List.cons_append]))

/-- 다른 `jb_co` 함수를 부른다. 남는 목표: 그 계약의 앞조건, 돌아온 뒤 (`r1 W1 s1 vs1`과 계약의 뒷조건 `hQ1`이 문맥에 있다) -/
elab "co_fn " h:ident xs:(ppSpace colGt term:max)* : tactic => do
  let (r, W, d, on) ← findOn
  withMainContext do
    let r ← Term.exprToSyntax r; let W ← Term.exprToSyntax W; let d ← Term.exprToSyntax d; let on ← Term.exprToSyntax on
    let r1 := mkIdent `r1; let W1 := mkIdent `W1; let s1 := mkIdent `s1; let vs1 := mkIdent `vs1; let hQ1 := mkIdent `hQ1
    evalTactic (← `(tactic| hw_stepkp
      ((rintro wd1 $s1:ident $vs1:ident ⟨hF1, $r1:ident, $W1:ident, d1, hd1, hOn1, ht1, he1, hm1, $hQ1:ident⟩ hz1 - -; (try dsimp only); hw_flat))
      (refine ⟨by first | assumption | io_mem, $on, ?_⟩)
      ($h _ $r (by co_same) (by co_same) (by co_same) $W $d $xs*)))

/-- 그림 둘이 같다: `hv_same [펼칠 정의, …]` -/
macro "hv_same" "[" ds:ident,* "]" : tactic => `(tactic| (
  apply hv_ext <;> (try intro k) <;> (try simp only [$[$ds:ident],*]) <;> first
    | done
    | rfl
    | (simp only [upd]; (repeat' split) <;> first | rfl | (subst_vars; first | rfl | contradiction | (simp_all; done)) | (simp_all; done))))

/-- 지금 세상을 읽기 좋은 식으로 바꾼다: `co_world W`(정의로 같을 때), `co_world W using [펼칠 정의, …]`(그림을 견주어) -/
syntax "co_world " term (" using " "[" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| co_world $w $[using [$ds,*]]?) => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some o := t.find? fun e => e.isAppOf ``On && e.getAppNumArgs ≥ 4 && !(e.getArg! (e.getAppNumArgs - 3)).hasLooseBVars && !(e.getArg! (e.getAppNumArgs - 3)).isFVar | throwError "co_world: 세상이 보이지 않는다"
  let cur := o.getArg! (o.getAppNumArgs - 3)
  let new ← Term.elabTermEnsuringType w (← inferType cur)
  Term.synthesizeSyntheticMVarsNoPostponing
  let c ← Term.exprToSyntax cur; let n ← Term.exprToSyntax (← instantiateMVars new)
  match ds with
  | none => evalTactic (← `(tactic| rw [show $c = $n from rfl]))
  | some ds =>
    let ds := ds.getElems
    evalTactic (← `(tactic| rw [show $c = $n from by simp only [$[$ds:ident],*]; congr 1; hv_same [$[$ds],*]]))

/-- import의 답을 받아 돌아온다 -/
macro "co_back" : tactic => `(tactic| (
  refine ⟨by first | exact False.elim | assumption | (intro h; simp_all; done), ?_⟩
  rintro vs1 hc1 - wd1 d1 hF1 hd1 hOn1 - - - hz1
  (first | (have e1 := carr1 hc1; subst e1) | (have e1 := carr0 hc1; subst e1) | (cases ‹∀ vs, CarriesAll _ vs → vs = _› _ hc1) | skip)
  (try dsimp only [one, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right, i32c, BLOCKED] at *)
  hw_flat))

/-- 함수 끝 -/
elab "co_end" : tactic => do
  let (r, W, d, on) ← findOn
  withMainContext do
    let r ← Term.exprToSyntax r; let W ← Term.exprToSyntax W; let d ← Term.exprToSyntax d; let on ← Term.exprToSyntax on
    evalTactic (← `(tactic| hw_end))
    evalTactic (← `(tactic| try (refine And.intro ?hF ?hG; case hF => (first | rfl | assumption | io_mem))))
    evalTactic (← `(tactic| refine Exists.intro $r (Exists.intro $W (Exists.intro $d (And.intro ?hd (And.intro $on (And.intro ?he1 (And.intro ?he2 (And.intro ?he3 ?_)))))))))
    evalTactic (← `(tactic| case hd => (first | exact id | assumption | (intro h; simp_all; done))))
    evalTactic (← `(tactic| case he1 => co_same))
    evalTactic (← `(tactic| case he2 => co_same))
    evalTactic (← `(tactic| case he3 => co_same))

/-- 목표 `CoreC …`를 코어 export의 계약으로: `co_call at_<export> c_<함수> 인자…`. 남는 목표는 사전조건과 돌아온 뒤이다.
문맥에 `I`와 `hN`이, 이름공간에 `kok`이 있어야 한다. -/
elab "co_call " a:ident c:ident xs:(ppSpace colGt term:max)* : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless t.isAppOf ``CoreC || t.isAppOf ``CoreT do throwError "co_call: CoreC 목표가 아님{indentExpr t}"
  let n := t.getAppNumArgs
  let W ← Term.exprToSyntax (t.getArg! (n - 3)); let r ← Term.exprToSyntax (t.getArg! (n - 4))
  let I := mkIdent `I; let hN := mkIdent `hN; let kok := mkIdent `kok
  evalTactic (← `(tactic| refine core_con rfl ($a $I _) (Nat.le_of_ble_eq_true rfl) (fun hs d => $c $I $hN hs.2.2 hs.1 ($kok $I $hN) $r $r rfl rfl rfl $W d $xs*) (fun hSt hA => ?pre) ?post))

/-- 주소로 부르는 함수(스레드의 몸)의 목표 `CoreT … (.inr fa) …`를 그 함수의 계약으로: `co_run ty_<함수> c_<함수> 인자…` -/
elab "co_run " a:ident c:ident xs:(ppSpace colGt term:max)* : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless t.isAppOf ``CoreT do throwError "co_run: CoreT 목표가 아님{indentExpr t}"
  let n := t.getAppNumArgs
  let W ← Term.exprToSyntax (t.getArg! (n - 3)); let r ← Term.exprToSyntax (t.getArg! (n - 4))
  let I := mkIdent `I; let hN := mkIdent `hN; let kok := mkIdent `kok
  evalTactic (← `(tactic| refine thr_con rfl ($a $I _) (Nat.le_of_ble_eq_true rfl) (fun hs d => $c $I $hN hs.2.2 hs.1 ($kok $I $hN) $r $r rfl rfl rfl $W d $xs*) (fun hSt hA => ?pre) ?post))

end Jeongbon.Assemble.React

namespace Jeongbon.Tool
open Lean Elab Command Meta Term Tactic
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib Jeongbon.Logic Jeongbon.Assemble Jeongbon.Abi Jeongbon.Assemble.React

/-- import의 짧은 이름 (`Gen.sanitize`와 같다) -/
def impName (s : String) : String :=
  let t := String.ofList (((s.splitOn ".").getLastD "").toList.map fun c => if c.isAlphanum then c else '_')
  if t.isEmpty || t.front.isDigit then "f" ++ t else t

initialize coExt : SimplePersistentEnvExtension IoInfo (Array IoInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (init := #[]) (· ++ ·) }

/-- 명세의 코어 import들: 온 이름, 코어 타입, 뜻 -/
def importsOf (prog : Ident) : CommandElabM (Array (String × Array Term × Array Term × Term)) := liftTermElabM do
  let p ← elabTerm prog none
  let l ← whnf (← mkAppM ``RSpec.imports #[p])
  let iface ← mkAppM ``RSpec.iface #[p]
  let mut l := l
  let mut out := #[]
  while l.isAppOfArity ``List.cons 3 do
    let x ← whnf (l.getArg! 1)
    let nm ← unsafe evalExpr String (mkConst ``String) (x.getArg! 2)
    let ty ← whnf (x.getArg! 3)
    let tys := fun (e : Expr) => do
      let mut e ← whnf e
      let mut out : Array Term := #[]
      while e.isAppOfArity ``List.cons 3 do
        out := out.push (← PrettyPrinter.delab (e.getArg! 1))
        e ← whnf (e.getArg! 2)
      return out
    let im ← whnf (← mkAppM ``Iface.imports #[iface, mkStrLit nm])
    unless im.isAppOfArity ``Option.some 2 do throwError "import {nm}의 뜻이 명세의 iface에 없다"
    out := out.push (nm, ← tys (ty.getArg! 2), ← tys (ty.getArg! 3), ← PrettyPrinter.delab (← whnf im.appArg!))
    l ← whnf (l.getArg! 2)
  return out

syntax (name := jbCo) "jb_co " ident (ppSpace bracketedBinder)* ppLine
  "requires " term ppLine "ensures " term ppLine "by " tacticSeq : command

elab_rules : command
  | `(jbCo| jb_co $x:ident $bs* requires $p ensures $q by $tac) => do
    let n := x.getId
    let ns := nsOf n
    let env ← getEnv
    let sig ← evalSig (n ++ `sig)
    let xs ← binderNames bs
    let i := fun (k : Name) => mkIdentFrom x (`_root_ ++ n ++ k)
    let id := fun (s : String) => mkIdent (.mkSimple s)
    unless env.contains (ns ++ `prog) do throwErrorAt x "명세 {ns}.prog가 보이지 않는다: {ns}.Spec을 import한다"
    let prog := mkIdent (ns ++ `prog)
    let fs := id "fs"; let m := id "m"; let S := id "S"; let args := id "args"; let W := id "W"
    let S' := id "S'"; let vs := id "vs"; let W' := id "W'"; let I := id "I"; let T := id "T"; let ι := id "ι"; let names := id "names"; let tys := id "tys"
    let r := id "r"; let r' := id "r'"; let r0 := id "_r0"; let dd := id "_d"; let hK := id "hK"; let wd := id "wd"; let On := id "hOn"; let hr := id "_hr"; let he := id "_he"; let hm := id "_hme"
    let Gh := mkIdent (ns ++ `Gh); let Kt := mkIdent (ns ++ `Kt)
    let inv ← if env.contains (ns ++ `cf) then `(React.Multi.Inv ($Kt $fs $m) ($(mkIdent (ns ++ `cf)) $I $fs $tys $names $m)) else `($(mkIdent (ns ++ `Inv)) $m)
    let E ← `(Env0.mk $I $prog $fs $tys $names $m)
    let host ← `(hostOf $E (stdS $E ($Kt $fs $m) $inv) (SX $E (stdS $E ($Kt $fs $m) $inv)) (CS.a $r0) ($r0).ex.canon $T)
    let a := id "a"; let d := id "d"; let hd := id "_hd"; let hF := id "_hF"; let hmod := id "_hmod"; let hz := id "hz"
    let ims ← importsOf prog
    let mut height := 0
    let mut hyps : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    let mut eqs : Array Ident := #[]
    for (sp, ks) in sig.nums do
      for (k, j) in ks.zipIdx do
        let h := id s!"_h{sp}{j}"
        let v ← if k == 0 && (sp == "mem" || sp == "g") then `(x0) else `(.«%» $(quote k))
        hyps := hyps.push (← `(bracketedBinder| ($h : $(mkIdent (`Jeongbon.Tool.Ix ++ .mkSimple sp)) $ι $(quote j) = $v)))
        eqs := eqs.push h
    let nums := eqs.size
    let insts : Array (TSyntax `term) := #[← `(($I).nd), ← `(($I).fmadd), ← `(($I).fmin), ← `(($I).fmax), ← `(($I).idot), ← `(($I).idotAdd), ← `(($I).iq15mulr),
      ← `(($I).truncU), ← `(($I).truncS), ← `(($I).swizzle), ← `(($I).laneselect), ← `(($I).rtrunc), mkIdent ``noHost]
    let mut pre : Array (TSyntax `tactic) := #[]
    let mut post : Array (TSyntax `tactic) := #[]
    for ((nm, _, _), j) in sig.callees.zipIdx do
      let y := ns ++ `Fn ++ .mkSimple nm
      let aj := id s!"a{j}"; let hc := id s!"_c{j}"; let hf := id s!"_hf{j}"
      hyps := hyps.push (← `(bracketedBinder| ($hc : IsCallee $ι $fs $m $(quote j) $aj)))
      eqs := eqs.push hf
      pre := pre.push (← `(tactic| obtain ⟨_, _, $hf, _, _, _⟩ := $hc))
      if nm.startsWith "imp_" then
        let s := (nm.drop 4).toString
        let C := id s!"c_{s}"
        let some (full, ts, rs, im) := ims.find? fun (f, _) => impName f == s | throwErrorAt x "import {s}가 명세에 없다"
        let ts : Array (TSyntax `term) := ts
        let rs : Array (TSyntax `term) := rs
        hyps := hyps.push (← `(bracketedBinder| ($C : IsHost $names $fs $m $aj $(quote full) [$ts,*] [$rs,*])))
        let hn := id s!"_hn{j}"; let hh := id s!"_hh{j}"; let hm := id s!"_hm{j}"
        pre := pre.push (← `(tactic| obtain ⟨$hn, ⟨_, _, $hh⟩, $hm⟩ := $C))
        pre := pre.push (← `(tactic| have $C := fun ($r0 : CS) => imp_con (E := $E) (K := $Kt $fs $m) (I := $inv) $hK $r0 (cn := ($r0).ex.canon) (T := $T) (im := $im) $hn rfl (by assumption) $hh
          (by simp [valtype_i32, valtype_i64, valtype_f32, valtype_f64]) rfl rfl (by decide)))
      else
        let C := id s!"c_{nm}"
        let con := mkIdent (`_root_ ++ y ++ `Con)
        if let some c := (coExt.getState env).find? (·.name == y) then
          height := max height c.height
          hyps := hyps.push (← `(bracketedBinder| ($C : $con $I $names $fs $m $tys $T $aj)))
          pre := pre.push (← `(tactic| unfold $(mkIdent (y ++ `Con)) at $C:ident))
        else if let some c := conOf? env y then
          if c.trap then throwErrorAt x "{y}는 trap할 수 있다: jb_co는 trap이 없는 계약만 쓴다"
          height := max height c.height
          hyps := hyps.push (← `(bracketedBinder| ($C : ∀ d, ($(quote c.height) ≤ d ∨ $T) → @$con $insts* $fs $m $T d $aj)))
          post := post.push (← `(tactic| replace $C := $C $d (Or.imp_left (fun h => by omega) $hd)))
          post := post.push (← `(tactic| unfold $(mkIdent (y ++ `Con)) at $C:ident))
        else throwErrorAt x "{y}의 계약이 없다 (Proof.lean을 import했는가?)"
    let nCal := sig.callees.length
    let k := sig.params.length; let rn := sig.results.length
    let con ← `(HCon $I $host $names $T $(quote (height + 1)) $a $(quote k) $(quote rn)
      (fun $wd $S $args => ($S).FUNCS = $fs ∧ On $E ($Kt $fs $m) $r $W $dd $wd ∧ $p)
      (fun _ $S $args $wd $S' $vs => ($S').FUNCS = $fs ∧ Exists fun ($r' : CS) => Exists fun ($W' : CW $prog (WT $Gh)) => ∃ d' : Bool, (d' = true → $dd = true) ∧ On $E ($Kt $fs $m) $r' $W' d' $wd ∧ ($r').task = ($r).task ∧ ($r').ex = ($r).ex ∧ ($r').me = ($r).me ∧ $q))
    let con ← if bs.isEmpty then pure con else `(∀ $bs*, $con)
    elabCommand (← `(command| set_option linter.unusedVariables false in
      def $(i `Con) ($I : Impl) ($names : Nat → Option String) ($fs : List funcinst) ($m : moduleinst) ($tys : List (List valtype × List valtype)) ($T : Prop) ($a : addr) : Prop :=
        ∀ ($r0 $r : CS) ($hr : ($r).task = ($r0).task) ($he : ($r).ex = ($r0).ex) ($hm : ($r).me = ($r0).me) ($W : CW $prog (WT $Gh)) ($dd : Bool), $con))
    let intr ← if xs.isEmpty then `(tactic| skip) else `(tactic| intro $[$xs]*)
    let as := (Array.range nCal).map fun j => id s!"a{j}"
    let simpEqs ← if eqs.isEmpty then `(tactic| skip) else `(tactic| (try simp only [$[$eqs:ident],*] at *))
    let body : Array (TSyntax `tactic) := #[
      ← `(tactic| obtain ⟨$(id "fi"), $(id "_hfa"), $hmod, $hF⟩ := $hF),
      ← `(tactic| dsimp only [$(mkIdent (n ++ `sig)):ident] at $hF:ident)] ++ pre ++ #[
      ← `(tactic| unfold $(mkIdent (n ++ `Con))), ← `(tactic| intro $r0 $r $hr $he $hm $W $dd), intr,
      ← `(tactic| refine hcon_of_body $hF rfl rfl (fun _ _ _ h => h.1 ▸ $(id "_hfa")) ?_),
      ← `(tactic| rintro $wd:ident $S:ident $args:ident $d:ident ⟨_hfs, $On:ident, $(id "_hpre")⟩ - $hd:ident $hz:ident),
      ← `(tactic| subst _hfs)] ++ post ++ #[
      ← `(tactic| jb_open $args),
      ← `(tactic| unfold callFrame $(mkIdent (n ++ `body)) at *),
      ← `(tactic| (try unfold i32c at *)),
      ← `(tactic| simp only [$hmod:ident] at *), simpEqs,
      ← `(tactic| ($tac))]
    let ab ← if nCal == 0 then pure #[] else pure #[← `(bracketedBinder| {$as* : addr})]
    elabCommand (← `(command|
      set_option maxHeartbeats 0 in
      set_option linter.unusedVariables false in
      theorem $(i `ok) ($ι : Ix) {$I : Impl} {$names : Nat → Option String} {$fs : List funcinst} {$m : moduleinst} {$tys : List (List valtype × List valtype)} {$T : Prop} {$a : addr} $ab*
        ($hF : IsFn $fs $m $a ($(i `ty) $ι) $(i `sig).extra ($(i `body) $ι) $(i `sig).params $(i `sig).results $(i `sig).defaults)
        ($hK : KOk.{0} $E ($Kt $fs $m)) $hyps* : $(i `Con) $I $names $fs $m $tys $T $a := by
        $[$body]*))
    if (← getEnv).contains (n ++ `ok) then
      modifyEnv (coExt.addEntry · { name := n, height := height + 1, nums, callees := sig.callees.map (·.1) })



/-! ## 모듈 -/

/-- 함수마다의 정리를 실제 번호로: `c_<이름>`, 그리고 export마다 `at_<이름>` -/
elab "jb_co_link " ns:ident : command => do
  let nsN := ns.getId
  let id := fun (n : Name) => mkIdent (nsN ++ n)
  let rid := fun (n : Name) => mkIdent (`_root_ ++ nsN ++ n)
  let A := fun (n : Name) => id (`Asm ++ n)
  let exs ← evalExports (nsN ++ `Asm ++ `exports)
  let fnames ← evalNames (nsN ++ `Asm ++ `fnames)
  let ims ← liftTermElabM do evalStrings (mkConst (nsN ++ `Asm ++ `imps))
  let I := mkIdent `I; let F := id `F; let m := id `m; let Kt := id `Kt; let prog := id `prog; let tys := A `tys
  let nms := mkIdent `names; let hN := mkIdent `hN; let hS := mkIdent `hS; let hw := mkIdent `hw; let hK := mkIdent `hK
  let last := fun (x : Name) => match x with | .str _ s => s | _ => ""
  let E ← `(Env0.mk $I $prog $F $tys $nms $m)
  for c in (coExt.getState (← getEnv)).filter fun c => c.name.getPrefix == nsN ++ `Fn do
    let addr := fun (y : String) => do
      if y.startsWith "imp_" then
        let some k := ims.findIdx? fun s => impName s == (y.drop 4).toString | throwError "{y}가 모듈에 없다"
        return k
      let some (_, k) := fnames.find? (·.1 == y) | throwError "{y}가 모듈에 없다"
      return k
    let fn := fun (y : String) => A (.mkSimple (if y.startsWith "imp_" then y else s!"fn_{y}"))
    let mut args : Array (TSyntax `term) := #[← `(IsFn.of $hS ($(fn (last c.name)) $hS $hw)), hK]
    for _ in [0:c.nums] do args := args.push (← `(rfl))
    for y in c.callees do
      let k ← addr y
      if y.startsWith "imp_" then
        args := args.push (← `(IsCallee.of (k := $(quote k)) (P := fun _ => True) $hS (($(fn y) $hS $hw).imp fun _ h => ⟨h.1, trivial⟩) rfl (by decide) (by kernel_rfl)))
        args := args.push (← `(IsHost.of $hN $hS ($(fn y) $hS $hw) $(A `mem0) rfl))
      else
        args := args.push (← `(IsCallee.of (k := $(quote k)) $hS ($(fn y) $hS $hw) rfl (by decide) (by kernel_rfl)))
        let cy := id (.mkSimple s!"c_{y}")
        args := args.push (← if (conOf? (← getEnv) (nsN ++ `Fn ++ .mkSimple y)).isSome then `(fun _ h => $cy $hS $hw h) else `($cy $I $hN $hS $hw $hK))
    elabCommand (← `(command|
      theorem $(rid (.mkSimple s!"c_{last c.name}")) ($I : Impl) {$nms : Nat → Option String} ($hN : NamesOk $(A `imps) $nms) {s : store} ($hS : s.FUNCS = $F) ($hw : store.wf s)
          ($hK : KOk.{0} $E ($Kt $F $m)) {$(mkIdent `T) : Prop} : $(mkIdent (c.name ++ `Con)) $I $nms $F $m $tys $(mkIdent `T) $(quote (← addr (last c.name))) := by
        useI $I, noHost
        exact $(mkIdent (c.name ++ `ok)) $(mkIdent (nsN ++ `Fn ++ `Index ++ .mkSimple (last c.name))) $args*))
    let k ← addr (last c.name)
    elabCommand (← `(command|
      theorem $(rid (.mkSimple s!"ty_{last c.name}")) ($I : Impl) ($nms : Nat → Option String) : FnTy $E $(quote k) (($tys).getD $(quote k) ([], [])).1 (($tys).getD $(quote k) ([], [])).2 :=
        .of (m := $(A `M)) rfl $(A `tysOk) rfl))
  for (nm, k) in exs do
    elabCommand (← `(command|
      theorem $(rid (.mkSimple s!"at_{nm.map fun c => if c.isAlphanum then c else '_'}")) ($I : Impl) ($nms : Nat → Option String) : FnAt $E $(quote nm) $(quote k) (($tys).getD $(quote k) ([], [])).1 (($tys).getD $(quote k) ([], [])).2 :=
        .of (F := $F) (mi := $m) rfl rfl (by kernel_rfl) (by kernel_rfl) rfl))

/-- 최종 정리. `<Ns>.kok`, `<Ns>.rinv`, `<Ns>.init_ok`에서 -/
elab "jb_co_module " ns:ident : command => do
  let nsN := ns.getId
  let id := fun (n : Name) => mkIdent (nsN ++ n)
  let rid := fun (n : Name) => mkIdent (`_root_ ++ nsN ++ n)
  let A := fun (n : Name) => id (`Asm ++ n)
  let M := A `M; let prog := id `prog; let I := mkIdent `I; let F := id `F; let m := id `m
  -- 호출 여럿의 틀(`Cf`)을 쓰는 성분은 `cf`, `cfok`, `fns`에서 불변식과 의무가 나온다
  let hasCf := (← getEnv).contains (nsN ++ `cf)
  let inv ← if hasCf then `(fun N => React.Multi.Inv ($(id `Kt) $F $m) ($(id `cf) $I $F $(A `tys) N $m)) else `(fun _ => $(id `Inv) $m)
  let rinv ← if hasCf then `(fun _ hN => React.Multi.rinv_cf (by first | exact $(id `cfok) | exact $(id `cfok) $I rfl) ($(id `fns) (I := $I) hN) fun h => h.elim) else `(fun _ hN => $(id `rinv) $I hN)
  let init ← if hasCf then `(fun _ h => React.Multi.inv_init (by first | exact $(id `cfok) | exact $(id `cfok) $I rfl) $(id `d0) rfl ($(id `init_ok) $I h)) else `(fun _ h => $(id `init_ok) $I h)
  elabCommand (← `(command|
    noncomputable def $(rid `proof) ($I : Impl) : RProof $I $M $prog where
      tys := $(A `tys)
      ims := $(A `imps)
      prov := by kernel_rfl
      imsLen := by kernel_rfl
      inst := $(A `inst)
      code := $(A `code)
      bootOk := $(A `bootOk)
      tysOk := $(A `tysOk)
      startWf := by rw [show startInstrs (startOf $M) = [] from rfl]; simp [WfL]
      start := rproof_start (fun _ => $(id `Kt) $F $m) $inv rfl (fun _ hN => $(id `kok) $I hN) $rinv $init))
  elabCommand (← `(command|
    /-- **최종 정리** -/
    theorem $(rid `verified) : Wasm.Verified $(id (`Lock ++ `bytes)) $(id `spec) :=
      reactVerified $(A `bytes_eq) $(mkIdent (nsN ++ `Asm ++ `bytes ++ `valid)) $(A `linkOk) fun I => ⟨$(id `proof) I⟩))

end Jeongbon.Tool
