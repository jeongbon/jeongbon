import Jeongbon.Elab.Ref
import Jeongbon.Rules.Exn

/-!
# 예외와 꼬리 호출을 엔진에 잇기 (무신뢰, design.md 8.13)

- `throw x`는 예외 인스턴스를 만들고 `ref.exn_addr a; throw_ref`가 된다. 그 뒤로는 `br`처럼 레이블을 벗어나 나간다.
- `try_table`의 핸들러에 닿으면 `catch` 목록을 차례로 맞춘다. 태그 주소가 같은지에 따라 갈래가 나뉜다.
- `return_call*`은 부른 함수의 계약으로 이 함수의 사후조건을 바로 보인다 (`FnEndX`의 셋째 갈래).
-/

namespace Jeongbon.Elab
open Lean Meta Elab Tactic
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Logic

/-- 첫 값 아닌 명령(레이블·핸들러)의 몸체가 `W ++ [ref.exn_addr a, throw_ref] ++ r`이면 그 규칙을 쓴다 -/
elab "wpe_thrown " thm:ident : tactic => withMainContext do
  let some e ← firstNV? | throwError "wpe: 명령 없음"
  let some es ← listElems e.appArg! | throwError "wpe: 몸체"
  let mut ws : Array Expr := #[]
  for e in es do
    if ← isValExpr e then ws := ws.push e
    else
      unless (← whnfR e).isConstOf ``instr.THROW_REF do throwError "wpe: 던짐 아님"
      break
  let some last := ws.back? | throwError "wpe: 던짐 아님"
  let last ← whnfR last
  unless last.isAppOfArity ``instr.«REF.EXN_ADDR» 1 && ws.size < es.length do throwError "wpe: 던짐 아님"
  let W ← Term.exprToSyntax (← mkListLit (mkConst ``instr) ws.pop.toList)
  let a ← Term.exprToSyntax last.appArg!
  evalTactic (← `(tactic| first
    | apply $thm (W := $W) (a := $a) (hs := rfl)
    | (apply $thm (W := $W) (a := $a); case hs => wpe_snv)))

macro_rules
  | `(tactic| wpe_label_ext) => `(tactic| first
    | apply wp_rcr_label_e (hs := rfl)
    | wpe_thrown wp_throw_label_e
    | (wpe_has_sym; apply wp_rcr_label_e; case hs => wpe_snv))

/-- 핸들러 몸체가 딱 `[ref.exn_addr a, throw_ref]`인가 -/
elab "wpe_at_catch" : tactic => withMainContext do
  let some e ← firstNV? | throwError "wpe: 명령 없음"
  let some [x, y] ← listElems e.appArg! | throwError "wpe: 던짐 아님"
  unless (← whnfR x).isAppOf ``instr.«REF.EXN_ADDR» && (← whnfR y).isConstOf ``instr.THROW_REF do throwError "wpe: 던짐 아님"

/-- 예외 인스턴스와 태그에 관한 사실: 힙 층을 지나 가정으로 -/
macro "wpe_exn_fact" : tactic => `(tactic| (
  (try simp only [wpe_keep])
  first
    | with_reducible assumption
    | wpe_hook))

macro "wpe_lits" : tactic => `(tactic| (try simp only [List.map_cons, List.map_nil, val.to_instr, List.cons_append, List.nil_append]))

macro "wpe_catch" : tactic => `(tactic| first
  | (apply wp_handler_nil_e; case he => wpe_exn_fact)
  | (apply wp_handler_catch_e
     case ht => wpe_exn_fact
     case he => wpe_exn_fact
     case' hk1 => wpe_lits)
  | (apply wp_handler_catch_ref_e
     case ht => wpe_exn_fact
     case he => wpe_exn_fact
     case' hk1 => wpe_lits)
  | (apply wp_handler_catch_all_e; case he => wpe_exn_fact)
  | (apply wp_handler_catch_all_ref_e; case he => wpe_exn_fact))

/-- 진행 중인 핸들러: 뒤에 명령이 있으면 합류, 없으면 몸체로 -/
macro "wpe_handler_live" : tactic => `(tactic| first
  | wpe_join
  | apply wp_handler_e (_hlive := rfl)
  | (apply wp_handler_e; case _hlive => wpe_snv))

macro_rules
  | `(tactic| wpe_ext THROW) => `(tactic| focus (
      apply wp_throw_e
      case ht => wpe_exn_fact
      case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
      case hl => rfl
      case hR => exact fun _ _ => trivial
      case' hk => (intro _x _hx _hz; (try simp only [wpe_keep] at _hx _hz ⊢))))
  | `(tactic| wpe_ext TRY_TABLE) => `(tactic| apply wp_try_table_e)
  | `(tactic| wpe_ext RETURN_CALL) => `(tactic| focus (
      apply wp_return_call_e
      case hx => assumption
      case hfi => first | ((try simp only [wpe_keep]); assumption) | wpe_hook
      case' hk => intro _hyy))
  | `(tactic| wpe_ext RETURN_CALL_INDIRECT) => `(tactic| focus (
      refine wp_return_call_indirect_s (i := ?i) (t := ?t) (a := ?a) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?ht ?hr ?hok ?_
      case hops => wpe_ops
      case' ht => ((try simp only [stable_smemSet, stable_sgSet, wpe_keep]); with_reducible assumption)
      case' hr => with_reducible assumption
      case' hok => ((try simp only [castOk_smemSet, castOk_sgSet]); with_reducible assumption)))
  | `(tactic| wpe_ext «HANDLER_%{%}%») => `(tactic| first
      | apply wp_handler_vals_e (hB := rfl)
      | apply wp_handler_map_e
      | apply wp_br_handler_e (hs := rfl)
      | apply wp_return_handler_e (hs := rfl)
      | apply wp_rcr_handler_e (hs := rfl)
      | apply wp_trap_handler_e (hs := rfl)
      | (wpe_at_catch; wpe_catch)
      | wpe_thrown wp_throw_handler_e
      | (wpe_has_sym; first
          | (apply wp_handler_vals_e; case hB => wpe_snv)
          | (apply wp_br_handler_e; case hs => wpe_snv)
          | (apply wp_return_handler_e; case hs => wpe_snv)
          | (apply wp_rcr_handler_e; case hs => wpe_snv)
          | (apply wp_trap_handler_e; case hs => wpe_snv))
      | wpe_handler_live)

/-- 부르는 함수의 인자 수가 함수 표와 맞음 -/
macro "wpe_arity" : tactic => `(tactic| (
  (try simp only [wpe_keep])
  first
    | with_reducible assumption
    | exact Arity.on (by with_reducible assumption) (by first | with_reducible assumption | wpe_hook)))

/-- 가정에 있는 `a`의 계약의 인자 수 -/
def arityOf (a : Expr) : TacticM (Option Nat) := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let r ← forallTelescope (← instantiateMVars d.type) fun _ b => do
      unless b.isAppOf ``Contract || b.isAppOf ``ContractX do return none
      let as := b.getAppArgs
      let off := if b.isAppOf ``Contract then as.size - 5 else as.size - 6
      unless as[off]! == a do return none
      return (← whnf as[off + 1]!).rawNatLit? <|> (← whnfR as[off + 1]!).nat?
    if r.isSome then return r
  return none

/-- 본문의 끝 `FnEndX`: 값과 `return`은 `FnEnd`로, 예외는 `throws`의 조건으로, 꼬리 호출은 부른 함수의 계약으로 -/
elab "wpe_fnendx" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``FnEndX do throwError "wpe: FnEndX 아님"
  let some es ← listElems (← instantiateMVars t.appArg!) | do
    evalTactic (← `(tactic| (refine fnEndX_vals ?_; wpe_fnend))); return
  let mut vs : Array Expr := #[]
  let mut k := 0
  for e in es do
    k := k + 1
    if ← isValExpr e then vs := vs.push e; continue
    let e ← whnfR e
    let is ← Term.exprToSyntax (← mkListLit (mkConst ``instr) (es.drop k))
    let some last := vs.back? | break
    let last ← whnfR last
    if e.isConstOf ``instr.THROW_REF then
      unless last.isAppOfArity ``instr.«REF.EXN_ADDR» 1 do throwError "wpe: throw_ref의 참조를 모름"
      let ws ← vs.pop.mapM fun e => do
        let some v ← instrToVal? (← whnfR e) | throwError "wpe: 값이 아님"
        pure v
      let ws ← Term.exprToSyntax (← mkListLit (mkConst ``val) ws.toList)
      let a ← Term.exprToSyntax last.appArg!
      evalTactic (← `(tactic| (refine fnEndX_throw (is := $is) (x' := $a) $ws ?_ ?_ ?_ ?_; all_goals (try simp only [sof_mk]); all_goals (try simp only [wpe_unfold]); all_goals wpe_snorm)))
      return
    if e.isAppOfArity ``instr.RETURN_CALL_REF 1 then
      unless last.isAppOfArity ``instr.«REF.FUNC_ADDR» 1 do throwError "wpe: 부를 함수를 모름"
      let all ← vs.pop.mapM fun e => do
        let some v ← instrToVal? (← whnfR e) | throwError "wpe: 값이 아님"
        pure v
      let a ← Term.exprToSyntax last.appArg!
      let yy ← Term.exprToSyntax e.appArg!
      -- 계약의 인자 수
      let some ar ← arityOf last.appArg! | throwError "wpe: 꼬리 호출할 함수의 계약이 없음"
      unless ar ≤ all.size do throwError "wpe: 인자 부족"
      let ws ← Term.exprToSyntax (← mkListLit (mkConst ``val) (all.extract 0 (all.size - ar)).toList)
      let args ← Term.exprToSyntax (← mkListLit (mkConst ``val) (all.extract (all.size - ar) all.size).toList)
      evalTactic (← `(tactic| focus (
        apply fnEndX_tail (k := $(quote ar)) (is := $is) (a := $a) (yy := $yy) $ws $args
        case hl => rfl
        case ha => wpe_arity
        case' hC => first | wpe_contract | (apply Contract.toX; wpe_contract)
        case' hpre => wpe_pre
        case' hk => (intro _S' _vs _hP; (try simp only [wpe_unfold] at _hP ⊢); (try simp only [wpeAddLit] at _hP); wpe_post _hP; all_goals wpe_snorm)
        case' hth => first | exact fun _ _ h => h.elim | (intro _S' _x _hP; (try simp only [wpe_unfold] at _hP ⊢); (try simp only [wpeAddLit] at _hP); wpe_post _hP; all_goals wpe_snorm))))
      return
    break
  evalTactic (← `(tactic| (refine fnEndX_vals ?_; wpe_fnend)))
macro_rules
  | `(tactic| wpe_end_ext) => `(tactic| wpe_fnendx)

end Jeongbon.Elab
