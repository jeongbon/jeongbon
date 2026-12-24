import Lean
import Jeongbon.Elab.Rules

/-- 풀이기가 사전조건을 맞출 때 펼치는 명세 보조 정의 (사용자가 붙인다) -/
register_simp_attr wpe_unfold

/-!
# 엘라보레이터 전술 (무신뢰, design.md 8.8)

`wp_go`는 WP 목표를 기호 실행한다.
1. 목록이 모두 값이면 `WP.done`으로 사후조건에 넘긴다(연속 전달형 레이블이면 바깥 목표로 돌아간다).
2. 아니면 `wp_split`으로 첫 값 아닌 명령에서 쪼개고(`splitNV`를 `rfl`로 계산), 규칙 표 `wp_rule`에서
   맞는 규칙을 `apply`한다.
3. 남은 부수 조건(적격성, 범위, 피연산자 모양)은 `wp_side`가 닫는다.

`first`의 마지막 대안은 오류 복구를 켠 채 돌아 `all_goals`가 실패한 목표를 `sorry`로 넘기므로,
마지막 대안은 언제나 `fail`로 둔다.

규칙 표는 `macro_rules | `(tactic| wp_rule) => …`로 늘린다. 새 규칙을 더하는 것이 명령·언어별 단순 개발이다.
실패하면 닫지 못한 목표가 남아 AI에게 돌아간다. 전술은 무신뢰라 틀려도 커널이 거른다.
-/

namespace Jeongbon.Elab
open Lean Elab Tactic Meta
open Jeongbon.Wasm Jeongbon.Logic

/-- 값 명령의 생성자 (`isValI`와 같다) -/
def valCtors : List Name :=
  [``instr.CONST, ``instr.VCONST, ``instr.«REF.I31_NUM», ``instr.«REF.NULL_ADDR»,
   ``instr.«REF.STRUCT_ADDR», ``instr.«REF.ARRAY_ADDR», ``instr.«REF.FUNC_ADDR»,
   ``instr.«REF.EXN_ADDR», ``instr.«REF.HOST_ADDR», ``instr.«REF.EXTERN»]

/-- 목록의 원소를 펼친다. 끝이 기호이면 `none`. -/
partial def listElems (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, a, t]) => return (← listElems t).map (a :: ·)
  | _ => return none

def isValExpr (e : Expr) : MetaM Bool := do
  -- 기호 값 `val.to_instr v`도 값이다
  let e' ← whnfR e
  if e'.isAppOfArity ``val.to_instr 1 || e'.isAppOfArity ``ref.to_instr 1 then return true
  let e ← whnf e
  match e.getAppFn with
  | .const n _ => return valCtors.contains n
  | _ => return false

/-- 값 명령을 값으로: `instr.CONST t c ↦ val.CONST t c`, `val.to_instr v ↦ v` (모든 값 생성자) -/
def instrToVal? (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfR (← instantiateMVars e)
  if e.isAppOfArity ``val.to_instr 1 then return some e.appArg!
  if e.isAppOfArity ``ref.to_instr 1 then
    let r ← whnfR e.appArg!
    if !(r.getAppFn.isConst && (← getEnv).contains (r.getAppFn.constName!.replacePrefix ``ref ``val)) then
      return some (mkApp (mkConst ``ref.to_val) r)
  let e ← if e.getAppFn.isConst && valCtors.contains e.getAppFn.constName! then pure e else whnf e
  let .const n _ := e.getAppFn | return none
  unless valCtors.contains n do return none
  return some (mkAppN (mkConst (n.replacePrefix ``instr ``val)) e.getAppArgs)

/-- 목표가 `WP Φ z l`이면 `l`을 준다. -/
def wpList? : TacticM (Option Expr) := do
  let t ← instantiateMVars (← getMainTarget)
  let t ← whnfR t
  match t.getAppFn with
  | .const ``WP _ => return some t.appArg!
  | .const ``WPK _ => return some t.appArg!
  | _ => return none

elab "wp_not_wp" : tactic => do
  if (← wpList?).isSome then throwError "WP 목표"

/-- 몸체를 벗어나는 명령: 둘러싼 레이블·프레임·핸들러 규칙이 처리한다. -/
def escCtors : List Name :=
  [``instr.BR, ``instr.RETURN, ``instr.RETURN_CALL_REF, ``instr.TRAP, ``instr.THROW_REF]

/-- 목록이 끝났는가: 모두 값이거나, 값들 뒤 첫 명령이 바깥으로 벗어나는 명령이다. -/
elab "wp_all_vals" : tactic => do
  let some l ← wpList? | throwError "WP 목표가 아님"
  let some es ← listElems l | throwError "끝이 기호인 목록"
  for e in es do
    unless ← isValExpr e do
      match (← whnf e).getAppFn with
      | .const n _ => if escCtors.contains n then return else throwError "값이 아닌 명령이 있음"
      | _ => throwError "값이 아닌 명령이 있음"

/-- 목표의 마지막 인자가 구체 목록이면 리터럴로 펼친다 (`take`·`drop`·`++`·투영을 계산). 정의상 같다. -/
elab "wp_norm" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isApp do return
  let l := t.appArg!
  let lty ← whnf (← inferType l)
  unless lty.isAppOf ``List do return
  let some es ← listElems l | return
  let es ← es.mapM (fun e => (whnfR e : MetaM Expr))
  let l' ← mkListLit lty.appArg! es
  replaceMainGoal [← g.replaceTargetDefEq (mkApp t.appFn! l')]

/-- 규칙 표 -/
syntax "wp_rule" : tactic
/-- 부수 조건 -/
syntax "wp_side" : tactic
/-- 기호 실행 -/
syntax "wp_go" : tactic
/-- 절단점의 귀납 가정: 결론이 WP인 가정을 하나씩 `apply`해 보고, 생긴 목표를 `wp_go`로 닫는다. -/
elab "wp_ih" : tactic => do
  let g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ty ← whnfR ty
    let concl ← forallTelescopeReducing ty fun _ b => pure b
    unless concl.getAppFn.isConstOf ``WP || concl.getAppFn.isConstOf ``WPK do continue
    let saved ← saveState
    try
      let gs ← g.apply (mkFVar d.fvarId)
      setGoals gs
      evalTactic (← `(tactic| all_goals wp_go))
      if (← getUnsolvedGoals).isEmpty then return
      restoreState saved
    catch _ => restoreState saved
  throwError "wp_ih: 맞는 귀납 가정이 없음"

/-- 갈래 가정: `p → 목표`이면 가정을 들이고, 모순이면 닫는다. -/
syntax "wp_intro" : tactic

/-- 구체 구문의 적격성: 생성자를 거꾸로 따라 내려간다. -/
syntax "wp_wf" : tactic

macro_rules
  | `(tactic| wp_wf) => `(tactic|
      repeat' (first
        | (apply Jeongbon.Rules.u32wf; first | omega | assumption | decide)
        | constructor
        | (intro _x _h; cases _h; done)
        | (intro _x _h; injection _h with _h; subst _h)
        | (intro _x _h; subst _h)
        | (simp only [WfL, List.forall_mem_cons, List.forall_mem_nil, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq, forall_eq', List.cons_append, List.nil_append,
            List.append_nil, List.append_eq, Option.toList, Option.some.injEq, implies_true, and_true,
            true_and, false_imp_iff, List.take, List.drop, List.length_cons, List.length_nil])
        | (simp; done)
        | (simp [*]; done)
        | omega))

theorem wf_const_i32 {a : Nat} (h : a < 2^32) : instr.wf (.CONST .I32 (uN.«%» a)) :=
  instr.wf.CONST (Jeongbon.Rules.u32wf a h)

macro_rules
  | `(tactic| wp_side) => `(tactic| (wp_not_wp; (try wp_norm); first
      | rfl
      | assumption
      | (simp [AllVal, isValI, WfL, wf_const_i32]; done)
      | (simp [AllVal, isValI, WfL, wf_const_i32, *]; done)
      | (wp_wf; done)
      | omega
      | decide
      | fail "wp_side"))

macro_rules
  | `(tactic| wp_intro) => `(tactic| (intro _hc; first | (simp at _hc; done) | wp_go | fail "wp_intro"))

macro_rules
  | `(tactic| wp_go) => `(tactic| first
      | wp_side
      | wp_intro
      | wp_ih
      | (wp_all_vals; refine WPK.done ?_; (try dsimp only); (try wp_norm); all_goals wp_go)
      | ((try wp_norm); apply wp_split; rfl; (try dsimp only); wp_rule)
      | fail "wp_go: 맞는 규칙이 없음")

/-- 규칙 하나를 쓰고 생긴 목표를 모두 닫는다. 실패하면 규칙 표의 다음 규칙으로 물러난다. -/
syntax "wp_use " term : tactic
macro_rules
  | `(tactic| wp_use $r) => `(tactic| first | (apply $r; all_goals wp_go) | fail "wp_use")

-- 규칙 표: 나중에 쓴 것을 먼저 시도한다.
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_add32_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_unreachable_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_nop_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_drop_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_br_if_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_block_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_loop_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_label_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_trap_label_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_return_label_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_br_succ_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_br_zero_e)
macro_rules | `(tactic| wp_rule) => `(tactic| wp_use wp_label_vals_e)

end Jeongbon.Elab
