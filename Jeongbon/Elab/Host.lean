import Jeongbon.Rules.HostRun
import Jeongbon.Elab.Par

/-!
# 바깥을 부르는 코드의 엘라보레이터 (무신뢰, design.md 8.12의 2)

함수 하나를 도는 목표는 `HW I S names (Ft T d) (fun w => FnEnd …) w (S; F) l`이다.
- `hw_go`: 바깥에 닿는 `call`, 그런 `call`이 든 루프의 머리, 함수 끝까지 순차 실행기로 간다.
  어느 `call`이 바깥에 닿는지는 문맥의 계약 가정(`HCon … a …`)과 함수 번호 가정(`….FUNCS[uval x]? = some a`)이 정한다.
- `hw_in`: 루프 머리에서 한 번 들어간다.
- `hw_step`: `call`을 계약으로 넘는다. 남는 목표는 사전조건과 돌아온 뒤.
- `hw_end`: 함수 끝.
-/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Elab Jeongbon.Lib
open Lean Meta Elab Tactic

/-- 문맥에서 바깥에 닿는 `call`의 함수 번호들 -/
def findStops : TacticM (Array Expr) := withMainContext do
  let mut as := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let (_, _, c) ← forallMetaTelescope ty
    if c.isAppOf ``HCon || c.isAppOf ``HImp then as := as.push (c.getArg! 5)
  let mut xs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    unless r.isAppOfArity ``Option.some 2 && l.isAppOf ``getElem? do continue
    unless as.contains r.appArg! do continue
    let i := l.appArg!
    if i.isAppOfArity ``uval 2 then xs := xs.push i.appArg!
    else xs := xs.push (mkApp2 (mkConst ``uN.«%») (mkNatLit 32) i)
  return xs

def runStop (skip : Bool) (tac : TacticM Unit) : TacticM Unit := do
  stopsRef.set { calls := ← findStops, skip }
  try tac finally stopsRef.set {}

elab "hw_wpe" : tactic => do runStop false (evalTactic (← `(tactic| wpe)))
elab "hw_wpe_in" : tactic => do runStop true (evalTactic (← `(tactic| wpe)))

/-- 멈춘 자리의 명령 목록을 한 꼴로 (루프 머리로 돌아왔을 때 처음과 같은 꼴이어야 한다) -/
macro "hw_flat" : tactic => `(tactic| (try simp only [List.nil_append, List.append_nil, List.cons_append, Option.toList, List.length_nil, List.length_cons, Nat.reduceAdd, Nat.zero_add, List.map_cons, List.map_nil, vti_const, vti_vconst, vti_i31, vti_null, vti_struct, vti_array, vti_func, vti_exn, vti_host, vti_extern]))

macro "hw_go" : tactic => `(tactic| (refine hw_run ?_; tw_open; hw_wpe; all_goals hw_flat))
macro "hw_in" : tactic => `(tactic| (refine hw_run ?_; tw_open; hw_wpe_in; all_goals hw_flat))

/-- 함수 끝 -/
macro "hw_end" : tactic => `(tactic| (refine hw_done ?_; wpe_flat; wpe_fnend; all_goals (try wpe_side)))

/-- `hw_stream`의 머리에서 바깥을 부르기 전에 함수가 끝난다 -/
macro "hw_end_now" : tactic => `(tactic| (refine hw_done (.inl ?_); wpe_flat; wpe_fnend; all_goals (try wpe_side)))

/-- `hw_ever`, `hw_stream` 안에서의 함수 끝: `h`는 그 규칙이 준 `Φ → Ψ` -/
macro "hw_end_by " h:term : tactic => `(tactic| (refine hw_done ($h _ _ _ ?_); wpe_flat; wpe_fnend; all_goals (try wpe_side)))

theorem wf_label {n : n} {c b : List instr} (hc : WfL c) (hb : WfL b) : instr.wf (.«LABEL_%{%}%» n c b) := .«LABEL_%{%}%» hc hb
theorem wf_frame {n : n} {f : frame} {b : List instr} (hf : frame.wf f) (hb : WfL b) : instr.wf (.«FRAME_%{%}%» n f b) := .«FRAME_%{%}%» hf hb

/-- 레이블이 겹친 목록의 적격성: 본문에서 온 부분은 이미 아는 것(`FnFacts.hbody`)에서 꺼낸다 -/
syntax "hw_wf" : tactic
macro_rules
  | `(tactic| hw_wf) => `(tactic| first
      | (wpe_wfl <;> first
          | (refine wf_label ?_ ?_ <;> hw_wf)
          | (refine wf_frame ?_ ?_ <;> first | wpe_side | hw_wf)
          | (wpe_wf; done))
      | wpe_side)

theorem funcs_tr {s s' : store} {a : Nat} {fi : funcinst} (h : s'.FUNCS = s.FUNCS) (h1 : s.FUNCS[a]? = some fi) : s'.FUNCS[a]? = some fi := h ▸ h1

/-- 돌아온 뒤의 저장소에서도 같은 함수 (`s'.FUNCS = s.FUNCS`가 문맥에 있다) -/
macro_rules
  | `(tactic| wpe_hook) => `(tactic| ((try simp only [wpe_keep]); exact funcs_tr (by with_reducible assumption) (by with_reducible assumption)))

/-- 계약의 사전조건 -/
macro "hw_pre" : tactic => `(tactic| (
  (try wpe_pre)
  all_goals try first
    | exact funcs_tr (by assumption) (by assumption)
    | ((try simp only [Nat.reduceAdd]); simp (disch := wpe_mem) only [wpe_ld]; done)
    | ((try simp only [Nat.reduceAdd]); simp (disch := wpe_mem) only [wpe_ld]; first | rfl | omega)
    | (simp; done)))

/-- `call`을 계약 `h`로 넘는다. 남는 목표: `hpre`, `hk`. -/
def hwStep (h : Term) (kont pre : TSyntax `tactic) : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| wpe_flat))
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOf ``HW do throwError "hw_step: HW 목표가 아님"
  let some (vs, i) ← redexOf t.appArg! | throwError "hw_step: 다음 명령이 없음"
  unless i.isAppOf ``instr.CALL do throwError "hw_step: call이 아님"
  let hC ← instantiateMVars (← inferType (← elabTerm h none))
  let (_, _, hC) ← forallMetaTelescope hC
  let some k ← (evalNat (← whnf (hC.getArg! 6))).run | throwError "hw_step: 인자 수"
  let toVal (e : Expr) : MetaM Expr := do
    let e ← whnfR e
    if let some v ← instrToVal? e then return v
    else throwError "hw_step: 상수가 아닌 인자"
  let vs ← vs.mapM fun e => toVal e
  let v0 ← Term.exprToSyntax (← mkListLit (mkConst ``val) (vs.take (vs.length - k)))
  let as ← Term.exprToSyntax (← mkListLit (mkConst ``val) (vs.drop (vs.length - k)))
  -- 바깥 함수를 바로 부르는 계약(`HImp`)이면, `hw_stream`의 머리(`Grd`)에서는 바깥에 닿았음을 적어 둔다
  let app ← if hC.isAppOf ``HImp then
      if (t.getArg! 4).getAppFn.isConstOf ``Grd then `(tactic| apply hw_callG (V0 := $v0) (args := $as) $h)
      else `(tactic| apply hw_call (V0 := $v0) (args := $as) (HImp.con (m' := 0) $h))
    else `(tactic| apply hw_call (V0 := $v0) (args := $as) $h)
  evalTactic (← `(tactic| (
    $app:tactic
    case hlen => rfl
    case hfo => tw_focus
    case hn => simp [noHandler]
    case hz => first | assumption | wpe_side
    case hl => (wpe_wf_init; hw_wf)
    case hx => assumption
    case hfi => ((try simp only [wpe_keep]); first | assumption | exact funcs_tr (by assumption) (by assumption))
    case hd => (simp only [sdepth]; first | omega | assumption | (refine Or.imp_left (fun h => ?_) (by assumption); omega))
    case' hk => ($kont:tactic)
    case' hpre => ($pre:tactic))))

elab "hw_step " h:term : tactic => do hwStep h (← `(tactic| ((try dsimp only); hw_flat))) (← `(tactic| hw_pre))
/-- 돌아온 뒤의 목표를 전술 `k`로 -/
elab "hw_stepk " "(" k:tactic ")" h:term : tactic => do hwStep h k (← `(tactic| hw_pre))
/-- 앞조건도 전술 `p`로 -/
elab "hw_stepkp " "(" k:tactic ")" "(" p:tactic ")" h:term : tactic => hwStep h k p

end Jeongbon.Assemble
