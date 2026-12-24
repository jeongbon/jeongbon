# 함수 단위 분할용 모듈 판정기 생성(무신뢰): Mod.lean 의 sol_Module_ok 에서 함수 판정 두 곳을
# 주어진 값(FC, DT)과의 비교로 바꾼다. 함수 판정은 가정 hF(함수마다 따로 증명한 정리들)로 받는다.
import re, sys
s = open('Jeongbon/Valid/Mod.lean').read()
i = s.index('def sol_Module_ok (a0'); j = s.index('\nend\n', i)
b = s[i:j]
def rep(old, new, pat=False):
    global b
    if pat:
        b2, n = re.subn(old, new, b)
    else:
        n = b.count(old); b2 = b.replace(old, new)
    assert n == 1, (old, n)
    b = b2

# 함수 하나의 판정에서 몸통 검사(exprB)를 가정으로 받는 판(큰 함수의 함수 안 분할용)
fi = s.index('def sol_Func_ok (C : context) (a1 : func)'); fj = s.index('\ndef ', fi + 10)
fb = s[fi:fj].rstrip()
call = 'exprB (v13) (expr\') (v14)'
assert fb.count(call) == 1
# 몸통 문맥·결과 타입만 내는 판
k = fb.index(call)
o1 = fb.rindex('(optB (', 0, k)   # 안쪽 optB (결과 타입)
o0 = fb.rindex('(optB (', 0, o1)  # 바깥 optB (문맥)
def balanced(t, i):
    d = 0
    for j in range(i, len(t)):
        if t[j] == '(': d += 1
        elif t[j] == ')':
            d -= 1
            if d == 0: return j + 1
    raise ValueError
ctxe = fb[o0 + len('(optB '): balanced(fb, o0 + len('(optB '))]
rte = fb[o1 + len('(optB '): balanced(fb, o1 + len('(optB '))]
fp = fb.index('if hc :'); fq = fb.index(' then some ⟨', fp); fe = fb.index(' else none', fq)
ectx = fb[:fp] + '(%s).bind (fun v13 => (%s).map (fun v14 => (v13, v14)))' % (ctxe, rte) + fb[fe + len(' else none'):]
ectx = ectx.replace('def sol_Func_ok (C : context) (a1 : func) : Option {o : deftype // context.wf C → Func_ok C a1 o} :=',
                    '/-- 분할 도구용(무신뢰): 함수 몸통을 검사할 문맥과 결과 타입 -/\ndef sol_Func_ectx (C : context) (a1 : func) : Option (context × resulttype) :=', 1)
assert 'sol_Func_ectx' in ectx
fE = fb.replace('def sol_Func_ok (C : context) (a1 : func) : Option {o : deftype // context.wf C → Func_ok C a1 o} :=',
                'def sol_Func_okE (EC : context) (ERT : resulttype) (C : context) (a1 : func)\n    (hE : expr.wf (funcExpr a1) ∧ (context.wf EC → Expr_ok EC (funcExpr a1) ERT)) :\n    Option {o : deftype // context.wf C → Func_ok C a1 o} :=', 1)
fE = fE.replace(call, '(decide (v13 = EC) && decide (v14 = ERT))')
assert fE.count('((wfB_expr (expr\')) && ') == 1
fE = fE.replace('((wfB_expr (expr\')) && ', '(true && ')
mw = re.search(r'\(wfB_expr_sound (h\d+)\)', fE); fE = fE.replace(mw.group(0), 'hE.1')
assert fE.count('(exprB_sound hc_v13 hp3)') == 1
fE = fE.replace('(exprB_sound hc_v13 hp3)', '(exprE hE hc_v13 hp3)')

b0 = b
pp = b0.index('if hc :'); qq = b0.index(' then some ⟨', pp); ee = b0.index(' else none', qq)
ctx = b0[:pp] + 'some (C, «dt*»)' + b0[ee + len(' else none'):]
ctx = ctx.replace('def sol_Module_ok (a0 : module) : Option {o : moduletype // Module_ok a0 o} :=',
                  '/-- 분할 도구용(무신뢰): 모듈 판정기가 함수 판정에 쓰는 문맥과 함수 타입 목록 -/\ndef sol_Module_ctx (a0 : module) : Option (context × List deftype) :=', 1)
assert 'sol_Module_ctx' in ctx
b = b.replace('def sol_Module_ok (a0 : module) :',
              'def sol_Module_okF (FC : context) (DT : List deftype) (a0 : module) (hF : FuncsOk FC DT (modFuncs a0)) :', 1)
rep("((«func*»).all (fun v7 => (wfB_func (v7))) && ", "(decide («dt*» = DT) && ")
rep("(zall2 ((«dt*»)) ((«func*»)) (fun dt func' => optEqS (sol_Func_ok (C) (func')) (dt)))", "(decide (C = FC))")
m = re.search(r"\(fun v34 hi dt func' e0 e1 => by have hq3 := zall2_sound (h\d+) v34 dt func' e0 e1; \(try simp only \[\] at hq3\); exact \(optEqS_sound hq3 \(wfB_context_sound (h\d+)\)\)\)", b)
hz, hw = m.group(1), m.group(2)
# 길이 같음(decide (len = len)) 가정의 이름: zall2 바로 앞
hl = 'h%d' % (int(hz[1:]) - 1)
m2 = re.search(r"\(allL2 (h\d+) \(fun v7 hv2 => \(wfB_func_sound hv2\)\)\)", b)
hd = m2.group(1)
b = b.replace(m2.group(0), "(fcs_wf hF (of_decide_eq_true %s) (of_decide_eq_true %s) (of_decide_eq_true %s) (wfB_context_sound %s))" % (hd, hl, hz, hw))
b = b.replace(m.group(0), "(fun v34 _ => fcs_ok hF (of_decide_eq_true %s) (of_decide_eq_true %s) (wfB_context_sound %s) v34)" % (hd, hz, hw))
head = '''import Jeongbon.Valid.Check

/-! # 함수 단위 분할 모듈 판정기 (생성됨: gen/modsplit.py, 무신뢰)

`sol_Module_okF FC DT m hF`는 `sol_Module_ok`와 같되 함수 판정을 하지 않는다. 대신 내부에서 계산한 문맥과 함수 타입
목록이 주어진 `FC`, `DT`와 같은지 보고, 함수마다의 판정은 가정 `hF`로 받는다. `hF`는 함수마다 따로 선언한 정리로
만든다(`fchk_sound`). 그래서 커널이 한 선언에서 하는 일은 머리 부분과 함수 하나로 나뉜다.
-/

namespace Jeongbon.Valid
open Jeongbon.Wasm Jeongbon.Decode Lean.Order

set_option match.ignoreUnusedAlts true
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def modFuncs : module → List func
  | .MODULE _ _ _ _ _ _ (@list.«%» _ fs) _ _ _ _ => fs

/-- 함수마다의 판정 결과 -/
def FuncsOk (FC : context) (DT : List deftype) (fs : List func) : Prop :=
  context.wf FC → ∀ (i : Nat) (dt : deftype) (f : func), DT[i]? = some dt → fs[i]? = some f → func.wf f ∧ Func_ok FC f dt

/-- 함수 하나의 판정 -/
def fchk (C : context) (dt : deftype) (f : func) : Bool := wfB_func f && optEqS (sol_Func_ok C f) dt

theorem fchk_sound {C : context} {dt : deftype} {f : func} (h : fchk C dt f = true) (hC : context.wf C) :
    func.wf f ∧ Func_ok C f dt := by
  simp only [fchk, Bool.and_eq_true] at h
  exact ⟨wfB_func_sound h.1, optEqS_sound h.2 hC⟩

theorem FuncsOk.nil (FC : context) : FuncsOk FC [] [] := by
  unfold FuncsOk; intro _ i dt f e; simp at e


def funcExpr : func → expr
  | .FUNC _ _ e => e

theorem exprE {EC C' : context} {ERT rt : resulttype} {e : expr}
    (hE : expr.wf e ∧ (context.wf EC → Expr_ok EC e ERT)) (hC : context.wf C')
    (h : (decide (C' = EC) && decide (rt = ERT)) = true) : Expr_ok C' e rt := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hE.2 hC

theorem FuncsOk.consP {FC : context} {dt : deftype} {f : func} {DT : List deftype} {fs : List func}
    (h : context.wf FC → func.wf f ∧ Func_ok FC f dt) (t : FuncsOk FC DT fs) : FuncsOk FC (dt :: DT) (f :: fs) := by
  unfold FuncsOk; intro hC i d g e0 e1
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e0 e1; subst e0 e1; exact h hC
  | succ i => exact t hC i d g e0 e1

theorem fchk_sound' {C : context} {dt : deftype} {f : func} (h : fchk C dt f = true) :
    context.wf C → func.wf f ∧ Func_ok C f dt := fun hC => fchk_sound h hC

theorem FuncsOk.cons {FC : context} {dt : deftype} {f : func} {DT : List deftype} {fs : List func}
    (h : fchk FC dt f = true) (t : FuncsOk FC DT fs) : FuncsOk FC (dt :: DT) (f :: fs) := by
  unfold FuncsOk; intro hC i d g e0 e1
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e0 e1; subst e0 e1; exact fchk_sound h hC
  | succ i => exact t hC i d g e0 e1

theorem fcs_wf {FC C : context} {DT dts : List deftype} {fs : List func} (hF : FuncsOk FC DT fs)
    (hd : dts = DT) (hl : dts.length = fs.length) (hc : C = FC) (hw : context.wf C) : ∀ v ∈ fs, func.wf v := by
  intro v hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  have hlt : i < DT.length := by
    subst hd; have := (List.getElem?_eq_some_iff.mp hi).1; omega
  subst hc
  exact (hF hw i _ v (List.getElem?_eq_getElem hlt) hi).1

theorem fcs_ok {FC C : context} {DT dts : List deftype} {fs : List func} (hF : FuncsOk FC DT fs)
    (hd : dts = DT) (hc : C = FC) (hw : context.wf C) :
    ∀ (i : Nat) (dt : deftype) (f : func), dts[i]? = some dt → fs[i]? = some f → Func_ok C f dt := by
  subst hd hc
  exact fun i dt f e0 e1 => (hF hw i dt f e0 e1).2

'''
MID = '''/-- 큰 함수 하나의 판정: 몸통은 조각 정리(`hE`)에서 -/
def fchkE (EC : context) (ERT : resulttype) (C : context) (dt : deftype) (f : func)
    (hE : expr.wf (funcExpr f) ∧ (context.wf EC → Expr_ok EC (funcExpr f) ERT)) : Bool :=
  (match f with | .FUNC x ls _ => wfB_idx x && ls.all wfB_local) && optEqS (sol_Func_okE EC ERT C f hE) dt

theorem fchkE_sound {EC : context} {ERT : resulttype} {C : context} {dt : deftype} {f : func}
    {hE : expr.wf (funcExpr f) ∧ (context.wf EC → Expr_ok EC (funcExpr f) ERT)}
    (h : fchkE EC ERT C dt f hE = true) : context.wf C → func.wf f ∧ Func_ok C f dt := by
  intro hC
  unfold fchkE at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, optEqS_sound h2 hC⟩
  cases f with
  | FUNC x ls e =>
    simp only [Bool.and_eq_true] at h1
    exact func.wf.FUNC (wfB_idx_sound h1.1) (allL (fun v hv => wfB_local_sound hv) h1.2) hE.1

'''
tail = '''

theorem checkF_sound {FC : context} {DT : List deftype} {m : module} {hF : FuncsOk FC DT (modFuncs m)}
    {mt : moduletype} (h : solV (sol_Module_okF FC DT m hF) = some mt) : Module_ok m mt := by
  unfold solV at h
  cases e : sol_Module_okF FC DT m hF with
  | none => rw [e] at h; cases h
  | some s => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact s.2

end Jeongbon.Valid
'''
open('Jeongbon/Valid/ModSplit.lean', 'w').write(head + ctx + '\n\n' + ectx + '\n\n' + fE + '\n\n' + MID + b + tail)
