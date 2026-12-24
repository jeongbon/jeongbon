#!/usr/bin/env python3
"""명세 함수의 계산되는 쌍둥이 생성기 (무신뢰, design.md 8.2 검사기 설계 2).

명세 함수는 커널이 계산하지 못한다(고전 `decide`, `partial_fixpoint`). 검사기가 쓰는 함수마다
쌍둥이 `«c$f»`를 만든다.
  - EQ: 재귀도 아니고 부르는 쌍둥이가 모두 EQ이면 `«c$f» = «$f»`.
  - LE: 그 밖(재귀 묶음, LE를 부름). `«c$f» ⊑ «$f»` (평평한 순서).
        한 걸음 함수 `«s$f»`가 LE 피호출자와 같은 재귀 묶음을 인자로 받는다.
        재귀 묶음은 연료 `«f$f» n`으로 펼친다.

쓰기: python3 gen/fixgen.py OUT.lean OUT.json 뿌리이름...
"""
import json
import re
import sys

SPEC = 'Jeongbon/Trusted/Wasm/Spec.lean'
# 타입 매개변수가 있어 같음 판정을 가질 수 없는 함수: 손으로 다룬다(Instrs.lean, Mod 머리말)
HANDF = 'Jeongbon/Valid/FreeT.lean'
EXCLUDE = {'«$setminus1_»', '«$setminus_»', '«$disjoint_»'}
FUEL = '1099511627776'   # 2^40


def parse_defs():
    L = open(SPEC).read().split('\n')
    defs = {}
    cur = None
    for i, ln in enumerate(L):
        m = re.match(r'def («\$[^»]*»)(.*) :=\s*$', ln)
        if m:
            cur = m.group(1)
            defs[cur] = {'head': m.group(2), 'body': [], 'partial': False}
            continue
        if cur is None:
            continue
        if ln.startswith('  '):
            defs[cur]['body'].append(ln)
        elif ln.strip() == 'partial_fixpoint':
            defs[cur]['partial'] = True
            cur = None
        else:
            cur = None
    return defs


def split_params(head):
    """' (a : T) (b : U) : R' → ([(a, T, '(')], R)"""
    ps = []
    i = 0
    s = head
    while True:
        s = s.lstrip()
        if not s or s[0] not in '({':
            break
        op = s[0]
        cl = ')' if op == '(' else '}'
        d = 0
        for j, c in enumerate(s):
            if c in '({[':
                d += 1
            elif c in ')}]':
                d -= 1
                if d == 0:
                    break
        inner = s[1:j]
        n, t = inner.split(' : ', 1)
        ps.append((n.strip(), t.strip(), op))
        s = s[j + 1:]
    s = s.strip()
    assert s.startswith(':'), head
    return ps, s[1:].strip()


def fun_type(ps, ret):
    return ' → '.join(['(%s : %s)' % (n, t) for n, t, _ in ps] + [ret])


def main():
    out, outj = sys.argv[1], sys.argv[2]
    roots = sys.argv[3:]
    defs = parse_defs()
    names = list(defs)
    tok = {n: re.compile(re.escape(n)) for n in names}
    body = {n: '\n'.join(defs[n]['body']) for n in names}
    calls = {n: {m for m in names if tok[m].search(body[n])} for n in names}
    # 정초 재귀로 컴파일된 함수(커널이 못 편다, gen/wfrec.lean이 나열)와 손으로 쓴 구조적 쌍둥이
    wfrec = set(open('gen/wfrec.txt').read().split())
    hand = {'«$%s»' % x for x in re.findall(r'^theorem «c([^»$]*)»\.eq', open(HANDF).read(), re.M)}
    for n in hand:
        calls[n] = set()
    # 닫힘
    cl = set(r for r in roots if r in defs)
    st = list(cl)
    while st:
        x = st.pop()
        for y in calls[x]:
            if y not in cl and y not in EXCLUDE:
                cl.add(y)
                st.append(y)
    cl -= EXCLUDE
    # 고전적 `∃` 판정을 쓰는 똑똑한 생성자(`T.C.ok?`)를 부르는 함수도 커널이 못 편다(손 쌍둥이 필요)
    src = open(SPEC).read()
    exok = set(re.findall(r'^def (\S+\.ok\?) [^\n]*\n  if ∃', src, re.M))
    bad = {n for n in cl if defs[n]['partial'] or n in wfrec or re.search(r'\bdecide\b|\bif\b', body[n])
           or any(o in body[n] for o in exok)}
    for n in sorted(b for b in bad - hand if any(o in body[b] for o in exok)):
        print('! 고전적 ∃ 생성자를 부르는데 손 쌍둥이가 없음:', n)
    for n in sorted(bad & wfrec - hand):
        print('! 정초 재귀인데 손 쌍둥이가 없음:', n)
    need = set(bad)
    ch = True
    while ch:
        ch = False
        for n in cl:
            if n not in need and calls[n] & need:
                need.add(n)
                ch = True
    # 강연결 묶음
    def reach(a):
        seen, st = set(), [a]
        while st:
            x = st.pop()
            for y in calls[x] & need:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return seen
    R = {n: reach(n) for n in need}
    scc = {n: frozenset([n] + [m for m in R[n] if n in R[m]]) for n in need}
    rec = {n: (n in R[n]) for n in need}
    # 순서: 피호출자 먼저
    order, done = [], set()

    def visit(n, stk=()):
        if n in done or n in stk:
            return
        for g in sorted(scc[n]):
            for m in sorted(calls[g] & need):
                if m not in scc[n]:
                    visit(m, stk + (n,))
        for m in sorted(scc[n]):
            if m not in done:
                done.add(m)
                order.append(m)
    for n in sorted(need):
        visit(n)
    kind = {}
    for n in order:
        if n in hand:
            kind[n] = 'EQ'
        elif rec[n] or any(kind.get(m) == 'LE' for m in calls[n] & need if m not in scc[n]):
            kind[n] = 'LE'
        else:
            kind[n] = 'EQ'
    # 같은 묶음은 같은 종류
    for n in order:
        if n not in hand and any(kind[m] == 'LE' for m in scc[n]):
            kind[n] = 'LE'
    sig = {n: split_params(defs[n]['head']) for n in need}
    ftype = {n: fun_type(*sig[n]) for n in need}
    for n in need:
        if kind[n] == 'LE' and not sig[n][1].startswith('Option'):
            print('! LE인데 Option이 아님:', n, sig[n][1])

    res = ['import Jeongbon.Valid.FreeT', '',
           '/-! # 명세 함수의 계산되는 쌍둥이 (생성됨: gen/fixgen.py, 무신뢰) -/', '',
           'set_option autoImplicit false', 'set_option match.ignoreUnusedAlts true',
           'set_option linter.unusedVariables false', 'set_option maxHeartbeats 4000000', 'set_option maxRecDepth 200000', '',
           'namespace Jeongbon.Valid', 'open Jeongbon.Wasm Lean.Order', '', 'noncomputable section', '',
           'theorem opt_le_some {α : Type} {x y : Option α} {r : α} (h : x ⊑ y) (e : x = some r) : y = some r := by',
           '  subst e; cases h; rfl', '',
           'theorem mono_some {α : Type} [PartialOrder α] {β : Type} {F : α → Option β} (hm : monotone F) {a b : α}',
           '    (hab : a ⊑ b) {r : β} (h : F a = some r) : F b = some r := opt_le_some (hm a b hab) h', '',
           'def fuelF : Nat := %s' % FUEL, '']

    def sub_calls(n, repl):
        b = body[n]
        for m in sorted(repl, key=len, reverse=True):
            b = tok[m].sub(lambda _m, r=repl[m]: r, b)
        return b

    def params_bind(n):
        return ' '.join(('(%s : %s)' if op == '(' else '{%s : %s}') % (p, t) for p, t, op in sig[n][0])

    def args_of(n):
        return ' '.join(p for p, _, _ in sig[n][0])

    def eq_tac(n, s_name):
        """«$n» = s_name … 꼴의 증명"""
        eqs = ['«c%s».eq' % m[2:-1] for m in calls[n] & need if kind[m] == 'EQ' and m not in scc[n]]
        return ('  funext %s\n  rw [%s.eq_def]\n  simp only [%s%s]\n  all_goals grind\n'
                % (args_of(n), n, s_name, ''.join(', ' + e + '.symm' for e in eqs)) if False else
                '  funext %s\n  rw [%s.eq_def]\n  simp only [%s%s]\n  all_goals grind\n'
                % (args_of(n), n, s_name, ''.join(', ←' + e for e in eqs)))

    emitted = set(hand)
    for n in order:
        if n in emitted:
            continue
        b = n[2:-1]   # 이름 몸통
        if kind[n] == 'EQ':
            repl = {m: '«c%s»' % m[2:-1] for m in calls[n] & need}
            res.append('def «c%s» %s : %s :=\n%s\n' % (b, params_bind(n), sig[n][1], sub_calls(n, repl)))
            eqs = ['«c%s».eq' % m[2:-1] for m in calls[n] & need]
            res.append('theorem «c%s».eq : «c%s» = %s := by\n  funext %s\n  rw [%s.eq_def]\n  first\n    | rfl\n    | (simp only [«c%s»%s]; done)\n    | (unfold «c%s»; rw [%s]; rfl)\n    | (simp only [«c%s»%s]; grind)\n'
                       % (b, b, n, args_of(n), n, b, ''.join(', ' + e for e in eqs), b, ', '.join(eqs) or 'id', b, ''.join(', ' + e for e in eqs)))
            emitted.add(n)
            continue
        grp = [m for m in order if m in scc[n]]
        outs = sorted({m for g in grp for m in calls[g] & need if kind[m] == 'LE' and m not in scc[n]})
        gs = grp + outs if rec[n] else outs
        gname = {m: 'g%d' % k for k, m in enumerate(gs)}
        for g in grp:
            gb = g[2:-1]
            repl = {}
            for m in calls[g] & need:
                repl[m] = gname[m] if m in gname else '«c%s»' % m[2:-1]
            gp = ' '.join('(%s : %s)' % (gname[m], ftype[m]) for m in gs)
            res.append('def «s%s» %s %s : %s :=\n%s\n' % (gb, gp, params_bind(g), sig[g][1], sub_calls(g, repl)))
            # 단조
            for k, m in enumerate(gs):
                others = ' '.join('(%s : %s)' % (gname[x], ftype[x]) for x in gs if x != m)
                app = ' '.join(gname[x] for x in gs)
                res.append('theorem «s%s».mono%d %s : monotone (fun (%s : %s) => «s%s» %s) := by\n'
                           '  unfold «s%s»; dsimp only\n'
                           '  repeat (apply monotone_of_monotone_apply; intro)\n'
                           '  repeat\' monotonicity\n'
                           % (gb, k, others, gname[m], ftype[m], gb, app, gb))
            # 고정점 등식
            eqs = ['«c%s».eq' % m[2:-1] for m in calls[g] & need if kind[m] == 'EQ' and m not in scc[n]]
            ee = ''.join(', ' + e for e in eqs)
            if eqs:
                res.append('theorem «s%s».eq : %s = «s%s» %s := by\n  funext %s\n  rw [%s.eq_def]\n  unfold «s%s»\n'
                           '  simp only [%s]\n  all_goals first\n    | rfl\n    | grind\n'
                           % (gb, g, gb, ' '.join(gs), args_of(g), g, gb, ', '.join(eqs)))
            else:
                res.append('theorem «s%s».eq : %s = «s%s» %s := by\n  funext %s\n  rw [%s.eq_def]\n  first\n    | rfl\n'
                           '    | (simp only [«s%s»%s]; done)\n    | (simp only [«s%s»%s]; grind)\n'
                           % (gb, g, gb, ' '.join(gs), args_of(g), g, gb, ee, gb, ee))

        def chain(g, cur):
            """«s$g» cur ⊑ «s$g» gs(명세) 사슬"""
            gb = g[2:-1]
            spec = list(gs)
            steps = []
            vals = list(cur)
            for k, m in enumerate(gs):
                lo = ' '.join(vals)
                hi_vals = vals[:k] + [spec[k]] + vals[k + 1:]
                others = ' '.join(v for j, v in enumerate(hi_vals) if j != k)
                steps.append(('«s%s».mono%d %s _ _ %s' % (gb, k, others, '%s'), k))
                vals = hi_vals
            return steps

        if rec[n]:
            res.append('mutual')
            for g in grp:
                gb = g[2:-1]
                nargs = len(sig[g][0])
                res.append('def «f%s» : Nat → %s\n  | 0 => fun %s => none\n  | k + 1 => «s%s» %s %s\n'
                           % (gb, ftype[g], ' '.join('_' for _ in range(nargs)), gb,
                              ' '.join('(«f%s» k)' % x[2:-1] for x in grp),
                              ' '.join('«c%s»' % x[2:-1] for x in outs)))
            res.append('end\n')
            for g in grp:
                gb = g[2:-1]
                res.append('def «c%s» : %s := «f%s» fuelF\n' % (gb, ftype[g], gb))
            # 귀납
            conj = ' ∧ '.join('(«f%s» k ⊑ %s)' % (g[2:-1], g) for g in grp)
            lines = ['theorem «f%s».le : ∀ k, %s := by' % (grp[0][2:-1], conj),
                     '  intro k',
                     '  induction k with',
                     ('  | zero => exact ⟨%s⟩' if len(grp) > 1 else '  | zero => exact %s') % ', '.join(
                         '(by intro %s; exact FlatOrder.rel.bot)' % ' '.join('_' for _ in sig[g][0]) for g in grp),
                     '  | succ k ih =>',
                     '    obtain ⟨%s⟩ := ih' % ', '.join('ih%d' % j for j in range(len(grp))) if len(grp) > 1
                     else '    have ih0 := ih',
                     ('    refine ⟨%s⟩' % ', '.join('?_' for _ in grp)) if len(grp) > 1 else '    refine ?_']
            for j, g in enumerate(grp):
                gb = g[2:-1]
                cur = ['(«f%s» k)' % x[2:-1] for x in grp] + ['«c%s»' % x[2:-1] for x in outs]
                hyp = ['ih%d' % grp.index(x) for x in grp] + ['«c%s».le' % x[2:-1] for x in outs]
                lines.append('    · show «s%s» %s ⊑ %s' % (gb, ' '.join(cur), g))
                lines.append('      rw [«s%s».eq]' % gb)
                vals = list(cur)
                for k, m in enumerate(gs):
                    hi = vals[:k] + [m] + vals[k + 1:]
                    others = ' '.join(v for i, v in enumerate(hi) if i != k)
                    lines.append('      refine PartialOrder.rel_trans («s%s».mono%d %s _ _ %s) ?_' % (gb, k, others, hyp[k]))
                    vals = hi
                lines.append('      exact PartialOrder.rel_refl')
            res.append('\n'.join(lines) + '\n')
            for j, g in enumerate(grp):
                res.append('theorem «c%s».le : «c%s» ⊑ %s := («f%s».le fuelF)%s\n'
                           % (g[2:-1], g[2:-1], g, grp[0][2:-1],
                              '' if len(grp) == 1 else '.' + '.'.join(['2'] * j + (['1'] if j < len(grp) - 1 else []))))
        else:
            g = grp[0]
            gb = g[2:-1]
            res.append('def «c%s» : %s := «s%s» %s\n' % (gb, ftype[g], gb, ' '.join('«c%s»' % x[2:-1] for x in outs)))
            lines = ['theorem «c%s».le : «c%s» ⊑ %s := by' % (gb, gb, g),
                     '  show «s%s» %s ⊑ %s' % (gb, ' '.join('«c%s»' % x[2:-1] for x in outs), g),
                     '  rw [«s%s».eq]' % gb]
            vals = ['«c%s»' % x[2:-1] for x in outs]
            for k, m in enumerate(gs):
                hi = vals[:k] + [m] + vals[k + 1:]
                others = ' '.join(v for i, v in enumerate(hi) if i != k)
                lines.append('  refine PartialOrder.rel_trans («s%s».mono%d %s _ _ «c%s».le) ?_' % (gb, k, others, m[2:-1]))
                vals = hi
            lines.append('  exact PartialOrder.rel_refl')
            res.append('\n'.join(lines) + '\n')
        emitted.update(grp)
    res += ['end', '', 'end Jeongbon.Valid', '']
    open(out, 'w').write('\n'.join(res))
    json.dump({n: {'kind': kind[n], 'type': ftype[n]} for n in need}, open(outj, 'w'), ensure_ascii=False, indent=0)
    print('쌍둥이', len(need), 'EQ', sum(1 for n in need if kind[n] == 'EQ'), 'LE', sum(1 for n in need if kind[n] == 'LE'))


if __name__ == '__main__':
    main()
