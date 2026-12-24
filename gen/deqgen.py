#!/usr/bin/env python3
"""명세 타입의 같음 판정 생성기 (무신뢰).

`deriving DecidableEq`는 안에 목록을 품는 mutual 타입을 못 다룬다. 그런 묶음은
생성자 쌍마다 갈래를 쓴 `decEq_T : (a b : T) → Decidable (a = b)`를 구조적 재귀로 만든다
(커널이 펼 수 있게: 정초 재귀는 커널 계산에서 멈춘다)
(대각선 갈래는 필드를 차례로 비교, 나머지는 `noConfusion`). 품은 `List T`/`list T`마다
보조 함수를 함께 두어 구조적 재귀가 되게 한다. 나머지 타입은 `deriving`을 쓴다.

쓰기: python3 gen/deqgen.py OUT.lean
"""
import re
import sys

SPEC = 'Jeongbon/Trusted/Wasm/Spec.lean'
L = open(SPEC).read().split('\n')


def parse_groups():
    groups, mut = [], None
    ctors = {}
    for i, ln in enumerate(L):
        if ln == 'mutual':
            mut = []
            continue
        if ln == 'end' and mut is not None:
            if mut:
                groups.append(mut)
            mut = None
            continue
        n = None
        m = re.match(r'inductive (\S+?)( \(.*\))? where$', ln)
        if m and not m.group(1).endswith('.wf'):
            n = m.group(1)
            cs = []
            j = i + 1
            while j < len(L) and L[j].startswith('  | '):
                t = L[j][4:]
                name = t.split(' ')[0]
                fields = re.findall(r'\((\S+) : ((?:[^()]|\([^()]*\))*)\)', t[len(name):])
                cs.append((name, [f[1].strip() for f in fields]))
                j += 1
            ctors[n] = cs
        m = re.match(r'structure (\S+?)( .*)? where$', ln)
        if m:
            n = m.group(1)
        if n:
            if mut is not None:
                mut.append(n)
            else:
                groups.append([n])
    return groups, ctors


GROUPS, CTORS = parse_groups()

# abbrev 이름 → 쓰는 타입 이름들, structure 필드
ABBR = {}
for ln in L:
    m = re.match(r'abbrev (\S+) .*: Type := (.*)$', ln)
    if m:
        ABBR[m.group(1)] = set(re.findall(r'[A-Za-z_«»*?\'0-9]+', m.group(2)))
ABBR_DEPS = {}
for i, ln in enumerate(L):
    m = re.match(r'structure (\S+?)( .*)? where$', ln)
    if m:
        deps = set()
        j = i + 1
        while j < len(L) and L[j].startswith('  ') and ' : ' in L[j]:
            deps |= set(re.findall(r'[A-Za-z_«»*?\'0-9]+', L[j].split(' : ', 1)[1]))
            j += 1
        ABBR_DEPS[m.group(1)] = deps


def nested(group):
    """묶음 타입이 품은 List/list/Option 묶음 타입들"""
    need = set()
    for t in group:
        for _, fs in CTORS[t]:
            for f in fs:
                f = f.strip()
                m = re.fullmatch(r'(List|list|Option) \(?([^()]+?)\)?', f)
                if m and m.group(2) in group:
                    need.add((m.group(1), m.group(2)))
                    if m.group(1) == 'list':
                        need.add(('List', m.group(2)))
    return need


def fname(kind, t):
    t = t.replace('«', '').replace('»', '')
    return 'decEq_%s' % t if kind is None else 'decEq_%s_%s' % (kind, t)


def field_dec(f, group):
    f = f.strip()
    m = re.fullmatch(r'\(?([^()\s]+)\)?', f)
    if m and m.group(1) in group:
        return fname(None, m.group(1))
    m = re.fullmatch(r'(List|list|Option) \(?([^()]+?)\)?', f)
    if m and m.group(2) in group:
        return fname(m.group(1), m.group(2))
    return 'decEq'


def gen_group(group):
    out = ['mutual']
    for t in group:
        cs = CTORS[t]
        arms = []
        for a, fa in cs:
            for b, fb in cs:
                xs = ['x%d' % k for k in range(len(fa))]
                ys = ['y%d' % k for k in range(len(fb))]
                pa = ('.%s %s' % (a, ' '.join(xs))).strip()
                pb = ('.%s %s' % (b, ' '.join(ys))).strip()
                if a != b:
                    arms.append('  | %s, %s => isFalse (fun e => %s.noConfusion e)' % (pa, pb, t))
                    continue
                if not fa:
                    arms.append('  | %s, %s => isTrue rfl' % (pa, pb))
                    continue
                body = []
                ind = '    '
                for k, f in enumerate(fa):
                    proj = '(%s.%s.inj e)' % (t, a)
                    if len(fa) > 1:
                        proj += '.2' * k + ('.1' if k < len(fa) - 1 else '')
                    body.append(ind + 'match %s x%d y%d with' % (field_dec(f, group), k, k))
                    body.append(ind + '| isFalse h => isFalse (fun e => h %s)' % proj)
                    body.append(ind + '| isTrue h%d =>' % k)
                subs = ' '.join('h%d' % k for k in range(len(fa)))
                body.append(ind + '  isTrue (by subst %s; rfl)' % subs)
                arms.append('  | %s, %s =>\n%s' % (pa, pb, '\n'.join(body)))
        out.append('def %s (a b : %s) : Decidable (a = b) := match a, b with\n%s\ntermination_by structural a\n'
                   % (fname(None, t), t, '\n'.join(arms)))
    for kind, t in sorted(nested(group)):
        f = fname(kind, t)
        el = fname(None, t)
        if kind == 'List':
            out.append('''def %s (a b : List %s) : Decidable (a = b) := match a, b with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match %s x y with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h0 =>
      match %s xs ys with
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
      | isTrue h1 => isTrue (by subst h0 h1; rfl)
termination_by structural a
''' % (f, t, el, f))
        elif kind == 'list':
            out.append('''def %s (a b : list %s) : Decidable (a = b) := match a, b with
  | .«%%» xs, .«%%» ys =>
    match %s xs ys with
    | isFalse h => isFalse (fun e => h (list.«%%».inj e))
    | isTrue h => isTrue (by subst h; rfl)
termination_by structural a
''' % (f, t, fname('List', t)))
        else:
            out.append('''def %s (a b : Option %s) : Decidable (a = b) := match a, b with
  | none, none => isTrue rfl
  | none, some _ => isFalse (fun e => by cases e)
  | some _, none => isFalse (fun e => by cases e)
  | some x, some y =>
    match %s x y with
    | isFalse h => isFalse (fun e => h (Option.some.inj e))
    | isTrue h => isTrue (by subst h; rfl)
termination_by structural a
''' % (f, t, el))
    out.append('end\n')
    for t in group:
        out.append('instance : DecidableEq %s := %s' % (t, fname(None, t)))
    return '\n'.join(out) + '\n'


def main():
    manual = set(sys.argv[2:])
    o = ['import Jeongbon.Trusted.Wasm.Spec', '', '/-! # 명세 타입의 같음 판정 (gen/deqgen.py가 생성, 무신뢰) -/', '',
         'namespace Jeongbon.Wasm', '']
    # instr처럼 생성자가 많은 자기 품기 타입은 같음 판정을 두지 않는다(검사기에 필요 없다).
    skip = {'instr', 'num_', 'vec_', 'lit_', 'pack_', 'lane_', 'frame', 'globalinst', 'funcinst', 'structinst', 'arrayinst', 'exninst'}
    changed = True
    while changed:
        changed = False
        for t, cs in CTORS.items():
            if t in skip:
                continue
            toks = set(re.findall(r'[A-Za-z_«»*?\'0-9]+', ' '.join(' '.join(fs) for _, fs in cs)))
            if toks & skip or (t in ABBR_DEPS and ABBR_DEPS[t] & skip):
                skip.add(t)
                changed = True
        for a, deps in ABBR_DEPS.items():
            if a not in skip and deps & skip:
                skip.add(a)
                changed = True
        for a, deps in ABBR.items():
            if a not in skip and deps & skip:
                skip.add(a)
                changed = True
    for g in GROUPS:
        if any(t in skip for t in g):
            o.append('-- 같음 판정 없음: %s' % ', '.join(g))
            continue
        if any(t in manual for t in g):
            o.append(gen_group(g))
        else:
            o.append('deriving instance DecidableEq for %s' % ', '.join(g))
    o += ['', 'end Jeongbon.Wasm']
    open(sys.argv[1], 'w').write('\n'.join(o) + '\n')


if __name__ == '__main__':
    main()
