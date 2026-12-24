#!/usr/bin/env python3
"""디코드 파서의 건전성 정리 생성기 (무신뢰, design.md 8.2 "디코드와 검증 규칙").

`gen/decgen.py`가 만든 파서마다
  snd_G : pG f s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r ∧ G b v
를 낸다(`W`는 값 타입의 적격, 없으면 `∃`만). 적격은 결론이다(명세의 `list.wf`가 원소 적격을 담지 않으므로). 갈래 몸통마다 정리 하나, 고르기 함수의 정리 하나.
출력은 Lean 커널이 검사한다.

쓰기: python3 gen/sndgen.py OUT.lean MODULE G1 G2 ...   (decgen.py와 같은 문법 목록)
"""
import re
import sys

import decgen as D

SRC = open(D.SPEC).read()


def has_wf(t):
    return re.search(r'^(def|inductive|abbrev) %s\.wf ' % re.escape(t), SRC, re.M) is not None


def W_of(typ):
    """값 타입의 적격 술어(Lean 식) 또는 None"""
    t = D.strip_parens(typ, tuple_ok=False)
    m = re.fullmatch(r'List \((.*)\)', t) or re.fullmatch(r'List (\S+)', t)
    if m:
        w = W_of(m.group(1))
        return None if w is None else '(fun l => ∀ x ∈ l, %s x)' % w
    if re.fullmatch(r"[A-Za-z_'0-9«»]+", t) and has_wf(t):
        # list 별칭이면 원소 적격도 담는다(명세의 list.wf는 길이만 본다)
        m = re.search(r'^abbrev %s : Type := list \((.*)\)$' % re.escape(t), SRC, re.M)
        if m:
            w = W_of(m.group(1))
            if w is not None:
                return '(fun v => %s.wf v ∧ ∀ x ∈ lelems v, %s x)' % (t, w)
        return t + '.wf'
    return None


def Wapp(W, x):
    m = re.fullmatch(r'\(fun v => (.*)\)', W) if W else None
    if m and x == 'v':
        return '(%s)' % m.group(1)
    m = re.fullmatch(r'\(fun l => ∀ x ∈ l, (.*) x\)', W) if W else None
    if m:
        return '(∀ x ∈ %s, %s x)' % (x, m.group(1))
    return '%s %s' % (W, x)


def concl(W, S0, name):
    body = '∃ b, %s = b ++ r ∧ %s b v' % (S0, name)
    return '%s ∧ %s' % (Wapp(W, 'v'), body) if W else body


def hpi_ty(typ, W, name):
    return '(hpi : ∀ {s : List Nat} {v : %s} {r : List Nat}, pi s = some (v, r) → AllB s → %s)' % (typ, concl(W, 's', name))


# 손으로 쓴 자식 파서의 건전성 정리: 파서 머리 → (정리, 적격 가정을 받는가)
HAND = {
    'pu32': ("snd_u32'", True), 'pu64': ("snd_u64'", True), 'puN': ("snd_uN'", True), 'psN': ("snd_sN'", True),
    'piN': ("snd_iN'", True), 'pfN': ("snd_fN'", True), 'pbyteF': ("snd_byteF'", True),
    'plimits': ("snd_limits'", True),
}
# 생성·손 문법의 값 타입(적격 가정 여부를 정함)
TYPES = {'Blaneidx': 'laneidx', 'Bmemarg': 'memidxop', 'Bheaptype': 'heaptype', 'Breftype': 'reftype',
         'Bvaltype': 'valtype', 'Bblocktype': 'blocktype', 'Bname': 'name', 'Btable': 'table'}


def child_snd(g, gargs):
    """자식 문법의 건전성 정리 항과 적격을 내는가"""
    if g == 'Blist':
        elem = D.strip_parens(gargs[1])
        se, we = child_snd(elem, [])
        if not we:
            return '(snd_list (W := fun _ => True) (fun h hs _ => %s h hs))' % se, False
        return "(snd_list' (fun h hs => %s h hs))" % se, True
    p, _ = D.parser_of(g, gargs, 'f')
    head = p.split()[0]
    if head in HAND:
        return HAND[head]
    typ = TYPES.get(g)
    if typ is None:
        try:
            head = D.inductive(g)[0]
            typ = '(' + D.strip_parens(head.split('List Nat → ', 1)[1].rsplit(' → Prop', 1)[0], tuple_ok=False) + ')'
        except Exception:
            typ = None
    w = W_of(typ) if typ else None
    return 'snd_' + g, ('L' if w.startswith('(fun v =>') else True) if w is not None else False


def bexpr(p, v, names):
    """바이트 변수 v를 자식 바이트 이름으로 쓴 식"""
    if v in p.seq:
        return '(' + ' ++ '.join(bexpr(p, x, names) for x in p.seq[v]) + ')'
    if v in p.alias and re.fullmatch(D.VAR, p.alias[v]):
        return bexpr(p, p.alias[v], names)
    if v in p.lit:
        return '[%d]' % p.lit[v]
    if v in p.flat:
        return '(List.flatten %s)' % names[('ws', p.flat[v])]
    if v in p.child:
        return names[('b', v)]
    raise Exception('%s.%s: %s' % (p.g, p.c, v))


def branch(name, typ, p, rest, pre, recursive, W, key=None):
    """갈래 몸통 `p.bname`의 건전성 정리. pre: 고르기가 이미 읽은 잎들(리터럴 또는 u32 부명령)."""
    fuel = 'g' if recursive else 'f'
    L = []
    params = []
    if recursive:
        params.append('{pi : P %s} {g : Nat}' % typ)
        params.append(hpi_ty(typ, W, name))
        app = '%s pi g s' % p.bname
    else:
        params.append('{f : Nat}')
        app = '%s f s' % p.bname
    names = {}
    pre_e = []
    for lf in pre:
        if lf[0] == 'lit':
            pre_e.append('[%d]' % lf[1])
        else:
            params.append('{bu : List Nat} (du : Bu32 bu (.«%%» %d))' % (key[-1] if isinstance(key, tuple) else key))
            bv = [b for b, c in p.child.items() if c[0] == lf[1]][0]
            names[('b', bv)] = 'bu'
            names[('d', bv)] = 'du'
            pre_e.append('bu')
    params.append('{s : List Nat} {v : %s} {r : List Nat}' % typ)
    params.append('(h : %s = some (v, r)) (hs : AllB s)' % app)
    S0 = 's'
    for x in reversed(pre_e):
        S0 = ('%s :: %s' % (x[1:-1], S0)) if x.startswith('[') else ('(%s ++ %s)' % (x, S0))
    if S0.startswith('(') and S0.endswith(')') and S0.count('(') == 1:
        S0 = S0[1:-1]
    PREB = ' ++ '.join(pre_e) + ' ++ ' if pre_e else ''
    L.append('theorem snd_%s %s :\n    %s := by' % (p.bname, ' '.join(params), concl(W, S0, name)))
    L.append('  unfold %s at h' % p.bname)
    L.append('  split_ok')
    L.append('  name_eqs')
    L.append('  cases h')
    if p.comp:
        L.append('  comp_inv')
    k = 0
    rest_e = []
    extra = []
    unh = []
    unh_at = []
    for j, lf in enumerate(rest):
        if lf[0] == 'lit':
            rest_e.append('[%d]' % lf[1])
            continue
        k += 1
        if lf[0] == 'child':
            _, i, g, gargs, pat = lf
            bv = [b for b, c in p.child.items() if c[0] == i][0]
            if g == name:
                snd, w = 'hpi', (('L' if W.startswith('(fun v =>') else True) if W else False)
            else:
                snd, w = child_snd(g, gargs)
            if w == 'L':
                L.append('  obtain ⟨⟨wf%d, ew%d⟩, b%d, rfl, d%d⟩ := %s e%d (by allb)' % (j, j, j, j, snd, k))
            elif w:
                L.append('  obtain ⟨wf%d, b%d, rfl, d%d⟩ := %s e%d (by allb)' % (j, j, j, snd, k))
            else:
                L.append('  obtain ⟨b%d, rfl, d%d⟩ := %s e%d (by allb)' % (j, j, snd, k))
            names[('b', bv)] = 'b%d' % j
            names[('d', bv)] = 'd%d' % j
            rest_e.append('b%d' % j)
            binders = dict(p.binders)
            inv = []
            pat2 = pat
            if pat in p.comp:
                pat2 = D.term_pattern(D.ctor_term(p.comp[pat][1]), inv)
                for x in inv:
                    extra.append('(%s := .«%%» t_%s)' % (x, x))
            if 'List.map (fun' in pat2:
                names[('d', bv)] = "(by simpa only [List.map_id'] using d%d)" % j
            if '«%»' in pat2 or 'List.map' in pat2:
                here = []
                for x in re.findall(r"«([^»%]+)»|([A-Za-z_][A-Za-z0-9_']*)", pat2):
                    q = bool(x[0])
                    x = x[0] or x[1]
                    xs = '«%s»' % x if q else x
                    if xs in binders and x not in inv and not re.fullmatch(D.VAR, x) and ("(%s := %s)" % (xs, xs)) not in extra:
                        extra.append('(%s := %s)' % (xs, xs))
                        unh.append(xs)
                        here.append(xs)
                if here:
                    unh_at.append('  unhide_at e%d %s' % (k, ' '.join(here)))
        elif lf[0] == 'iter':
            _, w, i, eg, egargs, epat, lst = lf
            if eg == name:
                snd, we = 'hpi', bool(W)
            elif eg == 'Binstr':
                snd, we = 'snd_Binstr', True
            else:
                snd, we = child_snd(eg, egargs)
            star = eg == name or eg == 'Binstr'
            if not we:
                inner = '(W := fun _ => True) (fun h hs _ => %s h hs)' % snd
                if star:
                    L.append('  obtain ⟨ws%d, rfl, E%d, -⟩ := snd_star %s _ _ _ _ e%d (by allb) (fun _ _ => trivial)' % (j, j, inner, k))
                else:
                    L.append('  obtain ⟨ws%d, rfl, L%d, E%d⟩ := snd_rep %s _ _ _ _ e%d (by allb) (fun _ _ => trivial)' % (j, j, j, inner, k))
            else:
                inner = 'hpi' if snd == 'hpi' else '(fun h hs => %s h hs)' % snd
                if star:
                    L.append("  obtain ⟨wf%d, ws%d, rfl, E%d, -⟩ := snd_star' %s _ _ _ _ e%d (by allb)" % (j, j, j, inner, k))
                else:
                    L.append("  obtain ⟨wf%d, ws%d, rfl, L%d, E%d⟩ := snd_rep' %s _ _ _ _ e%d (by allb)" % (j, j, j, j, inner, k))
            L.append('  have EL%d := E%d.1' % (j, j))
            names[('ws', w)] = 'ws%d' % j
            names[('E', w)] = 'E%d' % j
            rest_e.append('(List.flatten ws%d)' % j)
    REST = ' ++ '.join(rest_e) if rest_e else '[]'
    RI = len(L)
    L.append(None)
    # 생성 규칙 적용
    args = []
    bvars = set(p.seq) | set(p.lit) | set(p.flat) | set(p.child) | set(x for x in p.alias if re.fullmatch(D.VAR, x))
    bvars.add(p.bytes)
    for v in sorted(bvars, key=lambda x: int(x[1:]) if re.fullmatch(D.VAR, x) else 0):
        if re.fullmatch(D.VAR, v):
            args.append('(%s := %s)' % (v, bexpr(p, v, names)))
    for w in p.forall:
        if ('ws', w) in names:
            args.append('(%s := %s)' % (w, names[('ws', w)]))
    pf = []
    for i, h0 in enumerate(p.hyps):
        h = D.strip_parens(h0)
        pf.append(hyp_proof(p, i, h, names))
    if extra:
        L += unh_at
        L.append('  unhide' + ''.join(' ' + x for x in unh))
    if W:
        L[RI] = '  refine ⟨?_, %s, by simp, ?_⟩\n  rotate_left' % bexpr(p, p.bytes, names)
        if '«$concat_»' in p.concl:
            L[RI] += "\n  conv => arg 2; simp only [← concat_eq]"
    else:
        L[RI] = '  refine ⟨%s, by simp, ?_⟩' % bexpr(p, p.bytes, names)
    tacs = []
    pf2 = []
    for x in pf:
        m = re.fullmatch(r'\(by (.*)\)', x)
        if m:
            tacs.append(m.group(1))
            pf2.append('?_')
        else:
            pf2.append(x)
    L.append('  refine %s.%s %s %s %s' % (name, p.c, ' '.join(args), ' '.join(extra), ' '.join(pf2)))
    for t in tacs:
        L.append('  · %s' % t)
    if W:
        L.append('  wf_build')
    return '\n'.join(L) + '\n'


def hyp_proof(p, i, h, names):
    if '.wf' in h or (h.startswith('∀ v') and ' ∈ ' in h.split(',')[0]):
        return '(by wfa)'
    for v, (j, g, gargs, pat) in p.child.items():
        if j == i:
            return names[('d', v)]
    for w, (j, eg, egargs, epat, lst) in p.forall.items():
        if j == i:
            return names[('E', w)] + '.2'
    if any(j == i for j, _ in p.lens):
        return '(by lena)'
    if any(c[0] == i for c in p.comp.values()):
        return '(by compa)'
    m = re.fullmatch(r'(\S+) = (.*)', h)
    if m:
        return 'rfl'
    return '(by conda)'


def dispatch(name, typ, info, W):
    pname = info['pname']
    pre = []
    for k0 in sorted(info.get('sub') or {}):
        rec = info['recursive']
        if rec:
            ps = '{pi : P %s} {g : Nat} %s' % (typ, hpi_ty(typ, W, name))
            app = '%s.d%d pi g c s' % (pname, k0)
        else:
            ps = '{f : Nat}'
            app = '%s.d%d f c s' % (pname, k0)
        pre.append('\n'.join([
            'theorem snd_%s.d%d %s {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%%» c)) {s : List Nat} {v : %s} {r : List Nat}' % (pname, k0, ps, typ),
            '    (h : %s = some (v, r)) (hs : AllB s) :' % app,
            '    %s := by' % concl(W, '%d :: (bu ++ s)' % k0, name),
            '  unfold %s.d%d at h' % (pname, k0),
            '  snd_disp']) + '\n')
    if info['kind'] != 'lit' and info['ents'] and all(e[0] == 'U' for e in info['ents']):
        # u32 열쇠 고르기 함수
        pre.append('\n'.join([
            'theorem snd_%s.d {f : Nat} {c : Nat} {bu : List Nat} (du : Bu32 bu (.«%%» c)) {s : List Nat} {v : %s} {r : List Nat}' % (pname, typ),
            '    (h : %s.d f c s = some (v, r)) (hs : AllB s) :' % pname,
            '    %s := by' % concl(W, 'bu ++ s', name),
            '  unfold %s.d at h' % pname,
            '  snd_disp']) + '\n')
    return '\n'.join(pre) + dispatch0(name, typ, info, W)


def dispatch0(name, typ, info, W):
    pname = info['pname']
    if info['kind'] == 'lit' and info['recursive']:
        L = ['theorem snd_%s_aux : ∀ (g : Nat) {s : List Nat} {v : %s} {r : List Nat}, %s g s = some (v, r) → AllB s →' % (name, typ, pname),
             '    %s := by' % concl(W, 's', name),
             '  intro g',
             '  induction g with',
             '  | zero => intro s v r h; simp [%s] at h' % pname,
             '  | succ g ih =>',
             '    intro s v r h hs',
             '    unfold %s at h' % pname,
             '    snd_disp',
             '',
             'theorem snd_%s {f : Nat} {s : List Nat} {v : %s} {r : List Nat} (h : %s f s = some (v, r)) (hs : AllB s) :' % (name, typ, pname),
             '    %s := snd_%s_aux f h hs' % (concl(W, 's', name), name)]
        return '\n'.join(L) + '\n'
    L = ['theorem snd_%s {f : Nat} {s : List Nat} {v : %s} {r : List Nat} (h : %s f s = some (v, r)) (hs : AllB s) :' % (name, typ, pname),
         '    %s := by' % concl(W, 's', name),
         '  unfold %s at h' % pname,
         '  snd_disp']
    return '\n'.join(L) + '\n'


def ok_rules():
    names = re.findall(r'^theorem (okc_\S+_eq) ', open('Jeongbon/Decode/OkC.lean').read(), re.M)
    names += re.findall(r'^theorem (\S+_ok_eq) ', open('Jeongbon/Decode/Shape.lean').read(), re.M)
    names += ['inv_fbytes_eq', 'inv_ibytes_eq']
    return ('macro_rules | `(tactic| ok_rw) => `(tactic| simp only [%s])\n' % ', '.join(names))


def main():
    out_path, mod = sys.argv[1], sys.argv[2]
    specs = sys.argv[3:]
    out = [''.join('import %s\n' % m for m in mod.split(',')),
           '/-! # 생성된 파서 건전성 정리 (gen/sndgen.py, 무신뢰) -/\n',
           'namespace Jeongbon.Decode',
           'open Jeongbon.Wasm\n',
           'set_option maxHeartbeats 1000000\n',
           ok_rules()]
    sink = []
    todo = []
    for sp in specs:
        emit = not sp.startswith('!')
        sp = sp.lstrip('!')
        if ':' in sp:
            name, typ = sp.split(':', 1)
        else:
            name = sp
            head = D.inductive(name)[0]
            typ = '(' + D.strip_parens(head.split('List Nat → ', 1)[1].rsplit(' → Prop', 1)[0], tuple_ok=False) + ')'
        TYPES[name] = typ
        D.gen_grammar(name, typ, sink)
        if emit:
            todo.append(name)
    for name in todo:
        info = D.INFO[name]
        typ = info['typ']
        W = W_of(typ)
        out.append('/-! ## %s -/\n' % name)
        if info['kind'] == 'lit':
            rec = info['recursive']
            for key, (p, rest) in info['groups'].items():
                if (name, key) in D.OVERRIDE:
                    continue
                lv = p.leaves()
                pre = lv[:len(lv) - len(rest)]
                out.append(branch(name, typ, p, rest, pre, rec, W, key))
        else:
            for kind, key, p, rest in info['ents']:
                lv = p.leaves()
                pre = lv[:len(lv) - len(rest)]
                out.append(branch(name, typ, p, rest, pre, False, W, key))
        out.append(dispatch(name, typ, info, W))
    out.append('end Jeongbon.Decode\n')
    open(out_path, 'w').write('\n'.join(out))


if __name__ == '__main__':
    main()
