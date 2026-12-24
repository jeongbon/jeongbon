#!/usr/bin/env python3
"""타입 판정기 생성기 (무신뢰, design.md 8.2 검사기 설계 5).

Spec.lean의 귀납 관계 R마다 인증된 판정기
    sol_R (f) (입력…) : Option {o // context.wf C → R C 입력… o}
를 낸다. 규칙 하나의 판정:
  ① 입력을 결론의 패턴과 맞춘다(강제 변환 X.to_Y는 X의 생성자마다 갈래를 낸다).
  ② 남은 변수의 값을 찾는다(조회 등식, 함수인 관계, 스택, 힌트). 계산일 뿐 증명이 없다.
  ③ 모든 전제를 Bool로 다시 검사한다. 검사가 참이면 증명을 그 자리에서 만든다.
  ④ 결론의 출력을 낸다.
순환하는 관계 묶음은 연료 f 하나로 묶은 상호 재귀 정의다(f가 줄어든다).

쓰기: python3 gen/okgen.py OUT.lean
"""
import json
import os
import re
import sys

# 명세 함수의 계산되는 쌍둥이 (gen/fixgen.py가 만든 목록): 이름 → {kind: EQ|LE, type}
TW = json.load(open('gen/comp.json')) if os.path.exists('gen/comp.json') else {}


def tw_name(n):
    return '«c%s»' % n[2:-1]


# 고전적 판정을 쓰는 생성자 검사의 계산되는 쌍둥이(Decode/Shape.lean 손, Decode/OkC.lean 생성)
OKC = {'@ishape.«%».ok?': ('ishapeOk', 'ishape_ok_eq'), '@bshape.«%».ok?': ('bshapeOk', 'bshape_ok_eq'),
       '@instr.VEXTRACT_LANE.ok?': ('vextractOk', 'vextract_ok_eq'),
       '@instr.VSHUFFLE.ok?': ('vshuffleOk', 'vshuffle_ok_eq')}
for _ln in open('gen/okc.txt'):
    _o, _c = _ln.split()
    OKC['@' + _o] = (_c, _c + '_eq')


def tw_sub(s):
    for o, (c, _) in OKC.items():
        s = s.replace(o + ' ', 'Jeongbon.Decode.%s ' % c)
    s = s.replace('«$disjoint_» (name) ', 'disjN ')
    s = re.sub(r'«\$disjoint_» \((?:[^()]|\([^()]*\))*\) ', 'disjB ', s)
    for n in sorted(TW, key=len, reverse=True):
        if n in s:
            s = s.replace(n, tw_name(n))
    return s


def tw_proof(p, h):
    """decide (쌍둥이로 바꾼 p) = true 에서 p의 증명"""
    used = [n for n in sorted(TW, key=len, reverse=True) if n in p]
    eqs = [n for n in used if TW[n]['kind'] == 'EQ']
    les = [n for n in used if TW[n]['kind'] == 'LE']
    out = 'have hh := of_decide_eq_true %s; ' % h
    oks = [e for o, (_, e) in OKC.items() if o + ' ' in p]
    if oks:
        out += 'simp only [%s] at hh; ' % ', '.join('← Jeongbon.Decode.' + e for e in oks)
    if les:
        parts = split_top(strip_parens(p, tuple_ok=False), ' = ')
        if len(parts) != 2:
            raise KeyError('쌍둥이 전이: 꼴이 E = R 이 아님: ' + p[:120])
        E, Rr = parts
        # 하나씩: 앞의 것은 명세로, 뒤의 것은 쌍둥이로 둔 채 g로 추상
        for k, n in enumerate(les):
            Ek = E
            for m in les[k + 1:]:
                Ek = Ek.replace(m, tw_name(m))
            for m in eqs:
                Ek = Ek.replace(m, tw_name(m))
            Ek = re.sub(r'\(match (\S+) with \| uN\.«%» x0 => x0\)', r'(\1).1', Ek)
            g = 'g_tw'
            F = Ek.replace(n, g)
            out += ('have hh := mono_some (F := fun (%s : %s) => %s) (by repeat\' monotonicity) %s.le hh; '
                    % (g, TW[n]['type'], F, tw_name(n)))
    if eqs:
        out += 'simp only [%s] at hh; ' % ', '.join(tw_name(n) + '.eq' for n in eqs)
    if '«$disjoint_» (name)' in p:
        out += 'have hh := disjN_sound hh; '
    if '«$disjoint_»' in p:
        out += 'simp only [← disj_eq] at hh; '
    return out

sys.path.insert(0, 'gen')
from decgen import split_top, strip_parens, args_of  # noqa: E402

SPEC = 'Jeongbon/Trusted/Wasm/Spec.lean'
SRC = open(SPEC).read()
LINES = SRC.split('\n')

# 관계마다 인자의 쓰임(i 입력, o 출력)
MODES = {
    'Numtype_ok': 'ii', 'Vectype_ok': 'ii', 'Packtype_ok': 'ii',
    'Valtype_ok': 'ii', 'Reftype_ok': 'ii', 'Heaptype_ok': 'ii', 'Typeuse_ok': 'ii',
    'Deftype_ok': 'ii', 'Rectype_ok2': 'iii', 'Subtype_ok2': 'iii',
    'Comptype_ok': 'ii', 'Fieldtype_ok': 'ii', 'Storagetype_ok': 'ii',
    'Resulttype_ok': 'ii', 'Instrtype_ok': 'ii', 'Localtype_ok': 'ii',
    'Memarg_ok': 'iii', 'Blocktype_ok': 'iio', 'Catch_ok': 'ii', 'Instr_ok': 'iio',
    'Defaultable': 'i', 'Nondefaultable': 'i',
}
# 2단계(Mod.lean): 모듈 수준 관계. 명령 열 기계(Instrs.lean) 뒤에 온다.
MODES2 = {
    'Limits_ok': 'iii', 'Tagtype_ok': 'ii', 'Globaltype_ok': 'ii', 'Memtype_ok': 'ii', 'Tabletype_ok': 'ii',
    'Externtype_ok': 'ii', 'Subtype_ok': 'iii', 'Rectype_ok': 'iii', 'Instr_const': 'ii', 'Expr_const': 'ii',
    'Expr_ok_const': 'iii', 'Type_ok': 'iio', 'Types_ok': 'iio', 'Tag_ok': 'iio', 'Global_ok': 'iio',
    'Globals_ok': 'iio', 'Mem_ok': 'iio', 'Table_ok': 'iio', 'Local_ok': 'iio', 'Func_ok': 'iio',
    'Datamode_ok': 'iio', 'Data_ok': 'iio', 'Elemmode_ok': 'iii', 'Elem_ok': 'iio', 'Start_ok': 'ii',
    'Import_ok': 'iio', 'Externidx_ok': 'iio', 'Export_ok': 'iiio', 'Module_ok': 'io',
}
ORDER2 = list(MODES2)
SKIP = {('Instr_ok', 'block'), ('Instr_ok', 'loop'), ('Instr_ok', '«if»'), ('Instr_ok', 'try_table')}
ORDER = ['Numtype_ok', 'Vectype_ok', 'Packtype_ok',
         'Valtype_ok', 'Reftype_ok', 'Heaptype_ok', 'Typeuse_ok', 'Deftype_ok', 'Rectype_ok2',
         'Subtype_ok2', 'Comptype_ok', 'Fieldtype_ok', 'Storagetype_ok', 'Resulttype_ok',
         'Instrtype_ok', 'Localtype_ok', 'Memarg_ok', 'Blocktype_ok', 'Catch_ok', 'Defaultable', 'Nondefaultable', 'Instr_ok']

# 손으로 쓴 판정(Sub.lean, 머리말): 관계 → (Bool 틀, 증명 틀). {1}…은 인자, {wf1}은 인자1 문맥의 적격 증명,
# {F}는 현재 연료(부분 타입의 이음에 쓰는 Typeuse_ok 판정 okT에 넘긴다).
HAND = {
    'Expand': ('expC {1} {2}', '(expC_sound {h})'),
    'Heaptype_sub': ('subH {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subH_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) _ _ _ {h})'),
    'Reftype_sub': ('subR {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subR_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) {h})'),
    'Valtype_sub': ('subV {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subV_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) {h})'),
    'Resulttype_sub': ('subRTr {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subRTr_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) {h})'),
    'Storagetype_sub': ('subS {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subS_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) {h})'),
    'Fieldtype_sub': ('subF {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subF_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) {h})'),
    'Comptype_sub': ('subC {1} (fun t => (sol_Typeuse_ok {F} {1} t).isSome) (fuelC {1}) {2} {3}', '(subC_sound {wf1} (fun t ht => ((sol_Typeuse_ok {F} {1} t).get ht).2 {wf1}) {h})'),
}

# 변수 찾기 힌트: 규칙 → [(변수, 식)]. hqN은 입력 패턴에서 풀지 못한 N번째 부분(나중에 같음을 검사).
HINTS = {
    ('Limits_ok', 'rule0'): [
        ("n'", "(match v4 with | .«[%..%]» (.«%» n) _ => n)"),
        ("«m?»", "(match v4 with | .«[%..%]» _ m => m.map (fun x => match x with | .«%» y => y))")],
    ('Tagtype_ok', 'rule0'): [
        ("«t_1*»", "(match expU C typeuse' with | some (.«FUNC%->%» (.«%» a) _) => a | _ => [])")],
    ('Externtype_ok', 'func'): [
        ("«t_1*»", "(match expU C typeuse' with | some (.«FUNC%->%» (.«%» a) _) => a | _ => [])"),
        ("«t_2*»", "(match expU C typeuse' with | some (.«FUNC%->%» _ (.«%» a)) => a | _ => [])")],
    ('Subtype_ok', 'rule0'): [
        ("«x*»", "hq0.filterMap (fun t => match t with | ._IDX x => some x | _ => none)"),
        ("«comptype'*»", "«x*».filterMap (fun x => match (C.TYPES[x.1]?).bind «$unrolldt» with | some (.SUB _ _ c) => some c | none => none)"),
        ("«yy**»", "«x*».filterMap (fun x => match (C.TYPES[x.1]?).bind «$unrolldt» with | some (.SUB _ us _) => some us | none => none)")],
    ('Type_ok', 'rule0'): [("x", "(@uN.«%» 32 C.TYPES.length)")],
    ('Func_ok', 'rule0'): [
        ("«lct*»", "«local*».map (fun l => match l with | .LOCAL t => .«%%» (if (sol_Defaultable t).isSome then .SET else .UNSET) t)")],
    ('Module_ok', 'rule0'): [
        ("«xt_I*»", "«import*».filterMap (fun i => solV (sol_Import_ok ({ TYPES := «dt'*», TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], RECS := [] } : context) i))"),
        ("«dt*»", "«func*».filterMap (fun f => match f with | .FUNC x _ _ => «dt'*»[x.1]?)"),
        ("«jt*»", "«tag*».filterMap (fun t => solV (sol_Tag_ok C' t))"),
        ("«gt*»", "(solV (sol_Globals_ok («global*».length + 1) C' «global*»)).getD []"),
        ("«mt*»", "«mem*».filterMap (fun m => solV (sol_Mem_ok C' m))"),
        ("«tt*»", "«table*».filterMap (fun t => solV (sol_Table_ok C' t))"),
        ("«ok*»", "«data*».map (fun _ => datatype.OK)"),
        ("«rt*»", "«elem*».map (fun e => match e with | .ELEM rt _ _ => rt)"),
        ("«nm*»", "«export*».map (fun e => match e with | .EXPORT nm _ => nm)"),
        ("«xt_E*»", "«export*».filterMap (fun e => match e with | .EXPORT nm _ => solV (sol_Export_ok C e nm))")],
    ('Subtype_ok2', 'rule0'): [
        ("«comptype'*»", "«typeuse*».filterMap (fun t => match «$unrollht_» C (typeuse.to_heaptype t) with | some (.SUB _ _ c) => some c | none => none)"),
        ("«typeuse'**»", "«typeuse*».filterMap (fun t => match «$unrollht_» C (typeuse.to_heaptype t) with | some (.SUB _ us _) => some us | none => none)"),
    ],
    ('Instr_ok', '«select-impl»'): [
        ("t", "selT stk"), ("t'", "selT' (selT stk)"), ("numtype'", "numOf (selT' (selT stk))"),
        ("vectype'", "vectype.V128")],
    ('Instr_ok', '«struct.new»'): [("«mut?*»", "stMuts C x"), ("«zt*»", "stZts C x")],
    ('Instr_ok', '«struct.new_default»'): [("«mut?*»", "stMuts C x"), ("«zt*»", "stZts C x")],
    ('Instrtype_ok', 'rule0'): [
        ("«lct*»", "«x*».filterMap (fun x => (C).LOCALS[(match x with | uN.«%» x0 => x0)]?)"),
    ],
}

ID = r"(?:«[^»]*»|[A-Za-z_][A-Za-z_0-9'!?]*)"


def ident_re(n):
    return re.compile(r'(?<![\w\'«.])' + re.escape(n) + r'(?![\w\'»])')


def occurs(n, t):
    return ident_re(n).search(t) is not None


# ---------------------------------------------------------------- 명세 읽기

def inductive_ctors():
    """귀납 타입마다 생성자 (이름, 인자 수)"""
    out = {}
    for m in re.finditer(r'^inductive (\S+)(?: [^\n]*?)? where\n((?:  \|.*\n)+)', SRC, re.M):
        cs = []
        for ln in m.group(2).split('\n'):
            if not ln.startswith('  | '):
                continue
            body = ln[4:]
            name = body.split(' ', 1)[0]
            n = len(re.findall(r'\((?:[^()]|\([^()]*\))*?:', body))
            cs.append((name, n))
        out[m.group(1)] = cs
    return out


CTORS = inductive_ctors()
CTORNAMES = {'%s.%s' % (t, c) for t, cs in CTORS.items() for c, _ in cs}

def ctor_fields(T):
    a = SRC.index('inductive %s where' % T)
    b = SRC.index('\n\n', a)
    out = {}
    for ln in SRC[a:b].split('\n')[1:]:
        ln = ln[4:]
        name = ln.split(' ', 1)[0]
        rest = ln[len(name):]
        fs = []
        depth, cur = 0, ''
        for c in rest:
            if c == '(':
                depth += 1
                if depth == 1:
                    cur = ''
                    continue
            if c == ')':
                depth -= 1
                if depth == 0:
                    fs.append(cur)
                    continue
            if depth >= 1:
                cur += c
        flds = []
        for f in fs:
            n, t = f.split(' : ', 1)
            flds.append((n.strip(), t.strip()))
        ren = {}
        res = []
        for j, (n, t) in enumerate(flds):
            for o, nn in ren.items():
                t = re.sub(r'(?<![\w\'«])' + re.escape(o) + r'(?![\w\'»])', nn, t)
            ren[n] = 'f%d' % j
            res.append(('f%d' % j, t))
        out[name] = res
    return out


INSTR = ctor_fields('instr')

COERCE = {}
for m in re.finditer(r'^def (\S+)\.to_(\S+) : \S+ → \S+\n((?:  \|.*\n)+)', SRC, re.M):
    COERCE['%s.to_%s' % (m.group(1), m.group(2))] = (m.group(1), m.group(2))


class Rule:
    pass


def parse_rel(R):
    i = [k for k, l in enumerate(LINES) if l.startswith('inductive %s :' % R)][0]
    head = LINES[i]
    tys = [strip_parens(x) for x in split_top(head.split(' : ', 1)[1], ' → ')[:-1]]
    rules = []
    i += 1
    while LINES[i].startswith('  | '):
        ln = LINES[i][4:]
        r = Rule()
        r.R = R
        r.name, body = ln.split(' : ', 1)
        r.binders = []
        if body.startswith('∀ '):
            bpart, body = body[2:].split(', ', 1)
            for g in re.findall(r'\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}', bpart):
                names, ty = g.split(' : ', 1)
                for n in names.split():
                    r.binders.append((n, ty))
        parts = split_top(body, ' → ')
        r.prems = []
        for p in parts[:-1]:
            p = p.strip()
            if p.startswith('∀ {'):
                bp, p = p[2:].split(', ', 1)
                for g in re.findall(r'\{([^{}]*)\}', bp):
                    names, ty = g.split(' : ', 1)
                    for n in names.split():
                        r.binders.append((n, ty))
            r.prems.append(p)
        r.concl = args_of(parts[-1])
        rules.append(r)
        i += 1
    return tys, rules


def cname(name):
    return re.sub(r'[^A-Za-z0-9_]', '_', name.replace('«', '').replace('»', ''))


# ---------------------------------------------------------------- 패턴

class Pat:
    """패턴 만들기. 묶이지 않은 변수는 묶고, 나머지는 _ (검사가 다시 본다)."""

    def __init__(self, unb, holes=None, names=()):
        self.unb = set(unb)
        self.names = names
        self.holes = holes     # 입력 패턴: 풀 수 없는 부분은 새 변수로 받고 나중에 같음을 검사
        self.got = []          # 이번에 묶인 변수
        self.post = []         # (변수, 역변환 이름, 새 이름): 강제 변환을 거친 변수
        self.k = 0

    def fresh(self):
        self.k += 1
        return 'q%d' % self.k

    def __call__(self, e):
        e = strip_parens(e)
        if e in self.unb and e not in self.got:
            self.got.append(e)
            return e
        if e.startswith('[') and e.endswith(']'):
            inner = e[1:-1].strip()
            if not inner:
                return '[]'
            return '[%s]' % ', '.join(self(x) for x in split_top(inner, ', '))
        m = re.fullmatch(r'\{ (.*) \} : \w+', e, re.S) or re.fullmatch(r'\{ (.*) \}', e, re.S)
        if m and ':=' in m.group(1):
            fs = []
            for f in split_top(m.group(1), ', '):
                k, v = f.split(' := ', 1)
                fs.append('%s := %s' % (k.strip(), self(v)))
            return '{ %s }' % ', '.join(fs)
        if e in ('none', 'true', 'false', '[]'):
            return e
        if re.fullmatch(r'@?\w+\.\w+|@?\w+\.«[^»]*»', e) and e.lstrip('@') in CTORNAMES:
            return e
        a = args_of(e)
        hd = a[0]
        if hd == 'some' and len(a) == 2:
            return '(some %s)' % self(a[1])
        if hd in COERCE and len(a) == 2:
            X, Y = COERCE[hd]
            inner = args_of(strip_parens(a[1]))
            ih = inner[0].lstrip('@')
            if ih.startswith(X + '.') and ih in CTORNAMES:
                c = ih[len(X) + 1:]
                if '%s.%s' % (Y, c) in CTORNAMES:
                    return '(@%s.%s %s)' % (Y, c, ' '.join(self(x) for x in inner[1:]))
        if hd == 'List.append' and len(a) == 3:
            l = strip_parens(a[1])
            if l.startswith('[') and l.endswith(']') and len(split_top(l[1:-1], ', ')) == 1:
                return '(%s :: %s)' % (self(l[1:-1]), self(a[2]))
            r_ = strip_parens(a[2])
            if r_.startswith('[') and r_.endswith(']') and len(split_top(r_[1:-1], ', ')) == 1:
                q = self.fresh()
                k = len(self.post)
                self.post.append(None)
                pa = self(a[1])
                px = self(r_[1:-1])
                self.post[k] = ('unsnoc', q, '(%s, %s)' % (pa, px))
                return q
            return '_'
        if hd.startswith('@') and hd[1:] in CTORNAMES:
            return '(%s %s)' % (hd, ' '.join(self(x) for x in a[1:])) if len(a) > 1 else hd
        if hd in COERCE and len(a) == 2:
            v = strip_parens(a[1])
            if v in self.unb and v not in self.got:
                q = self.fresh()
                self.got.append(v)
                self.post.append(('inv_' + cname(hd), q, v))
                return q
        if self.holes is not None and e != '_' and any(occurs(n, e) for n in self.names):
            q = 'hq%d' % len(self.holes)
            self.holes.append((q, e))
            return q
        return '_'


def final_value(E):
    """E가 결국 내는 값의 식: `… >>= fun _ => some (P)` 의 P, `some (P)` 의 P, ok?는 목록."""
    E = strip_parens(E)
    segs = split_top(E, ' >>= ')
    last = strip_parens(segs[-1])
    m = re.match(r'fun \S+ => (.*)$', last, re.S)
    if m and len(segs) > 1:
        last = strip_parens(m.group(1))
    if last.startswith('some '):
        return strip_parens(last[5:])
    m = re.match(r'@list\.«%»\.ok\? \((\w+)\) (.*)$', last, re.S)
    if m:
        return '@list.«%» (' + m.group(1) + ') ' + m.group(2)
    if len(segs) > 1:
        return final_value(' >>= '.join(segs[:-1])) if False else None
    return None


# ---------------------------------------------------------------- 전제 검사 (Bool, 증명)

class Gen:
    def __init__(self, rels):
        self.rels = rels          # 이름 → (tys, rules)
        self.cyc = set()

    def wfname(self, T):
        return 'wfB_' + cname(T)

    def ctx_wf(self, arg, env):
        a = strip_parens(arg)
        if a in env:
            return env[a]
        raise KeyError('문맥 적격 증명 없음: ' + a)

    def rel_call(self, a, h, env, fuel):
        R = a[0]
        args = a[1:]
        # 문맥 인자의 적격 증명이 없으면(문맥 글자 그대로 등) 그 자리에서 wfB_context로 검사한다
        ci = None
        if R in HAND:
            for k in range(len(args)):
                if '{wf%d}' % (k + 1) in HAND[R][1]:
                    ci = k
        elif R in self.rels and self.rels[R][0][0] == 'context':
            ci = 0
        if ci is not None and strip_parens(args[ci]) not in env:
            L = args[ci]
            env2 = dict(env)
            env2[strip_parens(L)] = '(wfB_context_sound (andT %s).1)' % h
            b, pf = self.rel_call0(a, '(andT %s).2' % h, env2, fuel)
            return '(wfB_context %s && %s)' % (L, b), pf
        return self.rel_call0(a, h, env, fuel)

    def rel_call0(self, a, h, env, fuel):
        R = a[0]
        args = a[1:]
        if R in HAND:
            bt, pt = HAND[R]
            fm = {str(k + 1): x for k, x in enumerate(args)}
            fm['h'] = h
            fm['F'] = fuel
            for k in range(len(args)):
                if '{wf%d}' % (k + 1) in pt:
                    fm['wf%d' % (k + 1)] = self.ctx_wf(args[k], env)
            for k, x in fm.items():
                bt = bt.replace('{%s}' % k, x)
                pt = pt.replace('{%s}' % k, x)
            return bt, pt
        if R in self.rels:
            tys, _ = self.rels[R]
            mode = MODES[R]
            ins = [x for x, m in zip(args, mode) if m == 'i']
            outs = [x for x, m in zip(args, mode) if m == 'o']
            hasC = tys[0] == 'context'
            f = (fuel + ' ') if R in self.cyc else ''
            call = 'sol_%s %s%s' % (R, f, ' '.join(ins))
            wf = (' ' + self.ctx_wf(args[0], env)) if hasC else ''
            if not outs:
                return '(%s).isSome' % call, '(isSomeP %s%s)' % (h, wf)
            return 'optEqS (%s) %s' % (call, outs[0]), '(optEqS_sound %s%s)' % (h, wf)
        if R == 'Instrs_ok':
            return 'bchk %s' % ' '.join(args), '(hb _ _ _ %s %s)' % (self.ctx_wf(args[0], env), h)
        raise KeyError('판정 없는 관계: ' + R)

    def prem(self, p, h, env, fuel):
        p = strip_parens(p, tuple_ok=False)
        cs = split_top(p, ' ∧ ')
        if len(cs) > 1 and not p.startswith('∀') and not p.startswith('∃'):
            hs = ['%sc%d' % (h, k) for k in range(len(cs))]
            bp = [self.prem(c, hh, env, fuel) for c, hh in zip(cs, hs)]
            lets = []
            un = h
            for k in range(len(cs) - 1):
                lets.append('obtain ⟨%s, %s⟩ := andT %s' % (hs[k], h + 'r%d' % k, un))
                un = h + 'r%d' % k
            lets.append('have %s := %s' % (hs[-1], un))
            return conj([b for b, _ in bp]), '(by %s; exact ⟨%s⟩)' % ('; '.join(lets), ', '.join(x for _, x in bp))
        m = re.fullmatch(r'∀ (\S+) ∈ (.+?), (.*)', p, re.S)
        if m:
            v, xs, inner = m.group(1), m.group(2), m.group(3)
            hv = 'hv%d' % len(h)
            b, pr = self.prem(inner, hv, env, fuel)
            return '(%s).all (fun %s => %s)' % (xs, v, b), '(allL2 %s (fun %s %s => %s))' % (h, v, hv, pr)
        # ∀ (i : Nat), i < List.length (L) → ∀ (a : T) …, (L1)[i]? = some a → … → Q
        m = re.fullmatch(r'∀ \((\S+) : Nat\), \1 < List\.length (.+?) → ∀ (.*)', p, re.S)
        if m:
            i, L = m.group(1), m.group(2)
            rest = m.group(3)
            bs, rest = rest.split(', ', 1)
            vs = re.findall(r'\((' + ID + r') : ', bs)
            parts = split_top(rest, ' → ')
            looks = []
            for k in range(len(vs)):
                mm = re.fullmatch(r'(.+)\[' + re.escape(i) + r'\]\? = some ' + re.escape(vs[k]), parts[k].strip(), re.S)
                if not mm:
                    raise KeyError('목록 전제 모양: ' + p[:200])
                looks.append(mm.group(1))
            Q = ' → '.join(parts[len(vs):])
            hq = 'hq%d' % len(h)
            b, pr = self.prem(Q, hq, env, fuel)
            disc = ', '.join('%s[%s]?' % (l, i) for l in looks)
            pats = ', '.join('some %s' % v for v in vs)
            us = ', '.join('_' for _ in vs)
            if len(vs) <= 3 and not occurs(i, b):
                # 목록을 한 번 훑는다(색인마다 찾으면 제곱 시간)
                bb = '(zall%d %s (fun %s => %s))' % (len(vs), ' '.join('(%s)' % l for l in looks), ' '.join(vs), b)
                es = ' '.join('e%d' % k for k in range(len(vs)))
                pp = ('(fun %s hi %s %s => by have %s := zall%d_sound %s %s %s %s; (try simp only [] at %s); exact %s)') % (
                    i, ' '.join(vs), es, hq, len(vs), h, i, ' '.join(vs), es, hq, pr)
                return bb, pp
            bb = '(List.range (%s).length).all (fun %s => match %s with | %s => %s | %s => true)' % (L, i, disc, pats, b, us)
            es = ' '.join('e%d' % k for k in range(len(vs)))
            pp = ('(fun %s hi %s %s => by have %s := List.all_eq_true.mp %s %s (List.mem_range.mpr hi); '
                  'simp only [%s] at %s; exact %s)') % (i, ' '.join(vs), es, hq, h, i, ', '.join('e%d' % k for k in range(len(vs))), hq, pr)
            return bb, pp
        m = re.fullmatch(r'∀ \((\S+) : (.+?)\), (.*)', p, re.S)
        if not m:
            m = re.fullmatch(r'∀ (\S+), (.*)', p, re.S)
            if m:
                v, T, rest = m.group(1), None, m.group(2)
        else:
            v, T, rest = m.group(1), m.group(2), m.group(3)
        if m:
            parts = split_top(rest, ' → ')
            mm = re.fullmatch(r'(.+) = some ' + re.escape(v), parts[0].strip(), re.S)
            if not mm:
                raise KeyError('∀ 전제 모양: ' + p[:200])
            E = mm.group(1)
            Q = ' → '.join(parts[1:])
            ho = 'ho%d' % len(h)
            env2 = dict(env)
            extra_b, pre = [], ''
            if T == 'context':
                c0 = re.search(r'\(\(\{ TYPES := .*? \} : context\)\)', E)
                if not c0:
                    raise KeyError('문맥 식 모양: ' + E[:200])
                extra_b.append('wfB_context %s' % c0.group(0))
                env2[v] = 'hc_' + cname(v)
            hp = 'hp%d' % len(h)
            b, pr = self.prem(Q, hp, env2, fuel)
            if any(n in E for n in TW):
                raise KeyError('∀ 전제 안의 명세 함수(쌍둥이 필요): ' + E[:120])
            bb = '(optB (%s) (fun %s => %s))' % (E, v, b)
            if T == 'context':
                hw = 'hw%d' % len(h)
                hh = 'hh%d' % len(h)
                pp = ('(by obtain ⟨%s, %s⟩ := andT %s; exact fun %s %s => by '
                      'have %s : context.wf %s := (by first | exact ctx_cat %s (wfB_context_sound %s) (by first | exact bind_snd %s | exact bind_snd (bind_id_eq %s) | exact bind_id_eq %s | exact %s) | exact ctx_cat\' %s (wfB_context_sound %s) (by first | exact bind_snd %s | exact bind_snd (bind_id_eq %s) | exact bind_id_eq %s | exact %s)); '
                      'have %s := optB_some %s %s; exact %s)') % (
                    hw, hh, h, v, ho, env2[v], v, env['C'], hw, ho, ho, ho, ho, env['C'], hw, ho, ho, ho, ho, hp, hh, ho, pr)
                return '(%s && %s)' % (extra_b[0], bb), pp
            return bb, '(optAll2 %s (fun %s %s => %s))' % (h, v, hp, pr)
        if p.startswith('∃'):
            raise KeyError('∃ 전제: ' + p[:120])
        a = args_of(p)
        if a and a[0].endswith('.wf'):
            T = a[0][:-3]
            if T == 'context':
                return 'wfB_context %s' % a[1], '(wfB_context_sound %s)' % h
            return '(%s %s)' % (self.wfname(T), ' '.join(a[1:])), '(%s_sound %s)' % (self.wfname(T), h)
        if a and (a[0] in HAND or a[0] in self.rels or a[0] == 'Instrs_ok'):
            return self.rel_call(a, h, env, fuel)
        # uN 풀기 match는 투영으로 쓴다 (패턴 변수에 match를 걸면 타입 추론이 막힌다). 정의상 같다.
        p_ = tw_sub(re.sub(r'\(match (\S+) with \| uN\.«%» x0 => x0\)', r'(\1).1', p))
        return 'decide (%s)' % p_, '(by %s(try simp only [decide_to_cls] at hh ⊢); exact hh)' % tw_proof(p, h)


def conj(bs):
    if not bs:
        return 'true'
    out = bs[-1]
    for b in reversed(bs[:-1]):
        out = '(%s && %s)' % (b, out)
    return out


# ---------------------------------------------------------------- 규칙 하나

def gen_rule(G, r, fuel, extra, override=None):
    """규칙 r의 판정식(Option {o // …})을 낸다. extra: 스택 등 추가 입력 이름들."""
    tys, _ = G.rels[r.R]
    mode = MODES[r.R]
    bnames = [n for n, _ in r.binders]
    btypes = dict(r.binders)
    hasC = tys[0] == 'context'
    ins = [(k, strip_parens(x)) for k, (x, m) in enumerate(zip(r.concl[1:], mode)) if m == 'i']
    outs = [strip_parens(x) for x, m in zip(r.concl[1:], mode) if m == 'o']
    bound = set()
    if hasC:
        if ins[0][1] != 'C':
            raise KeyError('첫 입력이 C가 아님')
        bound.add('C')
    if override is not None:
        ins = [(-1, 'C')] + [(j, x) for j, x in enumerate(override)]
    # ① 입력 패턴
    branches = [([], [])]   # (패턴들, lets)
    G.holes = []
    for k, x in ins:
        if hasC and k <= 0 and x == 'C':
            continue
        P = Pat([n for n in bnames if n not in bound], G.holes, bnames)
        a = args_of(x)
        if a[0] in COERCE and len(a) == 2 and strip_parens(a[1]) in P.unb:
            X, Y = COERCE[a[0]]
            v = strip_parens(a[1])
            nb = []
            for pats, lets in branches:
                for c, n in CTORS[X]:
                    xs = ['x%d' % j for j in range(n)]
                    pat = ('(.%s %s)' % (c, ' '.join(xs))) if n else '.' + c
                    nb.append((pats + [pat], lets + [(v, '(%s.%s %s)' % (X, c, ' '.join(xs)) if n else '%s.%s' % (X, c))]))
            branches = nb
            bound.add(v)
            continue
        pat = P(x)
        if P.post:
            raise KeyError('입력의 강제 변환 중첩: ' + x)
        if pat == '_' and x not in ('_',):
            raise KeyError('입력 패턴 불가: ' + x)
        bound.update(P.got)
        branches = [(pats + [pat], lets) for pats, lets in branches]
    # ② 변수 찾기
    steps = []   # ('match', 식, 패턴) | ('let', 변수, 식)
    unb = lambda: [n for n in bnames if n not in bound]  # noqa: E731

    def vars_of(t):
        return {n for n in bnames if occurs(n, t)}

    def try_bind_eq(p):
        """(E >>= fun v => some (decide (v = PAT))) = some true"""
        q = strip_parens(p, tuple_ok=False)
        mm = re.fullmatch(r'(.*) = some true', q, re.S)
        if not mm:
            return False
        lhs = strip_parens(mm.group(1))
        segs = split_top(lhs, ' >>= ')
        if len(segs) < 2:
            return False
        last = strip_parens(segs[-1])
        m2 = re.fullmatch(r'fun (\S+) => some \(decide \((\S+) = (.*)\)\)', last, re.S)
        if not m2:
            return False
        A, PAT = m2.group(2), m2.group(3)
        if strip_parens(PAT) == m2.group(1) and A != m2.group(1):
            A, PAT = PAT.strip(), A   # decide (X = v) 꼴: 뒤집는다
        if A == m2.group(1):
            E = ' >>= '.join(segs[:-1])
        else:
            ks = [k for k in range(1, len(segs) - 1) if re.match(r'\(*fun ' + re.escape(A) + ' =>', segs[k])]
            if not ks:
                return False
            E = ' >>= '.join(segs[:ks[0]])
        need = vars_of(PAT) - bound
        if not need or vars_of(E) - bound:
            return False
        P = Pat(need)
        pat = P(PAT)
        if not P.got:
            return False
        steps.append(('match', E, 'some ' + pat))
        for fn_, q, v in P.post:
            steps.append(('match', '%s %s' % (fn_, q), 'some ' + v))
        bound.update(P.got)
        return True

    def eqs_in(t):
        out = []
        for m in re.finditer(r'decide \(|if ', t):
            j = m.end()
            if t[m.start():].startswith('decide ('):
                d, k = 1, j
                while d and k < len(t):
                    d += {'(': 1, ')': -1}.get(t[k], 0)
                    k += 1
                out.append(t[j:k - 1])
            else:
                k = t.find(' then ', j)
                if k > 0:
                    out.append(t[j:k])
        return out

    def try_bind_let(p):
        lam = set(re.findall(r'\bfun (\S+) =>', p))   # 람다로 묶인 이름은 밖에서 쓸 수 없다
        if ' || ' in p:
            # 선언 안의 등식은 꼭 성립하는 것이 아니다. 강제 변환 꼴 `E = X.to_Y (v)`만, 역으로 풀리면 그 값,
            # 아니면 X의 인자 없는 생성자로 정한다(어느 쪽이든 Bool 재검사가 건전성을 지킨다).
            for inner in eqs_in(p):
                sides = split_top(strip_parens(inner, tuple_ok=False), ' = ')
                if len(sides) != 2:
                    continue
                for a, b in (sides, sides[::-1]):
                    a = args_of(strip_parens(a))
                    if len(a) == 2 and a[0] in COERCE and strip_parens(a[1]) in bnames and strip_parens(a[1]) not in bound \
                            and not (vars_of(b) - bound) and not any(occurs(v, b) for v in lam):
                        X, _ = COERCE[a[0]]
                        nul = [c for c, n in CTORS.get(X, []) if n == 0]
                        if not nul:
                            continue
                        v = strip_parens(a[1])
                        steps.append(('let', v, '(match inv_%s (%s) with | some w => w | none => @%s.%s)' % (cname(a[0]), b, X, nul[0])))
                        bound.add(v)
                        return True
            return False
        for inner in eqs_in(p):
            sides = split_top(strip_parens(inner, tuple_ok=False), ' = ')
            if len(sides) != 2:
                continue
            for a, b in (sides, sides[::-1]):
                a = strip_parens(a)
                if a in bnames and a not in bound and not (vars_of(b) - bound) and not any(occurs(v, b) for v in lam):
                    steps.append(('let', a, b))
                    bound.add(a)
                    return True
                # 묶인 식 = 패턴
                if not (vars_of(b) - bound) and (vars_of(a) - bound) and not any(occurs(v, b) for v in lam):
                    P = Pat(vars_of(a) - bound)
                    pat = P(a)
                    if P.got and not re.search(r'\bfun\b|=>', b):
                        steps.append(('match', b, pat))
                        for fn_, q, v in P.post:
                            steps.append(('match', '%s %s' % (fn_, q), 'some ' + v))
                        bound.update(P.got)
                        return True
        return False

    def funrel(a):
        """함수인 관계 a(인자들)의 출력 계산식과 출력 위치"""
        R = a[0]
        if R == 'Expand':
            return 'expF %s' % a[1], 2
        if R in G.rels and 'o' in MODES[R]:
            mode = MODES[R]
            ins_ = [x for x, m in zip(a[1:], mode) if m == 'i']
            f = (fuel + ' ') if R in G.cyc else ''
            return 'solV (sol_%s %s%s)' % (R, f, ' '.join(ins_)), mode.index('o') + 1
        return None

    def try_bind_rel(p, outer=None):
        """관계 R(…, PAT) 에서 PAT의 변수를 R의 판정기 출력으로 묶는다"""
        a = args_of(strip_parens(p, tuple_ok=False))
        fr = funrel(a)
        if not fr:
            return False
        call, k = fr
        PAT = a[k] if outer is None else outer
        need = vars_of(PAT) - bound
        others = [x for j, x in enumerate(a[1:], 1) if j != k]
        if not need or any(vars_of(x) - bound for x in others):
            return False
        P = Pat(need)
        pat = P(PAT)
        if not P.got:
            return False
        steps.append(('match', call, 'some ' + pat))
        for fn_, q, v in P.post:
            steps.append(('match', '%s %s' % (fn_, q), 'some ' + v))
        bound.update(P.got)
        return True

    def try_bind_some(p):
        q = strip_parens(p, tuple_ok=False)
        mm = re.fullmatch(r'(.+) = some (' + ID + ')', q, re.S)
        if not mm:
            return False
        v = mm.group(2)
        if v not in bnames or v in bound or (vars_of(mm.group(1)) - bound):
            return False
        steps.append(('match', mm.group(1), 'some ' + v))
        bound.add(v)
        return True

    def try_bind_forall(p):
        """∀ (v : T), E = some v → Q"""
        q = strip_parens(p, tuple_ok=False)
        m = re.fullmatch(r'∀ \((\S+) : (.+?)\), (.*)', q, re.S)
        if not m:
            return False
        v = m.group(1)
        parts = split_top(m.group(3), ' → ')
        mm = re.fullmatch(r'(.+) = some ' + re.escape(v), parts[0].strip(), re.S)
        if not mm:
            return False
        E = mm.group(1)
        Q = ' → '.join(parts[1:])
        if not (vars_of(E) - bound):
            # E는 계산된다. Q 안에서 v를 써서 묶는다.
            if not (vars_of(Q) - bound):
                return False
            sub = Q.replace('(' + v + ')', '(' + 'VAL' + ')')
            bnames.append('VAL')
            bound.add('VAL')
            n0 = len(steps)
            steps.append(('match', E, 'some VAL'))
            ok = try_bind_forall(sub) or try_bind_rel(sub) or try_bind_eq(sub)
            bnames.remove('VAL')
            if not ok:
                del steps[n0:]
                return False
            return True
        # E에 묶이지 않은 변수: Q가 v를 내는 함수인 관계면 그 출력과 E의 최종 값을 맞춘다
        if len(parts) != 2:
            return False
        a = args_of(strip_parens(Q, tuple_ok=False))
        fr = funrel(a)
        if not fr or strip_parens(a[fr[1]]) != v:
            return False
        fv = final_value(E)
        if fv is None:
            return False
        return try_bind_rel(Q, outer=fv)

    hints = HINTS.get((r.R, r.name), [])
    for _ in range(4):
        prog = True
        while prog:
            prog = False
            for v, e in hints:
                if v not in bound and not (vars_of(e) - bound - {v}):
                    steps.append(('let', v, e))
                    bound.add(v)
                    prog = True
            for p in r.prems:
                if not (vars_of(p) - bound):
                    continue
                if try_bind_eq(p) or try_bind_let(p) or try_bind_some(p) or try_bind_forall(p) or try_bind_rel(p):
                    prog = True
        if not unb():
            break
        if 'stk' in extra and outs:
            it = args_of(strip_parens(outs[0]))
            if len(it) != 4 or len(args_of(strip_parens(it[1]))) != 3 or len(args_of(strip_parens(it[3]))) != 3:
                break
            L = strip_parens(args_of(strip_parens(it[1]))[2])
            O = strip_parens(args_of(strip_parens(it[3]))[2])
            # 입력 목록 = 앞부분 ++ [맨 위 항목들]
            lit = None
            if L.startswith('['):
                lit = L
            else:
                aa = args_of(L)
                if aa[0] == 'List.append' and len(aa) == 3 and strip_parens(aa[2]).startswith('['):
                    lit = strip_parens(aa[2])
                elif aa[0] == 'List.append' and len(aa) == 3:
                    a3 = args_of(strip_parens(aa[2]))
                    if a3[0] == 'List.append' and strip_parens(a3[2]).startswith('['):
                        lit = None
            if lit and (vars_of(lit) - bound):
                items = split_top(lit[1:-1], ', ')
                P = Pat(vars_of(lit) - bound)
                pats = [P(x) for x in items]
                if P.got:
                    # 스택 항목을 패턴 꼴에 맞춘다: 패턴의 상수 부분은 패턴에서, 변수 부분은 항목에서
                    # (BOT 항목은 가장 작은 선택: ht := BOT, null? := none). 스택 ≤ 입력 타입은 뒤의
                    # 부분 타입 검사가 확인하므로 어떤 선택도 건전하고, 이 선택이 가장 일반적이다.
                    fits = []
                    for pt in pats:
                        f = 'id'
                        a_ = args_of(strip_parens(pt))
                        if a_[0] == '@valtype.REF' and len(a_) == 3:
                            nn, hh = strip_parens(a_[1]), strip_parens(a_[2])
                            def cst(x):
                                return x not in P.got and not re.search(r'(?<![\w.])_(?![\w])|\bq\d+\b', x)
                            f = 'refFit %s %s' % ('(some (%s))' % nn if cst(nn) else 'none',
                                                  '(some (%s))' % hh if cst(hh) else 'none')
                        fits.append('(%s)' % f)
                    scr = 'topR stk %d' % len(items)
                    if any(f != '(id)' for f in fits):
                        scr = 'fitL (%s) [%s]' % (scr, ', '.join(fits))
                    steps.append(('match', scr, '[%s]' % ', '.join(pats)))
                    for fn_, q, v in P.post:
                        e = '%s %s' % (fn_, q)
                        if fn_.startswith('inv_'):
                            # BOT 항목은 역변환이 없다: 전제 `X ≤ v`가 있으면 가장 정밀한 v := X
                            for pr_ in r.prems:
                                mm = re.fullmatch(r'\(?\w+_sub \(C\) \((.+?)\) \(' + re.escape(v) + r'\)\)?', pr_.strip())
                                if mm and not (vars_of(mm.group(1)) - bound):
                                    e = 'invBot (%s %s) %s (%s)' % (fn_, q, q, mm.group(1))
                                    if btypes.get(v, '').strip() == 'reftype':
                                        # 항목 자신의 타입이 X의 상위가 아니면 계층의 꼭대기를 시도한다
                                        # (v가 하한 X와 스택 항목의 공통 상위이기만 하면 되므로 완전하다)
                                        e = ('first', '(%s %s).toList ++ topRefs' % (fn_, q))
                                    break
                        if isinstance(e, tuple):
                            steps.append(('first', e[1], v))
                        else:
                            steps.append(('match', e, 'some ' + v))
                    bound.update(P.got)
                    continue
            # 입력 = 앞 ++ (M ++ [항목들]) 에서 가운데 목록 M: 길이를 M ≤ E (Resulttype_sub) 전제의 E에서
            # 얻고, 스택에서 그만큼 가져온다(가장 정밀한 선택: 다른 상한들도 만족하기 쉽다).
            aa = args_of(L)
            if aa[0] == 'List.append' and len(aa) == 3:
                a3 = args_of(strip_parens(aa[2]))
                if a3[0] == 'List.append' and len(a3) == 3 and strip_parens(a3[2]).startswith('['):
                    M = strip_parens(a3[1])
                    k = len(split_top(strip_parens(a3[2])[1:-1], ', '))
                    if M in unb():
                        got = None
                        for p in r.prems:
                            if 'Resulttype_sub' not in p or not occurs(M, p):
                                continue
                            defs_ = {}
                            for seg in p.split(' → '):
                                mm = re.match(r'\s*\(?∀ \((v\d+) : resulttype\), (.*) = some \1\s*$', seg)
                                if mm:
                                    defs_[mm.group(1)] = mm.group(2)
                            mm = re.search(r'Resulttype_sub \(C\) \((v\d+)\) \((v\d+)\)', p)
                            qn = {x for g in re.findall(r'∀ \(([^:()]+) :', p) for x in g.split()}
                            if mm and mm.group(1) in defs_ and mm.group(2) in defs_ and occurs(M, defs_[mm.group(1)]) \
                                    and not (vars_of(defs_[mm.group(2)]) - bound) \
                                    and not any(occurs(x, defs_[mm.group(2)]) for x in qn - {mm.group(2)}):
                                got = defs_[mm.group(2)]
                                break
                        if got:
                            ln = '(match %s with | some (@list.«%%» _ ts) => ts.length | none => 0)' % got
                            steps.append(('let', M, '((topR stk (%s + %d)).take %s)' % (ln, k, ln)))
                            bound.add(M)
                            continue
            # 다형 목록 변수: 입력 쪽은 [], 출력 쪽은 t2h
            for n in unb():
                if btypes[n].startswith('List') and occurs(n, L) and not occurs(n, O):
                    steps.append(('let', n, 't1h'))
                    bound.add(n)
                elif btypes[n].startswith('List') and occurs(n, O) and not occurs(n, L):
                    steps.append(('let', n, 't2h'))
                    bound.add(n)
    if unb():
        raise KeyError('못 찾은 변수 %s' % unb())
    return branches, steps, ins, outs


def chk_of(G, r, fuel):
    tys, _ = G.rels[r.R]
    hasC = tys[0] == 'context'
    env = {'C': 'hC'} if hasC else {}
    for k, p in enumerate(r.prems):
        m = re.fullmatch(r'context\.wf \((\S+)\)', strip_parens(p))
        if m and m.group(1) not in env:
            env[m.group(1)] = '(wfB_context_sound h%d)' % k
    bs, ps = [], []
    for k, p in enumerate(r.prems):
        if hasC and strip_parens(p) == 'context.wf (C)':
            ps.append('hC')
            continue
        b, pr = G.prem(p, 'h%d' % k, env, fuel)
        bs.append((b, 'h%d' % k))
        ps.append(pr)
    return bs, ps


def emit_rule(G, r, fuel, extra, ind, override=None, closed=None):
    """규칙 하나의 식. 실패하면 none."""
    branches, steps, ins, outs = gen_rule(G, r, fuel, extra, override)
    holes = list(G.holes)
    bs, ps = chk_of(G, r, fuel)
    bs = bs + [('decide (%s = %s)' % (q, e), 'he%d' % k) for k, (q, e) in enumerate(holes)]
    tys, _ = G.rels[r.R]
    hasC = tys[0] == 'context'
    names = ['a%d' % k for k, _ in ins if not (hasC and k == 0)]
    if override is not None:
        names = ['f%d' % j for j in range(len(override))]
    named = ' '.join('(%s := %s)' % (n, n) for n, _ in r.binders)
    cond = conj([b for b, _ in bs])
    # 증명: andT로 나눈 뒤 생성자
    lets = []
    un = 'hc'
    hn = [h for _, h in bs]
    for k in range(len(hn) - 1):
        lets.append('obtain ⟨%s, hr%d⟩ := andT %s' % (hn[k], k, un))
        un = 'hr%d' % k
    if hn:
        lets.append('have %s := %s' % (hn[-1], un))
    for k in range(len(holes)):
        lets.append('have he%d := of_decide_eq_true he%d; rw [he%d]' % (k, k, k))
    prf = 'by %s%sexact %s.%s %s %s' % ('intro hC; ' if hasC else '', ''.join(l + '; ' for l in lets),
                                        r.R, r.name if not r.name.startswith('«') else r.name,
                                        named, ' '.join(ps))
    out = outs[0] if outs else '()'
    pad = ' ' * ind
    body = 'if hc : %s = true then some ⟨%s, %s⟩ else none' % (cond, out, prf)
    steps = [(kind, tw_sub(a), tw_sub(b)) for kind, a, b in steps]
    branches = [(pats, [(v, tw_sub(e)) for v, e in lts]) for pats, lts in branches]
    for kind, a, b in reversed(steps):
        if kind == 'let':
            body = 'let %s := %s\n%s%s' % (a, b, pad, body)
        elif kind == 'first':
            body = '(firstSome (%s) (fun %s =>\n%s   %s))' % (a, b, pad, body.replace('\n', '\n   '))
        else:
            if re.fullmatch(ID, strip_parens(a)):
                a = 'id %s' % a
            body = '(match %s with\n%s | %s =>\n%s   %s\n%s | _ => none)' % (a, pad, b, pad, body.replace('\n', '\n   '), pad)
    arms = []
    for pats, lts in branches:
        bb = body
        for v, e in reversed(lts):
            bb = 'let %s := %s\n%s    %s' % (v, e, pad, bb)
        if closed:
            bb = 'fun %s =>\n%s    %s' % (closed, pad, bb.replace('\n', '\n    '))
        arms.append('%s  | %s =>\n%s    %s' % (pad, ', '.join(pats), pad, bb.replace('\n', '\n    ')))
    if not names:
        return ('(fun %s => %s)' % (closed, body)) if closed else '(%s)' % body
    if closed:
        return '(match %s with\n%s\n%s  | %s => fun %s => none)' % (', '.join(names), '\n'.join(arms), pad, ', '.join('_' for _ in names),
                                                                  ' '.join('_' for _ in closed.split()))
    return '(match %s with\n%s\n%s  | %s => none)' % (', '.join(names), '\n'.join(arms), pad, ', '.join('_' for _ in names))


def sig(G, R, fuel):
    tys, _ = G.rels[R]
    mode = MODES[R]
    hasC = tys[0] == 'context'
    ps = []
    for k, (t, m) in enumerate(zip(tys, mode)):
        if m != 'i':
            continue
        ps.append(('C' if hasC and k == 0 else 'a%d' % k, t))
    outT = [t for t, m in zip(tys, mode) if m == 'o']
    argsR = []
    for k, (t, m) in enumerate(zip(tys, mode)):
        argsR.append(('C' if hasC and k == 0 else 'a%d' % k) if m == 'i' else 'o')
    prop = '%s %s' % (R, ' '.join(argsR)) if argsR else R
    if hasC:
        prop = 'context.wf C → ' + prop
    oT = outT[0] if outT else 'Unit'
    return ps, '{o : %s // %s}' % (oT, prop)


def roots():
    """검사기가 쓰는 명세 함수(규칙 전제와 손으로 쓴 부분) — fixgen의 뿌리"""
    MODES.update(MODES2)
    used = set()
    for r in list(MODES) + ['Expr_ok', 'Expand', 'Expand_use', 'Instrs_ok'] + list(HAND):
        try:
            _, rules = parse_rel(r)
        except Exception:
            continue
        for ru in rules:
            for q in ru.prems + [' '.join(ru.concl) if ru.concl else '']:
                used.update(re.findall(r'«\$[^»]*»', q))
    for f in ['Jeongbon/Valid/Sub.lean', 'gen/ok_prelude.lean', 'Jeongbon/Valid/Instrs.lean']:
        t = open(f).read()
        used.update(re.findall(r'«\$[^»]*»', t))
        used.update('«$%s»' % x for x in re.findall(r'«c([^»$]*)»', t))
    print(' '.join(sorted(used)))


def main():
    global ORDER
    if sys.argv[1] == '--roots':
        return roots()
    out = sys.argv[1]
    phase2 = len(sys.argv) > 2 and sys.argv[2] == 'mod'
    ORDER1 = list(ORDER)
    if phase2:
        MODES.update(MODES2)
        HAND['Expr_ok'] = ('exprB {1} {2} {3}', '(exprB_sound {wf1} {h})')
        HAND['Expand_use'] = ('expUB {2} {1} {3}', '(expUB_sound {wf2} {h})')
        ORDER = ORDER1 + ORDER2
    rels = {R: parse_rel(R) for R in ORDER}
    G = Gen(rels)
    # 순환 묶음
    deps = {R: set() for R in ORDER}
    for R in ORDER:
        for r in rels[R][1]:
            for p in r.prems:
                for S in ORDER:
                    if re.search(r'(?<![\w])' + S + r' \(', p):
                        deps[R].add(S)

    def reach(a):
        seen, st = set(), [a]
        while st:
            x = st.pop()
            for y in deps[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return seen
    G.cyc = {R for R in ORDER if R in reach(R)}
    res = ['import Jeongbon.Valid.Instrs' if phase2 else 'import Jeongbon.Valid.Sub', '',
           '/-! # 타입 판정기 (생성됨: gen/okgen.py, 무신뢰) -/', '',
           'namespace Jeongbon.Valid', 'open Jeongbon.Wasm Jeongbon.Decode Lean.Order', '',
           'set_option match.ignoreUnusedAlts true', 'set_option maxHeartbeats 4000000',
           'set_option linter.unusedVariables false', '', 'noncomputable section', '']
    if not phase2:
        res.append(open('gen/ok_prelude.lean').read())
    # 강제 변환의 역
    for c, (X, Y) in (COERCE.items() if not phase2 else []):
        if X not in CTORS or Y not in CTORS:
            continue
        arms = []
        for cn, n in CTORS[X]:
            xs = ' '.join('x%d' % j for j in range(n))
            arms.append('  | .%s %s => some (.%s %s)' % (cn, xs, cn, xs))
        res.append('def inv_%s : %s → Option %s\n%s\n  | _ => none\n' % (cname(c), Y, X, '\n'.join(arms)))
    errs = []

    def instr_helpers():
        tys, rules = rels['Instr_ok']
        groups = {}
        for r in rules:
            if (r.R, r.name) in SKIP:
                continue
            ip = strip_parens(r.concl[2])
            a = args_of(ip)
            c = a[0].split('.', 1)[1] if a[0].startswith('@instr.') else None
            if c is None:
                errs.append('Instr_ok.%s: 명령 패턴 %s' % (r.name, ip))
                continue
            groups.setdefault(c, []).append((r, a[1:]))
        out = []
        disp = []
        for c, rs in groups.items():
            flds = INSTR[c]
            alts = []
            for r, ov in rs:
                try:
                    alts.append(emit_rule(G, r, 'fuelT', ['stk'], 4, override=ov, closed='C stk t1h t2h'))
                except KeyError as e:
                    errs.append('Instr_ok.%s: %s' % (r.name, e))
            if not alts:
                continue
            fn = 'sol_I_' + cname(c)
            ps = ' '.join('(%s : %s)' % f for f in flds)
            fs = ' '.join(f for f, _ in flds)
            app = '(@instr.%s %s)' % (c, fs) if flds else '@instr.' + c
            # 규칙마다 닫힌 함수: 필드로 먼저 고르고(갈래는 바깥 변수를 품지 않음) 문맥·스택은 뒤에 받는다.
            # 커널이 펼칠 때 맞는 규칙의 본문만 만든다(커널 비용 원칙 ⑧).
            calls = []
            for k, a in enumerate(alts):
                out.append('def %s_%d : %s(C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C %s o} :=\n    %s%s\n'
                           % (fn, k, ''.join('%s → ' % ('(%s : %s)' % f) for f in flds), app,
                              ('fun %s => ' % fs) if flds else '', a))
                calls.append('%s_%d %s C stk t1h t2h' % (fn, k, fs))
            out.append('def %s (C : context) %s (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C %s o} :=\n    %s\n'
                       % (fn, ps, app, '\n    <|> '.join(calls)))
            disp.append('  | .%s %s => fun C stk t1h t2h => %s C %s stk t1h t2h' % (c, ' '.join(f for f, _ in flds), fn, ' '.join(f for f, _ in flds)))
        # 고르기는 명령만 보는 닫힌 함수로 둔다: 커널은 정의를 펼칠 때 몸통 전체를 인자로 채워 복사하므로,
        # 갈래들이 C·stk를 품으면 명령마다 수백 갈래를 복사한다.
        out.append('def sol_Instr_disp : (a1 : instr) → (C : context) → (stk t1h t2h : List valtype) → Option {o : instrtype // context.wf C → Instr_ok C a1 o}\n%s\n  | _ => fun _ _ _ _ => none\n' % '\n'.join(disp))
        out.append('def sol_Instr_ok (C : context) (a1 : instr) (stk t1h t2h : List valtype) : Option {o : instrtype // context.wf C → Instr_ok C a1 o} :=\n  sol_Instr_disp a1 C stk t1h t2h\n')
        return out

    def body_of(R, fuel):
        tys, rules = rels[R]
        ps, T = sig(G, R, fuel)
        extra = ['stk'] if R == 'Instr_ok' else []
        alts = []
        for r in rules:
            try:
                alts.append(emit_rule(G, r, fuel, extra, 4))
            except KeyError as e:
                errs.append('%s.%s: %s' % (R, r.name, e))
                alts.append('none')
        e = alts[0]
        for a in alts[1:]:
            e = '%s <|> %s' % (e, a)
        return ps, T, '\n    <|> '.join(alts)

    EMIT0 = ORDER2 if phase2 else ORDER1
    # 강하게 연결된 묶음(SCC) 단위로 의존 순서대로 낸다
    scc = {R: frozenset([R] + [S for S in reach(R) if R in reach(S)]) if R in G.cyc else frozenset([R])
           for R in ORDER}
    EMIT, done_ = [], set()

    def visit(R, stack=()):
        if R in done_ or R in stack:
            return
        for S in sorted(deps[R]):
            if S in EMIT0 and S not in scc[R]:
                visit(S, stack + (R,))
        for S in sorted(scc[R]):
            if S in EMIT0 and S not in done_:
                done_.add(S)
                EMIT.append(S)
    for R in EMIT0:
        visit(R)
    emitted = set()
    for R in EMIT:
        if R in emitted:
            continue
        if R == 'Instr_ok':
            res.extend(instr_helpers())
            emitted.add(R)
            continue
        if R in G.cyc:
            grp = [S for S in EMIT if S in scc[R]]
            res.append('mutual')
            for S in grp:
                ps, T, b_ = body_of(S, 'f')
                res.append('def sol_%s : (f : Nat) → %s → Option %s\n  | 0, %s => none\n  | f + 1, %s =>\n    %s\n'
                           % (S, ' → '.join('(%s : %s)' % p for p in ps), T,
                              ', '.join('_' for _ in ps), ', '.join(n for n, _ in ps), b_))
                emitted.add(S)
            res.append('end\n')
            continue
        ps, T, b_ = body_of(R, 'fuelT')
        res.append('def sol_%s %s : Option %s :=\n    %s\n' % (R, ' '.join('(%s : %s)' % p for p in ps), T, b_))
        emitted.add(R)
    res += ['end', '', 'end Jeongbon.Valid', '']
    open(out, 'w').write('\n'.join(res))
    for e in errs:
        print('!', e)


if __name__ == '__main__':
    main()
