#!/usr/bin/env python3
"""디코드 파서·소비 정리 생성기 (무신뢰, design.md 8.2 "디코드와 검증 규칙").

생성된 Spec.lean의 문법 유도 정의(`inductive B…`)를 읽어, 문법마다
  * 너그러운 파서 `pG : Nat → P T` (연료는 바이트 길이 상한)
  * 소비 정리 `cons_G : G b v → ∀ r f, b.length < f → pG f (b ++ r) = some (v, r)`
를 Lean으로 낸다. 출력은 Lean 커널이 검사하므로 이 도구는 신뢰 경로 밖이다.

쓰기: python3 gen/decgen.py OUT.lean MODULE G1 G2 ...
"""
import re
import sys

SPEC = 'Jeongbon/Trusted/Wasm/Spec.lean'


# ---------------------------------------------------------------- 읽기

def split_top(t, sep):
    out, depth, cur, i = [], 0, '', 0
    while i < len(t):
        c = t[i]
        if c in '([{⟨':
            depth += 1
        if c in ')]}⟩':
            depth -= 1
        if depth == 0 and t.startswith(sep, i):
            out.append(cur)
            cur = ''
            i += len(sep)
            continue
        cur += c
        i += 1
    out.append(cur)
    return out


def strip_parens(t, tuple_ok=True):
    t = t.strip()
    while t.startswith('(') and t.endswith(')'):
        depth = 0
        ok = True
        for i, c in enumerate(t):
            if c in '([{⟨':
                depth += 1
            if c in ')]}⟩':
                depth -= 1
            if depth == 0 and i < len(t) - 1:
                ok = False
                break
        if not ok:
            break
        inner = t[1:-1].strip()
        if tuple_ok and not inner.startswith('∀') and len(split_top(inner, ', ')) > 1:
            break
        t = inner
    return t


def args_of(t):
    """`G (a) (b) c` → ['G', 'a', 'b', 'c'] (최상위 공백으로 나눔)"""
    return [x for x in split_top(t.strip(), ' ') if x != '']


SRC = None


def inductive(name):
    global SRC
    if SRC is None:
        SRC = open(SPEC).read()
    a = SRC.index('inductive ' + name + ' ')
    b = SRC.index('\n\n', a)
    head = SRC[a:SRC.index('\n', a)]
    res = []
    for c in re.split(r'\n  \| ', SRC[a:b])[1:]:
        cname, rest = c.split(' : ', 1)
        binders = []
        while True:
            m = re.match(r'∀ ((\{[^{}]*\} ?)+), ', rest)
            if not m:
                break
            for bd in re.findall(r'\{([^{}]*)\}', m.group(1)):
                nm, ty = bd.split(' : ', 1)
                for x in nm.split():
                    binders.append((x, ty))
            rest = rest[m.end():]
        hs = [h.strip() for h in split_top(rest, ' → ')]
        res.append(Prod(name, cname, binders, hs[:-1], hs[-1]))
    return head, res


# ---------------------------------------------------------------- 생성 규칙 분석

VAR = r'v\d+'


class Prod:
    def __init__(self, gname, cname, binders, hyps, concl):
        self.g, self.c, self.binders, self.hyps, self.concl = gname, cname, binders, hyps, concl
        self.hname = ['h%d' % (i + 1) for i in range(len(hyps))]
        ca = args_of(concl)
        self.bytes = strip_parens(ca[-2])
        self.val = strip_parens(ca[-1])
        self.analyse()

    def analyse(self):
        self.seq, self.alias, self.lit, self.flat = {}, {}, {}, {}
        self.child = {}       # bytes var -> (hyp idx, G, gargs, pat)
        self.comp = {}        # target var -> (hyp idx, expr)
        self.forall = {}      # list-of-bytes var -> (hyp idx, elemG, gargs, elem pat, list var)
        self.lens = []        # (hyp idx, text)
        self.rec = []         # hyp idxs with recursive occurrence
        self.conds = []       # (hyp idx, text): 나머지 조건 — 엄격한 파서가 검사한다
        for i, h0 in enumerate(self.hyps):
            h = strip_parens(h0)
            m = re.fullmatch(r'(\S+) = (.*)', h)
            if '.wf' in h or h.startswith('∀ v') and ' ∈ ' in h.split(',')[0]:
                continue
            if h.startswith('∀ ('):
                parts = split_top(h, ' → ')
                last = args_of(strip_parens(parts[-1]))
                w = re.search(r'(' + VAR + r')\[(' + VAR + r')\]\? = some', h).group(1)
                lst = None
                for p in parts:
                    mm = re.fullmatch(r'\((.*)\)\[' + VAR + r'\]\? = some (\S+)', p.strip())
                    if mm:
                        lst = (strip_parens(mm.group(1)), mm.group(2))
                self.forall[w] = (i, last[0], last[1:-2], strip_parens(last[-1]), lst)
                if last[0] == self.g:
                    self.rec.append(i)
                continue
            if h.startswith('List.length'):
                self.lens.append((i, h))
                continue
            mc = re.fullmatch(r'(.*) = some (' + VAR + r')', h, re.S)
            if mc and not re.fullmatch(VAR, mc.group(1).strip()):
                self.comp[mc.group(2)] = (i, mc.group(1).strip())
                continue
            if m and re.fullmatch(VAR, m.group(1)):
                lhs, rhs = m.group(1), m.group(2).strip()
                if re.fullmatch(VAR + r'( \+\+ ' + VAR + r')+', rhs):
                    self.seq[lhs] = rhs.split(' ++ ')
                    continue
                if re.fullmatch(r'\[\d+\]', rhs):
                    self.lit[lhs] = int(rhs[1:-1])
                    continue
                if rhs.startswith('List.flatten '):
                    self.flat[lhs] = rhs.split()[1]
                    continue
                self.alias[lhs] = rhs
                continue
            if m and m.group(2).strip() in [b for b, _ in self.binders] and not re.fullmatch(VAR, m.group(1)):
                # «b*» = v4 꼴
                self.alias[m.group(2).strip()] = m.group(1)
                continue
            if h.startswith('B'):
                a = args_of(h)
                self.child[strip_parens(a[-2])] = (i, a[0], a[1:-2], strip_parens(a[-1]))
                if a[0] == self.g:
                    self.rec.append(i)
                continue
            # 나머지 조건: 엄격한 파서는 값이 정해진 뒤 검사한다
            self.conds.append((i, h))

    def leaves(self, v=None):
        v = v or self.bytes
        if v in self.seq:
            out = []
            for x in self.seq[v]:
                out += self.leaves(x)
            return out
        if v in self.alias and re.fullmatch(VAR, self.alias[v]):
            return self.leaves(self.alias[v])
        if v in self.lit:
            return [('lit', self.lit[v])]
        if v in self.flat:
            w = self.flat[v]
            return [('iter', w) + self.forall[w]]
        if v in self.child:
            return [('child',) + self.child[v]]
        raise Exception('%s.%s: 바이트 변수 %s를 풀 수 없다' % (self.g, self.c, v))


# ---------------------------------------------------------------- 값 패턴

def ctor_term(e):
    """`(ok? …) >>= fun _ => some (TERM)` 에서 TERM"""
    e = strip_parens(e)
    m = re.fullmatch(r'(.*) >>= fun _ => some (.*)', e, re.S)
    if not m:
        return None
    return strip_parens(m.group(2))


def term_pattern(t, inv):
    """생성자 항을 Lean 패턴으로. 앞 인자(매개변수)는 `_`, 마지막 인자가 필드.
    inv에 거꾸로 만들 바인더를 모은다."""
    a = args_of(t)
    if a[0].startswith('@') and len(a) >= 2:
        head = a[0] + ' ' + ' '.join('_' for _ in a[1:-1])
        arg = strip_parens(a[-1])
        mm = re.fullmatch(r'\((\d+) : Nat\)', arg)
        if mm:
            return head + ' ' + mm.group(1)
        mm = re.fullmatch(r'\(?match (\S+) with \| uN\.«%» x0 => x0\)?', arg)
        if mm:
            x = mm.group(1)
            inv.append(x)
            return head + ' t_' + x
        if re.fullmatch(r"[A-Za-z_'0-9«»*?]+", arg):
            return head + ' ' + arg
    raise Exception('패턴으로 바꿀 수 없다: ' + t)


# ---------------------------------------------------------------- 자식 파서

def lname(g):
    return g[1:].lower() if not g[1:2].isupper() or g in ('B',) else g[1:].lower()


PARSERS = {
    'Bbyte': ('pbyteF {f}', 'cons_BbyteF'),
    'Bu32': ('pu32 {f}', 'cons_Bu32'),
    'Bu64': ('pu64 {f}', 'cons_Bu64'),
    'BuN': ('puN {f} {a0}', 'cons_BuN'),
    'BsN': ('psN {f} {a0}', 'cons_BsN'),
    'BiN': ('piN {f} {a0}', 'cons_BiN'),
    'BfN': ('pfN {f} {a0}', 'cons_BfN'),
}


def parser_of(g, gargs, f):
    if g == 'Blist':
        elem = strip_parens(gargs[1])
        pe, ce = parser_of(elem, [], '{F}')
        lam = 'fun f => ' + pe.replace('{F}', 'f')
        return 'plist (%s) %s' % (lam, f), '(cons_Blist (fun h => %s h))' % ce
    if g in PARSERS:
        p, c = PARSERS[g]
        return p.format(f=f, a0=gargs[0] if gargs else ''), c
    return 'p%s %s' % (g[1:], f), 'cons_' + g


# ---------------------------------------------------------------- 몸통 생성

# 고전적 판정을 쓰는 생성자 검사와 그 손 쌍둥이(Decode/Shape.lean)
HANDOK3 = [('@ishape.«%».ok?', 'ishapeOk', 'ishape_ok_eq'), ('@bshape.«%».ok?', 'bshapeOk', 'bshape_ok_eq'),
           ('@instr.VEXTRACT_LANE.ok?', 'vextractOk', 'vextract_ok_eq'),
           ('@instr.VSHUFFLE.ok?', 'vshuffleOk', 'vshuffle_ok_eq')]
# 나머지 생성자 검사는 gen/okcgen.py의 쌍둥이(Decode/OkC.lean)
for ln in open('gen/okc.txt'):
    o, c = ln.split()
    HANDOK3.append(('@' + o, c, c + '_eq'))
HANDOK = [(o, c) for o, c, _ in HANDOK3]


def ntree(v, items, ind):
    """값 v(자연수 변수)로 고르는 이분 탐색 갈래. items: [(키, 식)] 정렬. 없는 키는 none.
    리터럴 match는 키마다 같음 판정을 차례로 하므로(커널에서 키 수에 비례) 대신 쓴다."""
    pad = ' ' * ind
    if len(items) == 1:
        k, e = items[0]
        return 'bif Nat.beq %s %d then\n%s  %s\n%selse none' % (v, k, pad, e.replace('\n', '\n' + pad + '  '), pad)
    m = len(items) // 2
    K = items[m][0]
    return 'bif Nat.ble %d %s then\n%s  %s\n%selse\n%s  %s' % (
        K, v, pad, ntree(v, items[m:], ind + 2), pad, pad, ntree(v, items[:m], ind + 2))


def csub(t):
    """커널이 계산하지 못하는 명세 함수를 계산되는 것으로 바꾼다(증명은 concat_eq 등으로 옮긴다)."""
    t = t.replace('«$inv_ibytes_» ', 'invIB ')
    for o, c in HANDOK:
        t = t.replace(o + ' ', c + ' ')
    k = '«$concat_» '
    while k in t:
        i = t.index(k)
        j = i + len(k)
        args = []
        for _ in range(2):
            assert t[j] == '(', t[i:i + 80]
            d = 0
            for e in range(j, len(t)):
                d += t[e] == '('
                d -= t[e] == ')'
                if d == 0:
                    break
            args.append(t[j:e + 1])
            j = e + 1
            while j < len(t) and t[j] == ' ' and len(args) < 2:
                j += 1
        t = t[:i] + 'List.flatten ' + args[1] + t[j:]
    return t


def body(pr, leaves, fuel, pi, typ):
    """leaves를 차례로 읽는 파서 몸통(남은 입력 이름은 s)."""
    lines = []
    ind = '  '
    closers = []
    inv_all = []
    for lf in leaves:
        if lf[0] == 'lit':
            lines.append(ind + 'match s with')
            lines.append(ind + '| %d :: s =>' % lf[1])
            closers.append((ind, '| _ => none'))
        elif lf[0] == 'child':
            _, i, g, gargs, pat = lf
            inv = []
            if pat in pr.comp:
                pat = term_pattern(ctor_term(pr.comp[pat][1]), inv)
                inv_all += inv
            mm = re.fullmatch(r'List\.map \(fun (\S+) => \1\) \((\S+)\)', pat)
            if mm:
                pat = mm.group(2)
            p, _ = parser_of(g, gargs, fuel)
            if g == pr.g:
                p = pi
            lines.append(ind + 'match %s s with' % p)
            lines.append(ind + '| some (%s, s) =>' % pat)
            closers.append((ind, '| _ => none'))
            for x in inv:
                ty = dict(pr.binders)[x]
                lines.append(ind + '  let %s : %s := .«%%» t_%s' % (x, ty, x))
        elif lf[0] == 'iter':
            _, w, i, eg, egargs, epat, lst = lf
            lstv = lst[0] if lst else None
            if eg == pr.g:
                lines.append(ind + 'match pstar %s stopI %s s with' % (pi, fuel))
            elif eg == 'Binstr':
                lines.append(ind + 'match pstar (pinstr %s) stopI %s s with' % (fuel, fuel))
            else:
                p, _ = parser_of(eg, egargs, '{F}')
                lam = 'fun f => ' + p.replace('{F}', 'f')
                cnt = count_of(pr, w)
                lines.append(ind + 'match %s with' % cnt)
                lines.append(ind + '| some c =>')
                closers.append((ind, '| _ => none'))
                ind += '  '
                lines.append(ind + 'match prep (%s) %s c s with' % (lam, fuel))
            lines.append(ind + '| some (%s, s) =>' % lstv)
            closers.append((ind, '| _ => none'))
        ind += '  '
    # 나머지 조건 검사(엄격): 쓰는 바인더가 모두 정해졌을 때만
    bound = set()
    for lf in leaves:
        if lf[0] == 'child':
            bound |= set(re.findall(r"«[^»]+»|[A-Za-z_][A-Za-z0-9_']*", lf[4]))
        elif lf[0] == 'iter':
            if lf[6]:
                bound.add(lf[6][0])
    bound |= set(inv_all) | set(pr.comp)
    for x in list(pr.comp):
        bound |= set(re.findall(r"«[^»]+»|[A-Za-z_][A-Za-z0-9_']*", pr.comp[x][1]))
    bnames = set(b for b, _ in pr.binders)
    pr.checked = []
    for ci, ctext in pr.conds:
        used = set(re.findall(r"«[^»]+»|[A-Za-z_][A-Za-z0-9_']*", ctext)) & bnames
        if used <= bound:
            lines.append(ind + 'if %s then' % csub(ctext))
            pr.checked.append((ci, ctext))
            closers.append((ind, 'else none'))
            ind += '  '
        else:
            sys.stderr.write('조건 생략 %s.%s: %s\n' % (pr.g, pr.c, ctext[:100]))
    v = pr.val
    if v in pr.comp:
        lines.append(ind + 'match %s with' % csub(pr.comp[v][1]))
        lines.append(ind + '| some v => some (v, s)')
        lines.append(ind + '| none => none')
    else:
        lines.append(ind + 'some ((%s : %s), s)' % (csub(v), typ))
    for ci, txt in reversed(closers):
        lines.append(ci + txt)
    return '\n'.join(lines), inv_all


def count_of(pr, w):
    for i, h in pr.lens:
        mm = re.fullmatch(r'\(?List\.length ' + w + r' = \(\((\d+) : Nat\)\)\)?', strip_parens(h))
        if mm:
            return 'some %s' % mm.group(1)
    for t, (i, e) in pr.comp.items():
        pass
    for i, h in enumerate(pr.hyps):
        hh = strip_parens(h)
        mm = re.fullmatch(r'(.*) = some \(List\.length ' + w + r'\)', hh, re.S)
        if mm:
            return mm.group(1)
    raise Exception('%s.%s: 반복 횟수를 모른다' % (pr.g, pr.c))


# ---------------------------------------------------------------- 갈래가 겹치는 생성 규칙

def if_body(ps):
    a, b = sorted(ps, key=lambda p: len(p.leaves()))
    return '''  match pblocktype g s with
  | some (bt, s) =>
    match pstar pi stopI g s with
    | some (i1, 11 :: s) => some ((%s : instr), s)
    | some (i1, 5 :: s) =>
      match pstar pi stopI g s with
      | some (i2, 11 :: s) => some ((%s : instr), s)
      | _ => none
    | _ => none
  | _ => none''' % (a.val.replace('(«in*»)', '(i1)'), b.val.replace('(«in_1*»)', '(i1)').replace('(«in_2*»)', '(i2)'))


def shuffle_body(ps):
    p = ps[0]
    return '''  match prep (fun f => planeidx f) g 16 s with
  | some (v12, s) =>
    let «l*» : List labelidx := v12.map (fun y => match y with | uN.«%%» t => uN.«%%» t)
    match %s with
    | some v => some (v, s)
    | none => none
  | _ => none''' % csub(p.comp[p.val][1])


OVERRIDE = {('Binstr', (4,)): if_body, ('Binstr', (253, 13)): shuffle_body}

SHUFFLE_PROOF = '''    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rename_i ls _ v10 v12 _ _ _
    have hB : ∀ i, i < v10.length → ∀ w v, v10[i]? = some w → v12[i]? = some v → Blaneidx w v := by
      intro i hi w v hw hv
      obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem (by omega)⟩
      exact h15 i hi w l v hw hl hv
    have hS0 := cons_rep (fun h => cons_Blaneidx h) h12 hB
    rw [h13] at hS0
    have hL : ls = v12.map (fun y => match y with | uN.«%%» t => uN.«%%» t) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < v10.length
      · obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨y, hy⟩ : ∃ y, v12[i]? = some y := ⟨v12[i], List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨w, hw⟩ : ∃ w, v10[i]? = some w := ⟨v10[i], List.getElem?_eq_getElem hi⟩
        have hc := h14 i hi w l y hw hl hy
        simp only [bind_some_eq] at hc
        obtain ⟨_, _, hc⟩ := hc
        cases l
        simp only [Option.some.injEq] at hc
        subst hc
        simp [hl, hy]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    subst hL
    try simp only [okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq, bshape_ok_eq, vshuffle_ok_eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_13, pinstr.b253_13, cons_Bu32 h8, hS0, h1,
      okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq, bshape_ok_eq, vshuffle_ok_eq]
'''

PROOF_OVERRIDE = {('Binstr', 'prod332'): SHUFFLE_PROOF}


# ---------------------------------------------------------------- 첫 바이트 집합

# 손으로 쓴 문법의 첫 바이트 집합(손 파일의 first_G와 같아야 한다). None은 셀 수 없음.
HAND_FIRST = {
    'Bnumtype': set(range(124, 128)),
    'Blimits': {0, 1, 4, 5},
    'Breftype': {99, 100} | set(range(105, 117)),
    'Bvaltype': set(range(124, 128)) | {123, 99, 100} | set(range(105, 117)),
    'Bheaptype': None, 'Bblocktype': None, 'Bu32': None, 'Bu64': None, 'BuN': None, 'BsN': None,
    'BiN': None, 'BfN': None, 'Bbyte': None, 'Bs33': None, 'Bmemarg': None, 'Blaneidx': None,
    'Blist': None, 'Bname': None, 'Bsection_': None, 'Binstr': None, 'Bexpr': None,
}
_FIRST = {}


def first_of(g):
    if g in HAND_FIRST:
        return HAND_FIRST[g]
    if g in _FIRST:
        return _FIRST[g]
    _FIRST[g] = None
    try:
        _, prods = inductive(g)
    except ValueError:
        return None
    acc = set()
    for p in prods:
        try:
            lv = p.leaves()
        except Exception:
            return None
        f = first_leaf(lv[0])
        if f is None:
            return None
        acc |= f
    _FIRST[g] = acc
    return acc


def first_leaf(lf):
    if lf[0] == 'lit':
        return {lf[1]}
    if lf[0] == 'child':
        return first_of(lf[2])
    return None


def first_def(g, S):
    body = ' || '.join('k == %d' % k for k in sorted(S))
    return 'def first_%s (k : Nat) : Bool := %s\n' % (g, body)


FIRST_SIMPS = 'Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq'


def first_tac(names):
    return 'first | rfl | (simp only [%s, %s] at *; omega)' % (', '.join('first_' + n for n in names), FIRST_SIMPS)


def head_lemma(name, typ, prods):
    S = first_of(name)
    if S is None:
        return ''
    L = [first_def(name, S)]
    L.append('theorem %s_hd {b : List Nat} {v : %s} (h : %s b v) : ∃ k t, b = k :: t ∧ first_%s k = true := by' % (name, typ, name, name))
    L.append('  cases h with')
    for p in prods:
        lv = p.leaves()
        L.append('  | %s %s =>' % (p.c, ' '.join(p.hname)))
        L.append('    subst_vars')
        if lv[0][0] == 'lit':
            L.append('    exact ⟨_, _, rfl, rfl⟩')
        else:
            c = lv[0][2]
            L.append('    obtain ⟨k, t, rfl, hk⟩ := %s_hd %s' % (c, p.hname[lv[0][1]]))
            L.append('    exact ⟨k, _, rfl, by %s⟩' % first_tac([c, name]))
    return '\n'.join(L) + '\n'


# ---------------------------------------------------------------- 고르기가 리터럴만이 아닌 문법

def u32_const(p, lf):
    if lf[0] == 'child' and lf[2] == 'Bu32' and lf[4] in p.comp:
        t = ctor_term(p.comp[lf[4]][1])
        mm = re.fullmatch(r'@uN\.«%» \(\(32 : Nat\)\) \(\((\d+) : Nat\)\)', t or '')
        if mm:
            return int(mm.group(1))
    return None


INFO = {}


def gen_choice(name, typ, prods, out):
    pname = 'p' + name[1:]
    ents = []
    for p in prods:
        lv = p.leaves()
        n = u32_const(p, lv[0])
        if n is not None:
            ents.append(('U', n, p, lv[1:]))
        elif lv[0][0] == 'lit':
            ents.append(('L', lv[0][1], p, lv[1:]))
        else:
            ents.append(('F', lv[0][2], p, lv))
    kinds = set(e[0] for e in ents)
    if 'U' in kinds and kinds != {'U'}:
        raise Exception(name + ': u32 고르기와 다른 고르기가 섞였다')
    defs, rfl = [], []
    for kind, key, p, rest in ents:
        p.bname = '%s.b%s%s' % (pname, kind, key)
        txt, p.inv = body(p, rest, 'f', None, typ)
        defs.append('def %s (f : Nat) : P %s := fun s =>\n%s\n' % (p.bname, typ, txt))
    if kinds == {'U'}:
        tr = ntree('c', sorted((key, '%s f s' % p.bname) for _, key, p, _ in ents), 2)
        defs.append('def %s.d (f : Nat) : Nat → P %s := fun c s =>\n  %s\n' % (pname, typ, tr))
        defs.append('def %s (f : Nat) : P %s := fun s => match pu32 f s with\n  | some (.«%%» c, s) => %s.d f c s\n  | none => none\n' % (pname, typ, pname))
        for _, key, p, _ in ents:
            rfl.append('theorem %s.d_%d (f : Nat) (s : List Nat) : %s.d f %d s = %s f s := rfl\n' % (pname, key, pname, key, p.bname))
            p.disp = [pname, '%s.d_%d' % (pname, key)]
            p.pre = []
    else:
        seen = set()
        for kind, key, p, _ in ents:
            S = {key} if kind == 'L' else first_of(key)
            if S is None or S & seen:
                raise Exception('%s: 첫 바이트로 고를 수 없다 (%s)' % (name, p.c))
            seen |= S
        conds = [('k == %d' % key) if kind == 'L' else ('first_%s k' % key) for kind, key, _, _ in ents]
        chain = ''
        for c, (kind, key, p, _) in zip(conds, ents):
            arg = 't' if kind == 'L' else '(k :: t)'
            chain += 'if %s then %s f %s else ' % (c, p.bname, arg)
        defs.append('def %s (f : Nat) : P %s := fun s => match s with\n  | k :: t => %snone\n  | [] => none\n' % (pname, typ, chain))
        fnames = sorted(set(key for kind, key, _, _ in ents if kind == 'F'))
        for j, (kind, key, p, _) in enumerate(ents):
            kv = str(key) if kind == 'L' else 'k'
            pre = []
            if kind == 'F':
                pre.append('    obtain ⟨k, t, rfl, hk⟩ := %s_hd %s' % (key, p.hname[p.leaves()[0][1]]))
            cs = []
            for i in range(j + 1):
                ci = conds[i].replace('k', kv) if conds[i].startswith('k ') else conds[i].replace(' k', ' ' + kv)
                pre.append('    have c%d : (%s) = %s := by %s' % (i, ci, 'true' if i == j else 'false', first_tac(fnames)))
                cs.append('c%d' % i)
            p.pre = pre
            p.disp = [pname] + cs + ['↓reduceIte', 'Bool.false_eq_true']
    INFO[name] = dict(typ=typ, prods=prods, kind='choice', ents=ents, pname=pname)
    out.append('/-! ## %s -/\n' % name)
    out += defs
    out += rfl
    out.append(proof(name, typ, pname, prods, False, False, choice=True))
    out.append(head_lemma(name, typ, prods))


# ---------------------------------------------------------------- 문법 하나

def gen_grammar(name, typ, out):
    head, prods = inductive(name)
    recursive = any(p.rec for p in prods)
    pname = 'p' + name[1:]
    pi = '(%s g)' % pname if recursive else None
    fuel = 'g' if recursive else 'f'
    # 고르기
    groups = {}
    shared = {}
    single = len(prods) == 1
    for p in prods:
        lv = p.leaves()
        if single:
            groups[()] = (p, lv)
            continue
        if lv[0][0] != 'lit':
            return gen_choice(name, typ, prods, out)
        key = (lv[0][1],)
        rest = lv[1:]
        if len(rest) > 0 and rest[0][0] == 'child' and rest[0][2] == 'Bu32' and rest[0][4] in p.comp:
            t = ctor_term(p.comp[rest[0][4]][1])
            mm = re.fullmatch(r'@uN\.«%» \(\(32 : Nat\)\) \(\((\d+) : Nat\)\)', t or '')
            if mm:
                key = key + (int(mm.group(1)),)
                rest = rest[1:]
        if key in groups:
            shared.setdefault(key, [groups[key][0]]).append(p)
            continue
        groups[key] = (p, rest)
    # 몸통
    defs = []
    sig_pi = '(pi : P %s) ' % typ if recursive else ''
    arg_pi = 'pi ' if recursive else ''
    for key, (p, lv) in groups.items():
        bname = '%s.b%s' % (pname, '_'.join(map(str, key)) or '0')
        if (name, key) in OVERRIDE:
            txt = OVERRIDE[(name, key)](shared.get(key, [p]))
            for q in shared.get(key, [p]):
                q.bname, q.inv, q.key = bname, [], key
        else:
            txt, inv = body(p, lv, fuel if not recursive else 'g', 'pi', typ)
            p.bname, p.inv, p.key = bname, inv, key
        nc = ''
        defs.append('%sdef %s %s(%s : Nat) : P %s := fun s =>\n%s\n' % (nc, bname, sig_pi, fuel if not recursive else 'g', typ, txt))
    # 고르기 함수
    top = {}
    sub = {}
    for key, (p, _) in groups.items():
        if len(key) == 1:
            top[key[0]] = p
        elif len(key) == 2:
            sub.setdefault(key[0], {})[key[1]] = p
    rfl = []
    nc = ''
    for k0, d in sub.items():
        dn = '%s.d%d' % (pname, k0)
        tr = ntree('c', [(k, '%s %s%s s' % (p.bname, arg_pi, 'g' if recursive else 'f')) for k, p in sorted(d.items())], 2)
        defs.append('%sdef %s %s(%s : Nat) : Nat → P %s := fun c s =>\n  %s\n' % (nc, dn, sig_pi, 'g' if recursive else 'f', typ, tr))
        for k, p in sorted(d.items()):
            rfl.append('theorem %s_%d %s(%s : Nat) (s : List Nat) : %s %s%s %d s = %s %s%s s := rfl' % (
                dn, k, sig_pi, 'g' if recursive else 'f', dn, arg_pi, 'g' if recursive else 'f', k, p.bname, arg_pi, 'g' if recursive else 'f'))
    if single:
        p = prods[0]
        main = '%sdef %s (f : Nat) : P %s := %s f\n' % (nc, pname, typ, p.bname)
    else:
        its = []
        for k, p in sorted(top.items()):
            its.append((k, '%s %s%s s' % (p.bname, '(%s g) ' % pname if recursive else '', 'g' if recursive else 'f')))
        for k0 in sorted(sub):
            its.append((k0, '(match pu32 %s s with\n  | some (.«%%» c, s) => %s.d%d %s%s c s\n  | none => none)' % (
                'g' if recursive else 'f', pname, k0, '(%s g) ' % pname if recursive else '', 'g' if recursive else 'f')))
        tr = ntree('b', sorted(its), 6)
        if recursive:
            main = '%sdef %s : Nat → P %s\n  | 0 => fun _ => none\n  | g + 1 => fun s => match s with\n    | b :: s =>\n      %s\n    | [] => none\n' % (
                nc, pname, typ, tr)
        else:
            main = '%sdef %s (f : Nat) : P %s := fun s => match s with\n    | b :: s =>\n      %s\n    | [] => none\n' % (
                nc, pname, typ, tr)
        for k, p in sorted(top.items()):
            if recursive:
                rfl.append('theorem %s_%d (g : Nat) (s : List Nat) : %s (g + 1) (%d :: s) = %s (%s g) g s := rfl' % (pname, k, pname, k, p.bname, pname))
            else:
                rfl.append('theorem %s_%d (f : Nat) (s : List Nat) : %s f (%d :: s) = %s f s := rfl' % (pname, k, pname, k, p.bname))
        for k0 in sorted(sub):
            if recursive:
                rfl.append('theorem %s_%d (g : Nat) (s : List Nat) : %s (g + 1) (%d :: s) = (match pu32 g s with\n      | some (.«%%» c, s) => %s.d%d (%s g) g c s\n      | none => none) := rfl' % (pname, k0, pname, k0, pname, k0, pname))
            else:
                rfl.append('theorem %s_%d (f : Nat) (s : List Nat) : %s f (%d :: s) = (match pu32 f s with\n      | some (.«%%» c, s) => %s.d%d f c s\n      | none => none) := rfl' % (pname, k0, pname, k0, pname, k0))
    INFO[name] = dict(typ=typ, prods=prods, kind='lit', recursive=recursive, single=single, groups=groups, shared=shared,
                      top=top, sub=sub, pname=pname)
    out.append('/-! ## %s -/\n' % name)
    if recursive:
        out.append('theorem %s_head {b : List Nat} {v : %s} (h : %s b v) : ∃ k t, b = k :: t ∧ stopI k = false := by\n  cases h <;> (subst_vars; exact ⟨_, _, rfl, rfl⟩)\n' % (name, typ, name))
    out += defs
    out.append(main)
    out += [r + '\n' for r in rfl]
    # 소비 정리
    out.append(proof(name, typ, pname, prods, recursive, single))
    if not recursive:
        out.append(head_lemma(name, typ, prods))


def proof(name, typ, pname, prods, recursive, single, choice=False):
    L = []
    if recursive:
        L.append('theorem cons_%s : ∀ {b : List Nat} {v : %s}, %s b v → ∀ r f, b.length < f → %s f (b ++ r) = some (v, r) := by' % (name, typ, name, pname))
        L.append('  intro b v h')
        L.append('  induction h with')
    else:
        L.append('theorem cons_%s {b : List Nat} {v : %s} (h : %s b v) : ∀ r f, b.length < f → %s f (b ++ r) = some (v, r) := by' % (name, typ, name, pname))
        L.append('  cases h with')
    for p in prods:
        if not hasattr(p, 'bname'):
            continue
        ihs = ' '.join('ih%d' % (j + 1) for j in range(len(p.rec)))
        L.append('  | %s %s %s =>' % (p.c, ' '.join(p.hname), ihs))
        if (name, p.c) in PROOF_OVERRIDE:
            L.append(PROOF_OVERRIDE[(name, p.c)].replace('%%', '%').rstrip('\n'))
            continue
        L.append('    intro r f hf')
        invh = []
        for leaf in p.leaves():
            if leaf[0] == 'child' and leaf[4] in p.comp:
                invh.append(p.hname[p.comp[leaf[4]][0]])
        if invh:
            L.append('    simp only [bind_some_eq] at %s' % ' '.join(invh))
        L.append('    destr')
        if p.inv:
            L.append('    cases_uN')
        if choice:
            L += p.pre
        if recursive:
            L.append('    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩')
        L.append('    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf')
        L.append('    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]')
        rw = []
        if choice:
            rw += p.disp
        elif not single:
            rw.append('%s_%d' % (pname, p.key[0]))
            if len(p.key) == 2:
                rw.append('%s.d%d_%d' % (pname, p.key[0], p.key[1]))
        else:
            rw.append(pname)
        rw.append(p.bname)
        fuel = 'g' if recursive else 'f'
        haves = []
        for leaf in p.leaves():
            if leaf[0] == 'child':
                i, g = leaf[1], leaf[2]
                if g == p.g:
                    rw.append('%s %s' % ('ih%d' % (p.rec.index(i) + 1), ''))
                else:
                    _, c = parser_of(g, leaf[3], fuel)
                    hc = 'hc%d' % i
                    haves.append('    have %s := %s %s' % (hc, c, p.hname[i]))
                    haves.append('    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at %s' % hc)
                    rw.append(hc)
            elif leaf[0] == 'iter':
                _, w, i, eg, egargs, epat, lst = leaf
                lenh = [p.hname[j] for j, h in p.lens if re.search(r'= List\.length ' + w + r'\)?$', strip_parens(h)) and lst and lst[0] in h]
                if eg == 'Binstr' and p.g != 'Binstr':
                    hs = 'hS%d' % len(haves)
                    lv = p.leaves()
                    nxt = lv[lv.index(leaf) + 1]
                    haves.append('    have %s := fun r => cons_star Binstr_head %s %s (fun i hi w v hw hv => cons_Binstr (%s i hi w v hw hv)) %d r f f rfl (by omega) (by omega)' % (hs, lenh[0], p.hname[i], p.hname[i], nxt[1]))
                    rw.append(hs)
                elif eg == p.g:
                    hs = 'hS%d' % len(haves)
                    lv = p.leaves()
                    nxt = lv[lv.index(leaf) + 1]
                    haves.append('    have %s := fun r => cons_star %s_head %s %s %s %d r g g rfl (by omega) (by omega)' % (hs, name, lenh[0], p.hname[i], 'ih%d' % (p.rec.index(i) + 1), nxt[1]))
                    rw.append(hs)
                else:
                    _, c = parser_of(eg, egargs, fuel)
                    hs = 'hS%d' % len(haves)
                    haves.append('    have %s := cons_rep (fun h => %s h) %s %s' % (hs, c, lenh[0], p.hname[i]))
                    rw.append(hs)
                    for j, h in enumerate(p.hyps):
                        if re.search(r'= some \(List\.length ' + w + r'\)', h):
                            rw.append(p.hname[j])
                        mm = re.fullmatch(r'\(?List\.length ' + w + r' = \(\((\d+) : Nat\)\)\)?', strip_parens(h))
                        if mm:
                            haves.append('    rw [%s] at %s' % (p.hname[j], hs))
        if p.val in p.comp:
            rw.append(p.hname[p.comp[p.val][0]])
        if any(lf[0] == 'child' and re.fullmatch(r'List\.map \(fun (\S+) => \1\) \((\S+)\)', lf[4]) for lf in p.leaves()):
            rw.append('List.map_id\'')
        vt = p.val + (p.comp[p.val][1] if p.val in p.comp else '')
        if '«$concat_»' in vt:
            rw.append('concat_eq')
        if '«$inv_ibytes_»' in vt:
            rw.append('inv_ibytes_eq')
            haves.append('    try simp (disch := first | rfl | omega) only [inv_ibytes_eq] at *')
        for o, _, e in HANDOK3:
            if o in vt:
                rw.append(e)
                haves.append('    try simp only [%s] at *' % e)
        # 엄격 검사 조건: 가정으로 참이 된다
        for ci, ctext in getattr(p, 'checked', []):
            hn = p.hname[ci]
            haves.append("    try simp only [List.map_id', concat_eq] at %s" % hn)
            rw += [hn, 'decide_true', 'ite_true', 'List.map_id\'', 'concat_eq']
        L += haves
        L.append('    simp (disch := first | rfl | omega) only [%s]' % ', '.join(dict.fromkeys(rw)))
    return '\n'.join(L) + '\n'


def main():
    out_path, mod = sys.argv[1], sys.argv[2]
    specs = sys.argv[3:]
    out = ['import %s\n' % mod,
           '/-! # 생성된 파서와 소비 정리 (gen/decgen.py, 무신뢰) -/\n',
           'namespace Jeongbon.Decode',
           'open Jeongbon.Wasm\n',
           'set_option maxHeartbeats 1000000\n',
           'noncomputable section\n']
    for sp in specs:
        if ':' in sp:
            name, typ = sp.split(':', 1)
        else:
            name = sp
            head = inductive(name)[0]
            typ = '(' + strip_parens(head.split('List Nat → ', 1)[1].rsplit(' → Prop', 1)[0], tuple_ok=False) + ')'
        gen_grammar(name, typ, out)
    out.append('end\n')
    out.append('end Jeongbon.Decode\n')
    open(out_path, 'w').write('\n'.join(out))


if __name__ == '__main__':
    main()
