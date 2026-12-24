#!/usr/bin/env python3
"""적격성 판정 생성기 (무신뢰, design.md 8.2 "디코드와 검증 규칙" 검사기 설계 1).

Spec.lean의 `X.wf`(inductive 또는 def)마다
  * 판정 함수 `wfB.X : (매개변수) → X → Bool`
  * 건전성 `wfB.X_sound : wfB.X … x = true → X.wf … x`
를 낸다. 전제의 모양은 넷뿐이다:
  Y.wf … t  |  ∀ v ∈ xs, 전제  |  ∀ v, o = some v → 전제  |  그 밖의 판정 가능한 명제(decide).
같은 mutual 묶음 안의 타입을 목록으로 품으면 목록 판정 함수를 따로 둔다(구조적 재귀).

쓰기: python3 gen/wfgen.py OUT.lean
"""
import re
import sys

sys.path.insert(0, 'gen')
from decgen import split_top, strip_parens, args_of  # noqa: E402

SPEC = 'Jeongbon/Trusted/Wasm/Spec.lean'
LINES = open(SPEC).read().split('\n')


class WF:
    pass


def binders(t):
    out, depth, cur = [], 0, ''
    for c in t:
        if c == '(':
            depth += 1
            if depth == 1:
                cur = ''
                continue
        if c == ')':
            depth -= 1
            if depth == 0:
                n, ty = cur.split(' : ', 1)
                out.append((n.strip(), ty.strip()))
                continue
        if depth >= 1:
            cur += c
    return out


def parse():
    out = []
    mutual = None
    i = 0
    while i < len(LINES):
        ln = LINES[i]
        if ln == 'mutual':
            mutual = []
        elif ln == 'end' and mutual is not None:
            for w in mutual:
                w.group = [x.name for x in mutual]
            mutual = None
        m = re.match(r'inductive (\S+)\.wf (.*): (.*) → Prop$', ln)
        if m:
            w = WF()
            w.kind = 'ind'
            w.name = m.group(1)
            w.params = binders(m.group(2))
            w.typ = m.group(3)
            w.rules = []
            w.group = [w.name]
            j = i + 1
            while j < len(LINES) and LINES[j].startswith('  | '):
                w.rules.append(LINES[j][4:])
                j += 1
            out.append(w)
            if mutual is not None:
                mutual.append(w)
            i = j
            continue
        m = re.match(r'def (\S+)\.wf (.*) : Prop :=$', ln)
        if m:
            w = WF()
            w.kind = 'def'
            w.name = m.group(1)
            ps = binders(m.group(2))
            w.params = ps[:-1]
            w.x, w.typ = ps[-1]
            body = []
            j = i + 1
            while j < len(LINES) and LINES[j].strip():
                body.append(LINES[j])
                j += 1
            w.body = body[0].strip() if len(body) == 1 else None
            w.arms = None
            if len(body) > 1 and body[0].strip().startswith('match '):
                w.head = body[0].strip()
                w.arms = [b.strip()[2:] for b in body[1:]]
            w.group = [w.name]
            out.append(w)
            if mutual is not None:
                mutual.append(w)
        i += 1
    return out


WFS = parse()


def data_ctors():
    d = {}
    for i, ln in enumerate(LINES):
        m = re.match(r'inductive (\S+?)(?: \(.*\))? where$', ln) or re.match(r'inductive (\S+?) (?:\(.*\) )?: .* where$', ln)
        if m:
            cs = []
            j = i + 1
            while j < len(LINES) and LINES[j].startswith('  | '):
                cs.append(LINES[j][4:].split(' ')[0])
                j += 1
            d[m.group(1)] = cs
        m = re.match(r'structure (\S+?)(?: .*)? where$', ln)
        if m:
            d[m.group(1)] = ['mk']
    return d


CTORS = data_ctors()


def exhaustive(w, pats):
    t = w.typ.split(' ')[0].strip('()')
    cs = CTORS.get(t)
    if cs is None:
        return False
    heads = set()
    for p in pats:
        h = p.split(' ')[0].lstrip('@')
        if h.startswith(t + '.') and all(x in ('_',) or not x.startswith('(') for x in p.split(' ')[1:]):
            heads.add(h[len(t) + 1:])
    return len(pats) == len(cs) and heads == set(cs)
BYNAME = {w.name: w for w in WFS}


def fn(name):
    return 'wfB_' + name.replace('.', '_').replace('«', '').replace('»', '')


# ---------------------------------------------------------------- 전제

class Gen:
    def __init__(self, w):
        self.w = w
        self.listhelp = set()

    def prem(self, p, h):
        """전제 p의 (판정식, 증명항). h는 판정식 = true 의 증명 이름."""
        p = strip_parens(p, tuple_ok=False)
        cs = split_top(p, ' ∧ ')
        if len(cs) > 1 and not p.startswith('∀') and not p.startswith('∃'):
            hs = ['%sc%d' % (h, k) for k in range(len(cs))]
            bp = [self.prem(c, hh) for c, hh in zip(cs, hs)]
            pr = '⟨%s⟩' % ', '.join(x for _, x in bp)
            un = h
            lets = []
            for k in range(len(cs) - 1):
                lets.append('obtain ⟨%s, %s⟩ := andT %s' % (hs[k], h + 'r%d' % k, un))
                un = h + 'r%d' % k
            lets.append('have %s := %s' % (hs[-1], un))
            return conj([b for b, _ in bp]), '(by %s; exact %s)' % ('; '.join(lets), pr)
        m = re.fullmatch(r'∀ (\S+) ∈ (.+?), (.*)', p, re.S)
        if m:
            v, xs, inner = m.group(1), m.group(2), m.group(3)
            ii = strip_parens(inner, tuple_ok=False)
            mm = re.fullmatch(r'(\S+)\.wf \(' + re.escape(v) + r'\)', ii)
            if mm and mm.group(1) in self.w.group and mm.group(1) in BYNAME and not BYNAME[mm.group(1)].params:
                y = mm.group(1)
                self.listhelp.add(y)
                return '(%s_list %s)' % (fn(y), xs), '(%s_list_sound %s)' % (fn(y), h)
            hv = 'hv%d' % len(h)
            b, pr = self.prem(inner, hv)
            return ('(%s).all (fun %s => %s)' % (xs, v, b),
                    '(allL (fun %s %s => %s) %s)' % (v, hv, pr, h))
        m = re.fullmatch(r'∀ (\S+), (\S+) = some \1 → (.*)', p, re.S)
        if m:
            v, o, inner = m.group(1), m.group(2), m.group(3)
            hv = 'ho%d' % len(h)
            b, pr = self.prem(inner, hv)
            return ('(optB %s (fun %s => %s))' % (o, v, b),
                    '(optAll (fun %s %s => %s) %s)' % (v, hv, pr, h))
        if p.startswith('∃ (exp\' : exp)'):
            body = p.split(', ', 1)[1]
            c = '(((«$E» N\') >>= fun e => intToNat (((e : Nat) : Int) - 1)) >>= fun k => some ((((2 : Nat) : Nat) : Int) - (((2 ^ k : Nat) : Nat) : Int)))'
            b = body.replace("exp')", 'c)')
            return ('(match %s with | some c => decide (%s) | none => false)' % (c, b),
                    '(by revert %s; split <;> intro %s <;> first | exact absurd %s Bool.false_ne_true | exact ⟨_, of_decide_eq_true %s⟩)' % (h, h, h, h))
        if p.startswith("∃ (Jnn' : Jnn)"):
            return ('(isJnn («$lanetype» (shape\')))',
                    '(match isJnn_sound %s with | ⟨J, e⟩ => ⟨J, by have hh := decide_eq_true e; (try simp only [decide_to_cls] at hh ⊢); exact hh⟩)' % h)
        a = args_of(p)
        if a and a[0].endswith('.wf') and a[0][:-3] in BYNAME:
            y = a[0][:-3]
            return '(%s %s)' % (fn(y), ' '.join(a[1:])), '(%s_sound %s)' % (fn(y), h)
        return 'decide (%s)' % p, '(by have hh := of_decide_eq_true %s; (try simp only [decide_to_cls] at hh ⊢); exact hh)' % h


def conj(bs):
    if not bs:
        return 'true'
    out = bs[-1]
    for b in reversed(bs[:-1]):
        out = '(%s && %s)' % (b, out)
    return out


def rule_parts(r):
    """'NAME {binders} : p1 → p2 → X.wf … (pat)' 를 (이름, 전제들, 패턴)으로."""
    name, rest = r.split(' ', 1)
    if rest.startswith(': '):
        body = rest[2:]
    else:
        body = split_top(rest, ' : ')
        body = ' : '.join(body[1:])
    parts = split_top(body, ' → ')
    concl = parts[-1]
    a = args_of(concl)
    return name, parts[:-1], a[-1]


def pattern(w, pat):
    pat = strip_parens(pat)
    a = args_of(pat)
    pnames = [p[0] for p in w.params]
    if len(a) == 1:
        return a[0]
    out = [a[0]]
    for x in a[1:]:
        xx = strip_parens(x)
        if xx in pnames or not re.fullmatch(r"[A-Za-z_'0-9«»*?.\-]+", xx.replace(' ', '')) or ' ' in xx:
            out.append('_')
        else:
            out.append(xx)
    return ' '.join(out)


def sig(w):
    return ' '.join('(%s : %s)' % p for p in w.params)


def isig(w):
    return ' '.join('{%s : %s}' % p for p in w.params)


def pargs(w):
    return ' '.join(p[0] for p in w.params)


def gen_fun(w, defs, thms):
    g = Gen(w)
    T = w.typ
    if w.kind == 'def' and w.arms is not None:
        arms, lem = [], set()
        for arm in w.arms:
            pat, rhs = arm.split(' => ', 1)
            pre = ''
            mm = re.match(r'((?:let [^;]*; )*)(.*)', rhs)
            pre, prem = mm.group(1), mm.group(2)
            if prem == 'True':
                if False:
                    d0 = w.head[len('match '):].split(',')[0].strip()
                    ty = dict(w.params + [(w.x, w.typ)]).get(d0, '').strip('()')
                    cs = CTORS.get(ty)
                    seen = set(a.split(' => ')[0].split(',')[0].strip().split('.')[-1].strip('()') for a in w.arms)
                    if cs and set(cs) <= seen:
                        continue
                arms.append('  | %s => true' % pat)
                continue
            b, pr = g.prem(prem, 'h')
            lem.add(pr)
            arms.append('  | %s => %s%s' % (pat, pre, b))
        defs.append('def %s %s (%s : %s) : Bool :=\n  %s\n%s' % (fn(w.name), sig(w), w.x, T, w.head, '\n'.join(arms)))
        tac = ' | '.join(['exact True.intro'] + ['exact %s' % x for x in sorted(lem)])
        thms.append('theorem %s_sound %s {%s : %s} (h : %s %s %s = true) : %s.wf %s %s := by\n  unfold %s at h\n  unfold %s.wf\n  split <;> (try dsimp only at h ⊢) <;> first | %s' % (
            fn(w.name), isig(w), w.x, T, fn(w.name), pargs(w), w.x, w.name, pargs(w), w.x, fn(w.name), w.name, tac))
        return g
    if w.kind == 'def':
        b, pr = g.prem(w.body, 'h')
        defs.append('def %s %s (%s : %s) : Bool := %s' % (fn(w.name), sig(w), w.x, T, b))
        thms.append('theorem %s_sound %s {%s : %s} (h : %s %s %s = true) : %s.wf %s %s := by\n  unfold %s at h\n  exact %s' % (
            fn(w.name), isig(w), w.x, T, fn(w.name), pargs(w), w.x, w.name, pargs(w), w.x, fn(w.name), pr))
        return g
    arms, parms = [], []
    for r in w.rules:
        name, prems, pat = rule_parts(r)
        hs = ['h%d' % k for k in range(len(prems))]
        bp = [g.prem(p, hh) for p, hh in zip(prems, hs)]
        pt = pattern(w, pat)
        arms.append('  | %s => %s' % (pt, conj([b for b, _ in bp])))
        L = ['  | %s, h => by' % pt]
        L.append('    simp only [%s] at h' % fn(w.name))
        for k in range(len(prems) - 1):
            L.append('    obtain ⟨h%d, h⟩ := andT h' % k)
        if prems:
            L.append('    have h%d := h' % (len(prems) - 1))
        L.append('    exact %s.wf.%s %s' % (w.name, name, ' '.join(pr for _, pr in bp)))
        parms.append('\n'.join(L))
    pats = [a.split(' => ')[0][4:] for a in arms]
    ex = exhaustive(w, pats)
    defs.append('def %s %s : %s → Bool\n%s%s' % (fn(w.name), sig(w), T, '\n'.join(arms), '' if ex else '\n  | _ => false'))
    thms.append('theorem %s_sound %s : ∀ {x : %s}, %s %s x = true → %s.wf %s x\n%s%s' % (
        fn(w.name), isig(w), T, fn(w.name), pargs(w), w.name, pargs(w), '\n'.join(parms),
        '' if ex else '\n  | _, h => by simp only [%s] at h; exact absurd h Bool.false_ne_true' % fn(w.name)))
    return g


def main():
    out_path = sys.argv[1]
    o = ['import Jeongbon.Valid.Utf8', '', 'set_option match.ignoreUnusedAlts true', 'set_option maxHeartbeats 2000000', '',
         '/-! # 적격성 판정 (gen/wfgen.py가 생성, 무신뢰) -/', '',
         'namespace Jeongbon.Valid', 'open Jeongbon.Wasm', '', 'noncomputable section', '',
         'theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h', '',
         'theorem allL {α : Type} {xs : List α} {B : α → Bool} {Q : α → Prop} (hB : ∀ v, B v = true → Q v)\n'
         '    (h : xs.all B = true) : ∀ v ∈ xs, Q v := fun v hv => hB v (List.all_eq_true.mp h v hv)', '',
         'def optB {α : Type} (o : Option α) (B : α → Bool) : Bool := match o with | some v => B v | none => true', '',
         'theorem optAll {α : Type} {o : Option α} {B : α → Bool} {Q : α → Prop} (hB : ∀ v, B v = true → Q v)\n'
         '    (h : optB o B = true) : ∀ v, o = some v → Q v := by\n'
         '  intro v e; subst e; exact hB v h', '',
         '/-- 명세의 `decide`는 고전 판정을 쓴다. 계산 가능한 판정으로 바꾼다. -/',
         'theorem decide_to_cls {p : Prop} (i : Decidable p) : @decide p i = @decide p (Classical.propDecidable p) := by\n'
         '  rw [Subsingleton.elim i (Classical.propDecidable p)]', '',
         'def isJnn : lanetype → Bool\n  | .I32 | .I64 | .I8 | .I16 => true\n  | _ => false', '',
         'theorem isJnn_sound {l : lanetype} (h : isJnn l = true) : ∃ J, l = Jnn.to_lanetype J := by\n'
         '  cases l <;> simp [isJnn] at h\n'
         '  · exact ⟨.I32, rfl⟩\n  · exact ⟨.I64, rfl⟩\n  · exact ⟨.I8, rfl⟩\n  · exact ⟨.I16, rfl⟩', '']
    done = set()
    for w in WFS:
        if w.name in done:
            continue
        grp = [BYNAME[n] for n in w.group]
        defs, thms, helpers, hthms = [], [], [], []
        gens = []
        for x in grp:
            gens.append(gen_fun(x, defs, thms))
            done.add(x.name)
        lh = set()
        for g in gens:
            lh |= g.listhelp
        for y in sorted(lh):
            T = BYNAME[y].typ
            helpers.append('def %s_list : List %s → Bool\n  | [] => true\n  | x :: xs => %s x && %s_list xs' % (fn(y), T, fn(y), fn(y)))
            hthms.append('theorem %s_list_sound : ∀ {xs : List %s}, %s_list xs = true → ∀ v ∈ xs, %s.wf v\n'
                         '  | [], _ => by intro v hv; simp at hv\n'
                         '  | x :: xs, h => by\n'
                         '    rw [%s_list] at h\n'
                         '    obtain ⟨h1, h2⟩ := andT h\n'
                         '    have ih1 := %s_sound h1\n'
                         '    have ih2 := %s_list_sound h2\n'
                         '    intro v hv\n'
                         '    rcases List.mem_cons.mp hv with rfl | hv\n'
                         '    · exact ih1\n'
                         '    · exact ih2 v hv' % (fn(y), T, fn(y), y, fn(y), fn(y), fn(y)))
        many = len(grp) > 1 or lh
        if many:
            defs = [d + ('\ntermination_by structural x => x' if d.startswith('def ') and ': Bool :=' not in d.split('\n')[0] else '') for d in defs]
            thms = [t + ('\ntermination_by structural x => x' if '∀ {x :' in t.split('\n')[0] else '') for t in thms]
            helpers = [d + '\ntermination_by structural x => x' for d in helpers]
            hthms = [t + '\ntermination_by structural xs => xs' for t in hthms]
        if many:
            o.append('mutual')
        o += [d + '\n' for d in defs + helpers]
        if many:
            o.append('end\n')
            o.append('mutual')
        o += [t + '\n' for t in thms + hthms]
        if many:
            o.append('end\n')
    o.append('end\n')
    o.append('end Jeongbon.Valid')
    txt = '\n'.join(o) + '\n'
    # 이름: `$utf8`은 고전 선택으로 바이트를 고르므로 커널이 계산하지 못한다. 길이만 필요하므로
    # 계산되는 `utf8Len`으로 판정하고 `utf8_len`(Valid/Utf8.lean)으로 옮긴다.
    i = txt.index('def wfB_name  : name → Bool')
    j = txt.index('\ndef ', i + 1)
    txt = txt[:i] + '''def wfB_name  : name → Bool
  | @name.«%» «char*» => «char*».all wfB_char && decide ((«char*».map utf8Len).sum < 2 ^ 32)

theorem wfB_name_sound  : ∀ {x : name}, wfB_name  x = true → name.wf  x
  | @name.«%» «char*», h => by
    simp only [wfB_name] at h
    obtain ⟨h0, h1⟩ := andT h
    have hall := allL (fun v hv => wfB_char_sound hv) h0
    refine name.wf.«%» hall ?_
    rw [utf8_len hall]
    simpa using of_decide_eq_true h1
''' + txt[j:]
    open(out_path, 'w').write(txt)


if __name__ == '__main__':
    main()
