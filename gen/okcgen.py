#!/usr/bin/env python3
"""명세의 생성자 검사(`T.C.ok?`)의 계산되는 쌍둥이 (무신뢰, design.md 8.2 검사기 설계 2).

명세는 같음 판정이 없던 타입의 `decide`를 고전 판정으로 만든다. 본문을 그대로 두고 `Deq`의 판정
아래에서 다시 만들면 커널이 계산한다. 두 정의는 판정 인스턴스만 다르므로 `congr`가 같음을 닫는다.
고전적 `∃`를 쓰는 것은 손으로 쓴다(Decode/Shape.lean).

쓰기: gen/okcgen.py 출력.lean
"""
import re
import sys

SPEC = 'Jeongbon/Trusted/Wasm/Spec.lean'
HAND = {'ishape.«%».ok?', 'bshape.«%».ok?', 'instr.VEXTRACT_LANE.ok?', 'instr.VSHUFFLE.ok?'}


def cname(n):
    return re.sub(r'[^A-Za-z0-9_]', '_', n.replace('«', '').replace('»', ''))


def main():
    out = sys.argv[1]
    src = open(SPEC).read()
    defs = {}
    for m in re.finditer(r'^def ([^\s]+\.ok\?) (.*?) : (Option .*?) :=\n  (.*)$', src, re.M):
        defs[m.group(1)] = (m.group(2), m.group(3), m.group(4))
    L = ['import Jeongbon.Valid.Deq', '',
         '/-! # 생성자 검사의 계산되는 쌍둥이 (gen/okcgen.py가 생성, 무신뢰) -/', '',
         'namespace Jeongbon.Decode', 'open Jeongbon.Wasm', '', 'noncomputable section', '']
    names = []
    for n in sorted(set(defs) - HAND):
        if n not in defs:
            continue
        ps, ret, body = defs[n]
        if '∃' in body:
            print('! 고전적 ∃: 손 쌍둥이 필요:', n)
            continue
        c = 'okc_' + cname(n)
        args = re.findall(r'\((\S+) : ', ps)
        L.append('def %s %s : %s :=\n  %s\n' % (c, ps, ret, body))
        L.append('theorem %s_eq : @%s = %s := by\n  funext %s\n  unfold %s %s\n'
                 '  first\n    | rfl\n    | (congr; done)\n    | (congr; funext _; congr; done)\n'
                 '    | (congr; funext _; congr; funext _; congr; done)\n'
                 % (c, n, c, ' '.join(args), n, c))
        names.append((n, c))
    L.append('end')
    L.append('end Jeongbon.Decode')
    open(out, 'w').write('\n'.join(L) + '\n')
    open('gen/okc.txt', 'w').write(''.join('%s %s\n' % x for x in names))
    print('생성자 검사 쌍둥이', len(names))


if __name__ == '__main__':
    main()
