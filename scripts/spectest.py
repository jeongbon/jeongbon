#!/usr/bin/env python3
"""공식 테스트(.wast)의 유효한 모듈이 검사기를 통과하는지 본다 (완전성 측정, 무신뢰).

검사기는 건전하므로(통과하면 Module_ok가 증명된다) 여기서 보는 것은 완전성이다: 유효한 모듈을
거부하면 검사기가 모자란 것이다. 모듈마다 디코드와 검사를 커널로 끝까지 확인한다(함수 단위 분할 `#jb_split`, `ONE=1`이면 모듈 하나를 `decide +kernel` 한 번으로).

쓰기: scripts/spectest.py [wast 파일 또는 디렉터리 ...]   (기본: tools/wasm-spec/test/core/*.wast, 동시 실행 수 JOBS=2,
파일마다 메모리 상한 MEMGB(기본 12/JOBS GB, 넘으면 실패로 침))
결과: _build/spectest/<이름>/ 아래에 변환된 모듈과 Lean 파일, 표준 출력에 파일마다 통과/전체.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, '_build', 'spectest')
WT = os.path.expanduser('~/.cargo/bin/wasm-tools')
TIMEOUT = 1800
# 모듈마다의 확인: 함수 단위 분할(기본) 또는 모듈 하나를 한 번에(ONE=1)
CHECK = ('theorem t%(k)d : ((decodeModule b%(k)d).bind check).isSome = true := by decide +kernel'
         if os.environ.get('ONE') else '#jb_split b%(k)d')
MEMGB = float(os.environ.get('MEMGB', 12 / int(os.environ.get('JOBS', '2'))))


def modules(wast, d):
    os.makedirs(d, exist_ok=True)
    js = os.path.join(d, 'm.json')
    r = subprocess.run([WT, 'json-from-wast', wast, '-o', js, '--wasm-dir', d], capture_output=True, text=True)
    if r.returncode != 0:
        return None, r.stderr.strip().splitlines()[-1:] or ['?']
    cmds = json.load(open(js))['commands']
    out = []
    for c in cmds:
        if c.get('type') == 'module' and c.get('filename', '').endswith('.wasm'):
            out.append((c['line'], os.path.join(d, c['filename'])))
    return out, None


def lean_file(mods, path):
    L = ['import Jeongbon.Tool.Split', '', 'set_option maxRecDepth 1000000', '',
         'open Jeongbon.Wasm Jeongbon.Valid Jeongbon.Decode', '']
    for k, (line, f) in enumerate(mods):
        b = list(open(f, 'rb').read())
        L.append('-- %s:%d' % (os.path.basename(f), line))
        L.append('def b%d : List Nat := %s' % (k, b))
        L.append(CHECK % {'k': k})
        L.append('')
    open(path, 'w').write('\n'.join(L))


def run(wast):
    name = os.path.splitext(os.path.relpath(wast, os.path.join(ROOT, 'tools/wasm-spec/test/core')))[0]
    d = os.path.join(OUT, name)
    mods, err = modules(wast, d)
    if mods is None:
        return name, 0, 0, ['변환 실패: ' + ' '.join(err)]
    if not mods:
        return name, 0, 0, []
    lf = os.path.join(d, 'T.lean')
    lean_file(mods, lf)
    try:
        r = subprocess.run(['scripts/cap.pl', str(TIMEOUT), 'lake', 'env', 'lean', lf], cwd=ROOT, capture_output=True, text=True,
                           env=dict(os.environ, CAPMEM_GB=str(MEMGB)))
        txt = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return name, 0, len(mods), ['시간 초과']
    if r.returncode in (124, 125):
        return name, 0, len(mods), ['시간 초과' if r.returncode == 124 else '메모리 초과']
    fails = set()
    src = open(lf).read().split('\n')
    for m in re.finditer(r'T\.lean:(\d+):\d+: error', txt):
        ln = int(m.group(1)) - 1
        mm = re.match(r'(?:theorem t|#jb_split b)(\d+)', src[ln]) if ln < len(src) else None
        if mm:
            fails.add(int(mm.group(1)))
        else:
            fails.add(-1)
    notes = ['%s' % src[src.index(CHECK % {'k': k}) - 2]
             for k in sorted(fails) if k >= 0]
    if -1 in fails:
        notes.append('기타 오류: ' + txt[:300])
    return name, len(mods) - len(fails - {-1}), len(mods), notes


def main():
    args = sys.argv[1:] or [os.path.join(ROOT, 'tools/wasm-spec/test/core')]
    files = []
    for a in args:
        if os.path.isdir(a):
            files += sorted(os.path.join(dp, f) for dp, _, fs in os.walk(a) for f in fs if f.endswith('.wast'))
        else:
            files.append(a)
    tp = tt = 0
    from concurrent.futures import ThreadPoolExecutor
    jobs = int(os.environ.get('JOBS', '2'))
    with ThreadPoolExecutor(jobs) as ex:
        results = ex.map(run, files)
    for name, p, t, notes in results:
        tp += p
        tt += t
        print('%-40s %4d / %4d' % (name, p, t), flush=True)
        for n in notes[:20]:
            print('    ' + n, flush=True)
    print('합계 %d / %d' % (tp, tt))


if __name__ == '__main__':
    main()
