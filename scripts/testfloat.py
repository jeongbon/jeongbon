#!/usr/bin/env python3
"""Berkeley TestFloat의 시험 벡터를 `연산 인자 = 기대값` 줄로 바꾼다 (numtest의 입력). 표준 출력으로 낸다."""
import os, subprocess, sys
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tools = f'{root}/tools'
build = 'build/Linux-x86_64-GCC'
gen = f'{tools}/berkeley-testfloat-3/{build}/testfloat_gen'
if not os.path.exists(gen):
    for r in ('berkeley-softfloat-3', 'berkeley-testfloat-3'):
        if not os.path.exists(f'{tools}/{r}'):
            subprocess.run(['git', 'clone', '-q', '--depth', '1', f'https://github.com/ucb-bar/{r}', f'{tools}/{r}'], check=True)
    q = dict(stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
    subprocess.run(['make'], cwd=f'{tools}/berkeley-softfloat-3/{build}', **q)
    subprocess.run(['make', 'testfloat_gen'], cwd=f'{tools}/berkeley-testfloat-3/{build}', **q)
seed = sys.argv[1] if len(sys.argv) > 1 else '1'
def isnan(t, v): return v % 2**31 > 0x7f800000 if t == 'f32' else v % 2**63 > 0x7ff0000000000000
def run(fn, ops, res, *opt):
    """`ops`: 이 벡터로 시험할 연산들. `res`: 결과 타입."""
    out = subprocess.run([gen, '-seed', seed, *opt, fn], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        *a, r, fl = [int(x, 16) for x in l.split()]
        invalid = fl & 0x10
        for op in ops:
            e = str(r)
            if res in ('f32', 'f64') and isnan(res, r): e = 'nan:arithmetic'
            if 'trunc_f' in op and invalid: e = 'trap'
            if 'trunc_sat' in op and invalid: continue
            print(op, *a, '=', e)
for f in ('f32', 'f64'):
    for o in ('add', 'sub', 'mul', 'div'): run(f'{f}_{o}', [f'{f}.{o}'], f)
    run(f'{f}_sqrt', [f'{f}.sqrt'], f)
    for o in ('eq', 'lt', 'le'): run(f'{f}_{o}', [f'{f}.{o}'], 'i32')
    for m, o in (('-rnear_even', 'nearest'), ('-rminMag', 'trunc'), ('-rmin', 'floor'), ('-rmax', 'ceil')):
        run(f'{f}_roundToInt', [f'{f}.{o}'], f, m)
    for i in ('i32', 'i64'):
        for p, s in (('i', 's'), ('ui', 'u')):
            run(f'{p}{i[1:]}_to_{f}', [f'{f}.convert_{i}_{s}'], f)
            run(f'{f}_to_{p}{i[1:]}', [f'{i}.trunc_{f}_{s}', f'{i}.trunc_sat_{f}_{s}'], i, '-rminMag')
run('f32_to_f64', ['f64.promote_f32'], 'f64')
run('f64_to_f32', ['f32.demote_f64'], 'f32')
