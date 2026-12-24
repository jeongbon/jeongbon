#!/usr/bin/env python3
"""wasm 공식 시험(test/core)의 수 연산 단언을 `연산 인자 = 기대값` 줄로 뽑는다. 표준 출력으로 낸다."""
import json, os, re, shutil, subprocess, sys
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
core = f'{root}/tools/wasm-spec/test/core'
out = f'{root}/_build/numtest'
os.makedirs(out, exist_ok=True)
tools = shutil.which('wasm-tools') or os.path.expanduser('~/.cargo/bin/wasm-tools')
files = ['i32', 'i64', 'f32', 'f64', 'f32_cmp', 'f64_cmp', 'f32_bitwise', 'f64_bitwise', 'conversions', 'float_misc']
bits = {'i32': 32, 'i64': 64, 'f32': 32, 'f64': 64}
def num(v):
    s = v['value']
    return s if s.startswith('nan') else str(int(s) % 2 ** bits[v['type']])
skipped = set()
for f in files:
    js = f'{out}/{f}.json'
    subprocess.run([tools, 'json-from-wast', f'{core}/{f}.wast', '--wasm-dir', out, '-o', js], check=True)
    for c in json.load(open(js))['commands']:
        if c['type'] not in ('assert_return', 'assert_trap') or c['action']['type'] != 'invoke': continue
        a = c['action']; op = a['field']
        if '.' not in op: op = f.split('_')[0] + '.' + op
        exp = 'trap' if c['type'] == 'assert_trap' else num(c['expected'][0])
        if not re.fullmatch(r'[if](32|64)\.[a-z0-9_]+', op): skipped.add(op); continue
        print(op, *map(num, a['args']), '=', exp)
if skipped: print('건너뜀:', sorted(skipped), file=sys.stderr)
