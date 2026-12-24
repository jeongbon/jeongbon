#!/usr/bin/env python3
"""Canonical ABI 차등 시험 생성기 (design.md 8.5).

Python 참조 정의(tools/component-model, definitions.py)로 무작위 타입·값을 내리고(lower),
무작위 메모리에서 들어올려(lift) 결과를 Lean `#guard`로 적는다.
생성된 Jeongbon/Check/AbiDiff.lean을 빌드하면 Lean 옮김이 같은 결과를 내는지 확인된다.

사용법: python3 -I scripts/abi_diff.py [개수] [씨앗] [출력 파일]
"""
import os, random, struct, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools/component-model/src/design/mvp/canonical-abi'))
import definitions  # noqa: E402
from definitions import *  # noqa: E402,F401,F403

definitions.DETERMINISTIC_PROFILE = True

def _trap():
    # 인스턴스를 잠그는 부분은 값 층 시험과 관계없다 (스레드 문맥 없이 부른다)
    raise Trap()
definitions.trap = _trap
MEM = 2048
ENCS = {'utf8': '.utf8', 'utf16': '.utf16', 'latin1+utf16': '.latin1utf16'}
HINTS = {StringHint.UTF8: '.UTF8', StringHint.UTF16: '.UTF16',
         StringHint.DYNAMIC_LATIN1: '.DYNAMIC_LATIN1', StringHint.DYNAMIC_UTF16: '.DYNAMIC_UTF16'}

# ---------- 무작위 타입 ----------

PRIMS = [BoolType, U8Type, U16Type, U32Type, U64Type, S8Type, S16Type, S32Type, S64Type,
         F32Type, F64Type, CharType, StringType]

def labels(n):
    return [f'l{i}' for i in range(n)]

def rtype(d):
    if d == 0 or random.random() < 0.4:
        return random.choice(PRIMS)()
    k = random.randrange(9)
    if k == 0:
        return ListType(rtype(d - 1), random.choice([None, None, random.randrange(1, 4)]))
    if k == 1:
        return RecordType([FieldType(l, rtype(d - 1)) for l in labels(random.randrange(1, 4))])
    if k == 2:
        return TupleType([rtype(d - 1) for _ in range(random.randrange(1, 4))])
    if k == 3:
        return VariantType([CaseType(l, random.choice([None, rtype(d - 1)])) for l in labels(random.randrange(1, 4))])
    if k == 4:
        return EnumType(labels(random.randrange(1, 5)))
    if k == 5:
        return OptionType(rtype(d - 1))
    if k == 6:
        return ResultType(random.choice([None, rtype(d - 1)]), random.choice([None, rtype(d - 1)]))
    if k == 7:
        return MapType(random.choice(PRIMS)(), rtype(d - 1))
    return FlagsType(labels(random.choice([1, 3, 8, 9, 16, 17, 32])))

# ---------- 무작위 값 ----------

def rchar():
    r = random.random()
    if r < 0.5:
        return chr(random.randrange(0x20, 0x7f))
    if r < 0.7:
        return chr(random.randrange(0x80, 0x100))
    if r < 0.9:
        return chr(random.randrange(0x100, 0xd800))
    return chr(random.randrange(0x10000, 0x110000))

def rstring():
    s = ''.join(rchar() for _ in range(random.randrange(6)))
    u16 = len(s.encode('utf-16-le')) // 2
    opts = [(StringHint.UTF8, len(s.encode('utf-8'))), (StringHint.UTF16, u16), (StringHint.DYNAMIC_UTF16, u16)]
    if all(ord(c) < 256 for c in s):
        opts.append((StringHint.DYNAMIC_LATIN1, len(s)))
    h, n = random.choice(opts)
    return (s, h, n)

def f32bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]

def f64bits(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]

def rfloat(bits):
    r = random.random()
    if r < 0.1:
        return float('nan')
    if r < 0.2:
        return random.choice([0.0, -0.0, float('inf'), float('-inf')])
    if bits == 32:
        while True:
            x = struct.unpack('<f', struct.pack('<I', random.getrandbits(32)))[0]
            if x == x:
                return x
    while True:
        x = struct.unpack('<d', struct.pack('<Q', random.getrandbits(64)))[0]
        if x == x:
            return x

def rval(t):
    match t:
        case BoolType(): return random.random() < 0.5
        case U8Type(): return random.randrange(2**8)
        case U16Type(): return random.randrange(2**16)
        case U32Type(): return random.randrange(2**32)
        case U64Type(): return random.randrange(2**64)
        case S8Type(): return random.randrange(-2**7, 2**7)
        case S16Type(): return random.randrange(-2**15, 2**15)
        case S32Type(): return random.randrange(-2**31, 2**31)
        case S64Type(): return random.randrange(-2**63, 2**63)
        case F32Type(): return rfloat(32)
        case F64Type(): return rfloat(64)
        case CharType(): return rchar()
        case StringType(): return rstring()
        case ListType(et, l): return [rval(et) for _ in range(l if l is not None else random.randrange(4))]
        case RecordType(fs): return {f.label: rval(f.t) for f in fs}
        case TupleType(ts): return {str(i): rval(x) for i, x in enumerate(ts)}
        case VariantType(cs):
            c = random.choice(cs)
            return {c.label: None if c.t is None else rval(c.t)}
        case EnumType(ls): return {random.choice(ls): None}
        case OptionType(x): return random.choice([{'none': None}, {'some': rval(x)}])
        case ResultType(ok, err):
            c, x = random.choice([('ok', ok), ('error', err)])
            return {c: None if x is None else rval(x)}
        case MapType(k, v): return [{'0': rval(k), '1': rval(v)} for _ in range(random.randrange(3))]
        case FlagsType(ls): return {l: random.random() < 0.5 for l in ls}
    raise ValueError(t)

# ---------- Lean 표기 ----------

def lstr(x):
    return '"' + x + '"'

def lty(t):
    match t:
        case ListType(et, l): return f'(.list {lty(et)} {"none" if l is None else f"(some {l})"})'
        case RecordType(fs): return '(.record [' + ', '.join(f'({lstr(f.label)}, {lty(f.t)})' for f in fs) + '])'
        case TupleType(ts): return '(.tuple [' + ', '.join(lty(x) for x in ts) + '])'
        case VariantType(cs):
            return '(.variant [' + ', '.join(f'({lstr(c.label)}, {lopt(c.t)})' for c in cs) + '])'
        case EnumType(ls): return '(.enum [' + ', '.join(lstr(l) for l in ls) + '])'
        case OptionType(x): return f'(.option {lty(x)})'
        case ResultType(ok, err): return f'(.result {lopt(ok)} {lopt(err)})'
        case MapType(k, v): return f'(.map {lty(k)} {lty(v)})'
        case FlagsType(ls): return '(.flags [' + ', '.join(lstr(l) for l in ls) + '])'
    return '.' + {'BoolType': 'bool', 'U8Type': 'u8', 'U16Type': 'u16', 'U32Type': 'u32', 'U64Type': 'u64',
                  'S8Type': 's8', 'S16Type': 's16', 'S32Type': 's32', 'S64Type': 's64', 'F32Type': 'f32',
                  'F64Type': 'f64', 'CharType': 'char', 'StringType': 'string'}[type(t).__name__]

def lopt(t):
    return 'none' if t is None else f'(some {lty(t)})'

def lint(n):
    return f'({n})' if n < 0 else str(n)

def lval(t, v):
    match t:
        case BoolType(): return f'(.bool {"true" if v else "false"})'
        case F32Type(): return f'(.float {0x7fc00000 if v != v else f32bits(v)})'
        case F64Type(): return f'(.float {0x7ff8000000000000 if v != v else f64bits(v)})'
        case CharType(): return f'(.char (Char.ofNat {ord(v)}))'
        case StringType():
            s, h, n = v
            return f'(.string (String.ofList [{", ".join(f"Char.ofNat {ord(c)}" for c in s)}]) {HINTS[h]} {n})'
        case ListType(et, _): return '(.list [' + ', '.join(lval(et, x) for x in v) + '])'
        case RecordType(fs): return '(.record [' + ', '.join(f'({lstr(f.label)}, {lval(f.t, v[f.label])})' for f in fs) + '])'
        case TupleType(ts): return '(.record [' + ', '.join(f'({lstr(str(i))}, {lval(x, v[str(i)])})' for i, x in enumerate(ts)) + '])'
        case VariantType(cs): return lcase({c.label: c.t for c in cs}, v)
        case EnumType(ls): return lcase({l: None for l in ls}, v)
        case OptionType(x): return lcase({'none': None, 'some': x}, v)
        case ResultType(ok, err): return lcase({'ok': ok, 'error': err}, v)
        case MapType(k, w): return '(.list [' + ', '.join(f'(.record [("0", {lval(k, e["0"])}), ("1", {lval(w, e["1"])})])' for e in v) + '])'
        case FlagsType(ls): return '(.flags [' + ', '.join(f'({lstr(l)}, {"true" if v[l] else "false"})' for l in ls) + '])'
    return f'(.int {lint(v)})'

def lcase(cases, v):
    [(l, x)] = v.items()
    t = cases[l]
    return f'(.variant {lstr(l)} {"none" if t is None else f"(some {lval(t, x)})"})'

def lnats(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'

# ---------- 참조 실행 ----------

class Heap:
    def __init__(self, n):
        self.memory = bytearray(n)
        self.last_alloc = 0

    def realloc(self, args):
        original_ptr, original_size, alignment, new_size = args
        if original_ptr != 0 and new_size < original_size:
            return [align_to(original_ptr, alignment)]
        ret = align_to(self.last_alloc, alignment)
        self.last_alloc = ret + new_size
        if self.last_alloc > len(self.memory):
            trap()
        self.memory[ret: ret + original_size] = self.memory[original_ptr: original_ptr + original_size]
        return [ret]

def mk_cx(direction, heap, enc, at='i32'):
    opts = CanonicalOptions()
    opts.memory = MemInst(heap.memory, at)
    opts.string_encoding = enc
    opts.realloc = heap.realloc
    opts.post_return = None
    opts.async_ = False
    opts.callback = None
    inst = ComponentInstance(Store())
    return LiftLowerContext(direction, opts, inst)

def flat_bits(ft, x):
    if ft == 'f32':
        return 0x7fc00000 if x != x else f32bits(x)
    if ft == 'f64':
        return 0x7ff8000000000000 if x != x else f64bits(x)
    return x

def flat_py(ft, bits):
    if ft == 'f32':
        return struct.unpack('<f', struct.pack('<I', bits))[0]
    if ft == 'f64':
        return struct.unpack('<d', struct.pack('<Q', bits))[0]
    return bits

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    out = ['-- 생성 파일: scripts/abi_diff.py가 만든다. 손으로 고치지 않는다.',
           'import Jeongbon.Check.AbiRun', '', 'namespace Jeongbon.Abi.Sim', '']
    stats = {'lower': 0, 'lowerTrap': 0, 'lift': 0, 'liftTrap': 0, 'skip': 0}
    for _ in range(count):
        ts = [rtype(2) for _ in range(random.choice([1, 1, 2, 3, 17]))]
        vs = [rval(t) for t in ts]
        enc = random.choice(list(ENCS))
        n = random.choice([MEM, MEM, 40])
        at = random.choice(['i32', 'i64'])
        m64 = 'true' if at == 'i64' else 'false'
        tys = '[' + ', '.join(lty(t) for t in ts) + ']'
        # 내리기
        heap = Heap(n)
        cx = mk_cx('lower', heap, enc, at)
        try:
            flat = lower_flat_values(cx, MAX_FLAT_PARAMS, vs, ts)
            fts = flatten_types(cx, ts)
            if len(fts) > MAX_FLAT_PARAMS:
                fts = [at]
            fb = [flat_bits(f, x) for f, x in zip(fts, flat)]
            mem = list(heap.memory[:heap.last_alloc])
            exp = f'some (some ({lnats(fb)}, {heap.last_alloc}, {lnats(mem)}))'
            stats['lower'] += 1
        except Trap:
            exp = 'some none'
            stats['lowerTrap'] += 1
        vals = '[' + ', '.join(lval(t, v) for t, v in zip(ts, vs)) + ']'
        out.append(f'#guard lowerDump {m64} {ENCS[enc]} {n} {tys} {vals} == {exp}')
        # 들어올리기: 무작위 메모리(앞부분은 방금 쓴 것)와 무작위 평탄 값
        heap2 = Heap(n)
        for i in range(min(64, n)):
            heap2.memory[i] = random.getrandbits(8)
        if heap.last_alloc and random.random() < 0.7:
            heap2.memory[:heap.last_alloc] = heap.memory[:heap.last_alloc]
        cx2 = mk_cx('lift', heap2, enc, at)
        fts = flatten_types(cx2, ts)
        if len(fts) > MAX_FLAT_PARAMS:
            fts = [at]
        if random.random() < 0.5 and exp != 'some none':
            fb2 = fb
        else:
            fb2 = [random.choice([random.randrange(8), random.getrandbits(32 if f in ('i32', 'f32') else 64)])
                   for f in fts]
        try:
            got = lift_flat_values(cx2, MAX_FLAT_PARAMS, CoreValueIter([flat_py(f, b) for f, b in zip(fts, fb2)]), ts)
            exp2 = 'some (some [' + ', '.join(lval(t, v) for t, v in zip(ts, got)) + '])'
            stats['lift'] += 1
        except Trap:
            exp2 = 'some none'
            stats['liftTrap'] += 1
        except (AssertionError, IndexError, ValueError, KeyError):
            stats['skip'] += 1
            continue
        nz = list(heap2.memory)
        while nz and nz[-1] == 0:
            nz.pop()
        out.append(f'#guard liftDump {m64} {ENCS[enc]} {n} {lnats(nz)} {tys} {lnats(fb2)} == {exp2}')
    out += ['', 'end Jeongbon.Abi.Sim', '']
    with open(sys.argv[3] if len(sys.argv) > 3 else os.path.join(ROOT, 'Jeongbon/Check/AbiDiff.lean'), 'w') as f:
        f.write('\n'.join(out))
    print(stats)

if __name__ == '__main__':
    main()
