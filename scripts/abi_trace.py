#!/usr/bin/env python3
"""Canonical ABI 호출 규약 대조: 무작위 시나리오 기록 생성기 (design.md 8.5 "대조 방법").

Python 참조 정의(definitions.py)의 `Store.lift`·`Store.lower`·`canon_*`를 그대로 돌린다. 게스트 코드와 바깥은
무작위로 움직인다. 참조 정의 안의 무작위 고르기(양보, 스케줄, 취소)도 기록한다.
기록은 AbiTest/Main.lean이 ABI 기계로 재생한다.

사용법: python3 -I scripts/abi_trace.py <시나리오 수> [첫 씨앗] > 기록
"""
import os, random, sys, threading, traceback

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools/component-model/src/design/mvp/canonical-abi'))
import definitions as D  # noqa: E402
from definitions import *  # noqa: E402,F401,F403

MEM = 256
R = random.Random()
D.DETERMINISTIC_PROFILE = False
threading.stack_size(1 << 19)

class World:
    pass
W = World()

def log(*xs):
    W.out.append(' '.join(str(x) for x in xs))

# ---------- 참조 정의 안의 고르기 ----------

class Choices:
    def randint(self, a, b):
        r = R.randint(a, b)
        who = sys._getframe(1).f_code.co_name
        # error-context.new는 1이 "빈 문자열"이고 기계는 0이 "빈 문자열"이다
        log('coin', 1 - r if who == 'canon_error_context_new' else r)
        return r

    def choice(self, xs):
        xs = sorted(xs, key=lambda t: t.ord)
        th = R.choice(xs)
        who = sys._getframe(1).f_code.co_name
        rd = [t.ord for t in W.threads if t.ready()] if who == 'tick' else [t.ord for t in xs]
        log({'tick': 'tick', 'canon_lift': 'sched'}[who], th.ord, *rd)
        return th

    def shuffle(self, xs):
        raise AssertionError('shuffle')

D.random = Choices()

def _trap():
    # 인스턴스를 잠그는 부분은 뺀다 (바깥 끝의 동작처럼 스레드 문맥이 없는 자리도 있다). 시나리오는 여기서 끝난다.
    raise Trap()
D.trap = _trap

def wset_get_pending_event(self):
    ready = [w for w in self.elems if w.has_pending_event()]
    i = R.randrange(len(ready))
    log('coin', i)
    return ready[i].get_pending_event()
D.WaitableSet.get_pending_event = wset_get_pending_event

_thread_init = D.Thread.__init__
def thread_init(self, task, f):
    # `rt.dtor`가 없는 소멸은 기계에 스레드가 없다 (게스트 코드가 안 돈다)
    self.ord = None
    _thread_init(self, task, f)
    if not W.quiet_thread:
        self.ord = len(W.threads)
        W.threads.append(self)
D.Thread.__init__ = thread_init

_end_init = D.End.__init__
def end_init(self, t, owner, code):
    _end_init(self, t, owner, code)
    self.ord = len(W.ends)
    self.given = False
    self.hostbuf = None
    W.ends.append(self)
D.End.__init__ = end_init

def host_string(s):
    v = rstring()
    log('host', val(StringType(), v))
    return v
D.host_defined_transformation = host_string

# 바깥 차례: 게스트가 부른 스트림 동작 뒤
def after(cls, name):
    f = getattr(cls, name)
    def g(self, *a):
        W.depth += 1
        try:
            f(self, *a)
        finally:
            W.depth -= 1
        if W.depth == 0:
            turn()
    setattr(cls, name, g)
for c in (D.ReadableStreamEnd, D.WritableStreamEnd, D.ReadableFutureEnd, D.WritableFutureEnd):
    after(c, 'copy')
after(D.End, 'cancel')
after(D.End, 'drop')
_fwd = D.End.forward
def forward(src, dst):
    W.depth += 1
    try:
        _fwd(src, dst)
    finally:
        W.depth -= 1
    turn()
D.End.forward = staticmethod(forward)

# ---------- 값 ----------

HINT = {StringHint.UTF8: 0, StringHint.UTF16: 1, StringHint.DYNAMIC_LATIN1: 2, StringHint.DYNAMIC_UTF16: 3}

def rstring():
    s = ''.join(chr(R.choice([R.randrange(32, 127), R.randrange(0xa0, 0x100), R.randrange(0x400, 0x500)]))
                for _ in range(R.randrange(4)))
    return (s, StringHint.UTF8, len(s.encode()))

def val(t, v):
    match t:
        case StringType():
            s, h, n = v
            return f's{",".join(str(ord(c)) for c in s)}:{HINT[h]}:{n}'
        case OwnType() | BorrowType(): return f'h{v}'
        case StreamType(): return f't{v.ord}'
        case FutureType(): return f'f{v.ord}'
        case None: return 'u'
    return f'i{v}'

def vals(ts, vs):
    return [val(t, v) for t, v in zip(ts, vs)]

class NoValue(Exception):
    pass

def host_ends():
    return [e for e in W.ends if e.owner is None and not e.given and not e.dropped_by_host]

def rval(t, used):
    """바깥이 건네는 값 (필요하면 먼저 새 끝을 만든다)"""
    match t:
        case StringType(): return rstring()
        case OwnType() | BorrowType(): return R.randrange(100)
        case StreamType() | FutureType():
            for e in host_ends():
                if e not in used and is_readable(e) and end_name(e) == ty_name(t) and e.state == End.State.IDLE and R.random() < .8:
                    used.append(e)
                    return e
            r, _ = new_ends(ty_name(t))
            used.append(r)
            return r
        case U8Type(): return R.randrange(256)
    return R.choice([R.randrange(8), R.randrange(2**32)])

def rvals(ts):
    used = []
    vs = [rval(t, used) for t in ts]
    for e in used:
        e.given = True
    return vs

def received(ts, vs):
    """바깥이 성분에서 값을 받았다"""
    for t, v in zip(ts, vs):
        if isinstance(t, (StreamType, FutureType)):
            v.given = False
    return vs

# ---------- 경계 (AbiTest/Main.lean의 `exportsL`, `importsL`, `builtins`와 같다) ----------

U32, U8, STR = U32Type(), U8Type(), StringType()
ENDS = {'su8': StreamType(U8), 'snone': StreamType(None), 'sstr': StreamType(STR), 'fu32': FutureType(U32)}

def ty_name(t):
    return next(k for k, x in ENDS.items() if type(x) == type(t) and x.t == t.t)
def is_readable(e):
    return isinstance(e, (ReadableStreamEnd, ReadableFutureEnd))
def is_stream(e):
    return isinstance(e, StreamEnd)
def end_name(e):
    return next(k for k, x in ENDS.items() if isinstance(x, StreamType) == is_stream(e) and x.t == e.t)

def new_ends(n):
    log('newends', n)
    t = ENDS[n]
    return (new_stream if isinstance(t, StreamType) else new_future)(t.t, None)

def setup():
    W.out, W.threads, W.ends, W.subs, W.callers = [], [], [], [], []
    W.depth, W.quiet_thread, W.budget, W.turns = 0, False, R.choice([30, 80, 200]), 0
    W.hosty, W.guesty = R.choice([.1, .25, .45]), R.choice([.8, .93])
    W.store = Store()
    W.inst = ComponentInstance(W.store)
    W.other = ComponentInstance(W.store)
    W.mem = MemInst(bytearray(MEM), 'i32')
    W.lastmem = bytes(MEM)
    W.rt0 = ResourceType(W.inst, 'i32')
    W.rt0.dtor = lambda args: guest('dtor', [], args)
    W.rt1 = ResourceType(W.other, 'i32')
    W.wild = R.choice([0.0, 0.0, 0.005, 0.02, 0.15])

    def opts(async_=False, cb=False, post=False):
        o = CanonicalOptions()
        o.string_encoding, o.memory = 'utf8', W.mem
        o.realloc = lambda args: guest('realloc', ['ptr'], args)
        o.async_ = async_
        o.callback = (lambda args: guest('cb', ['packed'], args)) if cb else None
        o.post_return = (lambda args: guest('post', [], args)) if post else None
        return o
    S, A, C = opts(), opts(True), opts(True, True)
    b0, o0, b1 = BorrowType(W.rt0), OwnType(W.rt0), BorrowType(W.rt1)
    su8, fu32 = ENDS['su8'], ENDS['fu32']
    ex = {
        'syn': ([U32, U32], [U32], False, S), 'str': ([STR], [STR], False, opts(post=True)),
        'asy': ([U32], [U32], True, S), 'ast': ([U32, su8], [U32], True, A), 'acb': ([STR], [U32], True, C),
        'bor': ([b0, o0], [o0], False, S), 'bo2': ([b1], [U32], True, A), 'fut': ([fu32], [su8], True, C),
        'spl': ([U32] * 17, [STR], True, A)}
    im = {
        'i_s': ([U32, STR], [U32], False, S), 'i_ss': ([U32], [STR], False, S), 'i_a': ([U32], [U32], True, S),
        'i_aa': ([U32, STR], [STR], True, A), 'i_st': ([su8, o0], [fu32], True, A), 'i_bo': ([b0], [], True, A),
        'i_bs': ([b1], [ENDS['snone']], True, S)}
    W.exports, W.imports = {}, {}
    for n, (ps, rs, a, o) in ex.items():
        ft = FuncType(ps, rs, a)
        cx = LiftLowerContext('lift', o, W.inst)
        res = {'str': ['strptr'], 'bor': ['own0']}.get(n, flatten_functype(cx, ft).results)
        if o.callback:
            res = ['packed']
        W.exports[n] = (W.store.lift((lambda n, res: lambda args: guest(n, res, args))(n, res), ft, o, W.inst), ft)
    for n, (ps, rs, a, o) in im.items():
        ft = FuncType(ps, rs, a)
        W.imports[n] = (W.store.lower((lambda n, ft: lambda s, r: host_func(n, ft, s, r))(n, ft), ft, o, W.inst), ft, o)
    # 내장 함수: 이름 -> (함수, 인자 종류)
    m = W.mem
    B = {
        'new0': (lambda x: canon_resource_new(W.rt0, x), ['any']),
        'drop0': (lambda i: canon_resource_drop(W.rt0, i), ['res0']),
        'drop1': (lambda i: drop1(i), ['res1']),
        'rep0': (lambda i: canon_resource_rep(W.rt0, i), ['res0']),
        'ctxget0': (lambda: canon_context_get('i32', 0), []), 'ctxget1': (lambda: canon_context_get('i32', 1), []),
        'ctxset0': (lambda v: canon_context_set('i32', 0, v), ['any']),
        'ctxset1': (lambda v: canon_context_set('i32', 1, v), ['any']),
        'bpinc': (canon_backpressure_inc, []), 'bpdec': (canon_backpressure_dec, []),
        'ret_u32': (lambda x: canon_task_return([U32], A, [x]), ['any']),
        'ret_str': (lambda p, n: canon_task_return([STR], A, [p, n]), ['ptr', 'len']),
        'ret_su8': (lambda x: canon_task_return([su8], A, [x]), ['r_su8']),
        'taskcancel': (canon_task_cancel, []),
        'wsnew': (canon_waitable_set_new, []),
        'wswait': (lambda s, p: canon_waitable_set_wait(m, s, p), ['ws', 'ptr']),
        'wspoll': (lambda s, p: canon_waitable_set_poll(m, s, p), ['ws', 'ptr']),
        'wsdrop': (canon_waitable_set_drop, ['ws']),
        'join': (canon_waitable_join, ['waitable', 'ws0']),
        'subcancel': (lambda i: canon_subtask_cancel(False, i), ['sub']),
        'subcancel_a': (lambda i: canon_subtask_cancel(True, i), ['sub']),
        'subdrop': (canon_subtask_drop, ['sub']),
        'tidx': (canon_thread_index, []),
        'tnew': (tnew, ['fi', 'any']),
        'tlater': (canon_thread_resume_later, ['thread']), 'tsuspend': (canon_thread_suspend, []),
        'tyield': (canon_thread_yield, []), 'tsr': (canon_thread_suspend_then_resume, ['thread']),
        'tyr': (canon_thread_yield_then_resume, ['thread']), 'tsp': (canon_thread_suspend_then_promote, ['thread']),
        'typ': (canon_thread_yield_then_promote, ['thread']),
        'ecnew': (lambda p, n: canon_error_context_new(S, p, n), ['ptr', 'len']),
        'ecmsg': (lambda i, p: canon_error_context_debug_message(S, i, p), ['ec', 'ptr']),
        'ecdrop': (canon_error_context_drop, ['ec'])}
    for n, t in ENDS.items():
        k = 'stream' if isinstance(t, StreamType) else 'future'
        f = lambda op, k=k: getattr(D, f'canon_{k}_{op}')
        B[f'new_{n}'] = ((lambda f, t: lambda: f(t))(f('new'), t), [])
        B[f'fwd_{n}'] = ((lambda f, t: lambda r, w: f(t, r, w))(f('forward'), t), [f'r_{n}', f'w_{n}'])
        for rn, rw, able in [('r', 'read', 'readable'), ('w', 'write', 'writable')]:
            for a, o in [('', S), ('a', A)]:
                B[f'copy{a}_{rn}_{n}'] = ((lambda f, t, o: lambda *x: f(t, o, *x))(f(rw), t, o),
                                          [f'{rn}_{n}', 'ptr'] + (['len'] if k == 'stream' else []))
                B[f'ccopy{a}_{rn}_{n}'] = ((lambda f, t, a: lambda i: f(t, a, i))(f(f'cancel_{rw}'), t, a == 'a'), [f'{rn}_{n}'])
            B[f'dropend_{rn}_{n}'] = ((lambda f, t: lambda i: f(t, i))(f(f'drop_{able}'), t), [f'{rn}_{n}'])
    W.builtins = B

def drop1(i):
    W.quiet_thread = True
    try:
        return canon_resource_drop(W.rt1, i)
    finally:
        W.quiet_thread = False

def tnew(fi, c):
    tbl = Table()
    tbl.array = [CoreFuncRef(CoreFuncType(['i32'], []), (lambda i: lambda args: guest(i, [], args, True))(i)) for i in range(4)]
    tbl.array[2].t = CoreFuncType(['i64'], [])
    tbl.array[3] = None
    return canon_thread_new_indirect(CoreFuncType(['i32'], []), tbl, fi, c)

# ---------- 게스트 ----------

def kind_ok(kind, h):
    match kind:
        case 'res0': return isinstance(h, ResourceHandle) and h.rt is W.rt0 and h.num_lends == 0
        case 'own0': return isinstance(h, ResourceHandle) and h.rt is W.rt0 and h.own and h.num_lends == 0
        case 'res1': return isinstance(h, ResourceHandle) and h.rt is W.rt1 and h.num_lends == 0
        case 'any0': return isinstance(h, ResourceHandle) and h.rt is W.rt0
        case 'ws': return isinstance(h, WaitableSet)
        case 'waitable': return isinstance(h, Waitable) and not h.has_sync_waiter
        case 'sub': return isinstance(h, Subtask)
        case 'ec': return isinstance(h, ErrorContext)
    rn, n = kind.split('_')
    return isinstance(h, End) and end_name(h) == n and is_readable(h) == (rn == 'r')

def garg(kind, op=''):
    """게스트가 넣을 인자. 넣을 만한 것이 없으면 NoValue (가끔은 아무 값)"""
    if R.random() < W.wild:
        return R.randrange(12)
    if kind == 'any': return R.choice([R.randrange(8), R.randrange(2**32)])
    if kind == 'ptr': return 8 * R.randrange(16)
    if kind == 'len': return R.randrange(4)
    if kind == 'fi': return R.randrange(2)
    if kind == 'strptr':
        p = 8 * R.randrange(8)
        poke(p, [8 * R.randrange(16), 0, 0, 0, R.randrange(4), 0, 0, 0])
        return p
    if kind == 'packed':
        ws = [i for i, h in enumerate(W.inst.handles.array) if isinstance(h, WaitableSet)]
        r = R.random()
        if W.budget > 0 and r < .3: return 1
        if W.budget > 0 and r < .8 and ws: return 2 | (R.choice(ws) << 4)
        return 0
    if kind == 'thread':
        me = current_thread()
        xs = [i for i, t in enumerate(W.inst.threads.array) if t is not None and t is not me and (t.suspended() or op in ('tsp', 'typ'))]
    elif kind == 'ws0' and R.random() < .2:
        return 0
    else:
        k = 'ws' if kind == 'ws0' else kind
        xs = [i for i, h in enumerate(W.inst.handles.array) if h is not None and kind_ok(k, h)]
        if xs and ('_' in k or k == 'sub'):
            good = [i for i in xs if state_ok(op, W.inst.handles.array[i])]
            if not good and R.random() < .95:
                raise NoValue()
            xs = good or xs
    if not xs:
        raise NoValue()
    return R.choice(xs)

def state_ok(op, h):
    """대부분 trap하지 않는 동작을 고른다 (나머지는 가끔 일부러)"""
    if isinstance(h, Subtask):
        if op == 'subdrop': return h.resolve_delivered()
        if op.startswith('subcancel'): return not (h.resolve_delivered() or h.cancellation_requested or h.in_waitable_set())
        return True
    sync = op.startswith('copy_') or op.startswith('ccopy_')
    if sync and h.in_waitable_set(): return False
    if op.startswith('ccopy'): return h.state == End.State.COPYING and not h.has_sync_waiter
    if op.startswith('dropend'):
        return not h.copying_or_cancelling() and (is_stream(h) or is_readable(h) or h.state == End.State.DONE)
    if op.startswith('copy'): return h.state == End.State.IDLE
    return h.state == End.State.IDLE and not h.in_waitable_set()

def poke(p, bs):
    log('poke', p, *bs)
    W.mem.bytes[p:p + len(bs)] = bytes(bs)
    W.lastmem = bytes(W.mem.bytes)

def show_mem():
    b = bytes(W.mem.bytes)
    if b != W.lastmem:
        log('mem', *b)
        W.lastmem = b

WEIGHT = {'tyield': 3, 'wsnew': 3, 'join': 12, 'wswait': 8, 'wspoll': 4, 'ret_u32': 6, 'ret_str': 6, 'ret_su8': 6,
          'taskcancel': 1, 'tnew': 5, 'tsuspend': 1, 'bpdec': 3, 'subcancel': 5, 'subcancel_a': 5, 'subdrop': 4}

def task_allows(name):
    """태스크 상태에 맞는 부름인가 (대부분의 이른 trap을 피한다)"""
    t = current_task()
    st = Task.State
    if name.startswith('ret_'):
        return t.opts.async_ and t.state != st.RESOLVED and t.num_borrows == 0 and name == {'ast': 'ret_u32', 'acb': 'ret_u32',
            'bo2': 'ret_u32', 'fut': 'ret_su8', 'spl': 'ret_str'}.get(getattr(t, 'name', ''), '')
    if name == 'taskcancel': return t.state == st.CANCEL_DELIVERED and t.num_borrows == 0
    if name == 'bpdec': return W.inst.backpressure > 0
    if name in ('wswait', 'tsuspend'): return R.random() < .5
    return True

def guest_op():
    if R.random() < .1:
        poke(8 * R.randrange(16), [R.randrange(0x20, 0x7f) for _ in range(8)])
        return
    if R.random() < .3:
        n = R.choice(list(W.imports))
        f, ft, o = W.imports[n]
        kinds = {'i_s': ['any', 'ptr', 'len'], 'i_ss': ['any', 'ptr'], 'i_a': ['any'], 'i_aa': ['any', 'ptr', 'len', 'ptr'],
                 'i_st': ['r_su8', 'own0', 'ptr'], 'i_bo': ['any0'], 'i_bs': ['res1']}[n]
        call = lambda *xs: f(list(xs))
    else:
        ns = list(W.builtins)
        n = R.choices(ns, [WEIGHT.get(k, 1) for k in ns])[0]
        call, kinds = W.builtins[n]
        if not task_allows(n) and R.random() > W.wild / 4:
            return
    try:
        args = [garg(k, n) for k in kinds]
    except NoValue:
        return
    log('gcall', n, *args)
    rs = call(*args)
    log('ans', *[r % 2**32 if r < 0 else r for r in rs])
    show_mem()

def guest(name, res, args, indirect=False):
    log('ecalli' if indirect else 'ecall', name, *args)
    show_mem()
    t = current_task()
    if name in W.exports:
        t.name = name
    if name == 'realloc':
        old, osz, al, n = args
        p = 8 * R.randrange(16) + (R.randrange(8) if R.random() < W.wild else 0)
        log('gret', p)
        return [p]
    if W.inst.may_leave:
        while W.budget > 0 and R.random() < W.guesty:
            W.budget -= 1
            guest_op()
        if name in ('ast', 'bo2', 'spl', 'cb', 'acb', 'fut') and t.state != Task.State.RESOLVED and R.random() < .5:
            finish(t)
    if R.random() < W.wild / 5:
        log('gfail')
        raise CoreWebAssemblyException()
    rs = []
    for k in res:
        try:
            rs.append(garg({'i32': 'any'}.get(k, k), 'own'))
        except NoValue:
            if k == 'own0':
                log('gcall', 'new0', 7)
                i = canon_resource_new(W.rt0, 7)
                log('ans', *i)
                rs += i
            else:
                rs.append(0)
    log('gret', *rs)
    return rs

def finish(t):
    """태스크를 끝낸다 (`task.return`)"""
    n = {'ast': 'ret_u32', 'acb': 'ret_u32', 'bo2': 'ret_u32', 'fut': 'ret_su8', 'spl': 'ret_str'}.get(getattr(t, 'name', ''))
    if n is None:
        return
    for i, h in enumerate(W.inst.handles.array):
        if isinstance(h, ResourceHandle) and h.borrow_scope is t and h.num_lends == 0:
            k = 'drop0' if h.rt is W.rt0 else 'drop1'
            log('gcall', k, i)
            log('ans', *W.builtins[k][0](i))
    if t.num_borrows:
        return
    f, kinds = W.builtins[n]
    try:
        args = [garg(k, n) for k in kinds]
    except NoValue:
        return
    log('gcall', n, *args)
    log('ans', *f(*args))

# ---------- 바깥 ----------

class Sub:
    pass

def host_func(name, ft, on_start, on_resolve):
    s = Sub()
    s.ord, s.name, s.ft, s.on_start, s.on_resolve = len(W.subs), name, ft, on_start, on_resolve
    s.state, s.cancel = 0, False
    W.subs.append(s)
    turn(lambda: ft.async_ or s.state == 2, s)
    def on_cancel():
        log('importcancel', s.ord)
        s.cancel = True
        turn(prefer=s)
    return on_cancel

def imp_start(s):
    log('impstart', s.ord)
    s.state = 1
    vs = received(s.ft.param_types(), s.on_start())
    log('importcall', s.ord, s.name, *vals(s.ft.param_types(), vs))

def imp_ret(s):
    vs = rvals(s.ft.result_type())
    log('impret', s.ord, *vals(s.ft.result_type(), vs))
    s.state = 2
    s.on_resolve(vs)
    received(s.ft.result_type(), vs)

def imp_cancelled(s):
    log('impcancelled', s.ord)
    s.state = 2
    s.on_resolve(None)

def sub_step(s):
    if s.cancel and R.random() < .4: imp_cancelled(s)
    elif s.state == 0: imp_start(s)
    else: imp_ret(s)

def start():
    n = R.choice(list(W.exports))
    f, ft = W.exports[n]
    vs = rvals(ft.param_types())
    c = Sub()
    c.ord, c.done, c.on_cancel, c.cancelled, c.started = len(W.callers), False, None, False, False
    W.callers.append(c)
    log('start', n, *vals(ft.param_types(), vs))
    def on_start():
        c.started = True
        turn()
        received(ft.param_types(), vs)
        return vs
    def on_resolve(r):
        c.done = True
        if r is None:
            log('cancelled', c.ord)
        else:
            log('ret', c.ord, *vals(ft.result_type(), received(ft.result_type(), r)))
        turn()
    c.on_cancel = W.store.invoke(f, on_start, on_resolve)

class RBuf(ReadableBuffer):
    def __init__(self, vs): self.vs, self.progress = vs, 0
    def remain(self): return len(self.vs) - self.progress
    def read(self, n):
        self.progress += n
        return self.vs[self.progress - n:self.progress]
class WBuf(WritableBuffer):
    def __init__(self, n): self.length, self.progress, self.got = n, 0, []
    def remain(self): return self.length - self.progress
    def write(self, vs):
        self.progress += len(vs)
        self.got += vs

def elem(t):
    return () if t is None else rval(t, [])

def end_step(e):
    W.depth += 1
    try:
        if e.has_pending_event() and R.random() < .8:
            log('take', e.ord)
            code, _, payload = e.get_pending_event()
            got = e.hostbuf.got if is_readable(e) and e.hostbuf else []
            e.hostbuf = None
            log('copied', e.ord, int(code), int(payload), *[val(e.t, v) for v in got])
        elif e.state == End.State.IDLE and R.random() < .75:
            n = R.choice([0, 1, 1, 2, 4]) if is_stream(e) else 1
            if e.other is None and not e.has_pending_event():
                return
            if is_readable(e):
                log('rd', e.ord, n)
                e.hostbuf = WBuf(n)
                e.copy(e.hostbuf)
            else:
                vs = [elem(e.t) for _ in range(n)]
                log('wr', e.ord, *[val(e.t, v) for v in vs])
                e.copy(RBuf(vs))
        elif e.state == End.State.COPYING and R.random() < .3:
            log('ccopy', e.ord)
            e.cancel()
        elif not e.copying_or_cancelling() and not e.dropped_by_host and R.random() < .3:
            log('dropend', e.ord)
            e.dropped_by_host = True
            e.drop()
    finally:
        W.depth -= 1
End.dropped_by_host = False

def host_step(prefer=None):
    r = R.random()
    subs = [s for s in W.subs if s.state < 2]
    if prefer is not None and prefer.state < 2 and r < .5:
        return sub_step(prefer)
    cs = [c for c in W.callers if not c.done and c.on_cancel and not c.cancelled and c.can_cancel()]
    es = [e for e in host_ends() if not e.dropped_by_host]
    if r < .12 and W.turns < 200 and len(W.callers) < 7:
        start()
    elif r < .5 and subs:
        sub_step(R.choice(subs))
    elif r < .56 and cs:
        c = R.choice(cs)
        c.cancelled = True
        log('cancel', c.ord)
        c.on_cancel()
    elif r < .6:
        new_ends(R.choice(list(ENDS)))
    elif es:
        end_step(R.choice(es))
Sub.can_cancel = lambda c: True

def turn(ok=lambda: True, prefer=None):
    """바깥 차례 (참조 정의가 바깥의 콜백을 부른 자리)"""
    W.turns += 1
    if W.depth > 0:
        return
    while W.budget > 0 and R.random() < W.hosty:
        W.budget -= 1
        host_step(prefer)
    while not ok():
        sub_step(prefer)
    log('done')

def scenario(seed):
    R.seed(seed)
    setup()
    try:
        start()
        for _ in range(R.randrange(10, 60)):
            log('quiet', *[t.ord for t in W.threads if t.ready()])
            log('pend', *[e.ord for e in W.ends if e.has_pending_event()])
            show_mem()
            if any(t.ready() for t in W.store.waiting) and R.random() < .6:
                W.store.tick()
            else:
                host_step()
    except Trap:
        log('trap')
    return W.out

def child(seed, w):
    def hook(a):
        # 게스트 스레드의 뜻밖의 예외: 다른 스레드가 영원히 기다리므로 여기서 끝낸다
        with os.fdopen(w, 'w') as f:
            tb = traceback.extract_tb(a.exc_traceback)[-3:]
            f.write(f'# 시나리오 {seed}: 생성기 오류\n# {a.exc_type.__name__}: {a.exc_value} {[(t.name, t.lineno) for t in tb]}\n')
        os._exit(0)
    threading.excepthook = hook
    try:
        out = scenario(seed)
        text = f'scenario {seed} {MEM}\n' + '\n'.join(out) + '\nend\n'
    except BaseException:
        text = f'# 시나리오 {seed}: 생성기 오류\n# ' + '\n# '.join(traceback.format_exc().splitlines()) + '\n'
        if '-v' in sys.argv:
            text += '# ' + '\n# '.join(W.out[-8:]) + '\n'
    with os.fdopen(w, 'w') as f:
        f.write(text)
    os._exit(0)

def main():
    a = [x for x in sys.argv[1:] if x != '-v']
    n, first = int(a[0]), int(a[1]) if len(a) > 1 else 1
    for seed in range(first, first + n):
        r, w = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(r)
            child(seed, w)
        os.close(w)
        with os.fdopen(r) as f:
            sys.stdout.write(f.read())
        os.waitpid(pid, 0)

if __name__ == '__main__':
    main()
