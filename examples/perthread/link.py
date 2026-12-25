#!/usr/bin/env python3
"""rust-lld로 링크한 뒤, 인스턴스의 시작 함수를 {링커의 시작 함수; thread_start}로 바꾼다.

링커의 시작 함수(`__wasm_init_memory`)는 데이터를 채우고 첫 스레드의 TLS를 놓는 일만 한다. 스레드마다 스택과 TLS의 자리를
주는 일은 도구가 맡는데, 여기서는 wasm-bindgen의 스레드 변환처럼 시작 함수에 덧붙인다.
"""
import subprocess, sys


def leb(n):
    out = b""
    while True:
        b, n = n & 127, n >> 7
        out += bytes([b | (128 if n else 0)])
        if not n:
            return out


def unleb(b, i):
    n = s = 0
    while True:
        n |= (b[i] & 127) << s
        s += 7
        i += 1
        if not b[i - 1] & 128:
            return n, i


def sections(b):
    i = 8
    while i < len(b):
        n, j = unleb(b, i + 1)
        yield b[i], b[j:j + n]
        i = j + n


def bump(sec, new):
    """목록 구획의 끝에 하나 더하기"""
    n, i = unleb(sec, 0)
    return leb(n + 1) + sec[i:] + new


def imported_funcs(sec):
    n, i = unleb(sec, 0)
    k = 0
    for _ in range(n):
        for _ in range(2):
            m, i = unleb(sec, i)
            i += m
        kind = sec[i]
        i += 1
        if kind == 0:
            k += 1
            _, i = unleb(sec, i)
        elif kind == 2:
            flag = sec[i]
            _, i = unleb(sec, i + 1)
            if flag & 1:
                _, i = unleb(sec, i)
        else:
            sys.exit("link.py: 모르는 import")
    return k


def patch(b):
    secs = dict((k, s) for k, s in sections(b) if k)
    # export에서 thread_start를 꺼내 지운다
    n, i = unleb(secs[7], 0)
    keep, ts = [], None
    for _ in range(n):
        j = i
        m, i = unleb(secs[7], i)
        name = secs[7][i:i + m]
        kind = secs[7][i + m]
        x, i = unleb(secs[7], i + m + 1)
        if name == b"thread_start" and kind == 0:
            ts = x
        else:
            keep.append(secs[7][j:i])
    old, _ = unleb(secs[8], 0)
    funcs, i = unleb(secs[3], 0)
    # 링커의 시작 함수와 같은 타입 () -> ()
    imp = imported_funcs(secs.get(2, b"\0"))
    for _ in range(old - imp + 1):
        ty, i = unleb(secs[3], i)
    body = b"\0\x10" + leb(old) + b"\x10" + leb(ts) + b"\x0b"
    secs[3] = bump(secs[3], leb(ty))
    secs[7] = leb(len(keep)) + b"".join(keep)
    secs[8] = leb(imp + funcs)
    secs[10] = bump(secs[10], leb(len(body)) + body)
    out = b[:8]
    for k, s in sections(b):
        s = secs.get(k, s)
        out += bytes([k]) + leb(len(s)) + s
    return out


if __name__ == "__main__":
    root = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    host = next(l[6:] for l in subprocess.check_output(["rustc", "-vV"], text=True).splitlines() if l.startswith("host: "))
    r = subprocess.run([f"{root}/lib/rustlib/{host}/bin/rust-lld", *sys.argv[1:]])
    if r.returncode:
        sys.exit(r.returncode)
    path = sys.argv[sys.argv.index("-o") + 1]
    with open(path, "rb") as f:
        b = f.read()
    with open(path, "wb") as f:
        f.write(patch(b))
