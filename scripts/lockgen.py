#!/usr/bin/env python3
"""WASM 바이너리를 `Lock.bytes` 청크 목록(Lean)으로 바꾼다.

청크 하나 = 머리(8바이트) 또는 섹션 하나(id, 길이, 내용). 값은 리틀 엔디언 Nat 리터럴이다.
사용법: scripts/lockgen.py <파일.wasm> <Lean 이름공간> <출력.lean>
"""
import sys


def leb(data, i):
    r, s = 0, 0
    while True:
        b = data[i]
        i += 1
        r |= (b & 0x7F) << s
        s += 7
        if b < 0x80:
            return r, i


def chunks(data):
    out = [data[:8]]
    i = 8
    while i < len(data):
        j = i + 1
        size, j = leb(data, j)
        out.append(data[i:j + size])
        i = j + size
    assert b"".join(out) == data
    return out


def main():
    src, ns, dst = sys.argv[1:4]
    data = open(src, "rb").read()
    lines = []
    for c in chunks(data):
        # 긴 청크는 16진수로: 십진수는 파이썬의 자릿수 한도에 걸리고 읽기도 느리다
        n = int.from_bytes(c, "little")
        lines.append(f"  ⟨{hex(n) if len(c) > 1500 else n}, {len(c)}⟩")
    body = ",\n".join(lines)
    text = (
        "-- 자동 생성: scripts/lockgen.py. 고치지 않는다.\n"
        "import Jeongbon.Trusted.Basic\n\n"
        f"namespace {ns}\n\n"
        f"/-- `{src.split('/')[-1]}`의 바이트 ({len(data)}바이트) -/\n"
        f"def bytes : Jeongbon.Bytes := [\n{body}]\n\n"
        f"end {ns}\n"
    )
    open(dst, "w").write(text)


if __name__ == "__main__":
    main()
