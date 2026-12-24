#!/usr/bin/env bash
# C: 명세의 파일만 있는 폴더에서 `OUT=<결과 폴더> c.sh zig-<버전>` (zig에 든 clang과 wasm-ld를 쓴다).
# 폴더의 .c를 모두(라이브러리의 것까지) 한 모듈로 짓는다. 머리 파일은 src와 Libs/<이름>/src에서 찾는다.
# export는 소스의 `__attribute__((export_name("…")))`로 적는다. 마지막 줄에 .wasm의 경로를 낸다.
set -euo pipefail
[[ "$1" == zig-* ]] || { echo "모르는 C 도구: $1 (zig-<버전>)" >&2; exit 1; }
VER="${1#zig-}"; T="${OUT:-target}"
if [[ "$(zig version 2>/dev/null || true)" == "$VER" ]]; then ZIG=(zig); else
  ZIG=(uvx --quiet --from "ziglang==$VER" python-zig); fi
WASM="$T/c/$(basename "$(dirname "$T")").wasm"
mkdir -p "$T/c"
SRC=(); while IFS= read -r f; do SRC+=("$f"); done < <(find . -name '*.c' | sed 's|^\./||' | LC_ALL=C sort)
INC=(-Isrc); for d in Libs/*/src; do [[ -d "$d" ]] && INC+=("-I$d"); done
"${ZIG[@]}" cc -target wasm32-freestanding -Os -flto -nostdlib -Wl,--no-entry -Wl,--strip-debug \
  "${INC[@]}" -o "$WASM" "${SRC[@]}" >&2
echo "$WASM"
