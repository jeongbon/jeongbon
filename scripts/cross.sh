#!/bin/bash
# 바깥 기준 대조 (design.md 8.4, 8.5): 신뢰하는 정의를 공식 테스트·참조 구현과 맞춘다.
#   scripts/cross.sh [씨앗]      (Python 3.14 이상. 없으면 uv run --python 3.14 scripts/cross.sh)
# 수 연산: 공식 WASM 테스트, Berkeley TestFloat. Canonical ABI: 참조 정의와의 무작위 대조(값 층, 호출 규약).
set -eo pipefail
cd "$(dirname "$0")/.."
seed=${1:-1}
mkdir -p _build/numtest _build/abitest
run() { CAPMEM_GB=${CAPMEM_GB:-6} perl scripts/cap.pl 3000 "$@"; }
run lake build Jeongbon.Num.Ops Jeongbon.Check.AbiRun
echo "== 수 연산: 공식 테스트"
python3 -I scripts/numtest.py > _build/numtest/core.txt
run lake env lean --run NumTest/Main.lean _build/numtest/core.txt
echo "== 수 연산: TestFloat (씨앗 $seed)"
python3 -I scripts/testfloat.py "$seed" > _build/numtest/tf.txt
run lake env lean --run NumTest/Main.lean _build/numtest/tf.txt
echo "== Canonical ABI: 값 (씨앗 $seed)"
python3 -I scripts/abi_diff.py 1500 "$seed" _build/abitest/diff.lean
run lake env lean _build/abitest/diff.lean && echo "맞음"
echo "== Canonical ABI: 호출 규약 (씨앗 $seed)"
python3 -I scripts/abi_trace.py 5000 "$((seed * 100000))" > _build/abitest/trace.txt
run lake env lean --run AbiTest/Main.lean _build/abitest/trace.txt
echo "대조 통과"
