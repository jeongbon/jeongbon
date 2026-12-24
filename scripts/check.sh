#!/usr/bin/env bash
# 정본 모듈 전체를 세 커널로 확인한다.
#   1. Lean C++ 커널 (lake build)
#   2. lean4lean (C++ 커널을 Lean으로 옮긴 것, 보조)
#   3. nanoda (Rust로 따로 만든 독립 커널)
# 사용법: scripts/check.sh            lean4lean은 모듈마다 확인 (import는 이미 확인된 것으로 둠)
#         scripts/check.sh --fresh    lean4lean도 Lean 기본 라이브러리부터 전부 다시 확인 (느림)
# nanoda는 언제나 Lean 기본 라이브러리부터 전부 다시 확인한다.
set -euo pipefail
cd "$(dirname "$0")/.."

L4L=tools/lean4lean/.lake/build/bin/lean4lean
NANODA=tools/nanoda_lib/target/release/nanoda_bin
if [[ ! -x "$L4L" ]]; then
  echo "lean4lean이 없다: tools/lean4lean에서 'lake build lean4lean'을 먼저 실행한다." >&2
  exit 1
fi
if [[ ! -x "$NANODA" ]]; then
  echo "nanoda가 없다: tools/nanoda_lib에서 'cargo build --release'를 먼저 실행한다." >&2
  exit 1
fi

echo "== Lean C++ 커널 (lake build)"
lake build

mods=$(find Jeongbon -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort)

if [[ "${1:-}" == "--fresh" ]]; then
  echo "== lean4lean --fresh (Jeongbon 전체와 그 의존성)"
  lake env "$L4L" --fresh Jeongbon
else
  for m in $mods; do
    echo "== lean4lean $m"
    lake env "$L4L" "$m"
  done
fi

# leanexport는 Lean 툴체인에 들어 있다 (lean4export가 4.35부터 Lean 본체에 합쳐짐).
# 허용 공리는 propext, Classical.choice, Quot.sound뿐이다. 그 밖의 공리(sorryAx 등)는
# 환경에서 빼므로, 그것을 쓰는 선언이 하나라도 있으면 nanoda가 실패한다.
echo "== nanoda (Jeongbon 전체와 그 의존성)"
lake env leanexport Jeongbon | "$NANODA" scripts/nanoda.json

echo "모두 통과"
