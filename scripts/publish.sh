#!/usr/bin/env bash
# 프로젝트를 끝까지 검증하고, 통과하면 해시로 부르는 꾸러미로 내놓는다 (design.md 8.14).
# 사용법: scripts/publish.sh <프로젝트 폴더>      마지막 줄이 다른 명세의 deps에 그대로 붙일 글이다.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; P="$(cd "$1" && pwd)"; n=$(basename "$P")
"$ROOT/scripts/verify.sh" "$P" >&2
read -r _ wasm <"$ROOT/_build/verify/$n.ok"
python3 "$ROOT/scripts/lib.py" publish "$P" "$ROOT/_build/verify/$n.build.json" "$wasm"
