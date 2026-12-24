#!/usr/bin/env bash
# 사용자 프로젝트를 끝에서 끝까지 확인한다 (design.md 단계 1). 여러 개를 한 번에 받는다.
#   명세 빌드 → 지시대로 WASM 빌드 → Lock.bytes 생성 → 본문 모듈 생성(Gen.lean) → 증명 빌드(Lean C++ 커널)
#   → 감사기(프로젝트마다)와 nanoda(독립 커널, 모두 묶어 한 번)
# 사용법: scripts/verify.sh [프로젝트 폴더 …]   (없으면 examples/* 전부)
#   프로젝트 폴더: 언어의 소스(rust: Cargo.toml, c: src/*.c), lakefile.toml([[lean_lib]] 이름 = 이름공간 <Ns>), spec.lock
#   <Ns>/Spec.lean(명세), <Ns>/Lock.lean(자동 생성), <Ns>.verified(최종 정리)
# 실패한 자리는 _build/worklist.md에 할 일 목록으로 모은다 (scripts/worklist.py). 하나가 실패해도 나머지를 계속한다.
# 메모리: 무거운 단계는 scripts/cap.pl로 묶는다 (CAPMEM_GB, 기본 10).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export CAPMEM_GB="${CAPMEM_GB:-10}"
# Lean을 한꺼번에 몇 개까지 돌리나: 하나가 2~3GB를 쓴다
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
CAP="$ROOT/scripts/cap.pl"
AUDIT="$ROOT/.lake/build/bin/audit"
NANODA="$ROOT/tools/nanoda_lib/target/release/nanoda_bin"
# 한 번에 하나만: 앞선 검증이 돌고 있으면 끝나기를 기다린다
mkdir -p "$ROOT/_build"; LOCK="$ROOT/_build/verify.pid"
until (set -C; echo $$ >"$LOCK") 2>/dev/null; do
  p=$(cat "$LOCK" 2>/dev/null); if [[ -z "$p" ]] || kill -0 "$p" 2>/dev/null; then sleep 1; else rm -f "$LOCK"; fi
done
trap 'rm -f "$LOCK"' EXIT
LOGS="$ROOT/_build/verify"; rm -rf "$LOGS"; mkdir -p "$LOGS"

[[ $# -gt 0 ]] || set -- "$ROOT"/examples/*/
[[ -x "$NANODA" ]] || { echo "nanoda가 없다: tools/nanoda_lib에서 'cargo build --release'를 먼저 실행한다." >&2; exit 1; }

echo "== 도구 빌드 (감사기, 생성기)"
(cd "$ROOT" && "$CAP" 3600 lake build audit Jeongbon.Tool.Gen Jeongbon.Tool.Export Jeongbon.Tool.Io) >"$LOGS/tools.log" 2>&1 \
  || { grep -A20 "error" "$LOGS/tools.log" | head -60; echo "실패: 도구 빌드" >&2; exit 1; }

# 하나를 증명 빌드까지. 성공하면 "<Ns> <wasm 경로>"를 파일로 남긴다.
prove() {
  set -euo pipefail
  cd "$1"
  local ns lang ver wasm
  ns=$(awk '/^\[\[lean_lib\]\]/{f=1;next} f&&/^name *=/{gsub(/[" ]/,"",$0); sub(/name=/,"",$0); print; exit}' lakefile.toml)
  [[ -n "$ns" ]] || { echo "error: lakefile.toml에 [[lean_lib]] 이름이 없다"; return 1; }
  echo "== $1 (이름공간 $ns): 명세 빌드"
  python3 "$ROOT/scripts/lib.py" unlock .
  "$CAP" 1800 lake build -q "$ns.Spec"
  local build="${2%.ok}.build.json"
  lake env "$AUDIT" build "$ns" >"$build"
  read -r lang ver < <(python3 -c 'import json,sys;d=json.load(open(sys.argv[1]));print(d["lang"],d["version"])' "$build")
  # 증명된 라이브러리를 해시로 받아 놓고, 명세에 적힌 파일만 담은 폴더에서 짓는다
  python3 "$ROOT/scripts/lib.py" sync . "$build"
  local stage; stage=$(python3 "$ROOT/scripts/lib.py" stage . "$build")
  echo "== WASM 빌드 ($lang $ver)"
  # 언어마다 scripts/lang/<언어>.sh 하나: 버전을 받아 명세의 파일만 있는 폴더에서 짓고, 마지막 줄에 .wasm의 경로를 낸다. 언어를 더하는 일은 이 파일 하나이다.
  [[ "$lang" =~ ^[a-z0-9_-]+$ && -f "$ROOT/scripts/lang/$lang.sh" ]] || { echo "error: 지원하지 않는 언어: $lang"; return 1; }
  wasm=$(cd "$stage" && OUT="$1/target" bash "$ROOT/scripts/lang/$lang.sh" "$ver" | tail -1)
  [[ -f "$wasm" ]] || { echo "error: WASM이 만들어지지 않았다: $wasm"; return 1; }
  echo "== Lock.bytes 생성 ($wasm)"
  python3 "$ROOT/scripts/lockgen.py" "$wasm" "$ns.Lock" "$ns/Lock.lean"
  if [[ -f Gen.lean ]]; then
    echo "== 본문 모듈 생성"
    "$CAP" 1800 lake env lean Gen.lean
  fi
  if [[ -d Libs ]]; then
    # 라이브러리의 증명은 실려 온 그대로 쓴다: 다시 지을 것이 있는지 lake의 기록으로 확인하고, 처음 보는 .olean은 커널에 한 번 다시 보인다
    echo "== 라이브러리"
    python3 "$ROOT/scripts/lib.py" check . "$CAP"
  fi
  echo "== 증명 빌드 (Lean C++ 커널)"
  # 메모리 상한에 걸리면(125) 지은 것은 두고, 한꺼번에 도는 수를 줄여 이어 간다
  local rc=0
  "$CAP" 3600 lake build || rc=$?
  if [[ $rc == 125 ]]; then rc=0; LEAN_NUM_THREADS=1 "$CAP" 3600 lake build || rc=$?; fi
  [[ $rc == 0 ]] || return $rc
  echo "$ns $wasm" >"$2"
}

fail=0; names=(); dirs=()
for d in "$@"; do
  P="$(cd "$d" && pwd)"; n=$(basename "$P"); t0=$SECONDS
  rm -f "$LOGS/$n.ok" "$LOGS/$n.audit.log"
  # `if` 안에서는 set -e가 꺼지므로 따로 띄운 셸에서 돌린다
  export -f prove; export ROOT CAP AUDIT
  bash -c 'prove "$1" "$2"' _ "$P" "$LOGS/$n.ok" >"$LOGS/$n.log" 2>&1
  if [[ -f "$LOGS/$n.ok" ]]; then
    echo "  ✓ 증명 $n ($((SECONDS-t0))초)"; names+=("$n"); dirs+=("$P")
  else echo "  ✗ 증명 $n ($((SECONDS-t0))초): $LOGS/$n.log"; fail=1; fi
done

# 두 검사는 서로 기대지 않으므로 동시에 돌린다. nanoda는 모두 묶고, 전에 통과한 모듈은 다시 보지 않는다
# (scripts/nanoda.py; NANODA_ALL=1이면 처음부터 모두). 라이브러리를 쓰는 프로젝트는 제 Libs의 증명으로 따로 본다:
# 같은 라이브러리라도 프로젝트마다 버전이 다를 수 있다.
nanoda() { (cd "$ROOT" && LEAN_PATH="$ROOT/.lake/build/lib/lean$1" "$CAP" 3600 python3 scripts/nanoda.py ${NANODA_ALL:+--all} "${@:2}"); }
if [[ ${#names[@]} -gt 0 ]]; then
  nss=(); alone=(); path=""; all=""
  for i in "${!names[@]}"; do
    ns=$(cut -d' ' -f1 "$LOGS/${names[$i]}.ok"); all="$all $ns"; own="${dirs[$i]}/.lake/build/lib/lean"
    if [[ -d "${dirs[$i]}/Libs" ]]; then
      for l in "${dirs[$i]}"/Libs/*/; do own="$own:${l}.lake/build/lib/lean"; done
      alone+=("$ns=:$own")
    else nss+=("$ns"); path="$path:$own"; fi
  done
  echo "== nanoda (독립 커널)와 감사:$all"
  (
    [[ ${#nss[@]} == 0 ]] || nanoda "$path" "${nss[@]}" || exit 1
    for a in ${alone[@]+"${alone[@]}"}; do echo; nanoda "${a#*=}" "${a%%=*}" || exit 1; done
  ) >"$LOGS/nanoda.log" 2>&1 &
  NPID=$!
  for i in "${!names[@]}"; do
    n=${names[$i]}; read -r ns wasm <"$LOGS/$n.ok"
    if (cd "${dirs[$i]}" && "$CAP" 1800 lake env "$AUDIT" check "$ns" "$wasm" spec.lock) >"$LOGS/$n.audit.log" 2>&1
    then echo "  ✓ 감사 $n"; else echo "  ✗ 감사 $n"; sed 's/^/    /' "$LOGS/$n.audit.log"; fail=1; fi
  done
  if wait $NPID; then echo "  ✓ nanoda:"; grep . "$LOGS/nanoda.log" | sed 's/^/    /'
  else echo "  ✗ nanoda"; tail -5 "$LOGS/nanoda.log"; fail=1; fi
fi
python3 "$ROOT/scripts/worklist.py" "$LOGS" "$ROOT/_build/worklist.md"
[[ $fail == 0 ]] && echo "전부 통과 (${SECONDS}초)" || { echo "실패가 있다: _build/worklist.md (${SECONDS}초)" >&2; exit 1; }
