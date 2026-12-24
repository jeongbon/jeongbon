#!/usr/bin/env bash
# 라이브러리·파일 고정의 거절 시험: 명세와 어긋난 것을 모두 거절하는가 (design.md 8.14)
# examples/usekit을 한 번 검증한 뒤에 돌린다. 임시 폴더의 사본에서만 고친다.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; U="$ROOT/examples/usekit"; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
B="$ROOT/_build/verify/usekit.build.json"; [[ -f "$B" ]] || { echo "먼저 scripts/verify.sh examples/usekit" >&2; exit 1; }
REG="${JB_REGISTRY:-$HOME/.jeongbon/registry}"; H=$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["deps"][0]["hash"])' "$B")
fail=0
fresh() { rm -rf "$T/p" "$T/home"; mkdir -p "$T/p" "$T/home" "$T/reg"; cp -R "$U/src" "$U/Cargo.toml" "$U/Cargo.lock" "$U/lakefile.toml" "$U/lake-manifest.json" "$T/p/"; cp "$B" "$T/b.json"; cp "$REG/$H.tar.gz" "$T/reg/"; }
run() { (HOME="$T/home" JB_REGISTRY="$T/reg" python3 "$ROOT/scripts/lib.py" sync "$T/p" "$T/b.json" && HOME="$T/home" JB_REGISTRY="$T/reg" python3 "$ROOT/scripts/lib.py" stage "$T/p" "$T/b.json") 2>&1; }
ed() { python3 -c 'import json,sys;p=sys.argv[1];d=json.load(open(p));exec(sys.argv[2]);json.dump(d,open(p,"w"))' "$T/b.json" "$1"; }
no() { local o; if o=$(run); then echo "  ✗ 받아들였다: $1"; fail=1; elif grep -q "$2" <<<"$o"; then echo "  ✓ 거절: $1"; else echo "  ✗ 다른 까닭으로 실패: $1"; echo "$o" | tail -3; fail=1; fi; }
fresh; if o=$(run); then echo "  ✓ 그대로면 통과"; else echo "  ✗ 그대로인데 거절"; echo "$o"; fail=1; fi
printf 'x' >>"$T/p/Libs/mathkit/src/lib.rs"; o=$(run); cmp -s "$T/p/Libs/mathkit/src/lib.rs" "$U/Libs/mathkit/src/lib.rs" && echo "  ✓ 고쳐진 라이브러리 소스를 되돌림" || { echo "  ✗ 고쳐진 라이브러리 소스가 남음"; fail=1; }
fresh; printf 'x' >>"$T/reg/$H.tar.gz"; no "내용이 바뀐 꾸러미" "명세의 해시와 다르다"
fresh; ed 'd["deps"][0]["hash"]="0"*64'; no "레지스트리에 없는 해시" "받지 못했다"
fresh; ed 'd["deps"][0]["version"]="0.2.0"'; no "해시와 다른 버전" "가리키는 것은"
fresh; ed 'd["deps"]=[]'; no "명세에 없는 의존성" "명세의 deps에 없는"
fresh; ed 'd["deps"].append(dict(name="serde",version="1.0.0",hash=""))'; no "빌드가 쓰지 않는 의존성" "Cargo.lock에 없는"
fresh; rm "$T/p/src/lib.rs"; no "없는 파일" "파일이 없다"
fresh; ed 'd["files"].remove("Cargo.lock")'; no "Cargo.lock을 적지 않은 명세" "Cargo.lock가 없다"
fresh; ed 'd["files"].append("../x")'; no "프로젝트 밖의 파일" "안이어야"
fresh; echo 'fn x(){}' >"$T/p/src/extra.rs"; run >/dev/null; [[ ! -e "$T/p/target/spec/src/extra.rs" ]] && echo "  ✓ 명세에 없는 파일은 빌드에 들어가지 않음" || { echo "  ✗ 명세에 없는 파일이 빌드에 들어감"; fail=1; }
[[ $fail == 0 ]] && echo "라이브러리·파일 고정 시험 통과" || exit 1
