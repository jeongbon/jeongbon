#!/usr/bin/env bash
# SpecTec IL → Jeongbon/Trusted/Wasm/Spec.lean 생성 (design.md 8.2)
# 원천: 공식 wasm-3.0 SpecTec 파일 + threads 확장 diff(spec/threads.diff, 신뢰 대상, 공식 threads 문서와 1:1)
set -euo pipefail
cd "$(dirname "$0")/.."
eval "$(opam env --switch=jeongbon)"
dune build ./tools/wasm-spec/spectec/jeongbon-gen/main.exe
SRC=_build/spec/wasm-3.0-threads
rm -rf "$SRC"; mkdir -p _build/spec
cp -r tools/wasm-spec/specification/wasm-3.0 "$SRC"
patch -s -d "$SRC" -p1 < spec/threads.diff
patch -s -d "$SRC" -p1 < spec/fixes.diff
mkdir -p Jeongbon/Trusted/Wasm
BASE_OUT=Jeongbon/Logic/Base.lean _build/default/tools/wasm-spec/spectec/jeongbon-gen/main.exe Jeongbon/Trusted/Wasm/Spec.lean \
  $(ls "$SRC"/*.spectec | grep -v -e "/6\.[0-9]-text" -e "/X\.")
# 디코드 파서·소비 정리 생성 (gen/decgen.py, 무신뢰 — 결과는 Lean이 검사)
python3 gen/okcgen.py Jeongbon/Decode/OkC.lean
python3 gen/decgen.py Jeongbon/Decode/Gen1.lean Jeongbon.Decode.Det \
  Btypeidx:typeidx Btagidx:tagidx Bglobalidx:globalidx Bmemidx:memidx Btableidx:tableidx \
  Bfuncidx:funcidx Bdataidx:dataidx Belemidx:elemidx Blocalidx:localidx Bfieldidx:fieldidx \
  Blabelidx:labelidx Bs33:s33 Bi32:i32 Bi64:i64 Bf32:f32 Bf64:f64 \
  Babsheaptype:heaptype Bvectype:vectype Bcastop:castop
python3 gen/decgen.py Jeongbon/Decode/Gen2.lean Jeongbon.Decode.Hand2 Bcatch:«catch» Binstr:instr
python3 gen/decgen.py Jeongbon/Decode/Gen3.lean Jeongbon.Decode.Gen2 Bexternidx Bresulttype Bmut Bpacktype \
  Bstoragetype Bfieldtype Bcomptype Bsubtype Brectype Btagtype Bglobaltype Bmemtype Btabletype Bexterntype \
  Bexpr Belemkind Belem Blocals Bdata Btype Bmem Btag Bglobal
python3 gen/decgen.py Jeongbon/Decode/Gen4.lean Jeongbon.Decode.Hand3 Bimport Bexport Bfunc Bcode Bstart \
  Bdatacnt Bmagic Bversion
# 디코드 파서 건전성 정리 (gen/sndgen.py, gen/sndmod.py)
bash scripts/sndgen.sh
python3 gen/deqgen.py Jeongbon/Valid/Deq.lean heaptype
python3 gen/wfgen.py Jeongbon/Valid/Wf.lean
# 명세 함수의 계산되는 쌍둥이 (뿌리: 검사기가 쓰는 명세 함수 전부)
lake env lean gen/wfrec.lean > gen/wfrec.txt
python3 gen/fixgen.py Jeongbon/Valid/Comp.lean gen/comp.json $(python3 gen/okgen.py --roots)
python3 gen/okgen.py Jeongbon/Valid/Ok.lean
python3 gen/okgen.py Jeongbon/Valid/Mod.lean mod
