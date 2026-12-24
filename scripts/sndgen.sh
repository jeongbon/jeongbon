#!/bin/bash
# 디코드 파서 건전성 정리 생성 (gen/sndgen.py, 무신뢰 — 결과는 Lean이 검사). 문법 목록은 scripts/gen.sh의 decgen.py와 같다.
set -e
cd "$(dirname "$0")/.."
export PYTHONPATH=gen
python3 gen/sndgen.py Jeongbon/Decode/SndG1.lean Jeongbon.Decode.Gen1,Jeongbon.Decode.Snd0 \
  Btypeidx:typeidx Btagidx:tagidx Bglobalidx:globalidx Bmemidx:memidx Btableidx:tableidx \
  Bfuncidx:funcidx Bdataidx:dataidx Belemidx:elemidx Blocalidx:localidx Bfieldidx:fieldidx \
  Blabelidx:labelidx Bs33:s33 Bi32:i32 Bi64:i64 Bf32:f32 Bf64:f64 \
  Babsheaptype:heaptype Bvectype:vectype Bcastop:castop

python3 gen/sndgen.py Jeongbon/Decode/SndG2.lean Jeongbon.Decode.SndInstrH Bcatch:«catch» Binstr:instr
python3 gen/sndgen.py Jeongbon/Decode/SndG3.lean Jeongbon.Decode.Gen3,Jeongbon.Decode.SndG2 Bexternidx Bresulttype Bmut Bpacktype \
  Bstoragetype Bfieldtype Bcomptype Bsubtype Brectype Btagtype Bglobaltype Bmemtype Btabletype Bexterntype \
  Bexpr Belemkind Belem Blocals Bdata Btype Bmem Btag Bglobal
python3 gen/sndgen.py Jeongbon/Decode/SndG4.lean Jeongbon.Decode.Gen4,Jeongbon.Decode.SndH3 Bimport Bexport Bfunc !Bcode Bstart \
  Bdatacnt Bmagic Bversion
python3 gen/sndmod.py > Jeongbon/Decode/SndMod.lean
