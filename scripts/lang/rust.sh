#!/usr/bin/env bash
# Rust: 명세의 파일만 있는 폴더에서 `OUT=<결과 폴더> rust.sh <버전>`. 마지막 줄에 .wasm의 경로를 낸다.
set -euo pipefail
VER="$1"; export CARGO_TARGET_DIR="${OUT:-target}"
if [[ "$(rustc --version | awk '{print $2}')" == "$VER" ]]; then TC=(); else
  rustup toolchain install "$VER" --profile minimal >&2; TC=("+$VER"); fi
rustup target add wasm32-unknown-unknown ${TC[@]+--toolchain "$VER"} >/dev/null 2>&1 || true
# --locked: Cargo.lock을 바꾸지 않는다.
R="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release"
# 다른 모듈에 끼워 쓰이는 라이브러리(rlib)는 lib.py가 만든 껍데기가 끌어 쓰는 모양으로 짓는다: 끼워 쓰일 때와 기계어가 같아진다
NAME=$(awk -F'"' '/^\[/{s=$0} s=="[package]"&&/^name/{print $2; exit}' Cargo.toml | tr - _)
BUILT="$NAME"; [[ -d zzz_export ]] && { cd zzz_export; BUILT=zzz_export; }
env -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS cargo ${TC[@]+"${TC[@]}"} build --release --target wasm32-unknown-unknown --locked --quiet >&2
[[ "$BUILT" == "$NAME" ]] || cp "$R/$BUILT.wasm" "$R/$NAME.wasm"
echo "$R/$NAME.wasm"
