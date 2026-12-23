#!/bin/sh
# Builds the wallet for browsers, with and without threads, into dist/. Needs: rustup target add wasm32-wasip1 wasm32-wasip1-threads
# The site serves these two files from web/public. Folder names of the building machine are left out of them.
set -e; cd "$(dirname "$0")"; mkdir -p dist; top="$(cd .. && pwd)"; cargo="${CARGO_HOME:-$HOME/.cargo}"
for t in wasm32-wasip1-threads:prover wasm32-wasip1:prover-one; do target="${t%%:*}"
  cargo build --release --lib --target "$target" --config "target.$target.rustflags=[\"--remap-path-prefix=$top=pool\",\"--remap-path-prefix=$cargo=cargo\"]"
  cp "target/$target/release/zsol_browser.wasm" "dist/${t##*:}.wasm"; done
ls -l dist; sha256sum dist/*.wasm
