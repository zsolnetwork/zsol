#!/bin/sh
# Builds the test process as WebAssembly, which is what the site runs: dist/verifier.wasm and its hash.
# Needs: rustup target add wasm32-wasip1. A native build for the processor of `pool` is `npm run build:mining`, used with MINING_VERIFIER.
set -e; cd "$(dirname "$0")"; mkdir -p dist; T=${TARGET_DIR:-target}
top=$(cd ../.. && pwd); cargo=${CARGO_HOME:-$HOME/.cargo} # names of folders on the building machine stay out of the file
RUSTFLAGS="-Ctarget-feature=+simd128,+bulk-memory -Clink-arg=-zstack-size=16777216 --remap-path-prefix=$top=. --remap-path-prefix=$cargo=cargo" cargo rustc --release --target wasm32-wasip1 --target-dir "$T" -- -Clink-arg=--max-memory=1610612736
cp "$T/wasm32-wasip1/release/mining-verifier.wasm" dist/verifier.wasm
sha256sum dist/verifier.wasm | cut -d' ' -f1 > dist/verifier.sha256; cat dist/verifier.sha256
