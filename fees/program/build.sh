#!/usr/bin/env bash
# Builds deploy/fee_vault.so in the image that public verification uses, so that everybody arrives at the same bytes.
# Needs Docker. Same as:  solana-verify build --library-name zsol_fee_vault --arch v3
set -euo pipefail
cd "$(dirname "$0")"
IMAGE=solanafoundation/solana-verifiable-build@sha256:c4af3f46594d74759cf6bb0cc0565ec46a1b6abd66272a5bc969601947df4a3a # Solana 4.3.2
WORK=$(mktemp -d); trap 'rm -rf "$WORK"' EXIT
cp -r Cargo.toml Cargo.lock src "$WORK"
# shellcheck disable=SC2086
docker run --rm ${DOCKER_EXTRA:-} -v "$WORK:/build" -w /build "$IMAGE" bash -c 'RUSTUP_TOOLCHAIN=$(rustup show active-toolchain | cut -d" " -f1) cargo build-sbf --arch v3 -- --locked'
mkdir -p deploy
install -m 644 "$WORK/target/deploy/zsol_fee_vault.so" deploy/fee_vault.so
sha256sum deploy/fee_vault.so
