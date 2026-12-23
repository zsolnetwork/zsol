# Vendored research code and every change to it

Source: https://github.com/anthropics/crypto-notes, note `000012-pq-zcash`, directory `code/`. Written by Claude, released under MIT and
CC0 (both texts are beside this file). Paths below `vendor/` equal the paths below `code/`, so `diff -r` shows the changes.

Copied: `systems/hash-node-design/prototype/{facts,circuits,ledger}`, `shared/cell-prototype/{base,prover,step,sigrows,delivery,wirecheck}`,
`shared/sealed-cells/rows`, `shared/signature-rows/mldsa/src`, and seven files of `shared/blake3-proof/prover/src`.

No circuit, proof format, signature or KEM was changed. The hash functions are the same under new domain tags (below), so proofs and keys of the
research code mean nothing here, and the reverse.

Removed
- Tests, examples, binaries, mutation lists and C references of all crates; `delivery/build.rs`, which built only those references.
- The test worlds with their fixed-seed generators: `ledger/src/{world,scenes,search}.rs`, `circuits/src/wallet/kit.rs`,
  `circuits/src/sync/sim.rs`, `circuits/src/standin.rs`, and the last two functions of `circuits/src/ml.rs` (test accounts).

Edited
- `ledger/src/lib.rs`, `circuits/src/{lib,sync,wallet}.rs`: the module lists, without the files above. `circuits/src/ml.rs`: its imports.
- `ledger/src/chain.rs`: `Block::wtx` and `Block::stamp_digest` are `pub`, so that `core` computes them with the same code.
- `Cargo.toml` files: workspace members, test targets and dev-dependencies that no longer exist.

- `ledger/src/chain.rs`, rule K2: a new constant `window`, and `Rules::recent`. A block proof may use the newest anchor or one up to `window`
  blocks older. The research settings get the window that they had. This chain uses 32.
- Every domain tag `pq shielded test` is now `pq shielded zsol` (keyed BLAKE3, SHAKE, cSHAKE, the KEM). Known answers that follow from the
  tags: `delivery/src/l34.rs` and `l35.rs` (`KNOWN`), computed with the research's independent Python implementation
  (`delivery/c/reference.py`) under the new tag, not with this code; `ledger/src/keys.rs` (`VECTORS`), a self-check of key derivation.

- Reading random bytes and the program's own file goes through the new `prover/src/os.rs`: on Unix the same files as before, on Windows
  `BCryptGenRandom` and the path of the executable. Used in `prove.rs`, `step/src/lib.rs`, `sigrows/src/lib.rs`, `ledger/src/device.rs`.
- Windows only: `prover/build.rs` does not compile `c/wide.c`, and `wide::have` is false, so the Rust routines take over. Windows can
  make and check wallet proofs; it cannot make block proofs in reasonable time or at all, and nothing there tries.

- WebAssembly: `blake3-proof/prover/src/arch_wasm.rs` gives the prover's x86 intrinsics on 128-bit vectors, with carry-less products made
  from integer products. Files that named `std::arch::x86_64` now name `prover::arch`, and immediates are written as `f::<N>(..)`, which is
  the same on x86. `wide::have` is false there, as on Windows. `delivery/src/self_test.rs`: the self-test runs in the build's test and not
  on first use, since WebAssembly computes the same on every machine. `os.rs`: randomness from the browser; a build is named by its source.
- `ledger/src/chain.rs`: `Chain::follow`, for a wallet that reads accepted blocks without checking their proofs again. `apply` is as before.

Switched on
- The feature `strict` of `base`. It turns off the research code's hooks that delete named checks or replace witness words. The flag is
  hashed into the circuit digest, so proofs of a build with hooks are refused.
