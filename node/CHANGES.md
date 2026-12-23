# Changes to Agave

Base: https://github.com/apfitzge/agave, commit 4a6dd2f873daba301e5e67733742a0cde7295a42 (edgenet). Everything not listed here is as it was there.

Added
- `programs/shielded-pool`: the native program that checks private payment blocks
- `shield-ctl`: a command line tool for the pool's admin and block submission
- `run-local.sh`, `run-follower.sh`, `scripts/rustc-native-verifier.sh`

Changed
- `builtins/src/lib.rs`: registers the shielded pool program
- `core/src/repair/serve_repair.rs`: any node can be asked for missing blocks, with or without stake
- `core/src/validator.rs`: prepares the verifier before the validator starts
- `fs/src`, `accounts-db/src/account_storage_reader.rs`: plain file reads and writes where the system forbids io_uring, as most containers do
- `gossip/src/node.rs`: `ADVERTISE_PORTS`, for hosts that map ports
- `ledger/src/blockstore/cleanup_service.rs`: a lower minimum for how much block history is kept
- `metrics/src/metrics.rs`: a panic inside the block verifier fails that transaction and does not stop the node
- `reserved-account-keys/src/lib.rs`: reserves the address of the shielded pool program
- `rpc/src/rpc.rs`: the getSupply call
- `runtime/src/genesis_utils.rs`: locks the withdraw and stake authority of the first validator
- `test-validator/src/lib.rs`: `SMALL_GENESIS`, a genesis without faucet sized balances
- `validator/src/commands/run/args.rs`: defines `--advertised-ip`, which upstream reads but never defined
- `validator/src/commands/run/execute.rs`: `ALLOW_LOW_NOFILE`, for small local chains
- `README.md` and `SECURITY.md`: a few lines on top
- Build files: `.cargo/config.toml`, `.gitignore`, `Cargo.lock`, `Cargo.toml`, `builtins/Cargo.toml`, `core/Cargo.toml`
