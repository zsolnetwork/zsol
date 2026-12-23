# ZSOL

A fork of Solana whose validators check hash based proofs of private payments. SOL is bridged in from Solana,
moves privately, and is bridged back out. The payment design is the hash-node design from note 000012 of
Anthropic's crypto-notes, written by Claude. This is an independent project.

| Folder | What is in it |
|-|-|
| `node/` | The Solana fork and the shielded pool program |
| `pool/` | Payment engine, prover, block maker and `shield-cli` |
| `bridge/` | Mainnet escrow program and relayer |
| `mining/` | Adversarial mining through an MCP connector |
| `fees/` | The program that holds the token's fees and burns its token side |
| `web/` | Site, explorer, wallet and API |
| `shared/` | Addresses that all parts read |
| `docs/` | [Architecture](docs/ARCHITECTURE.md), [Security](docs/SECURITY.md), [Settings](docs/CONFIG.md) |

## Run a node

You need Linux and a recent x86 processor with AVX 512, GFNI, VBMI2 and VPCLMULQDQ: Intel servers since Ice Lake, AMD
since Zen 4. This prints four lines when yours is ready:

    grep -oE -m1 'avx512f|gfni|avx512_vbmi2|vpclmulqdq' /proc/cpuinfo | sort -u

Install Rust from [rustup.rs](https://rustup.rs) and, on Ubuntu:

    sudo apt-get install build-essential clang llvm libclang-dev cmake pkg-config libssl-dev libudev-dev zlib1g-dev protobuf-compiler libprotobuf-dev curl bzip2

**Follow the chain.** The node starts from the latest state and checks every block after it, private ones included.

    cd node
    cargo build --release -p agave-validator -p shield-ctl --features agave-validator/agave-unstable-api
    LEADER_RPC=<rpc of a node> LEADER_GOSSIP=<host:port of its entrypoint> EXPECTED_HASH=<genesis hash> sh run-follower.sh

The genesis hash is on [zsol.network/node](https://zsol.network/node). The two addresses belong to any node that lets
others join, and the page names one when there is a public one.

**A chain of your own**, on one machine, with a faucet:

    cd node
    cargo build --profile fast -p agave-validator -p shield-ctl --bin solana-test-validator --bin agave-validator --bin shield-ctl \
        --features agave-validator/agave-unstable-api
    sh run-local.sh

**Pay from your own machine**, so that no one else sees your key:

    cd pool
    RUSTFLAGS="-C target-cpu=native" cargo build --release
    ./target/release/shield-cli keygen my.key
    ./target/release/shield-cli --url https://zsol.network/api --seed my.key balance

## Check the programs on Solana

`bridge/program` and `fees/program` build to the same bytes everywhere. With Docker, run `build.sh` in either folder and
compare the hash it prints, or use `solana-verify`.

    solana-verify build --library-name zsol_bridge --arch v3        # in bridge/program
    solana-verify get-program-hash -u mainnet-beta <program address>

## The site

Needs Node 22 or newer.

    npm install
    npm start          # http://localhost:3000
    npm test

It starts without the other parts and leaves out what it cannot read. See each folder for how to run the rest.

`npm test` includes a check against a real prover. It runs when `pool/target/release/shieldd` exists, or set
`SHIELDD` to its path.

## Before you use it

This is research code with capped deposits. Read [SECURITY.md](docs/SECURITY.md) first.

## Licence

MIT for the code written here, see [LICENSE](LICENSE). `node/` is Apache 2.0. [NOTICE](NOTICE) lists the works it builds on.
