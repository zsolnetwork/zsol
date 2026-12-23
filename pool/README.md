# The shielded engine

`core` is the consensus check that every node runs. `wallet` proves payments and makes blocks. `daemon` holds `shieldd` and
`shield-cli`. `vendor` is the research code, with [a list of every change](vendor/CHANGES.md).

    cargo build --release
    cargo test --release -p shielded-wallet -- --nocapture --test-threads=1

It needs clang and a processor with AVX 512, GFNI, VBMI2 and VPCLMULQDQ. [STATUS.md](STATUS.md) explains the rules it
uses and what it does and does not promise.
