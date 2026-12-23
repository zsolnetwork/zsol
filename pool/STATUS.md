# The shielded engine: how it works, what it promises, what it does not

`core` is the consensus function that the native program calls. `wallet` proves payments and makes blocks. `daemon` has `shieldd`
(HTTP on 127.0.0.1) and `shield-cli`. `vendor` is the research code, with a list of changes.

    cargo build --release                      # AVX-512, GFNI, VBMI2, VPCLMULQDQ and clang needed
    cargo test --release -p shielded-wallet -- --nocapture --test-threads=1
    daemon/local-test.sh                       # HTTP and the command line, on a throwaway chain

## Rules chosen for this chain (core/src/params.rs)

| Choice | Value | Why |
|-|-|-|
| Proofs | the research's full-size small set, `Shapes::SMALL` | round error at most 2^-132; the insecure test shapes and the stand-in are not used |
| Epoch | 1,024 blocks | the specification has 4,096. Longer epochs mean fewer history proofs for old notes but more state |
| Anchor lag and grid | 1 | the specification waits 11 to 26 blocks against reorganizations; `shieldd` follows finalized blocks |
| Anchor window | 32 blocks | a finished block proof survives up to 32 foreign blocks that come first; only its header is made anew |
| Life of a version | 64 blocks | an unmined payment dies by then and its notes are free again |
| Account version | 1, the preimage-proof signature | ML-DSA-87 needs larger circuits and is left out |
| Off | transparent inputs, coinbase outputs, unproved filler values | the research signs transparent inputs with a logged placeholder |
| Added | fee floor of 100,000 lamports per cell and 25,000 per withdrawal; one withdrawal per payment, at least 890,880 lamports, to no reserved address; no blocks without content | they keep the withdrawal queue payable and blocks worth their price |

`tools/windows.py` is the research's timing test with these numbers; its output is `tools/windows.out`: no refused first release, no payment
that a block could not lift, and no epoch that validators forget before an anchor covers it.

Block numbers count shielded blocks, which are made only when there is a deposit or a payment.

## Money

- Value enters only as `Mint`, which must equal the head of the deposit queue: same address, same amount, same order.
- Value leaves only as a public output of a proved payment, with a 32-byte Solana address for its script.
- After every block: supply = previous supply + mints - unshields - fees.
- A one-cell payment costs 100,000 lamports, a withdrawal 125,000. The program pays a block's fees to whoever submitted it.
- A note of 25,000 lamports or less is dust: the wallet neither counts nor spends it.

## Limits. Read before putting real money in

1. **Research code, no audit.** A mistake in a circuit or in the verifier would let someone create value inside the pool, and nobody could
   see it, because amounts are hidden. It would show only when withdrawals exceed deposits. The program's solvency check then stops
   withdrawals; it does not bring money back. This is why deposits are capped.
2. **Soundness through recursion is assumed.** The research proves its bounds for a random oracle and then lets circuits compute that
   hash. It says so. 2^-132 is the error of one round, not the security of the system: for 2^40 payments the research computes about 120
   bits against classical and 58 to 60 bits against quantum attackers.
3. **A known trapdoor that nobody should be able to use.** The hiding circuits accept any statement from someone who knows a BLAKE3
   preimage of zero. No one generates a secret; finding one would break the hash.
4. **Not constant time.** Someone who can time the prover or share its processor may learn secrets.
5. **`shieldd` sees what it proves.** It is given the seed. Use `shield-cli` to keep the seed and the proving on your own machine.
6. **Deposits and withdrawals are public** in amount and address. Privacy inside the pool also depends on how many people use it.
   Withdrawing the amount that was just deposited links the two. Privacy of the whole system is a sketch in the research.
7. **`shieldd` signs its uploads and claims with ed25519.** That key holds only money for transaction costs. A payment itself is
   protected by its proof, not by this signature. Solana mainnet and the bridge are not post-quantum.
8. **Anyone may make blocks.** A foreign block that comes first costs the maker one more transaction, not a new proof. Someone who keeps
   paying can still delay payments, and pushes epochs forward, which costs wallets more history proofs. Money is not at risk; service is.
9. **One `BRANCH`, one chain.** `BRANCH` in params.rs was drawn at random. Draw a new one for every new genesis.
10. **State.** About 0.3 kB per payment for up to two epochs, 9 MiB at most. A full state refuses payments until epochs roll over.
11. **Old blocks are needed to spend old coins.** Validators keep only the state. Lose every copy of the blocks and notes that sleep in closed
    epochs cannot be found or spent. Run `shieldd --archive DIR` with DIR on another disk: a block is done only when both copies are written, and
    either copy restores the other. Anyone can take a checked copy with `shield-cli export DIR`. Nodes prune history, so do not rely on them.
12. **`shieldd` bounds what strangers can ask.** One proof at a time with 12 waiting, two scans with 24 waiting, 120 new wallets a minute
    (`SHIELD_NEW_WALLETS_PER_MINUTE`). Beyond that it answers "busy". Put real limits per visitor in front of it.
