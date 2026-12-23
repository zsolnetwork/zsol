# Architecture

A fork of Solana (Agave, edgenet branch, commit `4a6dd2f873da`) with one extra native program. The program
lets every validator check block proofs for private payments. The payment system is the "hash-node" design
from [note 000012](https://github.com/anthropics/crypto-notes/tree/main/notes/000012-pq-zcash) of Anthropic's
crypto-notes, written by Claude and released under MIT or CC0. This is an independent project.

```
 browser ── web/ ──┬── pool/daemon  takes in payments, builds private blocks
                   ├── node/        our chain, with the shielded pool program
                   └── bridge/      relayer that watches both chains
                                      │
                             Solana mainnet: escrow program
```

## node/

`node/programs/shielded-pool` is compiled into the validator. It keeps all consensus state in accounts:
the pool's lamports and settings, a queue of deposits, a queue of payouts, and the serialized shielded state.

| Instruction | Who | Effect |
|-|-|-|
| Shield | anyone | Moves SOL into the pool and queues a coin for a shielded address |
| BufferWrite, SubmitBlock | anyone | Uploads a private block in pieces, then checks its proof and applies it |
| Claim | anyone | Pays a queued payout to the address it was made for |
| SetPaused, SetCaps | admin | Pauses Shield and SubmitBlock, or changes the caps. Claim cannot be paused |

There is no instruction that lets the admin take funds. After every instruction the pool must still hold at
least what it owes: shielded supply, queued deposits and unclaimed payouts.

## pool/

`pool/core` is the engine used by the validator: decode a block, verify the proof, apply the ledger rules,
return the new state. `pool/daemon` adds the wallet, the prover and the block maker. `pool/vendor` holds the
parts of the research prototype that they use.

A payment is a set of facts: each spend and each output is valid, the fee is within what was signed, and the
values balance. Each fact is a leaf of a Merkle tree and a proof covers the root. Proofs of several payments
merge, and a private block carries one proof. The proof system is built on keyed BLAKE3. The owner's approval
is a proof of knowledge of a BLAKE3 preimage. Notes are sent to their receivers with a lattice KEM.

## bridge/

A program on Solana mainnet holds deposited SOL. The relayer credits the same amount on our chain from a
reserve created at genesis. In the other direction SOL is returned to the reserve with a memo that names a
mainnet address, and M of N attestors sign its release. Both directions wait for finalized transactions.

## web/

One Express service that renders every page on request and passes a fixed list of API calls to the parts
above. Browser code is bundled in memory at start. The wallet key is made in the browser with
`crypto.getRandomValues` and kept in session storage for the open tab. A public Ed25519 account is derived
from it (`SHA-256("public account v1" || key)`); the browser signs Shield and unwrap transactions with that
account itself. Private sends and unshields are proved in the browser by the
WebAssembly module of `pool/browser`, and only the finished payment is sent. A browser that cannot do this asks before it
hands the key to `pool/daemon`.
