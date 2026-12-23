# A prototype of the hash-node design

This Rust workspace implements [the hash-node design](../../../../notes/systems/hash-node-design.md): its circuits, its aggregation tower, and a test ledger with a relay pool, a wallet and a signing device. The proof system is that of [`shared/cell-prototype`](../../../shared/cell-prototype/), whose crate `step` holds the recursive step of Section A.1, with its ranks, padded fold and trapdoor.

| Crate | What it holds |
|-|-|
| `facts` | The values and facts of Section A.2, outside the circuit and inside it, and the trees of rule K5 |
| `circuits` | The registry, and the applications of Section A.5: the wallet's (`wallet`), sync with its cache, sieve and service (`sync`), aggregation (`agg`, `tower`) and the ML-DSA circuits (`ml`) |
| `ledger` | Bodies, the validator with undo, the relay pool, keys and delivery, the device and the wallet |

## Running it

The code needs clang and AVX-512. The wide steps and the tuned kernels also need GFNI, VBMI2 and VPCLMULQDQ.

    sh run.sh      # rewrites the .out files beside it; about ten minutes on 12 cores
    sh times.sh    # rewrites times/, on one core
    sh kernels.sh > kernels.out

| Output | What it shows |
|-|-|
| `sizes.out` | Hash calls, room and bytes of every circuit, the proofs and ranks of each workflow, and the count of distinct keys |
| `tests.out`, `wallet_attacks.out`, `ledger_tests.out` | The tests of the step, the circuits and the ledger, with the attacks by name |
| `free_words.out`, `wallet_words.out` | The words of each circuit that no constraint defines, by kind, and the changes of one word that a wallet circuit accepts |
| `sync_search.out`, `forks.out` | Random searches over witnesses of sync and over reorganizations, with all checks and with one deleted at a time |
| `mine.out` | Every kind of payment, mined on the stand-in and with real proofs, with the balance tested after each block |
| `times/` | Times of the wallet, the shapes, the tower, block checking, the ML-DSA circuits, sync and the cell design. With `UNTUNED=1` the prover leaves out the kernels of Section E.1 |
| `kernels.out` | The phases of a proof and of the fold, with the plain and the tuned kernels, which give the same bytes |

The scripts call these programs, in `circuits/src/bin` and `ledger/src/bin`. The first lines of each give its arguments.

| Program | What it does |
|-|-|
| `wallet_sizes`, `sync_counts`, `wallet_flows`, `keys` | Count the calls and bytes of the wallet's steps and of sync, the proofs and ranks of each workflow, and the keys |
| `wallet_times`, `shape_bench`, `tower_times`, `ml_times`, `sync_bench` | Time the wallet, one step in each shape, the tower, the ML-DSA circuits and sync. Three of them also print sizes |
| `blocks`, `rules_only` | Time a block's relay, merging, sealing and check, and the check without the block proof |
| `acc_bench` | Times Check, the accumulators and the tower's steps under both sets of kernels |
| `free_words`, `sync_search`, `forks`, `mine` | Print the outputs of the same names |

The test `second_check` compares Check with the portable implementation in [`shared/sealed-cells/reference`](../../../shared/sealed-cells/reference/), which shares no code with the prover and reads the matrices as lists of entries.

Tests run on one of three systems: the *stand-in*, which checks each relation outside the circuit and logs the result, real proofs in small insecure shapes, or real proofs at full size. Every check has a name. An attack must be refused, and must be accepted once the checks that it names are deleted.

## Where it stops

The transparent pool is a placeholder with an ideal signature, and the filler values of test blocks have no proofs. Runs with real proofs use epochs of 32 blocks and versions that live 8, in trees of full depth. The specified intervals run on the stand-in. It does not implement upgrades, peers, retries, sessions, the waits that privacy needs, or the device's commands other than ENROL and APPROVE. The ML-DSA check runs only as a step of its own. Nothing is constant-time. All keys are test keys: seeds and the hosts' fresh bytes come from a generator with a fixed seed, and only provers and devices read the operating system's. The provers' hedge key is zero.

As in the design, the hiding circuits have a *simulation trapdoor*: they also accept a preimage of the all-zero digest. Nobody generates a secret, but whoever found such a preimage could forge proofs.

Some checks have no attack. In the step it is `step.td.bit`, which the two tests that it selects imply. The last lines of `wallet_attacks.out` list the wallet's, each with the reason, and Section BS.5 gives the five of sync.
