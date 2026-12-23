// One entry per source. A file is shown only if it exists in this repo when the page is drawn.
const V = 'pool/vendor/systems/hash-node-design/prototype';
const C = 'pool/vendor/shared/cell-prototype';
const NOTE = 'https://github.com/anthropics/crypto-notes/tree/main/notes/000012-pq-zcash';

export const SOURCES = [
  {
    id: 'hash-node', title: 'Exploring post quantum cryptography through Zcash', url: NOTE,
    by: 'Claude. Note 000012 in the crypto notes published by Anthropic, 2026',
    short: 'The hash node design: payments as facts, facts in a tree, one proof for the root.',
    text: 'The note rebuilds a private payment system from hashes and lattices. The payment rules, the circuits and the block proofs here come from its hash node design.',
    also: ['Read the hash node design', `${NOTE.replace('/tree/', '/blob/')}/notes/systems/hash-node-design.md`],
    files: [`${V}/ledger/src/lib.rs`, `${V}/circuits/src/wallet.rs`, 'pool/core/src/lib.rs', 'node/programs/shielded-pool/src/lib.rs'], live: true,
  },
  {
    id: 'zerocash', title: 'Zerocash: Decentralized Anonymous Payments from Bitcoin', url: 'https://eprint.iacr.org/2014/349',
    by: 'Ben Sasson, Chiesa, Garman, Green, Miers, Tromer and Virza, 2014',
    short: 'Coins as commitments, spent once by revealing a nullifier.',
    text: 'The model of private money used here: a coin is a commitment, and spending it reveals a nullifier that stops it from being spent twice.',
    files: [`${V}/facts/src/values.rs`, `${V}/ledger/src/notes.rs`], live: true,
  },
  {
    id: 'evolving-nullifiers', title: 'A Note on Notes: Towards Scalable Anonymous Payments via Evolving Nullifiers and Oblivious Synchronization', url: 'https://eprint.iacr.org/2025/2031',
    by: 'Bowe and Miers, 2025',
    short: 'Nullifiers that change over time, so validators can forget old ones.',
    text: 'A coin has a different nullifier in each epoch, so validators need only the recent ones to refuse a second spend.',
    files: [`${V}/facts/src/epoch.rs`, `${V}/circuits/src/sync.rs`], live: true,
  },
  {
    id: 'tachyon', title: 'Tachyon', url: 'https://github.com/tachyon-zcash/tachyon',
    by: 'The Tachyon project for Zcash',
    short: 'Proofs from many payments merge into one stamp for the block.',
    text: 'The shape of a payment, with its actions, paired marks and mergeable proofs, follows Tachyon. The curves underneath are replaced.',
    files: [`${V}/ledger/src/body.rs`, `${V}/circuits/src/agg.rs`], live: true,
  },
  {
    id: 'blake3', title: 'BLAKE3: One Function, Fast Everywhere', url: 'https://github.com/BLAKE3-team/BLAKE3-specs',
    by: 'O’Connor, Aumasson, Neves and Wilcox O’Hearn, 2020',
    short: 'The hash function under every commitment, tree and proof.',
    text: 'Coins, trees and the proof system all use keyed BLAKE3. A proof is mostly a statement that many BLAKE3 calls were made correctly.',
    files: [`${C}/prover/src/hash.rs`], live: true,
  },
  {
    id: 'fls', title: 'Multiple Noninteractive Zero Knowledge Proofs Under General Assumptions', url: 'https://doi.org/10.1137/s0097539792230010',
    by: 'Feige, Lapidot and Shamir, 1999',
    short: 'The trapdoor technique behind the privacy argument.',
    text: 'The steps that hide a payment also accept a secret that nobody holds. That branch, in the manner of this paper, is what the privacy argument leans on.',
    files: [`${C}/step/src/lib.rs`], live: true,
  },
  {
    id: 'ml-dsa', title: 'ML DSA signatures in Solana’s edgenet Agave', url: 'https://csrc.nist.gov/pubs/fips/204/final',
    by: 'NIST FIPS 204 and the Agave contributors',
    short: 'Post quantum signatures for ordinary accounts.',
    text: 'The node is forked from Agave’s edgenet code, which accepts ML DSA signatures on ordinary transactions next to Ed25519.',
    files: ['node/perf/src/sigverify.rs', 'node/entry/src/entry.rs'],
  },
];
