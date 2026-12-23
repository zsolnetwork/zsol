//! Every constant of this chain in one place.
use circuits::registry::{build, Config, Shapes};
use delivery::{Dk, L34};
use facts::Params;
use ledger::chain::Rules;
use std::sync::OnceLock;
use step::{Registry, System};

/// The key-delivery mechanism (diversified Module-LWE KEM, set L34 of the research).
pub type Kem = L34;

/// Circuits and trees. 28-deep epoch trees, 29-deep append-only trees, as in the specified small set.
///
/// Epoch length. The research has two settings: `specified` (4,096 blocks per epoch, versions live 128
/// blocks, anchors 11 to 26 blocks old) and `short` (32 / 8 / 1). Those intervals exist because a proof-of-work
/// chain reorganizes: an anchor has to be buried before a wallet may prove against it. Here blocks are read at the
/// finalized commitment of the chain that executes them, so the anchor lag and grid are 1, and a note can be
/// spent in the very next block. A block proof may use any of the last `WINDOW` anchors, so that foreign blocks do not spoil it. The epoch stays long (1,024 blocks), because every epoch that a note sleeps
/// through costs its owner one more exclusion proof, while the state that validators keep grows with the
/// epoch: 1,024 keeps the state of a busy chain within one 10 MB account.
/// A version lives 64 blocks and must satisfy g <= 190 (slot numbering) and g <= E/4 (closing).
pub const P: Params = Params { lg_e: 10, g: 64, ..Params::SMALL };

/// Unit of the fixed fee: a one-cell payment costs 4 units (100,000 lamports), plus 1 for a withdrawal output.
/// Notes of at most one unit are dust and are never picked as inputs.
pub const FEE_UNIT: u64 = 25_000;
/// How much older than the newest anchor a block proof's anchor may be. WINDOW + g stays below the ring's 256 and below E/4.
pub const WINDOW: i64 = 32;
/// The least withdrawal: the rent minimum of an empty account, below which a new address cannot be paid.
pub const MIN_UNSHIELD: u64 = 890_880;
/// Above this size, blocks without payments may pass, so that epochs roll and the state shrinks.
pub const STATE_HIGH: usize = MAX_STATE / 4 * 3;
/// Above this size only withdrawals may pass.
pub const STATE_FULL: usize = MAX_STATE / 8 * 7;
pub const MAX_MINTS: usize = 16;
pub const MAX_BLOCK: usize = 512 << 10;
pub const MAX_STATE: usize = 9 << 20;

pub fn rules() -> Rules {
    Rules { p: P, branch: BRANCH, vers: vec![1], ct: Kem::CT, grid: 1, lag: 1, window: WINDOW, step: 16, fin: 16, long: 144,
        sw: 11, b_min: FEE_UNIT, subsidy: 1 << 55, max_stamps: 1, stamp_bytes: 1 << 18, block_bytes: MAX_BLOCK,
        filler: false, remain: [16, 8, 12], min_new: 64, shift: 0 }
}
/// Names the chain inside every signature and the first anchor. Drawn at random. Draw a new one for every new genesis: two chains with
/// one value would accept each other's signatures.
pub const BRANCH: u32 = 0xd8cb7eda;

/// Real proofs at the research's full-size shapes (round error 2^-132). Never `Shapes::TEST`, never the stand-in.
pub fn config() -> Config { Config { p: P, shapes: Shapes::SMALL, system: System::Real, cyclic: false, tower: true } }

/// The circuits. Building them takes seconds, so nodes call `warm` when they start.
pub fn registry() -> &'static Registry {
    static R: OnceLock<Registry> = OnceLock::new();
    R.get_or_init(|| { assert!(!base::HOOKS, "test hooks compiled in"); build(&config()) })
}

/// Bits of the worst round error among the shapes in use, computed by the prover library from its soundness theorem. This is the
/// error of one round of the interactive proof. It is not the security level of the whole system (see STATUS.md).
pub fn round_error_bits() -> f64 { let s = Shapes::SMALL; [s.c, s.b, s.w, s.d, s.a, s.s].iter().map(|x| prover::circuit::Shape::parse(x).bits()).fold(f64::INFINITY, f64::min) }
