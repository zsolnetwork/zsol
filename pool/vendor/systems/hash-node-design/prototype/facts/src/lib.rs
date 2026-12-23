//! Hashes, values, facts and trees of facts (Sections A.1 and A.2), outside the circuit (values.rs, tree.rs) and inside it (gadgets.rs).
pub mod epoch; pub mod gadgets; pub mod tree; pub mod values;
pub use base::{b2, bytes, words, Dg, Z};

pub const MAX_DIGEST: Dg = [!0; 4];
/// The largest value.
pub const MAX: u64 = (1 << 51) - 1;

/// Constants of a branch that circuits and validators share.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Params { /** log2 of the blocks in an epoch */ pub lg_e: u32, /** blocks in the life of a version */ pub g: u64, /** depth of an epoch tree */ pub dg: usize,
    /** depth of a block's subtree in an append-only tree */ pub tier: usize, /** epochs in a unit of the cache */ pub un: usize, /** bits that name a sub-period; 0 without suffix trees */ pub sx: usize }
impl Params {
    pub const SMALL: Params = Params { lg_e: 12, g: 128, dg: 28, tier: 16, un: 13, sx: 0 };
    pub const LARGE: Params = Params { lg_e: 12, g: 128, dg: 36, tier: 24, un: 10, sx: 0 };
    /// Short epochs for test chains, with trees of the same depth.
    pub const fn short(self) -> Params { Params { lg_e: 5, g: 8, ..self } }
    pub const fn e(&self) -> u64 { 1 << self.lg_e }
    /// depth of an append-only tree
    pub const fn dr(&self) -> usize { self.tier + 13 }
    pub const fn epoch(&self, height: u64) -> u64 { height >> self.lg_e }
    /// the height at which epoch j closes; j may be -1
    pub const fn cl(&self, j: i64) -> i64 { (j + 1) * self.e() as i64 - 1 }
}
