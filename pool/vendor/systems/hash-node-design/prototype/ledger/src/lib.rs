//! The test ledger: bodies, validator, relay pool, device and wallet.
pub use base::{b2, bytes, on, words, Dg, Z};
pub use facts::{Params, MAX, MAX_DIGEST};
/// The name of the check that refused.
pub type Res<T> = Result<T, &'static str>;
/// A named check: true if it holds, or if a test has deleted it.
#[inline] pub fn holds(name: &'static str, ok: bool) -> bool { ok || !on(name) }
macro_rules! must { ($n:expr, $c:expr) => { if !$crate::holds($n, $c) { return Err($n); } } }
pub mod body; pub mod chain; pub mod device; pub mod keys; pub mod notes; pub mod pool; pub mod prove; pub mod wallet;
