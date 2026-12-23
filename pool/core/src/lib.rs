//! The shielded engine: a pure function from (state bytes, block bytes, queued deposits) to the next state bytes.
//!
//! It verifies one post-quantum proof per stamp and every ledger rule of the hash-node design (crypto-notes 000012, rules K0 to K7).
//! No clock, no randomness, no files, no network. The circuits are the only thing kept in memory; they are constants.
pub mod address; pub mod codec; pub mod params; pub mod reserved; pub mod state;
pub use address::{deposit_address, parse_address};
pub use codec::{decode_block, encode_block};
pub use params::{registry, rules};
use std::panic::{catch_unwind, AssertUnwindSafe};

/// Queued deposits, in order.
pub struct Ctx<'a> { pub mints: &'a [Mint] }
#[derive(Clone, Debug, PartialEq)]
pub struct Mint { pub addr: Vec<u8>, pub lamports: u64 }
#[derive(Clone, Debug, PartialEq)]
pub struct Applied { pub state: Vec<u8>, pub mints_used: usize, pub unshields: Vec<([u8; 32], u64)>, /** height of the applied block */ pub height: u64, /** hash of its header */ pub head: [u8; 32], pub fees: u64, pub payments: u32 }
/// The public numbers in a state.
#[derive(Clone, Debug, PartialEq)]
pub struct Info { /** height of the next block */ pub next: u64, pub head: [u8; 32], pub supply: u64 }

/// The digest of the circuits. It covers every constraint matrix, shape and rank band, and is hashed into every proof.
pub const CIRCUITS: &str = "026651a0eddb8124768359dc1b1c7546463ff8a36447c794df0b360928d7552f";
/// Build the circuits and the verifier's tables now rather than in the first block, and test both ways of deciding a proof's claim
/// against each other. Returns the digest of the circuits. Panics if this build's circuits are not the chain's.
pub fn warm() -> [u8; 32] { static W: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new(); *W.get_or_init(|| { let r = registry(); let d = delivery::hash::by(&r.reg);
    assert!(d.iter().map(|x| format!("{x:02x}")).collect::<String>() == CIRCUITS, "the circuits of this build differ from the chain's"); assert!(r.deciders_agree(), "the verifier fails its self-test");
    // a real block of a throwaway chain, made by `wallet/tests/fixture.rs`: this processor must accept it, and refuse it with one bit changed
    let b = include_bytes!("../fixtures/block.bin"); assert_eq!(verify_alone(b, None), Ok(1), "this build refuses a valid proof");
    let mut x = decode_block(b).unwrap(); let n = x.stamps[0].object.len() / 2; x.stamps[0].object[n] ^= 1; x.header.stamps = x.stamp_digest(); assert_eq!(encode_block(&x).and_then(|x| verify_alone(&x, None)), Err("K1.check"), "this build accepts a false proof"); d }) }

/// The state before block 0.
pub fn genesis() -> Vec<u8> { state::State::genesis(&rules()).encode() }

pub fn info(state: &[u8]) -> Result<Info, &'static str> { let s = state::State::decode(state)?; Ok(Info { next: s.next, head: delivery::hash::by(&s.head), supply: s.pool }) }

/// Can a deposit be sent to these bytes? Accepts a full address and the short deposit form.
pub fn valid_address(addr: &[u8]) -> bool { quiet(|| parse_address(addr).map(|_| ())).is_ok() }

/// Verify a block against a state. Any malformed or false input gives an error, whose text names the rule.
pub fn apply_block(state: &[u8], block: &[u8], ctx: &Ctx) -> Result<Applied, &'static str> { quiet(|| {
    let mut s = state::State::decode(state)?; let b = decode_block(block)?;
    // only the deposits that this block claims are read
    let queued = ctx.mints.iter().take(b.mints.len()).map(|m| parse_address(&m.addr).map(|(pk, dv)| (pk, dv, m.lamports))).collect::<Result<Vec<_>, _>>()?;
    let o = s.apply(&rules(), registry(), &b, &queued, state.len())?; let state = s.encode(); if state.len() > params::MAX_STATE { return Err("state.full"); }
    Ok(Applied { state, mints_used: b.mints.len(), unshields: o.unshields, height: s.next - 1, head: delivery::hash::by(&s.head), fees: o.fees, payments: o.payments }) }) }

/// The deposits that a block claims, as a queue that would let it pass. For followers that replay a block which a chain has already accepted.
pub fn block_mints(block: &[u8]) -> Result<Vec<Mint>, &'static str> { quiet(|| Ok(decode_block(block)?.mints.iter().map(|m| Mint { addr: address::short(1, &m.pk, &m.dv), lamports: m.v }).collect())) }

/// Check a block's proof with nothing but the block: it shows that the payments are true relative to an anchor: the one in the header, or the one given if the proof was made for an earlier block. That the
/// anchor belongs to the chain, and that nothing was spent twice, takes the state (`apply_block`). Returns the number of payments.
pub fn verify_alone(block: &[u8], anchor: Option<[u8; 32]>) -> Result<u32, &'static str> { quiet(|| { let b = decode_block(block)?; state::alone(&rules(), registry(), &b, anchor.map(|a| delivery::hash::dg(&a)))?; Ok(b.txs.len() as u32) }) }

/// A second net under the parsers: a panic becomes an error.
fn quiet<T>(f: impl FnOnce() -> Result<T, &'static str>) -> Result<T, &'static str> { catch_unwind(AssertUnwindSafe(f)).unwrap_or(Err("panic")) }
