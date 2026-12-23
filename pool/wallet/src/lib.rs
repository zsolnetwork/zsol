//! Everything that is not consensus: a chain archive, a relay pool with a block maker, and wallets that prove.
//!
//! Randomness: note secrets, proof masks and the device's signature bits come from the operating system. The hedge key of every proof is
//! derived from the owner's seed, or drawn from the operating system for block proofs, and is never zero.
pub mod maker; pub mod user;
pub use maker::{Archive, Maker};
pub use user::{Balance, Entry, Sent, User};
use delivery::hash::dg;
pub use ledger::body::Tx;
use ledger::{keys::Address, Dg};
pub fn bytes32(d: &Dg) -> [u8; 32] { delivery::hash::by(d) }
use shielded_core::params::Kem;

pub type Res<T> = Result<T, &'static str>;

/// 32 fresh bytes from the operating system.
pub fn fresh() -> Dg { let mut b = [0; 32]; getrandom::fill(&mut b).expect("the operating system has no randomness"); dg(&b) }
/// The provers' randomness: a secret hedge key, and bytes of the operating system on top. The step adds more of them itself.
pub fn coins(hedge: Dg) -> step::Coins { step::Coins { hedge, fresh: fresh(), session: fresh(), tape: true, ..Default::default() } }

const PREFIX: &str = "zsol1";
/// The text form of a full address.
pub fn show_address(a: &Address) -> String { use base64::Engine; format!("{PREFIX}{}", base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(a.encode())) }
pub fn read_address(s: &str) -> Res<Address> { use base64::Engine; let b = base64::engine::general_purpose::URL_SAFE_NO_PAD.decode(s.trim().strip_prefix(PREFIX).ok_or("address.prefix")?).map_err(|_| "address.text")?; Address::parse::<Kem>(&b, &shielded_core::rules().vers) }
pub use ledger::pool::Version;
/// A proved payment as bytes: anchor height, length and body of the transaction, proof.
pub fn write_version(v: &Version) -> Vec<u8> { let t = v.tx.encode(); [&v.h.to_le_bytes()[..], &(t.len() as u32).to_le_bytes(), &t, &v.object].concat() }
pub fn read_version(b: &[u8]) -> Res<Version> { use delivery::Dk; let mut r = shielded_core::codec::Rd(b); let h = r.u64()? as i64; let n = r.u32()? as usize; let t = r.n(n)?; if t.get(4) != Some(&0) { return Err("inputs.disabled"); } Ok(Version { tx: Tx::parse(t, Kem::CT)?, h, object: r.0.to_vec() }) }
/// A digest of any bytes, for logs.
pub fn digest(b: &[u8]) -> [u8; 32] { bytes32(&ledger::b2("log digest", b)) }
