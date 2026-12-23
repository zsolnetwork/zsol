//! Addresses. A full address (1.5 kB) carries the KEM key that a private payment needs. A deposit is public and its note needs no
//! ciphertext, so the short deposit form (67 bytes) with only the payment key and the diversifier is enough, and fits an ordinary transaction.
use crate::{codec::Res, params::Kem};
use delivery::{hash::{by, dg, NET}, D};
use ledger::{b2, keys::Address, Dg};

/// First byte of the short form. A full address has a fixed length, so the two cannot be confused.
const SHORT: u8 = 0xD1;
pub const SHORT_LEN: usize = 67;
fn check(body: &[u8]) -> [u8; 16] { by(&b2("deposit address", body))[..16].try_into().unwrap() }

pub fn deposit_address(a: &Address) -> Vec<u8> { short(a.ver, &a.pk, &a.dv) }
pub(crate) fn short(ver: u8, pk: &Dg, dv: &D) -> Vec<u8> { let mut o = vec![SHORT, NET, ver]; o.extend(by(pk)); o.extend(dv); let c = check(&o); o.extend(c); o }
/// The payment key and diversifier of either form.
pub fn parse_address(b: &[u8]) -> Res<(Dg, D)> {
    let vers = &[1];
    if b.len() == SHORT_LEN { if b[0] != SHORT || b[1] != NET || !vers.contains(&b[2]) { return Err("adr.net"); } if check(&b[..51]) != b[51..] { return Err("adr.check"); } return Ok((dg(&b[3..35]), b[35..51].try_into().unwrap())); }
    let a = Address::parse::<Kem>(b, vers)?; Ok((a.pk, a.dv))
}
