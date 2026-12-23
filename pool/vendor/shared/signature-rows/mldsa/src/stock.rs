//! Reference signer and verifier from the fips204 crate.
use crate::native::*; use fips204::traits::{SerDes, Signer, Verifier, KeyGen};
macro_rules! by { ($s:expr, $m:ident, $e:expr) => { if $s.k == 6 { use fips204::ml_dsa_65 as $m; $e } else { use fips204::ml_dsa_87 as $m; $e } } }
pub fn sign(s: &Set, sk: &[u8], rnd: &[u8; 32], ctx: &[u8], m: &[u8]) -> Vec<u8> { by!(s, d, d::PrivateKey::try_from_bytes(sk.try_into().unwrap()).unwrap().try_sign_with_seed(rnd, m, ctx).unwrap().to_vec()) }
pub fn verify(s: &Set, pk: &[u8], ctx: &[u8], m: &[u8], g: &[u8]) -> bool { by!(s, d, match (pk.try_into().map(d::PublicKey::try_from_bytes), g.try_into()) { (Ok(Ok(k)), Ok(g)) => k.verify(m, g, ctx), _ => false }) }
pub fn keygen(s: &Set, xi: &[u8; 32]) -> (Vec<u8>, Vec<u8>) { by!(s, d, { let (p, k) = d::KG::keygen_from_seed(xi); (p.into_bytes().to_vec(), k.into_bytes().to_vec()) }) }
