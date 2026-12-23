//! The KEM slot, an ideal instance and ML-KEM-1024.
use crate::hash::*; use base::*; use ml_kem::{ml_kem_1024 as mk, Decapsulate, KeyExport};
pub type D = [u8; 16]; pub type Mu = [u8; 32];
pub trait Dk { const ID: u8; const EK: usize; const CT: usize; type Sk;
    fn key(sd: &Dg) -> Self::Sk; fn addr(sk: &Self::Sk, d: &D, sg: &Dg) -> Vec<u8>;
    /// DK id inside hashes: H2 of the byte, the tables and the defining text (the ideal instance: the byte)
    fn hid() -> &'static [u8] { const { &[Self::ID] } }
    /// canonical seed from 32 uniform bytes
    fn seed(x: Mu) -> Mu { x }
    fn canon(_: &Mu) -> bool { true }
    fn valid(ek: &[u8]) -> bool { ek.len() == Self::EK }
    /// c without x
    fn core(d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> Vec<u8>;
    fn raw(sk: &Self::Sk, c: &[u8], ad: &Dg) -> Mu;
    fn mask(mu: &Mu, ad: &Dg) -> D;
    fn enc(d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> Vec<u8> { let mut c = Self::core(d, sg, ek, mu, ad); c.extend(xor::<16>(d, &Self::mask(mu, ad))); c }
    /// filler from secret coins
    fn fill(coins: &Dg) -> Vec<u8> { let mut c = vec![0; Self::CT]; fo(coins, "fill.bytes", &[], &mut c); c }
    fn lab(mu: &Mu, c: &[u8], ad: &Dg) -> D { xor(&c[Self::CT - 16..], &Self::mask(mu, ad)) }
    /// every step on every input; the bit is the verdict
    fn dec(sk: &Self::Sk, sg: &dyn Fn(&D) -> Dg, c: &[u8], ad: &Dg) -> (bool, D, Mu) { assert_eq!(c.len(), Self::CT); let mu = Self::raw(sk, c, ad); let d = Self::lab(&mu, c, ad); let s = sg(&d);
        let ek = Self::addr(sk, &d, &s); let ok = eq(&Self::core(&d, &s, &ek, &mu, ad), &c[..Self::CT - 16]); (ok | !on("dk.reenc"), d, mu) } }
/// Ideal instance for fuzzing: ek hides sd under a constant that only this impl may use. Addresses of one key decode each other's seed. NOT SECURE.
pub struct Toy;
impl Dk for Toy { const ID: u8 = 0xf0; const EK: usize = 32; const CT: usize = 80; type Sk = Dg;
    fn key(sd: &Dg) -> Dg { *sd } fn addr(sk: &Dg, d: &D, sg: &Dg) -> Vec<u8> { xor::<32>(&by(sk), &ga::<32>("toy.x", &[d, opt("dk.x.sg", &by(sg))])).into() }
    fn core(d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> Vec<u8> { let sk = Self::addr(&dg(ek), d, sg); let u: Mu = ga("toy.g", &[mu, opt("dk.g.ad", &by(ad)), d, opt("dk.g.sg", &by(sg)), opt("dk.g.hb", ek)]); [u, xor(mu, &ga::<32>("toy.v", &[&sk, &u]))].concat() }
    fn raw(sk: &Dg, c: &[u8], _: &Dg) -> Mu { xor(&c[32..], &ga::<32>("toy.v", &[&by(sk), &c[..32]])) }
    fn mask(mu: &Mu, ad: &Dg) -> D { ga("toy.m", &[mu, opt("dk.m.ad", &by(ad))]) } }
/// Instance MK: ML-KEM-1024, G scopes. After Decaps the wrapper tests its own coin m: FULL re-encapsulates m; else it compares K with the first half of SHA3-512(m || H(ek)), which saves an Encaps a key and adds a collision term to the bounds.
pub struct Mk<const G: usize, const FULL: bool>; pub type Stock = Mk<8, false>;
pub struct MkSk { sd: Dg, k: Vec<(Dcp, Vec<u8>, Mu)> }
type Dcp = mk::DecapsulationKey; fn decaps(k: &Dcp, c: &[u8]) -> Mu { k.decapsulate(c.try_into().unwrap()).into() }
fn keygen(k: &Dg, j: u8) -> (mk::DecapsulationKey, Vec<u8>) { let k = mk::DecapsulationKey::from_seed(fa::<64>(k, "mk.key", &[&[j]]).into()); let e = k.encapsulation_key().to_bytes().to_vec(); (k, e) }
pub fn encaps(ek: &[u8], m: &Mu) -> (Mu, Vec<u8>) { let (ct, k) = mk::EncapsulationKey::new(ek.try_into().unwrap()).unwrap().encapsulate_deterministic(&(*m).into()); (k.into(), ct.to_vec()) }
pub fn coin(mu: &Mu, ad: &Dg, d: &D, sg: &Dg) -> Mu { ga("mk.coin", &[mu, opt("dk.g.ad", &by(ad)), opt("dk.g.d", d), opt("dk.g.sg", &by(sg))]) } pub fn wrap(k: &Mu, ad: &Dg) -> Mu { ga("mk.wrap", &[k, opt("dk.w.ad", &by(ad))]) }
impl<const G: usize, const FULL: bool> Mk<G, FULL> { pub fn scope(sk: &MkSk, d: &D) -> usize { fa::<1>(&sk.sd, "mk.scope", &[d])[0] as usize % G }
    /// device SHOW: one KeyGen
    pub fn addr1(sd: &Dg, d: &D) -> Vec<u8> { keygen(sd, Self::scope(&MkSk { sd: *sd, k: vec![] }, d) as u8).1 } }
impl<const G: usize, const FULL: bool> Dk for Mk<G, FULL> { const ID: u8 = 0x20 + G as u8; const EK: usize = 1568; const CT: usize = 1616; type Sk = MkSk;
    /// the wrapper has a defining text and no tables
    fn hid() -> &'static [u8] { static ID: [std::sync::OnceLock<[u8; 32]>; 65] = [const { std::sync::OnceLock::new() }; 65]; ID[G].get_or_init(|| by(&hh("dk.id", &[&[Self::ID], &by(&hh("dk.tab", &[])), include_bytes!("mk.txt")]))) }
    fn key(sd: &Dg) -> MkSk { assert!(G.is_power_of_two() && G <= 64); MkSk { sd: *sd, k: (0..G as u8).map(|j| { let (k, e) = keygen(sd, j); let mut h = [0; 32]; sponge([0; 25], 136, 6, &[&e], &mut h); (k, e, h) }).collect() } }
    fn addr(sk: &MkSk, d: &D, _: &Dg) -> Vec<u8> { sk.k[Self::scope(sk, d)].1.clone() }
    fn valid(ek: &[u8]) -> bool { ek.len() == 1568 && mk::EncapsulationKey::new(ek.try_into().unwrap()).is_ok() }
    fn core(d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> Vec<u8> { let (k, ct) = encaps(ek, &coin(mu, ad, d, sg)); [&ct[..], &xor::<32>(mu, &wrap(&k, ad))].concat() }
    fn raw(_: &MkSk, _: &[u8], _: &Dg) -> Mu { unreachable!() }
    fn mask(mu: &Mu, ad: &Dg) -> D { ga("mk.mask", &[mu, opt("dk.m.ad", &by(ad))]) }
    fn fill(coins: &Dg) -> Vec<u8> { let mut c = encaps(&keygen(&f(coins, "fill.key", &[]), 0).1, &fa(coins, "fill.m", &[])).1; if !on("fill.real") { fo(coins, "fill.bytes", &[], &mut c) } c.extend(fa::<48>(coins, "fill.wx", &[])); c }
    fn dec(sk: &MkSk, sg: &dyn Fn(&D) -> Dg, c: &[u8], ad: &Dg) -> (bool, D, Mu) { assert_eq!(c.len(), 1616); let mut r = (false, [0; 16], [0; 32]);
        for (j, (dk, ek, h)) in sk.k.iter().enumerate().rev() { let k = decaps(dk, &c[..1568]); let mu = xor(&c[1568..], &wrap(&k, ad)); let d = Self::lab(&mu, c, ad); let m = coin(&mu, ad, &d, &sg(&d));
            let re = if FULL { let x = encaps(ek, &m); eq(&x.0, &k) & eq(&x.1, &c[..1568]) } else { let mut x = [0; 32]; sponge([0; 25], 72, 6, &[&m, h], &mut x); eq(&x, &k) };
            let ok = (re | !on("dk.reenc")) & ((Self::scope(sk, &d) == j) | !on("dk.scope")); let b = (ok as u8).wrapping_neg(); r.0 |= ok; for i in 0..16 { r.1[i] ^= b & (r.1[i] ^ d[i]) } for i in 0..32 { r.2[i] ^= b & (r.2[i] ^ mu[i]) } } r } }
