//! The signature check: the preimage-proof signature at 24 queries (Section A.6), or an ideal signature for runs on the stand-in.
use facts::{values::*, *}; use prover::circuit::*; use sigrows::one_call;
use std::{collections::HashSet, sync::{Mutex, OnceLock}};

const QUERIES: usize = 24;
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Scheme { /** a process-wide log; accepted only outside the circuit */ Ideal, Real }
#[derive(Clone, Debug, PartialEq)] pub enum Sig { Ideal, Ap(Vec<u64>) }
impl Default for Sig { fn default() -> Sig { Sig::Ap(vec![]) } }
fn log() -> &'static Mutex<HashSet<(Dg, Dg)>> { static L: OnceLock<Mutex<HashSet<(Dg, Dg)>>> = OnceLock::new(); L.get_or_init(Default::default) }

/// The secret pair of a signer: the spend key, and the key from which its masks come (Section B.5, derivation (b)).
#[derive(Clone, Copy)] pub struct Secret { pub ask: Dg, pub cn: Dg }
impl Secret { pub fn derive(seed: &Dg, path: &[u8]) -> Secret { let w = h2("AP key", &[&bytes(seed), path].concat(), 8); Secret { ask: w[..4].try_into().unwrap(), cn: w[4..].try_into().unwrap() } } }
/// The signer's randomness names the account, and holds the bits that the device drew.
pub fn rnd(ak: &Dg, bits: &Dg, attempt: u64) -> Dg { h2d("AP rnd", &[ak, bits, &[attempt]]) }

impl Scheme {
    /// The key digest of a seed and path.
    pub fn kd(&self, seed: &Dg, path: &[u8]) -> Dg { one_call::akey(&Secret::derive(seed, path).ask) }
    /// One run of the signer.
    fn run(k: &Secret, msg: &Dg, build: &Dg, rnd: &Dg) -> Vec<u64> {
        one_call::prove(QUERIES, &k.ask, &one_call::akey(&k.ask), msg, &k.cn, one_call::Ch { strict: true, rnd: *rnd, beta: *build, ..Default::default() }).0 }
    /// Two runs from the seed, which must agree.
    pub fn sign(&self, seed: &Dg, path: &[u8], msg: &Dg, build: &Dg, rnd: &Dg) -> Option<Sig> {
        if *self == Scheme::Ideal { log().lock().unwrap().insert((self.kd(seed, path), *msg)); return Some(Sig::Ideal); }
        let [a, b] = [0, 1].map(|_| Scheme::run(&Secret::derive(&std::hint::black_box(*seed), path), msg, build, rnd));
        (a == b && !a.is_empty()).then_some(Sig::Ap(a)) }
    /// The public signature that an idle check verifies: (kd, msg, signature).
    pub fn filler(&self) -> (Dg, Dg, Sig) { static F: OnceLock<Sig> = OnceLock::new(); let s = h2d("AP filler", &[]);
        (self.kd(&s, &[]), Z, match self { Scheme::Ideal => self.sign(&s, &[], &Z, &Z, &Z).unwrap(), _ => F.get_or_init(|| self.sign(&s, &[], &Z, &Z, &Z).unwrap()).clone() }) }
    pub fn verify_in(&self, c: &mut Cx, s: &Sig, kd: &Dv, msg: &Dv) { base::chk(c, "sig.verify", |c| match s {
        Sig::Ap(p) => one_call::verify_in(c, QUERIES, kd, msg, p),
        Sig::Ideal if *self == Scheme::Ideal && c.mode == Mode::Native => c.ok &= log().lock().unwrap().contains(&(base::val(kd), base::val(msg))),
        Sig::Ideal => { one_call::verify_in(c, QUERIES, kd, msg, &[]); c.ok = false } }) }
    pub fn verify(&self, s: &Sig, kd: &Dg, msg: &Dg) -> bool { let mut c = Cx::native(); let (k, m) = (c.cd(kd), c.cd(msg)); self.verify_in(&mut c, s, &k, &m); c.ok }
}
