//! Transactions, their identifiers and their facts (Section A.3). The transparent pool is a stub with an ideal signature.
use crate::{notes::*, *};
use delivery::hash::{by, dg};
use facts::values as v;

/// An output of the transparent pool, named by its transaction and index.
pub type Coin = (Dg, u8);
/// The transparent items X: inputs, outputs (script, value), lock time and expiry.
#[derive(Clone, Debug, Default, PartialEq)] pub struct X { pub ins: Vec<Coin>, pub outs: Vec<(Dg, u64)>, pub lock: u32, pub expiry: u32 }
impl X { pub fn encode(&self) -> Vec<u8> { let mut o = vec![self.ins.len() as u8]; for i in &self.ins { o.extend(by(&i.0)); o.push(i.1); }
        o.push(self.outs.len() as u8); for x in &self.outs { o.extend(by(&x.0)); o.extend(x.1.to_le_bytes()); } o.extend(self.lock.to_le_bytes()); o.extend(self.expiry.to_le_bytes()); o }
    /// The counts take one byte each.
    pub fn fits(&self) -> bool { self.ins.len() < 256 && self.outs.len() < 256 }
    /// units nX of the fixed fee
    pub fn units(&self) -> u64 { (self.ins.len() + self.outs.len()) as u64 } }
#[derive(Clone, Debug, PartialEq)] pub struct Slot { pub ho: u64, pub pay: PayHalf }
pub fn own_half(ho: u64) -> Dg { b2("HN slot own", &ho.to_le_bytes()) }
pub fn slot_digest(own: &Dg, pay: &Dg) -> Dg { b2("HN slot", &[by(own), by(pay)].concat()) }
/// The mutable part, in which the versions of a payment differ.
#[derive(Clone, Debug, Default, PartialEq)] pub struct Mutable { pub pairs: Vec<[Dg; 2]>, pub fee: u64, pub cm_f: Dg, pub x: u32 }
impl Mutable { pub fn encode(&self) -> Vec<u8> { let mut o = Vec::with_capacity(64 * self.pairs.len() + 44); for p in &self.pairs { o.extend(by(&p[0])); o.extend(by(&p[1])); }
    o.extend(self.fee.to_le_bytes()); o.extend(by(&self.cm_f)); o.extend(self.x.to_le_bytes()); o } }
/// A transaction. With no cells, l and slots are empty and there is no shielded part.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Tx { pub branch: u32, pub x: X, pub vbal: i64, pub l: Vec<Dg>, pub slots: Vec<Slot>, pub mt: Mutable, /** one signature per transparent input */ pub auth: Vec<Dg> }

/// The digest of the effecting data, from what a device reads: X, vbal, L and the digests of the slots.
pub fn effecting(branch: u32, x: &X, vbal: i64, l: &[Dg], slots: &[Dg]) -> Vec<u8> {
    let core = b2("HN core", &[&vbal.to_le_bytes()[..], &[(l.len() / 4) as u8], &bytes(&l.concat())].concat());
    [&branch.to_le_bytes()[..], &by(&b2("HN transparent", &x.encode())), &by(&core), &by(&b2("HN slots", &bytes(&slots.concat())))].concat() }
pub fn txid_of(e: &[u8]) -> Dg { b2("HN txid", e) }
/// The sighash also covers the script and amount of every coin spent.
pub fn sighash_of(e: &[u8], spent: &[(Dg, u64)]) -> Dg { let s: Vec<u64> = spent.iter().flat_map(|c| [&c.0[..], &[c.1]].concat()).collect();
    b2("HN sighash", &[e, &by(&b2("HN spent", if s.is_empty() || on("m.amounts") { &s } else { &[][..] }.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().as_slice()))].concat()) }

struct Rd<'a>(&'a [u8]);
impl<'a> Rd<'a> { fn n(&mut self, n: usize) -> Res<&'a [u8]> { if self.0.len() < n { return Err("K1.short"); } let (a, b) = self.0.split_at(n); self.0 = b; Ok(a) }
    fn d(&mut self) -> Res<Dg> { Ok(dg(self.n(32)?)) } fn u(&mut self) -> Res<u64> { Ok(u64::from_le_bytes(self.n(8)?.try_into().unwrap())) }
    fn w(&mut self) -> Res<u32> { Ok(u32::from_le_bytes(self.n(4)?.try_into().unwrap())) } fn b(&mut self) -> Res<usize> { Ok(self.n(1)?[0] as usize) } }
impl Tx {
    pub fn cells(&self) -> usize { self.l.len() / 4 }
    /// The shielded part: effecting core, delivery slots, mutable part.
    pub fn body(&self) -> Vec<u8> { let mut o = self.vbal.to_le_bytes().to_vec(); o.push(self.cells() as u8); o.extend(bytes(&self.l.concat()));
        for s in &self.slots { o.extend(s.ho.to_le_bytes()); o.extend(s.pay.hp.to_le_bytes()); o.extend(&s.pay.ct); o.extend(s.pay.out); o.extend(s.pay.mem); }
        o.extend(self.mt.encode()); o }
    /// Branch, X, its signatures, a flag for the shielded part, and the body.
    pub fn encode(&self) -> Vec<u8> { let mut o = self.branch.to_le_bytes().to_vec(); o.extend(self.x.encode()); o.extend(bytes(&self.auth.concat()));
        o.push(!self.l.is_empty() as u8); if !self.l.is_empty() { o.extend(self.body()); } o }
    /// ct: the length of the branch's ciphertexts
    pub fn parse(b: &[u8], ct: usize) -> Res<Tx> { let r = &mut Rd(b); let mut t = Tx { branch: r.w()?, ..Default::default() };
        for _ in 0..r.b()? { t.x.ins.push((r.d()?, r.b()? as u8)); } for _ in 0..r.b()? { t.x.outs.push((r.d()?, r.u()?)); } (t.x.lock, t.x.expiry) = (r.w()?, r.w()?);
        for _ in 0..t.x.ins.len() { t.auth.push(r.d()?); }
        if r.b()? > 0 { t.vbal = r.u()? as i64; let c = r.b()?; if c == 0 { return Err("K1.cells"); } for _ in 0..4 * c { t.l.push(r.d()?); }
            for _ in 0..c { t.slots.push(Slot { ho: r.u()?, pay: PayHalf { hp: r.u()?, ct: r.n(ct)?.to_vec(), out: r.n(48)?.try_into().unwrap(), mem: r.n(528)?.try_into().unwrap() } }); }
            for _ in 0..4 * c - 1 { t.mt.pairs.push([r.d()?, r.d()?]); } (t.mt.fee, t.mt.cm_f, t.mt.x) = (r.u()?, r.d()?, r.w()?); }
        must!("K1.canonical", t.encode() == b); Ok(t) }
    pub fn ct_digests(&self) -> Vec<Dg> { self.slots.iter().map(|s| s.pay.ct_digest()).collect() }
    pub fn effecting_with(&self, ct: &[Dg]) -> Vec<u8> { effecting(self.branch, &self.x, self.vbal, &self.l, &self.slots.iter().zip(ct).map(|(s, d)| slot_digest(&own_half(s.ho), &s.pay.digest_with(d))).collect::<Vec<_>>()) }
    pub fn effecting(&self) -> Vec<u8> { self.effecting_with(&self.ct_digests()) }
    pub fn txid(&self) -> Dg { txid_of(&self.effecting()) }
    pub fn vid(&self, txid: &Dg) -> Dg { b2("HN vid", &[&by(txid)[..], &self.mt.encode()].concat()) }
    pub fn wtxid(&self, txid: &Dg) -> [Dg; 2] { [*txid, b2("HN wtxid", &[self.mt.encode(), bytes(&self.auth.concat())].concat())] }
    /// The facts of all positions, f last.
    pub fn facts(&self) -> Vec<Dg> { let (x, u) = (self.mt.x as u64, self.l.len() - 1);
        let mut f: Vec<Dg> = self.mt.pairs.iter().zip(&self.l).map(|(p, a)| v::fact_d(x, a, &p[0], &p[1])).collect(); f.push(v::fact_f(x, self.mt.fee, &self.l[u], &self.mt.cm_f)); f }
    pub fn bundle(&self, m: &Dg) -> Dg { v::fact_b(self.l.len() as u64, self.vbal as u64, m, &v::list_digest(&self.l)) }
    /// The version digest, for the sighash m.
    pub fn vd(&self, m: &Dg) -> Dg { v::version_digest(&self.facts(), &self.bundle(m)) }
    pub fn tachygrams(&self) -> impl Iterator<Item = &Dg> { self.mt.pairs.iter().flatten().chain((!self.l.is_empty()).then_some(&self.mt.cm_f)) }
}

/// The ideal signature of the transparent pool: a script is a digest of the secret, and signatures are logged.
pub mod ideal { use super::*; use std::{collections::HashSet, sync::Mutex};
    static LOG: Mutex<Option<HashSet<(Dg, Dg, Dg)>>> = Mutex::new(None);
    pub fn script(sk: &Dg) -> Dg { b2("HN script", &by(sk)) }
    pub fn sign(sk: &Dg, m: &Dg) -> Dg { let s = b2("HN ideal sig", &[by(sk), by(m)].concat()); LOG.lock().unwrap().get_or_insert_with(Default::default).insert((script(sk), *m, s)); s }
    pub fn verify(script: &Dg, m: &Dg, s: &Dg) -> bool { LOG.lock().unwrap().as_ref().is_some_and(|l| l.contains(&(*script, *m, *s))) } }
