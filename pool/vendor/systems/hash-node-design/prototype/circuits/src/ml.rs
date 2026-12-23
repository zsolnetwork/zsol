//! The ML-DSA circuits (Sections A.6, BM.1 and BM.2): ml checks one signature in the region of shape M, and mlw hides it.
use crate::{registry::*, wallet::flows::{Held, Prover}};
use facts::{gadgets::*, tree::Tree, values::{self, fact_sig, h2d}, *}; use prover::{circuit::*, region::Region};
use rows::{native::{self, S87}, stock, Gad, RHO0}; use std::{any::Any, sync::{Arc, OnceLock}}; use step::{Entry, Registry};

#[derive(Clone, Copy, PartialEq, Debug)] pub enum Class { /** standard keys */ F, /** one matrix seed for all keys */ S }
/// The input words of the region.
#[derive(Clone, Default)] pub struct MlWit(pub Arc<Vec<u64>>);
impl Class {
    pub fn alg(self) -> u64 { [values::ALG_ML_F, values::ALG_ML_S][self as usize] }
    pub fn shape(self) -> &'static str { ["12,52,1,0,0,1,352,6,12,54,17,5,9,28,14/38,763,4@8", "12,52,1,0,0,1,512,6,11,59,18,4,9,27,17/59,718,4@8"][self as usize] }
    /// Names the matrix seed, the context and the layout of the key words.
    pub fn text(self) -> Dg { words([b"ML-DSA-87 F rho:key ctx:pqsig0 1", b"ML-DSA-87 S rho:RH0 ctx:pqsig0 1"][self as usize])[..].try_into().unwrap() }
    fn place(self, shape: &str) -> Gad { let mut g = Gad::new(S87, [6, 5][self as usize], false); g.r.place(&Shape::parse(shape)); g }
    fn gadget(self) -> &'static Gad { static G: [OnceLock<Gad>; 2] = [const { OnceLock::new() }; 2]; G[self as usize].get_or_init(|| self.place(self.shape())) }
    /// None for a key of another length or, in class S, with another matrix seed.
    pub fn kd(self, pk: &[u8]) -> Option<Dg> { (pk.len() == 2592 && base::need("ml.seed", self == Class::F || pk[..32] == RHO0)).then(|| values::kh("mlk", &[&[self.alg()], &self.text(), &self.gadget().key_words(&native::key(&S87, pk))])) }
    pub fn keys(self, seed: &Dg, path: &[u64]) -> Key { let xi = bytes(&h2d("ML xi", &[seed, path, &self.text()])).try_into().unwrap();
        let (pk, sk) = if self == Class::S { native::keygen(&S87, &xi, Some(&RHO0)) } else { stock::keygen(&S87, &xi) }; Key { kd: self.kd(&pk).unwrap(), pk, sk, coin: h2d("ML coin", &[seed, path, &self.text()]) } }
    /// None unless Verify accepts and SampleInBall stays within one block.
    pub fn witness(self, pk: &[u8], msg: &Dg, sig: &[u8]) -> Option<MlWit> { (pk.len() == 2592 && sig.len() == S87.siglen() && stock::verify(&S87, pk, &rows::ctx(0), &bytes(msg), sig) && !long(sig)).then_some(())?; self.unchecked(pk, msg, sig, 0) }
    /// The same words with no test of validity.
    pub fn unchecked(self, pk: &[u8], msg: &Dg, sig: &[u8], context: u8) -> Option<MlWit> { let (g, k) = (self.gadget(), native::key(&S87, pk)); let mut w = g.blank(); w[g.usew() as usize] = rows::ctx_lane(context); g.put_key(&mut w, &k);
        Some(MlWit(Arc::new(g.wit(&w, &k, msg, &native::sig_decode(&S87, sig)?)?))) }
    /// The check on the region's words; returns (kd, msg).
    pub fn check(self, c: &mut Cx, r: &Arc<Region>, w: &MlWit) -> (Dv, Dv) { let g = self.gadget(); let own = if w.0.is_empty() { g.blank() } else { w.0.to_vec() };
        let was = c.ok; let v = c.region(r, &own); if !base::on("ml.region") { c.ok = was; } else if was && !c.ok { base::need("ml.region", false); }
        chk(c, "ml.context", |c| { let k = c.ck(rows::ctx_lane(0)); c.eqk(&v[g.usew() as usize], &k) });
        let head: Vec<Kv> = [&[self.alg()][..], &self.text()].concat().iter().map(|x| c.ck(*x)).collect(); let key: Vec<Kv> = g.hashed().iter().map(|i| v[*i as usize].clone()).collect();
        (kh(c, "mlk", &[W(&head), W(&key)]).1, dv(&v[g.msg as usize..])) }
    /// The wallet's circuits with ml and mlw, and the ranks that they move.
    pub fn registry(self, cf: &Config, shape: &'static str) -> Registry { let r = Arc::new(self.place(shape).r); let q = r.clone(); let mut t = table(cf, &[MLW]); let kids = t.iter().find(|e| e.id == PAY).unwrap().slots[0].ids.clone();
        let app = move |c: &mut Cx, k: &[Dv], w: Option<&dyn Any>| { let (kd, msg) = self.check(c, &q, &w.map_or_else(MlWit::default, |w| w.downcast_ref::<MlWit>().unwrap().clone())); let h = c.ck(7 + (self.alg() << 8));
            let s = kh(c, "st", &[W(&[h]), W(&kd), W(&msg)]).1; sn(c, &k[0], &s) };
        let mut e = Entry::new(ML, "ml", shape, (56, 184), &kids, 1, 4, app); e.region = Some(r); t.push(e);
        t.push(Entry::new(MLW, "mlw", cf.shapes.c, (56, 184), &[ML], 1, 4, |_: &mut Cx, k: &[Dv], _: Option<&dyn Any>| k[0].clone()));
        for e in &mut t { let up = |r: u64| if r >= 168 { r + SHIFT } else { r }; e.band = (up(e.band.0), up(e.band.1)); }
        from_table(cf, t) }
}
/// Ranks from 168 up rise by this much.
pub const SHIFT: u64 = 26;
/// SampleInBall reads past one block of output.
pub fn long(sig: &[u8]) -> bool { native::ball(S87.tau, &native::h(&sig[..S87.ct], 136)).is_none() }
pub struct Key { pub pk: Vec<u8>, sk: Vec<u8>, pub kd: Dg, coin: Dg }
impl Key {
    /// Hedged signing in pure mode. It verifies before release, and signs again if the circuit has no witness.
    pub fn sign(&self, build: &Dg, ak: &Dg, msg: &Dg, fresh: &Dg, own: &Dg) -> Option<Vec<u8>> { self.sign_in(0, build, ak, msg, fresh, own) }
    pub fn sign_in(&self, context: u8, build: &Dg, ak: &Dg, msg: &Dg, fresh: &Dg, own: &Dg) -> Option<Vec<u8>> { let (m, x) = (bytes(msg), rows::ctx(context));
        (0..8).map(|j| stock::sign(&S87, &self.sk, &bytes(&h2d("ML rnd", &[&self.coin, build, &self.kd, ak, msg, fresh, own, &[j]])).try_into().unwrap(), &x, &m)).find(|s| !long(s)).filter(|s| stock::verify(&S87, &self.pk, &x, &m, s)) }
}
/// Turn a signature into a SIG fact above the child: ml, then mlw.
pub fn absorb(pv: &Prover, class: Class, child: &Held, pk: &[u8], msg: &Dg, sig: &[u8]) -> Option<Held> { let t = Tree::sn(child.tree.clone(), Tree::leaf(fact_sig(class.alg(), &class.kd(pk)?, msg)));
    pv.step(MLW, None, &[&pv.step(ML, None, &[child], &class.witness(pk, msg, sig)?, t.clone())?], &(), t) }
