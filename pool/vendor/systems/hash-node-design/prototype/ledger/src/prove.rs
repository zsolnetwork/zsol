//! From an approved plan to a version: the history of old notes (Section A.8), Prove (Section A.9.4) and joint payments (Section A.7).
use crate::{chain::*, keys::*, pool::Version, wallet::*, *};
use circuits::{sync::{cache::{self, Cache, Paths}, service, sieve::Reader}, wallet::{build::Seat, flows::{Approval, Held, Prover}, open::{self, Draw, Item}}};
use delivery::{hash::*, Dk};
use facts::{epoch::{Birth, Closed, Exclusion, Ring}, values::{self as v, Anchor, Path}};

/// What a prover reads from the chain at the anchor after block h. Notes of epochs below old are spent through their NOTE facts.
pub struct View<'a> { pub c: &'a Chain, pub h: i64, pub old: u64, ring: Ring }
impl<'a> View<'a> { pub fn new(c: &'a Chain, h: i64, old: u64) -> View<'a> { View { c, h, old, ring: c.ring_at(h) } }
    pub fn draw(&self, tx: &crate::body::Tx) -> Draw<'_> { Draw { chain: self, x: tx.mt.x as u64, fee: tx.mt.fee, rung: self.c.rules.rung(tx) } } }
impl open::Chain for View<'_> {
    fn anchor(&self) -> Anchor { *self.c.anchor(self.h) }
    fn ring(&self, old: &Dg) -> Option<Path> { self.ring.find(old) }
    fn member(&self, cm: &Dg, e0: u64) -> Option<Path> { if e0 < self.old { None } else { self.c.path_at(e0, cm, self.h) } }
}

/// A host's exclusion paths and cache. All of it can be lost.
pub struct History { pub paths: Paths, pub cache: Cache, fixed: Option<cache::Held>, pages: usize, /** mode C: a service answers lists of nullifiers; otherwise the host sieves the values itself */ pub served: Option<Service> }
/// A service's paths for lists that start at an epoch.
pub type Service = fn(&[Closed], u64, &[Vec<Dg>]) -> Vec<Vec<Option<Exclusion>>>;
impl History {
    pub fn new(p: &Params, pages: usize) -> History { History { paths: Paths::new(p, 0, Z), cache: Cache::new(pages, true, 0), fixed: None, pages, served: None } }
    /// The epoch at which the cache has settled.
    pub fn settled(&self) -> u64 { self.cache.settled }
    /// Read every epoch tree whose time has come, for the live notes, and prove what is due.
    pub fn session<K: Dk>(&mut self, pv: &mut cache::Prover, c: &Chain, w: &Wallet<K>) -> Res<()> { let r = &c.rules;
        if self.paths.end > 0 && c.closed.get(self.paths.end as usize - 1).map(|e| e.t) != Some(self.paths.before(self.paths.end)) { *self = History { served: self.served, ..History::new(&r.p, self.pages) }; }
        while r.rd(self.paths.end) <= c.tip() { let (j, e) = (self.paths.end, &c.closed[self.paths.end as usize]);
            // a service is shown no note whose spend is final
            let live = |n: &Owned| self.served.is_none() || n.spent.is_none_or(|h| (h + r.fin) as i64 > c.tip()); for n in w.notes.iter().filter(|n| !live(n)) { self.paths.spent(&n.lambda); }
            let (new, watched): (Vec<&Owned>, Vec<(Dg, Dg)>) = (w.notes.iter().filter(|n| n.e0 == j && n.note.v > r.b_min && live(n)).collect(), self.paths.notes.iter().map(|(l, n)| (*l, n.nf(j))).collect());
            let (gaps, births) = if let Some(answer) = self.served { let notes: Vec<(Dg, Dg)> = self.paths.notes.iter().map(|(l, n)| (*l, n.k)).chain(new.iter().map(|n| (n.lambda, n.k))).collect();
                    let l = service::request(&r.p, &w.accts[0].keys.vs, c.next(), &notes, j, j + 1); let a = answer(&c.closed, j, &l); must!("history.verdict", service::verdict(&r.p, &l, &a, &[e.prev, e.t]));
                    let gaps: Vec<(Dg, Option<Exclusion>)> = l.iter().zip(a).map(|(x, mut g)| (x[0], g.pop().flatten())).collect();
                    // the gap of a new note comes from the service, and the rest of its evidence from the wallet's own scan and the served lists
                    let births = new.iter().map(|n| { let nf = v::nf(&n.lambda, &n.k, j); (n.cm, (|| Some(Birth { gap: gaps.iter().find(|g| g.0 == nf)?.1.clone()?, ..e.birth(&r.p, &n.cm, &nf, true)? }))()) }).collect(); (gaps, births) }
                else { let mut rd = Reader::new(&r.p, r.sw, 16 * self.pages, w.accts[0].hedge); for x in &watched { rd.watch(x.1); }
                    for (slot, vals) in &e.r.blocks { rd.feed(*slot, vals, &new.iter().filter_map(|n| Some((vals.iter().position(|x| *x == n.cm)?, v::nf(&n.lambda, &n.k, j)))).collect::<Vec<_>>()); }
                    rd.close(&e.lists(), &e.prev, &e.t).ok_or("history.lists")? };
            let held: Vec<_> = watched.iter().map(|x| (x.0, gaps.iter().find(|g| g.0 == x.1).and_then(|g| g.1.clone()))).collect(); for x in held.iter().filter(|x| x.1.is_none()) { self.paths.spent(&x.0); }
            let born = new.iter().filter_map(|n| Some(cache::Note { cm: n.cm, e0: j, k: n.k, value: n.note.v, position: n.height << 32 | n.cm[0] >> 32, birth: births.iter().find(|b| b.0 == n.cm)?.1.clone()?, paths: vec![] })).collect();
            if !self.paths.take(e.t, &held.into_iter().filter_map(|x| Some((x.0, x.1?))).collect(), born) { return Err("history.paths"); } }
        if self.cache.session(pv, &self.paths) { Ok(()) } else { Err("history.session") } }
    /// Ready: the NOTE facts of the old inputs among these items, under a hiding step.
    pub fn ready(&mut self, sync: &mut cache::Prover, pv: &Prover, items: &[Item]) -> Res<Option<Held>> {
        let old: Vec<Dg> = items.iter().filter_map(|i| match i { Item::Spend(s) if s.note.e0 < self.settled() => Some(s.note.lambda()), _ => None }).collect(); if old.is_empty() { return Ok(None); }
        if self.fixed.is_none() { self.fixed = sync.fixed(); } let (h, _) = self.cache.ready(sync, &self.paths, self.fixed.as_ref().ok_or("history.fixed")?, &old).ok_or("history.ready")?;
        pv.pick(&Held { obj: (*h.obj).clone(), tree: h.tree }, &[], Some(pv.ranks.notes)).map(Some).ok_or("history.pick") }
}

/// The approvals of a plan, by mask, and the transparent signatures.
#[derive(Clone, Default)] pub struct Approved { pub masks: Vec<Approval>, pub auth: Vec<Dg>, /** message, key and signature of each ML-DSA signer */ pub ml: Vec<(Dg, Vec<u8>, Vec<u8>)> }
/// The tests that Prove makes first; it returns the anchor height and expiry that it draws.
pub fn draw(c: &Chain, p: &Plan) -> Res<(i64, u64)> { let h = c.rules.default_anchor(c.tip()); let x = c.rules.default_x(h);
    must!("prove.block", p.h <= h && c.hash(p.h) == p.block); must!("prove.deadline", x <= p.terms.dl); must!("prove.spent", !c.conflicts(&p.version(&c.rules.p, x, 0, &[]))); must!("prove.coin", c.spent_coins(&p.tx).is_ok()); Ok((h, x)) }
/// A first release leaves room for one renewal (Section A.9.3).
pub fn first(c: &Chain, p: &Plan, x: u64) -> Res<()> { must!("prove.first", x + c.rules.step <= p.terms.dl); Ok(()) }
pub fn release(tx: crate::body::Tx, h: i64, o: &Held) -> Version { Version { tx, h, object: o.obj.encode() } }

/// The pads of a joint payment. Each ordered pair of parties shares a key through the KEM, under a session key of the receiver and a label that binds M and both indices.
pub fn seats<K: Dk>(shared: &Dg, session: &[Dg]) -> Vec<Seat> { let keys: Vec<Inc<K>> = session.iter().map(|s| Ivk { ver: 1, ow: Z, iv: *s }.expand()).collect(); let n = keys.len();
    let half = |p: usize, q: usize| { let (a, ad) = (keys[q].address(&[0; 16]), hh("edge", &[&by(shared), &[p as u8, q as u8]])); let mu = K::seed(fa(&session[p], "edge.mu", &[&by(&ad)]));
        let (ok, _, got) = K::dec(&keys[q].sk, &|d| keys[q].sg(d), &K::enc(&a.dv, &a.sg, &a.ek, &mu, &ad), &ad); assert!(ok && got == mu); f(&dg(&mu), "edge.key", &[&by(shared), &[p.min(q) as u8, p.max(q) as u8]]) };
    let mut s: Vec<Seat> = (0..n).map(|p| Seat { p, edges: vec![] }).collect();
    for p in 0..n { for q in p + 1..n { let (u, m) = v::ex("edge", &v::xor(&half(p, q), &half(q, p))); s[p].edges.push((q, u, m)); s[q].edges.push((p, u, m)); } } s }
