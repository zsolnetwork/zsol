//! The relay pool and the planner (Sections A.10 and BA.4). Each version enters alone with its own object; aggregates are a cache.
use crate::{body::*, chain::*, *};
use circuits::{registry::*, tower::*};
use delivery::hash::by;
use facts::{tree::Tree, values as v};
use std::collections::{BTreeMap, HashMap, HashSet};
use step::Registry;

#[derive(Clone, Debug)] pub struct Version { pub tx: Tx, pub h: i64, pub object: Vec<u8> }
/// vids are sorted; the live versions fill, in txid order, the positions that are not cuts.
#[derive(Clone, Debug)] pub struct Aggregate { pub vids: Vec<Dg>, pub cuts: Vec<(u32, Dg)>, pub h: i64, pub object: Vec<u8> }
impl Aggregate { /// bytes that the cuts take
    pub fn cut_bytes(&self) -> usize { 4 + 36 * self.cuts.len() } }
#[derive(Clone)] pub struct Pooled { pub v: Version, pub txid: Dg, pub piece: Piece, pub pays: u64 }
/// shown is the version without its delivery slots.
#[derive(Clone)] struct Record { txid: Dg, rung: u64, x: u64, keys: Vec<Dg>, shown: Tx }
/// A held aggregate: its leaves in order, with the vid of each live one.
#[derive(Clone)] pub struct Held { pub piece: Piece, pub h: i64, pub list: Vec<(Dg, Option<Dg>)> }
#[derive(Clone, Default)]
pub struct Pool { pub versions: BTreeMap<Dg, Pooled>, records: BTreeMap<Dg, Record>, pub aggregates: BTreeMap<Dg, Held>, failed: HashSet<Dg>, /** bytes of bodies and objects; 0 for no limit */ pub room: usize,
    /** calls of Check so far */ pub checks: usize }
fn keys(tx: &Tx) -> Vec<Dg> { tx.tachygrams().copied().chain(tx.l.last().copied()).chain(tx.x.ins.iter().map(|c| b2("HN coin", &[&by(&c.0)[..], &[c.1]].concat()))).collect() }

impl Pool {
    fn bytes(&self) -> usize { self.versions.values().map(|p| p.v.tx.body().len() + p.v.object.len()).sum() }
    /// Admit a version. returning: it comes back after a reorganization.
    pub fn admit(&mut self, reg: &Registry, c: &Chain, m: Version, returning: bool) -> Res<Dg> { let (r, tx, x, tip) = (&c.rules, &m.tx, m.tx.mt.x as u64, c.tip());
        if tx.cells() == 0 || m.h > tip || m.h < -r.grid || m.object.len() < 3 { return Err("relay.form"); }
        let rung = r.rung(tx); must!("relay.id", m.object[0] as usize == PAY); must!("relay.rank", u16::from_le_bytes([m.object[1], m.object[2]]) as u64 == version_rank(rung) + r.shift);
        must!("relay.grid", m.h % r.grid == 0); must!("relay.default", x == r.default_x(m.h));
        let k = c.check_tx(tx)?; must!("relay.K4", !c.conflicts(tx)); must!("relay.fee", k.phi >= r.phi0(tx.cells(), &tx.x));
        let own: Vec<&Dg> = tx.tachygrams().collect(); must!("relay.K4.self", (1..own.len()).all(|i| !own[..i].contains(&own[i])));
        if !returning { must!("relay.deep", m.h <= tip + 1 - r.lag); must!("relay.remain", x as i64 - tip >= r.remain[0] as i64); }
        let (vid, ks) = (tx.vid(&k.txid), keys(tx)); if self.versions.contains_key(&vid) { return Ok(vid); }
        let left = |o: &Record| (o.x as i64 - tip) as u64; let mut displaced = vec![];
        for (id, o) in self.records.iter().filter(|o| o.1.x as i64 > tip && o.1.keys.iter().any(|q| ks.contains(q))) {
            if *id == vid { must!("relay.evicted", returning || self.room == 0 || self.bytes() + tx.body().len() + m.object.len() <= self.room); continue; }
            let same = o.txid == k.txid; let higher = same && rung > o.rung && x >= o.x;
            let later = x > o.x && left(o) < r.remain[1 + !same as usize] && (rung >= o.rung || !self.versions.contains_key(id) || !on("relay.rung"));
            must!("relay.yield", higher || later); displaced.push(*id); }
        let (vd, anc) = (tx.vd(&k.m), c.anchor(m.h).digest()); let obj = reg.decode(&m.object, &v::at(&vd, &anc)).ok_or("relay.object")?; self.checks += 1; must!("relay.check", reg.check(&obj));
        for id in displaced { self.versions.remove(&id); }
        self.records.insert(vid, Record { txid: k.txid, rung, x, keys: ks, shown: Tx { slots: vec![], ..tx.clone() } }); let pays = k.phi + tx.mt.fee;
        self.versions.insert(vid, Pooled { v: m, txid: k.txid, piece: Piece { obj, tree: Tree::leaf(vd), anc }, pays }); Ok(vid) }
    /// Evict until the pool fits, drawing versions in proportion to bytes per fee.
    pub fn evict(&mut self, rng: &mut base::Rng) { while self.room > 0 && self.bytes() > self.room { let w: Vec<(Dg, f64)> = self.versions.iter().map(|(id, p)| (*id, (p.v.tx.body().len() + p.v.object.len()) as f64 / p.pays.max(1) as f64)).collect();
        let mut z = rng.below(1 << 32) as f64 / (1u64 << 32) as f64 * w.iter().map(|x| x.1).sum::<f64>(); let id = w.iter().find(|x| { z -= x.1; z < 0. }).unwrap_or(&w[0]).0; self.versions.remove(&id); } }
    /// After a new tip: drop what the chain has killed.
    pub fn sweep(&mut self, c: &Chain) { let dead: Vec<Dg> = self.versions.iter().filter(|p| c.check_tx(&p.1.v.tx).is_err() || c.conflicts(&p.1.v.tx) || p.1.v.h > c.tip() || c.anchor(p.1.v.h).digest() != p.1.piece.anc).map(|p| *p.0).collect();
        for id in dead { self.versions.remove(&id); self.records.remove(&id); } 
        self.records.retain(|_, o| o.x as i64 > c.tip() && !(on("relay.killed") && (c.conflicts(&o.shown) || c.spent_coins(&o.shown).is_err())));
        let live = &self.versions; self.aggregates.retain(|_, a| a.h <= c.tip() && c.anchor(a.h).digest() == a.piece.anc && a.list.iter().any(|x| x.1.is_some_and(|id| live.contains_key(&id)))); }

    /// The message for a held or newly made aggregate; versions that are not kept become cuts.
    pub fn message(a: &Held, keep: impl Fn(&Dg) -> bool) -> Aggregate { let (mut vids, mut cuts) = (vec![], vec![]);
        for (i, (vd, id)) in a.list.iter().enumerate() { match id { Some(id) if keep(id) => vids.push(*id), _ => cuts.push((i as u32, *vd)) } } vids.sort(); Aggregate { vids, cuts, h: a.h, object: a.piece.obj.encode() } }
    /// Take an aggregate, after restoring the cuts of pooled versions.
    pub fn pull(&mut self, reg: &Registry, c: &Chain, m: &Aggregate) -> Res<Dg> { let n = m.vids.len() + m.cuts.len();
        if n < 2 || n > 2048 || m.h > c.tip() || m.h < -c.rules.grid || m.object.len() < 3 || !m.cuts.windows(2).all(|w| w[0].0 < w[1].0) || m.cuts.last().is_some_and(|x| x.0 as usize >= n) { return Err("agg.form"); }
        must!("agg.sorted", m.vids.windows(2).all(|w| w[0] < w[1])); must!("agg.id", m.object[0] as usize == REL); must!("agg.rank", u16::from_le_bytes([m.object[1], m.object[2]]) as u64 == aggregate_rank(n) + c.rules.shift);
        let mut live = m.vids.iter().map(|id| self.versions.get(id).map(|p| (by(&p.txid), p.piece.tree.root, *id)).ok_or("agg.unknown")).collect::<Res<Vec<_>>>()?; live.sort(); let (mut live, mut cuts) = (live.into_iter(), m.cuts.iter().peekable());
        let pooled: HashMap<Dg, Dg> = self.versions.iter().map(|p| (p.1.piece.tree.root, *p.0)).collect();
        let list: Vec<(Dg, Option<Dg>)> = (0..n as u32).map(|i| match cuts.next_if(|x| x.0 == i) { Some(x) => (x.1, pooled.get(&x.1).copied().filter(|_| on("agg.restore"))), None => { let x = live.next().unwrap(); (x.1, Some(x.2)) } }).collect();
        // a restored cut may not repeat a version or stand out of order
        let order: Vec<[u8; 32]> = list.iter().filter_map(|x| Some(by(&self.versions[&x.1?].txid))).collect(); must!("agg.order", order.windows(2).all(|w| w[0] < w[1]));
        let (tree, anc) = (Tree::packed(&list.iter().map(|x| Tree::leaf(x.0)).collect::<Vec<_>>()), c.anchor(m.h).digest()); let root = v::at(&tree.root, &anc);
        let name = b2("HN name", &[&m.object[..3], &by(&root)].concat()); let count = |l: &[(Dg, Option<Dg>)]| l.iter().filter(|x| x.1.is_some()).count();
        if let Some(a) = self.aggregates.get_mut(&name).filter(|_| on("agg.name")) { if count(&list) > count(&a.list) { (a.list, a.piece.tree) = (list, tree); } return Ok(name); }
        must!("agg.half", 2 * count(&list) >= n); must!("agg.anchor", list.iter().filter_map(|x| x.1).all(|id| m.h + 255 >= self.versions[&id].v.tx.mt.x as i64));
        let covered: HashSet<Dg> = self.aggregates.values().filter(|a| grade(a.list.len()) >= grade(n)).flat_map(|a| a.list.iter().filter_map(|x| x.1)).collect();
        must!("agg.new", list.iter().filter(|x| x.1.is_some_and(|id| !covered.contains(&id))).count() >= c.rules.min_new);
        let key = b2("HN failed", &[&by(&name)[..], &n.to_le_bytes(), &m.object].concat()); must!("agg.failed", !self.failed.contains(&key));
        let obj = reg.decode(&m.object, &root).ok_or("agg.object")?; self.checks += 1; if !holds("agg.check", reg.check(&obj)) { self.failed.insert(key); return Err("agg.check"); }
        self.aggregates.insert(name, Held { piece: Piece { obj, tree, anc }, h: m.h, list }); Ok(name) }

    /// The planner: the aggregates to build on for the wanted versions, low ranks first. Up to four steps lead from an aggregate to shape D, whose rank must not exceed cap.
    pub fn plan(&self, c: &Chain, want: &[Dg], h: i64, cap: u64) -> Vec<&Held> { let mut left: HashSet<Dg> = want.iter().copied().collect(); let mut a: Vec<&Held> = self.aggregates.values().filter(|a| a.h <= h && a.h >= h - 256 && holds("plan.rank", a.piece.obj.rank + 4 <= cap + c.rules.shift)).collect();
        a.sort_by_key(|a| a.piece.obj.rank); a.retain(|a| { let new: Vec<Dg> = a.list.iter().filter_map(|x| x.1).filter(|id| left.contains(id)).collect();
            let take = holds("plan.new", new.len() >= c.rules.min_new) && holds("plan.half", 2 * new.len() >= a.list.len()); if take { for id in new { left.remove(&id); } } take }); a }
    /// An object of shape D over the versions, sorted by txid, at the anchor after block h. It falls back on the versions' own objects.
    pub fn descend(&self, t: &Tower, c: &Chain, vids: &[Dg], h: i64, cap: u64) -> Option<(Piece, Vec<Dg>)> { let mut v: Vec<(&Dg, &Pooled)> = vids.iter().map(|id| (id, &self.versions[id])).collect(); v.sort_by_key(|p| by(&p.1.txid));
        let ring = c.ring_at(h); let to = Target { anc: *c.anchor(h), ring: &|a| ring.find(a) }; let want: Vec<Dg> = v.iter().map(|p| p.1.piece.tree.root).collect();
        let plan = self.plan(c, vids, h, cap); let a: Vec<&Piece> = plan.iter().map(|a| &a.piece).collect(); let have: HashSet<Dg> = plan.iter().flat_map(|a| a.list.iter().map(|x| x.0)).collect();
        let all: Vec<&Piece> = v.iter().map(|p| &p.1.piece).collect(); let rest: Vec<&Piece> = all.iter().copied().filter(|p| !have.contains(&p.tree.root)).collect();
        let d = t.descend(&rest, &a, &[], &to, &want).or_else(|| t.descend(&all, &[], &[], &to, &want))?; Some((d, v.iter().map(|p| *p.0).collect())) }
    /// Merge versions into an aggregate for relay.
    pub fn aggregate(&self, t: &Tower, c: &Chain, vids: &[Dg]) -> Option<Held> { let h = c.rules.default_anchor(c.tip()); let (d, ids) = self.descend(t, c, vids, h, aggregate_rank(vids.len()) - 1)?;
        Some(Held { list: leaves(&d.tree).into_iter().zip(ids.into_iter().map(Some)).collect(), piece: t.release(&d)?, h }) }
    /// The versions that the next block can take: their anchors are no later than the stamp's.
    pub fn ready(&self, c: &Chain) -> Vec<Dg> { let h = c.rules.anchors(c.next())[0]; self.versions.iter().filter(|p| p.1.v.h <= h && c.rules.alive(p.1.v.tx.mt.x as u64, c.next())).map(|p| *p.0).collect() }
    /// Add the versions to a block, with one stamp for each group.
    pub fn fill(&self, t: &Tower, c: &Chain, groups: &[Vec<Dg>], mut b: Block) -> Option<Block> { let h = c.rules.anchors(c.next())[0];
        let mut g: Vec<&Vec<Dg>> = groups.iter().filter(|g| !g.is_empty()).collect(); g.sort_by_key(|g| g.iter().map(|id| by(&self.versions[id].txid)).min()); let mut at = vec![];
        for (i, ids) in g.iter().enumerate() { b.stamps.push(Stamp { h, object: t.seal(&self.descend(t, c, ids, h, TOP_RANK - 2)?.0)?.obj.encode() });
            for id in *ids { b.txs.push(self.versions[id].v.tx.clone()); at.push((by(&self.versions[id].txid), i as u8)); } }
        if g.len() > 1 { at.sort(); b.assign = at.iter().map(|x| x.1).collect(); } Some(b) }
}
