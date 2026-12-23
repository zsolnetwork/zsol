//! What the rules read, and nothing else. A node that has only these bytes gives the same verdict as one that replayed the chain.
//!
//! The rules K0 to K7 follow `Chain::check_tx`, `Chain::run` and `Chain::stamps` of the vendored research validator line by line, under
//! the same names. That validator keeps every block, every closed epoch with its values, and undo data. Here a closed epoch shrinks to
//! its root and its link, old anchors shrink to the ring of 256 digests, and a block is never undone, since the chain that runs this
//! code does not undo executed blocks. `shielded_wallet::Archive::apply` runs both validators on every block and stops if they differ.
//! Beyond the research rules: fees have a floor, a payment has at most one withdrawal, with a least amount and no reserved address, blocks
//! without content are refused, and a nearly full state lets only withdrawals through.
use crate::{codec::*, params::*, reserved::RESERVED};
use circuits::registry::{SEAL, TOP_RANK};
use delivery::hash::{by, dg};
use facts::{epoch::*, values::{self as v, Anchor}};
use ledger::{b2, body::*, bytes, chain::{Block, Rules}, notes::Note, Dg, MAX, MAX_DIGEST, Z};
use std::collections::{BTreeMap, HashMap, HashSet};
use step::Registry;

macro_rules! must { ($n:expr, $c:expr) => { if !$c { return Err($n); } } }

#[derive(Clone)]
pub struct State {
    /// height of the next block
    pub next: u64,
    /// hash of the last block's header
    pub head: Dg,
    /// anchor after the last block
    pub tip: Dg,
    /// leaves of the ring of the 256 anchors before it
    ring: Vec<Dg>,
    /// value inside the pool, in lamports
    pub pool: u64,
    /// number of closed epochs, and (link, root of the append-only tree) of the last two, newest first
    closed: u64,
    links: [(Dg, Dg); 2],
    /// trees of the epochs that the chain of epochs does not cover yet
    open: BTreeMap<u64, AppendTree>,
    /// values that may not appear until a height: forward (nullifiers of the next epoch, commitments) and backward
    fwd: HashMap<Dg, u32>,
    bw: HashMap<Dg, u32>,
}
/// What a block did.
pub struct Outcome { pub unshields: Vec<([u8; 32], u64)>, pub fees: u64, pub payments: u32 }

impl State {
    pub fn genesis(r: &Rules) -> State {
        let first = Anchor { rest: b2("HN branch", &r.branch.to_le_bytes()), ..Default::default() };
        State { next: 0, head: Z, tip: first.digest(), ring: vec![Z; 256], pool: 0, closed: 0, links: [(Z, Z); 2], open: BTreeMap::new(), fwd: HashMap::new(), bw: HashMap::new() }
    }
    pub fn encode(&self) -> Vec<u8> {
        let mut o = vec![VERSION]; o.extend(self.next.to_le_bytes()); o.extend(by(&self.head)); o.extend(by(&self.tip)); o.extend(bytes(&self.ring.concat()));
        o.extend(self.pool.to_le_bytes()); o.extend(self.closed.to_le_bytes()); for (t, r) in &self.links { o.extend(by(t)); o.extend(by(r)); }
        o.push(self.open.len() as u8);
        for (j, t) in &self.open { o.extend(j.to_le_bytes()); o.extend((t.blocks.len() as u32).to_le_bytes());
            for (s, l) in &t.blocks { o.extend((*s as u16).to_le_bytes()); o.extend((l.len() as u32).to_le_bytes()); o.extend(bytes(&l.concat())); } }
        for m in [&self.fwd, &self.bw] { let mut l: Vec<_> = m.iter().collect(); l.sort_unstable(); o.extend((l.len() as u32).to_le_bytes()); for (x, u) in l { o.extend(by(x)); o.extend(u.to_le_bytes()); } }
        o
    }
    pub fn decode(b: &[u8]) -> Res<State> {
        if b.len() > MAX_STATE { return Err("state.size"); }
        let r = &mut Rd(b); if r.u8()? != VERSION { return Err("state.version"); }
        let (next, head, tip) = (r.u64()?, r.dg()?, r.dg()?); must!("state.height", next < 1 << 32);
        let ring = (0..256).map(|_| r.dg()).collect::<Res<_>>()?; let (pool, closed) = (r.u64()?, r.u64()?); must!("state.epoch", closed == next.saturating_sub(P.e() / 4) / P.e()); let mut links = [(Z, Z); 2]; for l in &mut links { *l = (r.dg()?, r.dg()?); }
        let (mut open, mut last) = (BTreeMap::new(), None);
        for _ in 0..r.u8()? { let j = r.u64()?; must!("state.order", last < Some(j)); last = Some(j); let mut t = AppendTree::new(&P); let mut at = None;
            for _ in 0..r.count(38)? { let s = r.u16()?; must!("state.order", at < Some(s) && s >> SLOT_BITS == 0); at = Some(s);
                let n = r.count(32)?; must!("state.slot", n > 0 && n as u64 <= block_cap(&P)); t.push(s, &r.n(32 * n)?.chunks(32).map(dg).collect::<Vec<_>>()); }
            open.insert(j, t); }
        let mut maps = [HashMap::new(), HashMap::new()];
        for m in &mut maps { let n = r.count(36)?; m.reserve(n); let mut last = None; for _ in 0..n { let x = r.dg()?; must!("state.order", last < Some(x)); last = Some(x); m.insert(x, r.u32()?); } }
        r.end()?; let [fwd, bw] = maps; Ok(State { next, head, tip, ring, pool, closed, links, open, fwd, bw })
    }

    /// The digest of the anchor after block h; any negative height names the first.
    fn anchor(&self, h: i64) -> Option<Dg> { let (h, tip) = (h.max(-1), self.next as i64 - 1); if h == tip { Some(self.tip) } else if h < tip && h >= tip - 256 { Some(self.ring[Ring::leaf(h)]) } else { None } }
    fn live(m: &HashMap<Dg, u32>, x: &Dg, t: u64) -> bool { m.get(x).is_some_and(|u| t <= *u as u64) }
    /// (link, root) of epoch j
    fn epoch(&self, j: i64) -> (Dg, Dg) {
        if j < 0 { return (Z, Z); } let back = self.closed as i64 - 1 - j;
        if back >= 0 { return self.links.get(back as usize).copied().expect("the rules read the last two closed epochs only"); }
        (Z, self.open.get(&(j as u64)).map_or(empty_nt()[P.dr()], |r| r.root()))
    }
    /// The epoch that block t adds to the epoch chain.
    fn closing(t: u64) -> Option<u64> { let e = P.e(); (t + 1 >= e + e / 4 && (t + 1 - e / 4) % e == 0).then(|| (t + 1 - e / 4) / e - 1) }

    /// The form of rule K1 and rules K3 and K6, for transactions without transparent inputs.
    fn check_tx(&self, r: &Rules, tx: &Tx) -> Res<(Dg, Dg, u64, Vec<Dg>)> {
        let (c, t) = (tx.cells(), self.next);
        must!("K3.branch", tx.branch == r.branch); must!("inputs.disabled", tx.x.ins.is_empty() && tx.auth.is_empty()); must!("K6.some", c > 0);
        must!("K1.form", tx.l.len() == 4 * c && tx.slots.len() == c && tx.mt.pairs.len() == 4 * c - 1 && tx.x.fits() && tx.slots.iter().all(|s| s.pay.ct.len() == r.ct));
        must!("K1.cells", c <= 60);
        must!("K1.repeat", (1..tx.l.len()).all(|i| !tx.l[..i].contains(&tx.l[i])));
        must!("K1.vbal", tx.vbal.unsigned_abs() <= MAX); must!("K1.fee", tx.mt.fee <= MAX); must!("K1.x", (tx.mt.x as u64) < (1 << 32) - r.p.e());
        must!("K1.zero", tx.tachygrams().all(|x| *x != Z)); must!("K1.max", tx.tachygrams().all(|x| *x != MAX_DIGEST));
        let x = tx.mt.x as u64; must!("K3.step", (x + 1) % r.step == 0); must!("K3.late", t <= x); must!("K3.early", x < t + r.p.g);
        let ct = tx.ct_digests(); let e = tx.effecting_with(&ct); let m = sighash_of(&e, &[]);
        extra(tx)?; must!("K6.value", tx.x.outs.iter().all(|o| o.1 <= MAX));
        let phi = tx.vbal as i128 - tx.x.outs.iter().map(|o| o.1 as i128).sum::<i128>(); must!("K6.phi", phi >= 0); must!("fee.low", phi >= r.phi0(c, &tx.x) as i128);
        must!("K6.spend", tx.vbal as i128 + tx.mt.fee as i128 > 0); must!("K6.zero", tx.x.lock == 0 && tx.x.expiry == 0);
        Ok((txid_of(&e), m, phi as u64, ct))
    }

    /// Apply a block. On an error self is left half changed, so callers drop it.
    pub fn apply(&mut self, r: &Rules, reg: &Registry, b: &Block, queued: &[(Dg, [u8; 16], u64)], size: usize) -> Res<Outcome> {
        let (t, p) = (self.next, &r.p); must!("state.height", t < (1 << 32) - 2 * p.e());
        must!("K0.link", b.header.height == t && b.header.prev == self.head); must!("K0.anchor", b.header.anchor == self.tip);
        must!("K0.bytes", b.size(r.ct) <= r.block_bytes); must!("K0.stamps", b.stamps.len() <= r.max_stamps && b.stamps.iter().map(|s| s.object.len()).sum::<usize>() <= r.stamp_bytes);
        must!("block.disabled", b.filler.is_empty() && b.coinbase.is_empty());
        must!("block.empty", !b.txs.is_empty() || !b.mints.is_empty() || size > STATE_HIGH); must!("state.reserved", size <= STATE_FULL || b.txs.iter().all(|x| !x.x.outs.is_empty()));
        // shields: exactly the first n of the queue, in order
        must!("mints.queue", b.mints.len() <= queued.len() && b.mints.iter().zip(queued).all(|(m, q)| (m.pk, m.dv, m.v) == *q));
        let mut epoch = None;
        if let Some(j) = Self::closing(t) { must!("state.epoch", j == self.closed); let tree = self.open.remove(&j).unwrap_or(AppendTree::new(p)); let mut list = vec![];
            for (s, l) in &tree.blocks { list.extend(bytes(&[(*s as i64 + p.cl(j as i64 - 1) - 190) as u64, l.len() as u64])); list.extend(bytes(&l.concat())); }
            let c = Closed::new(p, r.sw, tree, self.epoch(j as i64 - 1).0).ok_or("K5.full")?; epoch = Some((c.s.root(), b2("HN values", &list)));
            self.links = [(c.t, c.r.root()), self.links[0]]; self.closed += 1; }
        must!("K5.header", b.header.epoch == epoch);
        let keep = |j: u64| p.cl(j as i64 + 1) as u32; let supply = self.pool as i128;
        let (mut base, mut versions, mut ids, mut ct, mut fees, mut outs) = (BTreeMap::<u64, Vec<Dg>>::new(), vec![], vec![], vec![], 0i128, vec![]);
        for tx in &b.txs { let (txid, m, phi, c) = self.check_tx(r, tx)?; ids.push(txid); ct.extend(c); fees += phi as i128 + tx.mt.fee as i128;
            outs.extend(tx.x.outs.iter().map(|o| (by(&o.0), o.1)));
            let j = p.epoch(tx.mt.x as u64); let vals = base.entry(j).or_default();
            for [a, z] in &tx.mt.pairs { must!("K4.tg0", !Self::live(&self.fwd, a, t)); must!("K4.tg1", !Self::live(&self.fwd, z, t)); must!("K4.bw", !Self::live(&self.bw, z, t));
                self.fwd.insert(*z, keep(j)); let until = p.cl(j as i64 - 1); if until >= t as i64 { self.bw.insert(*a, until as u32); } vals.push(*a); }
            must!("K4.cmF", !Self::live(&self.fwd, &tx.mt.cm_f, t)); self.fwd.insert(tx.mt.cm_f, keep(j)); vals.push(tx.mt.cm_f);
            versions.push((txid, tx.vd(&m))); }
        must!("K0.distinct", ids.iter().collect::<HashSet<_>>().len() == ids.len());
        must!("K7.count", b.mints.len() <= MAX_MINTS); must!("K7.value", b.mints.iter().all(|m| 0 < m.v && m.v <= MAX));
        for (i, m) in b.mints.iter().enumerate() { let cm = Note::mint(t, i as u64, m.v, &m.pk).cm(); must!("K4.mint", !Self::live(&self.fwd, &cm, t)); self.fwd.insert(cm, keep(p.epoch(t))); base.entry(p.epoch(t)).or_default().push(cm); }
        // conservation, stated directly: what is inside = what was inside + shields - unshields - fees
        let (minted, paid) = (b.mints.iter().map(|m| m.v as i128).sum::<i128>(), outs.iter().map(|o| o.1 as i128).sum::<i128>());
        let pool = supply + minted - paid - fees; must!("K6.pool", pool >= 0 && pool <= MAX as i128);
        // the same number as the research validator computes, from vbal and fee
        must!("K6.sum", pool == supply + minted - b.txs.iter().map(|x| x.vbal as i128 + x.mt.fee as i128).sum::<i128>()); self.pool = pool as u64;
        must!("K0.wtx", b.header.wtx == b.wtx(&ids)); must!("K0.stamp.digest", b.header.stamps == b.stamp_digest()); must!("K0.stream", b.header.stream == b.stream(&ct));
        self.stamps(r, reg, b, versions)?;
        for (j, vals) in base { must!("K0.values", vals.len() as u64 <= block_cap(p)); if vals.is_empty() { continue; } let s = slot(p, j, t); must!("state.slot", j >= self.closed && s >> SLOT_BITS == 0);
            self.open.entry(j).or_insert(AppendTree::new(p)).push(s, &vals); }
        self.ring[Ring::leaf(t as i64 - 1)] = self.tip; let k = p.epoch(t + 1) as i64;
        let mut w = Ring::default(); for (i, x) in self.ring.iter().enumerate() { if *x != Z { w.set(i, *x); } }
        self.tip = Anchor { k: k as u64, t: [self.epoch(k - 1).0, self.epoch(k - 2).0], r: [self.epoch(k - 1).1, self.epoch(k).1, self.epoch(k + 1).1], w: w.root(), rest: b2("HN pool", &bytes(&[t, self.pool])) }.digest();
        self.next += 1; self.head = b.header.hash(); let n = self.next; self.fwd.retain(|_, u| *u as u64 >= n); self.bw.retain(|_, u| *u as u64 >= n);
        Ok(Outcome { unshields: outs, fees: fees as u64, payments: b.txs.len() as u32 })
    }
    /// Rules K1 and K2 on the stamps: here the block proof is checked.
    fn stamps(&self, r: &Rules, reg: &Registry, b: &Block, mut versions: Vec<(Dg, Dg)>) -> Res<()> {
        versions.sort_by_key(|x| by(&x.0)); let n = b.stamps.len(); must!("K1.covered", versions.is_empty() || n > 0);
        if n == 0 { return if b.assign.is_empty() { Ok(()) } else { Err("K1.assign") }; }
        must!("K1.assign", b.assign.len() == if n > 1 { versions.len() } else { 0 } && b.assign.iter().all(|s| (*s as usize) < n));
        let mut lists = vec![vec![]; n]; for (i, x) in versions.iter().enumerate() { let s = *b.assign.get(i).unwrap_or(&0) as usize; must!("K1.order", s == 0 || !lists[s - 1].is_empty()); lists[s].push(x.1); }
        for (s, l) in b.stamps.iter().zip(lists) { must!("K1.count", !l.is_empty() && l.len() <= 1 << 18); must!("K2.anchor", r.recent(self.next, s.h));
            let anc = self.anchor(s.h).ok_or("K2.future")?; let o = reg.decode(&s.object, &v::at(&v::packed(&l), &anc)).ok_or("K1.object")?;
            must!("K1.seal", o.id == SEAL && o.rank == TOP_RANK + r.shift); must!("K1.check", reg.check(&o)); } Ok(())
    }
    /// Test helper: n values in the forward set that nothing will ever match.
    #[doc(hidden)] pub fn stuff_for_tests(&mut self, n: usize) { let u = P.cl(P.epoch(self.next) as i64 + 1) as u32; for i in 0..n as u64 { self.fwd.insert([i, 1, 1, 1], u); } }
    /// Values in the open trees, and in the forward and backward sets.
    pub fn sizes(&self) -> [usize; 3] { [self.open.values().map(|t| t.len()).sum(), self.fwd.len(), self.bw.len()] }
}

/// The rules of this chain on one payment by itself, beyond the research rules, for relays.
pub fn admissible(r: &Rules, tx: &Tx) -> Res<()> { extra(tx)?; must!("inputs.disabled", tx.x.ins.is_empty() && tx.auth.is_empty()); must!("fee.low", tx.vbal as i128 - tx.x.outs.iter().map(|o| o.1 as i128).sum::<i128>() >= r.phi0(tx.cells(), &tx.x) as i128); Ok(()) }
/// At most one withdrawal, worth at least the rent minimum, to an address that can receive money.
fn extra(tx: &Tx) -> Res<()> { must!("out.count", tx.x.outs.len() <= 1); must!("out.small", tx.x.outs.iter().all(|o| o.1 >= MIN_UNSHIELD)); must!("out.reserved", tx.x.outs.iter().all(|o| { let d = by(&o.0); RESERVED.iter().all(|r| r.1 != d) })); Ok(()) }

/// The proof of a block under an anchor, by default the one that its header names.
pub fn alone(r: &Rules, reg: &Registry, b: &Block, anchor: Option<Dg>) -> Res<()> {
    must!("block.no_proof", b.stamps.len() == 1 && !b.txs.is_empty()); must!("block.anchor", anchor.is_some() || b.stamps[0].h == b.header.height as i64 - 1); let anc = anchor.unwrap_or(b.header.anchor); must!("K0.stamp.digest", b.header.stamps == b.stamp_digest());
    let s = State { next: b.header.height, tip: b.header.anchor, ..State::genesis(r) }; let (mut ids, mut ct, mut l) = (vec![], vec![], vec![]);
    for tx in &b.txs { let (id, m, _, c) = s.check_tx(r, tx)?; ids.push(id); ct.extend(c); l.push((by(&id), tx.vd(&m))); }
    must!("K0.wtx", b.header.wtx == b.wtx(&ids)); must!("K0.stream", b.header.stream == b.stream(&ct)); l.sort();
    let o = reg.decode(&b.stamps[0].object, &v::at(&v::packed(&l.iter().map(|x| x.1).collect::<Vec<_>>()), &anc)).ok_or("K1.object")?;
    must!("K1.seal", o.id == SEAL && o.rank == TOP_RANK + r.shift); must!("K1.check", reg.check(&o)); Ok(())
}
