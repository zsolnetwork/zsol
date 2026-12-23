//! Blocks and the validator: rules K0 to K7 of Section A.4, with undo.
use crate::{body::*, notes::Note, *};
use circuits::registry::{SEAL, TOP_RANK};
use delivery::{hash::by, D};
use facts::{epoch::*, values::{self as v, Anchor, Path}};
use std::{collections::{BTreeMap, HashMap, HashSet}, sync::Arc};
use step::Registry;

/// Constants of a branch.
#[derive(Clone, Debug)]
pub struct Rules { pub p: Params, pub branch: u32, /** payable account versions */ pub vers: Vec<u8>, /** bytes of a ciphertext */ pub ct: usize,
    /** anchors lie on multiples of grid, at least lag blocks back */ pub grid: i64, pub lag: i64, /** a stamp may use the newest of these anchors or one up to this many blocks older */ pub window: i64, /** x + 1 is a multiple of step */ pub step: u64, pub fin: u64,
    /** the long deadline lies this far above x */ pub long: u64, pub sw: usize, pub b_min: u64, pub subsidy: u64,
    pub max_stamps: usize, pub stamp_bytes: usize, pub block_bytes: usize, /** test chains: blocks may carry values without proofs */ pub filler: bool,
    /** relay policy: blocks that must remain, and the blocks left at which a record yields to the same txid and to another */ pub remain: [u64; 3], /** new versions that an aggregate must bring */ pub min_new: usize,
    /** by how much the ML-DSA circuits raise the ranks from 168 up */ pub shift: u64 }
impl Rules {
    pub fn specified(p: Params, ct: usize) -> Rules { let big = p.tier > 16;
        Rules { p, branch: 1, vers: vec![1, 2], ct, grid: 8, lag: 11, window: 8, step: 64, fin: 128, long: 1152, sw: if big { 16 } else { 11 }, b_min: 100, subsidy: 1 << 40,
            max_stamps: if big { 255 } else { 4 }, stamp_bytes: if big { 1 << 24 } else { 1 << 18 }, block_bytes: 1 << if big { 34 } else { 26 }, filler: false, remain: [24, 12, 16], min_new: 64, shift: 0 } }
    /// Epochs of 32 blocks and versions that live for 8, with the other intervals scaled down.
    pub fn short(p: Params, ct: usize) -> Rules { Rules { grid: 1, lag: 1, window: 1, step: 4, fin: 16, long: 36, filler: true, remain: [1, 2, 3], min_new: 2, ..Rules::specified(p.short(), ct) } }
    /// The heights whose anchors a stamp in block t may use (rule K2); -grid names the first anchor.
    pub fn anchors(&self, t: u64) -> [i64; 2] { let h = (t as i64 - self.lag).div_euclid(self.grid) * self.grid; [h, h - self.grid].map(|h| h.max(-self.grid)) }
    /// Rule K2 with a window: whether a stamp in block t may use the anchor after block h.
    pub fn recent(&self, t: u64, h: i64) -> bool { let a = self.anchors(t)[0]; h % self.grid == 0 && h <= a && h >= (a - self.window).max(-self.grid) }
    /// The default anchor height at a tip, and the default expiry for an anchor height (Section A.9.3).
    pub fn default_anchor(&self, tip: i64) -> i64 { self.anchors((tip + 1) as u64)[0] }
    pub fn default_x(&self, h: i64) -> u64 { ((h + self.p.g as i64 + 1) as u64 / self.step * self.step).max(self.step) - 1 }
    pub fn alive(&self, x: u64, t: u64) -> bool { t <= x && x < t + self.p.g }
    /// the standard fixed fee
    pub fn phi0(&self, c: usize, x: &X) -> u64 { (4 * c as u64 + x.units()) * self.b_min }
    pub fn rung(&self, tx: &Tx) -> u64 { (1 + tx.mt.fee / self.phi0(tx.cells(), &tx.x)).ilog2().min(4) as u64 }
    /// the height from which wallets read the tree of epoch j
    pub fn rd(&self, j: u64) -> i64 { self.p.cl(j as i64) + self.p.e() as i64 / 2 }
}
#[derive(Clone, Debug, PartialEq)] pub struct Mint { pub pk: Dg, pub dv: D, pub v: u64 }
#[derive(Clone, Debug, PartialEq)] pub struct Stamp { pub h: i64, pub object: Vec<u8> }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Header { pub height: u64, pub prev: Dg, pub wtx: Dg, pub stamps: Dg, pub anchor: Dg, pub stream: Dg, /** s_j and lf_j, in the block that extends the epoch chain */ pub epoch: Option<(Dg, Dg)> }
impl Header { pub fn hash(&self) -> Dg { let e = self.epoch.unwrap_or_default(); b2("HN header", &bytes(&[&[self.height, self.epoch.is_some() as u64][..], &self.prev, &self.wtx, &self.stamps, &self.anchor, &self.stream, &e.0, &e.1].concat())) } }
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Block { pub header: Header, /** transparent outputs of the coinbase */ pub coinbase: Vec<(Dg, u64)>, pub mints: Vec<Mint>, pub txs: Vec<Tx>, pub stamps: Vec<Stamp>,
    /** with several stamps, the stamp of each version in txid order */ pub assign: Vec<u8>, pub filler: Vec<Dg> }
impl Block {
    fn mint_bytes(&self) -> Vec<u8> { self.mints.iter().flat_map(|m| [&by(&m.pk)[..], &m.dv, &m.v.to_le_bytes()].concat()).collect() }
    /// The coinbase names its height.
    pub fn coinbase_id(&self) -> Dg { b2("HN coinbase", &[bytes(&[self.header.height]), X { outs: self.coinbase.clone(), ..Default::default() }.encode(), self.mint_bytes()].concat()) }
    pub fn wtx(&self, ids: &[Dg]) -> Dg { let mut w = by(&self.coinbase_id()).to_vec(); for (t, id) in self.txs.iter().zip(ids) { w.extend(bytes(&t.wtxid(id).concat())); } w.extend(bytes(&self.filler.concat())); b2("HN wtxids", &w) }
    pub fn stamp_digest(&self) -> Dg { let mut w = vec![self.stamps.len() as u8]; for s in &self.stamps { w.extend(s.h.to_le_bytes()); w.extend(by(&b2("HN stamp", &s.object))); } w.extend(&self.assign); b2("HN stamps", &w) }
    /// The digest of what a scanning wallet needs; ct holds the digests of all ciphertexts in order. Each version starts with its number of cells, so that the stream parses in one way.
    pub fn stream(&self, ct: &[Dg]) -> Dg { let (mut a, mut b, counted) = (vec![], bytes(&ct.concat()), on("stream.cells"));
        for t in self.txs.iter().filter(|t| t.cells() > 0) { if counted { a.push(t.cells() as u8); } a.extend(t.mt.encode()); let n = t.l.len(); b.extend(by(&t.l[n - 1])); b.extend(by(&t.l[n - 4]));
            for s in &t.slots { b.extend(s.ho.to_le_bytes()); b.extend(s.pay.hp.to_le_bytes()); } }
        a.push(0); a.extend(self.mint_bytes()); b2("HN stream", &[by(&b2("HN stream a", &a)), by(&b2("HN stream b", &b))].concat()) }
    pub fn size(&self, ct: usize) -> usize { self.txs.iter().map(|t| 15 + 65 * t.x.ins.len() + 40 * t.x.outs.len() + if t.cells() > 0 { (384 + 592 + ct) * t.cells() - 11 } else { 0 }).sum::<usize>()
        + self.stamps.iter().map(|s| 8 + s.object.len()).sum::<usize>() + self.assign.len() + 56 * self.mints.len() + 40 * self.coinbase.len() }
}
#[derive(Clone, Default)] struct Undo { fwd: Vec<(Dg, Option<u64>)>, bw: Vec<(Dg, Option<u64>)>, spent: Vec<(Coin, (Dg, u64))>, made: Vec<Coin>, slots: Vec<(u64, usize)>, pool: i128, ring: Option<(usize, Dg)>, closed: bool }

#[derive(Clone)]
pub struct Chain { pub rules: Rules, pub blocks: Vec<Arc<Block>>, /** anchors[h + 1] follows block h */ pub anchors: Vec<Anchor>, ring: Ring, /** append-only trees that the epoch chain does not yet cover */ pub open: BTreeMap<u64, AppendTree>,
    /** closed epochs, with their values (the archive) */ pub closed: Vec<Closed>, fwd: HashMap<Dg, u64>, bw: HashMap<Dg, u64>, expire: BTreeMap<u64, Vec<Dg>>,
    pub utxo: HashMap<Coin, (Dg, u64)>, pub pool: i128, undo: Vec<Undo> }
/// What the tests on a transaction yield: txid, sighash and fixed fee.
pub struct Checked { pub txid: Dg, pub m: Dg, pub phi: u64, ct: Vec<Dg> }

impl Chain {
    pub fn new(rules: Rules) -> Chain { let first = Anchor { rest: b2("HN branch", &rules.branch.to_le_bytes()), ..Default::default() };
        Chain { rules, blocks: vec![], anchors: vec![first], ring: Ring::default(), open: BTreeMap::new(), closed: vec![], fwd: HashMap::new(), bw: HashMap::new(), expire: BTreeMap::new(), utxo: HashMap::new(), pool: 0, undo: vec![] } }
    pub fn next(&self) -> u64 { self.blocks.len() as u64 }
    pub fn tip(&self) -> i64 { self.next() as i64 - 1 }
    pub fn hash(&self, h: i64) -> Dg { if h < 0 { Z } else { self.blocks[h as usize].header.hash() } }
    /// The anchor after block h; any negative height names the first.
    pub fn anchor(&self, h: i64) -> &Anchor { &self.anchors[(h + 1).max(0) as usize] }
    /// The ring W inside the anchor after block h.
    pub fn ring_at(&self, h: i64) -> Ring { let mut r = Ring::default(); for g in (h - 256).max(-1)..h { r.set(Ring::leaf(g), self.anchor(g).digest()); } r }
    pub fn tree(&self, j: u64) -> Option<&AppendTree> { self.closed.get(j as usize).map(|c| &c.r).or(self.open.get(&j)) }
    /// The path of a value in r_j as the anchor after block h holds it.
    pub fn path_at(&self, j: u64, cm: &Dg, h: i64) -> Option<Path> { let p = &self.rules.p; let r = self.tree(j)?; let (s, i) = r.find(cm)?; let last = h - p.cl(j as i64 - 1) + 190; if s as i64 > last { return None; }
        let mut t = r.clone(); for later in r.blocks.range(last as usize + 1..).map(|b| *b.0) { t.pop(later); } Some(t.path(s, i)) }
    fn root(&self, j: i64) -> Dg { if j < 0 { Z } else { self.tree(j as u64).map_or(empty_nt()[self.rules.p.dr()], |r| r.root()) } }
    fn link(&self, j: i64) -> Dg { if j < 0 { Z } else { self.closed.get(j as usize).map_or(Z, |c| c.t) } }
    fn live(m: &HashMap<Dg, u64>, x: &Dg, t: u64) -> bool { m.get(x).is_some_and(|u| t <= *u) }
    /// Whether rule K4 would refuse the version at the next height.
    pub fn conflicts(&self, tx: &Tx) -> bool { let t = self.next(); tx.tachygrams().any(|x| Self::live(&self.fwd, x, t)) || tx.mt.pairs.iter().any(|p| Self::live(&self.bw, &p[1], t)) }
    pub fn spent_coins(&self, tx: &Tx) -> Res<Vec<(Dg, u64)>> { tx.x.ins.iter().map(|c| self.utxo.get(c).copied().ok_or("K6.coin")).collect() }

    /// The form of rule K1 and rules K3 and K6, at the next height.
    pub fn check_tx(&self, tx: &Tx) -> Res<Checked> { let (r, c, t) = (&self.rules, tx.cells(), self.next());
        must!("K3.branch", tx.branch == r.branch);
        if tx.l.len() != 4 * c || tx.slots.len() != c || tx.mt.pairs.len() != (4 * c).max(1) - 1 || tx.auth.len() != tx.x.ins.len() || !tx.x.fits() || tx.slots.iter().any(|s| s.pay.ct.len() != r.ct) { return Err("K1.form"); }
        must!("K1.cells", c <= 60);
        if c > 0 { must!("K1.repeat", (1..tx.l.len()).all(|i| !tx.l[..i].contains(&tx.l[i])));
            must!("K1.vbal", tx.vbal.unsigned_abs() <= MAX); must!("K1.fee", tx.mt.fee <= MAX); must!("K1.x", (tx.mt.x as u64) < (1 << 32) - r.p.e());
            must!("K1.zero", tx.tachygrams().all(|x| *x != Z)); must!("K1.max", tx.tachygrams().all(|x| *x != MAX_DIGEST));
            let x = tx.mt.x as u64; must!("K3.step", (x + 1) % r.step == 0); must!("K3.late", t <= x); must!("K3.early", x < t + r.p.g); }
        else if tx.vbal != 0 || tx.mt != Mutable::default() { return Err("K6.empty"); }
        must!("K6.twice", (1..tx.x.ins.len()).all(|i| !tx.x.ins[..i].contains(&tx.x.ins[i])));
        let spent = self.spent_coins(tx)?; let ct = tx.ct_digests(); let e = tx.effecting_with(&ct); let m = sighash_of(&e, &spent);
        must!("K6.sig", spent.iter().zip(&tx.auth).all(|(s, a)| ideal::verify(&s.0, &m, a)));
        must!("K6.time", tx.x.lock as u64 <= t && (tx.x.expiry == 0 || t <= tx.x.expiry as u64)); must!("K6.value", tx.x.outs.iter().all(|o| o.1 <= MAX));
        let phi = tx.vbal as i128 + spent.iter().map(|s| s.1 as i128).sum::<i128>() - tx.x.outs.iter().map(|o| o.1 as i128).sum::<i128>();
        must!("K6.phi", phi >= 0); must!("K6.some", c > 0 || !tx.x.ins.is_empty() && !tx.x.outs.is_empty());
        if tx.x.ins.is_empty() { must!("K6.spend", tx.vbal as i128 + tx.mt.fee as i128 > 0); must!("K6.zero", tx.x.lock == 0 && tx.x.expiry == 0); }
        Ok(Checked { txid: txid_of(&e), m, phi: phi as u64, ct }) }

    fn put(m: &mut HashMap<Dg, u64>, log: &mut Vec<(Dg, Option<u64>)>, ex: &mut BTreeMap<u64, Vec<Dg>>, x: &Dg, until: i64) { if until >= 0 { log.push((*x, m.insert(*x, until as u64))); ex.entry(until as u64).or_default().push(*x); } }
    fn forward(&mut self, u: &mut Undo, x: &Dg, until: i64) { Self::put(&mut self.fwd, &mut u.fwd, &mut self.expire, x, until) }
    /// The epoch that block t adds to the epoch chain.
    fn closing(&self, t: u64) -> Option<u64> { let e = self.rules.p.e(); (t + 1 >= e + e / 4 && (t + 1 - e / 4) % e == 0).then(|| (t + 1 - e / 4) / e - 1) }
    fn close(&self, j: u64) -> Res<(Closed, Dg)> { let p = &self.rules.p; let r = self.open.get(&j).cloned().unwrap_or(AppendTree::new(p));
        let mut list = vec![]; for (s, b) in &r.blocks { list.extend(bytes(&[(*s as i64 + p.cl(j as i64 - 1) - 190) as u64, b.len() as u64])); list.extend(bytes(&b.concat())); }
        Ok((Closed::new(p, self.rules.sw, r, self.link(j as i64 - 1)).ok_or("K5.full")?, b2("HN values", &list))) }

    /// Apply a block whose bodies are parsed. A refused block changes nothing.
    pub fn apply(&mut self, reg: &Registry, b: &Arc<Block>) -> Res<()> { self.enter(Some(reg), b) }
    /// The same without checking the block's proof: for a wallet that reads blocks which validators have already accepted.
    pub fn follow(&mut self, b: &Arc<Block>) -> Res<()> { self.enter(None, b) }
    fn enter(&mut self, reg: Option<&Registry>, b: &Arc<Block>) -> Res<()> { let mut u = Undo { pool: self.pool, ..Default::default() };
        match self.run(reg, b, &mut u) { Err(e) => { self.revert(u); Err(e) }
            Ok(a) => { self.anchors.push(a); self.blocks.push(b.clone()); self.undo.push(u); let old = self.next().saturating_sub(self.rules.fin + 1);
                while let Some(e) = self.expire.first_entry().filter(|e| *e.key() < old) { let (k, xs) = e.remove_entry(); for x in xs { for m in [&mut self.fwd, &mut self.bw] { if m.get(&x) == Some(&k) { m.remove(&x); } } } } Ok(()) } } }
    fn run(&mut self, reg: Option<&Registry>, b: &Block, u: &mut Undo) -> Res<Anchor> { let (t, r) = (self.next(), self.rules.clone()); let p = &r.p;
        must!("K0.link", b.header.height == t && b.header.prev == self.hash(self.tip())); must!("K0.anchor", b.header.anchor == self.anchor(self.tip()).digest());
        must!("K0.bytes", b.size(r.ct) <= r.block_bytes); must!("K0.stamps", b.stamps.len() <= r.max_stamps && b.stamps.iter().map(|s| s.object.len()).sum::<usize>() <= r.stamp_bytes);
        if !r.filler && !b.filler.is_empty() { return Err("K5.filler"); }
        let mut epoch = None; if let Some(j) = self.closing(t) { let (c, lf) = self.close(j)?; epoch = Some((c.s.root(), lf)); self.open.remove(&j); self.closed.push(c); u.closed = true; }
        must!("K5.header", b.header.epoch == epoch);
        let life = on("K4.fwd.life") as i64; let keep = |j: u64| p.cl(j as i64 + life);
        let (mut base, mut versions, mut ids, mut ct, mut fees) = (BTreeMap::<u64, Vec<Dg>>::new(), vec![], vec![], vec![], 0i128);
        for tx in &b.txs { let k = self.check_tx(tx)?; ids.push(k.txid); ct.extend(&k.ct); fees += k.phi as i128 + tx.mt.fee as i128;
            for c in &tx.x.ins { if let Some(o) = self.utxo.remove(c) { u.spent.push((*c, o)); } }
            for (i, o) in tx.x.outs.iter().enumerate() { self.utxo.insert((k.txid, i as u8), *o); u.made.push((k.txid, i as u8)); }
            if tx.cells() == 0 { continue; } let j = p.epoch(tx.mt.x as u64); let vals = base.entry(j).or_default();
            for [a, z] in &tx.mt.pairs { must!("K4.tg0", !Self::live(&self.fwd, a, t)); must!("K4.tg1", !Self::live(&self.fwd, z, t)); must!("K4.bw", !Self::live(&self.bw, z, t));
                self.forward(u, z, keep(j)); let until = p.cl(j as i64 - 1); if until >= t as i64 { Self::put(&mut self.bw, &mut u.bw, &mut self.expire, a, until); } vals.push(*a); }
            must!("K4.cmF", !Self::live(&self.fwd, &tx.mt.cm_f, t)); self.forward(u, &tx.mt.cm_f, keep(j)); vals.push(tx.mt.cm_f);
            self.pool -= tx.vbal as i128 + tx.mt.fee as i128; versions.push((k.txid, tx.vd(&k.m))); }
        must!("K0.distinct", ids.iter().collect::<HashSet<_>>().len() == ids.len());
        must!("K7.count", b.mints.len() <= 16); if b.coinbase.len() > 255 { return Err("K1.form"); } must!("K7.value", b.mints.iter().all(|m| 0 < m.v && m.v <= MAX) && b.coinbase.iter().all(|o| o.1 <= MAX));
        must!("K7.subsidy", b.mints.iter().map(|m| m.v as i128).sum::<i128>() + b.coinbase.iter().map(|o| o.1 as i128).sum::<i128>() <= r.subsidy as i128 + fees);
        let id = b.coinbase_id(); for (i, o) in b.coinbase.iter().enumerate() { self.utxo.insert((id, i as u8), *o); u.made.push((id, i as u8)); }
        for (i, m) in b.mints.iter().enumerate() { let cm = Note::mint(t, i as u64, m.v, &m.pk).cm(); must!("K4.mint", !Self::live(&self.fwd, &cm, t)); self.forward(u, &cm, keep(p.epoch(t))); base.entry(p.epoch(t)).or_default().push(cm); self.pool += m.v as i128; }
        base.entry(p.epoch(t)).or_default().extend(&b.filler); must!("K6.pool", self.pool >= 0);
        must!("K0.wtx", b.header.wtx == b.wtx(&ids)); must!("K0.stamp.digest", b.header.stamps == b.stamp_digest()); must!("K0.stream", b.header.stream == b.stream(&ct));
        if let Some(reg) = reg { self.stamps(reg, b, versions)?; }
        // with K5.slot deleted, the slot follows G
        for (j, vals) in base { must!("K0.values", vals.len() as u64 <= block_cap(p)); let s = if on("K5.slot") { slot(p, j, t) } else { (t as i64 - p.cl(j as i64 - 1) + p.g as i64 + 182) as usize }; 
            if vals.is_empty() || (j as usize) < self.closed.len() || s >> SLOT_BITS > 0 { continue; } // the last two cases arise only with rule K3 deleted
            self.open.entry(j).or_insert(AppendTree::new(p)).push(s, &vals); u.slots.push((j, s)); }
        let leaf = Ring::leaf(self.tip()); u.ring = Some((leaf, self.ring.set(leaf, self.anchor(self.tip()).digest())));
        let k = p.epoch(t + 1) as i64;
        Ok(Anchor { k: k as u64, t: [self.link(k - 1), self.link(k - 2)], r: [self.root(k - 1), self.root(k), self.root(k + 1)], w: self.ring.root(), rest: b2("HN pool", &bytes(&[t, self.pool as u64])) }) }
    /// Rules K1 and K2 on the stamps.
    fn stamps(&self, reg: &Registry, b: &Block, mut versions: Vec<(Dg, Dg)>) -> Res<()> { versions.sort_by_key(|x| by(&x.0)); let n = b.stamps.len();
        must!("K1.covered", versions.is_empty() || n > 0); if n == 0 { return if b.assign.is_empty() { Ok(()) } else { Err("K1.assign") }; }
        if b.assign.len() != if n > 1 { versions.len() } else { 0 } || b.assign.iter().any(|s| *s as usize >= n) { return Err("K1.assign"); }
        let mut lists = vec![vec![]; n]; for (i, x) in versions.iter().enumerate() { let s = *b.assign.get(i).unwrap_or(&0) as usize; must!("K1.order", s == 0 || !lists[s - 1].is_empty()); lists[s].push(x.1); }
        for (s, l) in b.stamps.iter().zip(lists) { if l.is_empty() || l.len() > 1 << 18 { return Err("K1.count"); }
            must!("K2.anchor", self.rules.recent(self.next(), s.h)); if s.h > self.tip() { return Err("K2.future"); }
            let o = reg.decode(&s.object, &v::at(&v::packed(&l), &self.anchor(s.h).digest())).ok_or("K1.object")?;
            must!("K1.seal", o.id == SEAL && o.rank == TOP_RANK + self.rules.shift); must!("K1.check", reg.check(&o)); } Ok(()) }
    fn revert(&mut self, u: Undo) { for (m, log) in [(&mut self.fwd, u.fwd), (&mut self.bw, u.bw)] { if on("undo.sets") { for (x, old) in log.into_iter().rev() { match old { Some(o) => m.insert(x, o), None => m.remove(&x) }; } } }
        if on("undo.coins") { self.utxo.extend(u.spent); } for c in u.made { self.utxo.remove(&c); }
        if on("undo.trees") { for (j, s) in u.slots { self.open.get_mut(&j).unwrap().pop(s); } } self.open.retain(|_, r| !r.blocks.is_empty());
        if u.closed { let c = self.closed.pop().unwrap(); if !c.r.blocks.is_empty() { self.open.insert(self.closed.len() as u64, c.r); } }
        if let (Some((l, old)), true) = (u.ring, on("undo.ring")) { self.ring.set(l, old); } if on("undo.pool") { self.pool = u.pool; } }
    /// Undo the last block.
    pub fn pop(&mut self) -> Arc<Block> { let b = self.blocks.pop().unwrap(); self.anchors.pop(); let u = self.undo.pop().unwrap(); self.revert(u); b }
    /// Fill in the header of a block for the next height.
    pub fn finish(&self, mut b: Block) -> Arc<Block> { let t = self.next(); b.header.height = t; let ids: Vec<Dg> = b.txs.iter().map(|x| x.txid()).collect();
        b.header = Header { height: t, prev: self.hash(self.tip()), wtx: b.wtx(&ids), stamps: b.stamp_digest(), anchor: self.anchor(self.tip()).digest(), stream: b.stream(&b.txs.iter().flat_map(|x| x.ct_digests()).collect::<Vec<_>>()),
            epoch: self.closing(t).and_then(|j| self.close(j).ok()).map(|c| (c.0.s.root(), c.1)) }; Arc::new(b) }
    /// The state that later blocks depend on, to compare a chain with its replay.
    pub fn state(&self) -> Dg { let t = self.next(); let set = |m: &HashMap<Dg, u64>| { let mut l: Vec<_> = m.iter().filter(|e| *e.1 >= t).map(|e| [&e.0[..], &[*e.1]].concat()).collect(); l.sort(); l.concat() };
        let mut c: Vec<_> = self.utxo.iter().map(|e| [&e.0 .0[..], &[e.0 .1 as u64, e.1 .1], &e.1 .0].concat()).collect(); c.sort();
        b2("HN state", &bytes(&[set(&self.fwd), set(&self.bw), c.concat(), self.anchor(self.tip()).words(), self.ring.root().to_vec(), vec![self.pool as u64, self.closed.len() as u64], self.open.values().flat_map(|r| r.root()).collect()].concat())) }
}
