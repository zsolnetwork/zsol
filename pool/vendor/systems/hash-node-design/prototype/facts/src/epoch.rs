//! The trees of rule K5: append-only trees, epoch and suffix trees, the epoch chain and the ring of anchors.
//! All are sparse, so a tree of full depth costs only what it holds.
use crate::values::{self, climb, gap_leaf, kh, less, Path};
use crate::*;
use prover::hash::{bcast, compress16, transpose16, V};
use prover::arch::*; use std::collections::BTreeMap;

/// out[i] = KH(c[stride * i], c[stride * i + 1]), sixteen at a time.
fn hash_pairs(g: &'static str, c: &[Dg], stride: usize, out: &mut [Dg]) {
    let n = out.len() & !15;
    assert!(out.is_empty() || c.len() >= stride * (out.len() - 1) + 2);
    unsafe {
        let (k, z) = (bcast(&base::kdom(g)), _mm512_setzero_si512());
        for p in (0..n).step_by(16) {
            let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512(c.as_ptr().add(stride * (p + l)) as *const _));
            transpose16(&mut m);
            let mut o = compress16(&k, &m, z, z);
            transpose16(&mut o);
            for l in 0..16 { _mm256_storeu_si256(out.as_mut_ptr().add(p + l) as *mut _, _mm512_castsi512_si256(o[l])); }
        }
    }
    for i in n..out.len() { out[i] = kh(g, &[&c[stride * i], &c[stride * i + 1]]); }
}
/// The next level up; an unpaired node meets the empty value.
fn level_up(g: &'static str, c: &[Dg], empty: &Dg) -> Vec<Dg> {
    let mut o = vec![Z; c.len().div_ceil(2)];
    hash_pairs(g, c, 2, &mut o[..c.len() / 2]);
    if c.len() % 2 == 1 { o[c.len() / 2] = kh(g, &[&c[c.len() - 1], empty]); }
    o
}
fn empties(g: &'static str, leaf: Dg) -> Vec<Dg> { let mut e = vec![leaf]; for l in 0..40 { e.push(kh(g, &[&e[l], &e[l]])); } e }
/// Roots of empty subtrees of an append-only tree, by height.
pub fn empty_nt() -> &'static [Dg] { static E: std::sync::OnceLock<Vec<Dg>> = std::sync::OnceLock::new(); E.get_or_init(|| empties("nt", Z)) }
/// Roots of subtrees of padding in an epoch tree, by height.
pub fn empty_gn() -> &'static [Dg] { static E: std::sync::OnceLock<Vec<Dg>> = std::sync::OnceLock::new(); E.get_or_init(|| empties("gn", gap_leaf(&Z, &Z))) }
/// The levels 0..=depth over a prefix of the leaves.
fn levels(g: &'static str, leaves: Vec<Dg>, depth: usize, empty: &[Dg]) -> Vec<Vec<Dg>> {
    let mut t = vec![leaves];
    for l in 0..depth { let u = level_up(g, &t[l], &empty[l]); t.push(u); }
    t
}
fn path_in(t: &[Vec<Dg>], i: usize, empty: &[Dg]) -> Path {
    (0..t.len() - 1).map(|l| (i >> l & 1 == 1, *t[l].get(i >> l ^ 1).unwrap_or(&empty[l]))).collect()
}

/// Levels above a block's subtree.
pub const SLOT_BITS: usize = 13;
/// The slot of block t in the tree of epoch j.
pub fn slot(p: &Params, j: u64, t: u64) -> usize { (t as i64 - p.cl(j as i64 - 1) + 190) as usize }
/// The most values that one block may add to one epoch (rule K0).
pub fn block_cap(p: &Params) -> u64 { (1 << p.tier).min(((1u64 << p.dg) - (1 << 16.min(p.dg - 1)) - 1) / (p.e() + 191)) }
/// The root of one block's subtree.
pub fn block_root(tier: usize, vals: &[Dg]) -> Dg { *levels("nt", vals.to_vec(), tier, empty_nt())[tier].first().unwrap_or(&empty_nt()[tier]) }
/// The path of value i to the root of its block's subtree.
pub fn block_path(tier: usize, vals: &[Dg], i: usize) -> Path { path_in(&levels("nt", vals.to_vec(), tier, empty_nt()), i, empty_nt()) }

/// The append-only tree r_j. The values are kept beside it until they are dropped.
#[derive(Clone, Debug, PartialEq)]
pub struct AppendTree { pub tier: usize, top: Vec<BTreeMap<usize, Dg>>, pub blocks: BTreeMap<usize, Vec<Dg>> }
impl AppendTree {
    pub fn new(p: &Params) -> AppendTree { AppendTree { tier: p.tier, top: vec![BTreeMap::new(); SLOT_BITS + 1], blocks: BTreeMap::new() } }
    fn node(&self, l: usize, i: usize) -> Dg { *self.top[l].get(&i).unwrap_or(&empty_nt()[self.tier + l]) }
    fn set(&mut self, slot: usize, mut x: Dg) {
        for l in 0..=SLOT_BITS { let i = slot >> l;
            if x == empty_nt()[self.tier + l] { self.top[l].remove(&i); } else { self.top[l].insert(i, x); }
            if l < SLOT_BITS { x = kh("nt", &[&self.node(l, i & !1), &self.node(l, i | 1)]); } }
    }
    /// Record a block's values at its slot.
    pub fn push(&mut self, slot: usize, vals: &[Dg]) {
        assert!(slot < 1 << SLOT_BITS && vals.len() <= 1 << self.tier);
        if !vals.is_empty() { self.set(slot, block_root(self.tier, vals)); self.blocks.insert(slot, vals.to_vec()); }
    }
    /// Undo push.
    pub fn pop(&mut self, slot: usize) { if self.top[0].contains_key(&slot) { self.set(slot, empty_nt()[self.tier]); } self.blocks.remove(&slot); }
    pub fn root(&self) -> Dg { self.node(SLOT_BITS, 0) }
    /// The upper part of a path, from a block's root.
    pub fn slot_path(&self, slot: usize) -> Path { (0..SLOT_BITS).map(|l| (slot >> l & 1 == 1, self.node(l, slot >> l ^ 1))).collect() }
    pub fn path(&self, slot: usize, i: usize) -> Path { [block_path(self.tier, &self.blocks[&slot], i), self.slot_path(slot)].concat() }
    pub fn find(&self, x: &Dg) -> Option<(usize, usize)> { self.blocks.iter().find_map(|(s, v)| Some((*s, v.iter().position(|y| y == x)?))) }
    /// The values from a slot on, in block order.
    pub fn values(&self, from: usize) -> Vec<Dg> { self.blocks.range(from..).flat_map(|b| b.1.iter().copied()).collect() }
    pub fn len(&self) -> usize { self.blocks.values().map(|v| v.len()).sum() }
}

/// Sort as 256-bit numbers: one pass of buckets on the top bits, then each bucket.
pub fn sort(v: Vec<Dg>) -> Vec<Dg> {
    let cmp = |a: &Dg, b: &Dg| a.iter().rev().cmp(b.iter().rev());
    if v.len() < 1 << 12 { let mut v = v; v.sort_unstable_by(cmp); return v; }
    let split = |src: &[Dg], dst: &mut [Dg], shift: u32, bits: u32| -> Vec<usize> {
        let key = |x: &Dg| (x[3] >> shift) as usize & ((1 << bits) - 1);
        let mut at = vec![0usize; (1 << bits) + 1];
        for x in src { at[key(x) + 1] += 1; }
        for i in 0..1 << bits { at[i + 1] += at[i]; }
        let ends = at.clone();
        for x in src { let k = key(x); dst[at[k]] = *x; at[k] += 1; }
        ends };
    let total = v.len().ilog2().saturating_sub(3); let first = total.min(11); let second = (total - first).min(16);
    let mut o = vec![Z; v.len()]; let ends = split(&v, &mut o, 64 - first, first); let mut v = v;
    for b in ends.windows(2) { let (src, dst) = (&o[b[0]..b[1]], &mut v[b[0]..b[1]]);
        for c in split(src, dst, 64 - first - second, second).windows(2) { dst[c[0]..c[1]].sort_unstable_by(cmp); } }
    v
}

/// A gap leaf with its path.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Exclusion { pub lo: Dg, pub hi: Dg, pub path: Path }
impl Exclusion {
    pub fn root(&self) -> Dg { climb("gn", &gap_leaf(&self.lo, &self.hi), &self.path) }
    /// The root under which x is absent, if the gap holds it and the path has the depth.
    pub fn excludes(&self, x: &Dg, depth: usize) -> Option<Dg> { (less(&self.lo, x) && less(x, &self.hi) && self.path.len() == depth).then(|| self.root()) }
    /// the two values, the position and the siblings
    pub fn bytes(&self) -> usize { 64 + 8 + 32 * self.path.len() }
}

/// The part of an epoch tree from level sw up, which the list of digests at that level and aux determine.
#[derive(Clone, Debug, PartialEq)]
pub struct Top { pub dg: usize, pub sw: usize, lv: Vec<Vec<Dg>>, ones: Vec<Dg>, pub aux: Dg }
impl Top {
    /// None unless the list is shorter than the level.
    pub fn new(dg: usize, sw: usize, list: Vec<Dg>, aux: Dg) -> Option<Top> {
        if !base::need("list.short", list.len() < 1 << (dg - sw)) || list.len() > 1 << (dg - sw) { return None; }
        let e = empty_gn(); let mut ones = vec![gap_leaf(&MAX_DIGEST, &aux)];
        for l in 0..sw { ones.push(kh("gn", &[&e[l], &ones[l]])); }
        let mut lv = vec![list];
        for l in sw..dg { let (last, c) = ((1usize << (dg - l)) - 1, &lv[l - sw]);
            if let Some(x) = c.get(last) { ones[l] = *x; }
            ones.push(kh("gn", &[c.get(last - 1).unwrap_or(&e[l]), &ones[l]]));
            let u = level_up("gn", &c[..c.len().min(last - 1)], &e[l]); lv.push(u); }
        Some(Top { dg, sw, lv, ones, aux })
    }
    pub fn root(&self) -> Dg { self.ones[self.dg] }
    pub fn list(&self) -> &[Dg] { &self.lv[0] }
    fn node(&self, l: usize, i: usize) -> Dg { if i + 1 == 1 << (self.dg - l) { self.ones[l] } else { *self.lv[l - self.sw].get(i).unwrap_or(&empty_gn()[l]) } }
    /// The path from digest i of the list.
    pub fn path(&self, i: usize) -> Path { (self.sw..self.dg).map(|l| { let i = i >> (l - self.sw); (i & 1 == 1, self.node(l, i ^ 1)) }).collect() }
    /// The siblings of the all-ones path, from the last leaf.
    pub fn ones(&self) -> Path { (0..self.sw).map(|l| (true, empty_gn()[l])).chain(self.path((1 << (self.dg - self.sw)) - 1)).collect() }
}
/// The length of the list for a tree over n values.
pub fn list_len(n: usize, sw: usize) -> usize { (n + 1).div_ceil(1 << sw) }
/// The levels of one block of 2^sw leaves; ys holds the bounds of its gaps.
fn gap_block(ys: &[Dg], sw: usize) -> Vec<Vec<Dg>> { let mut l = vec![Z; ys.len() - 1]; hash_pairs("gl", ys, 1, &mut l); levels("gn", l, sw, empty_gn()) }
/// The exclusion path for gap i of a block, if the block hashes to digest b of the list.
pub fn exclusion_in(top: &Top, b: usize, ys: &[Dg], i: usize) -> Option<Exclusion> { let t = gap_block(ys, top.sw);
    (top.list().get(b) == Some(&t[top.sw][0])).then(|| Exclusion { lo: ys[i], hi: ys[i + 1], path: [path_in(&t, i, empty_gn()), top.path(b)].concat() }) }

/// An epoch tree or a suffix tree: the sorted list 0, y_1 .. y_n, max and the levels from sw up.
#[derive(Clone, Debug, PartialEq)]
pub struct EpochTree { pub ys: Vec<Dg>, pub top: Top }
impl EpochTree {
    /// None if the values do not fit.
    pub fn new(dg: usize, sw: usize, mut vals: Vec<Dg>, aux: Dg) -> Option<EpochTree> {
        vals.extend([Z, MAX_DIGEST]); let ys = sort(vals); let n = ys.len() - 1;
        let list = (0..n).step_by(1 << sw).map(|a| gap_block(&ys[a..=n.min(a + (1 << sw))], sw)[sw][0]).collect();
        Some(EpochTree { top: Top::new(dg, sw, list, aux)?, ys })
    }
    pub fn root(&self) -> Dg { self.top.root() }
    pub fn len(&self) -> usize { self.ys.len() - 2 }
    pub fn contains(&self, x: &Dg) -> bool { self.ys[1..self.ys.len() - 1].binary_search_by(|y| y.iter().rev().cmp(x.iter().rev())).is_ok() }
    /// The path of gap g.
    pub fn gap(&self, g: usize) -> Exclusion { let (sw, n) = (self.top.sw, self.ys.len() - 1); let a = g >> sw << sw; exclusion_in(&self.top, g >> sw, &self.ys[a..=n.min(a + (1 << sw))], g - a).unwrap() }
    /// None if x is recorded, 0 or max.
    pub fn exclusion(&self, x: &Dg) -> Option<Exclusion> { let g = self.ys.partition_point(|y| less(y, x)); (g > 0 && self.ys[g] != *x).then(|| self.gap(g - 1)) }
}
/// The levels of the tree over the roots of the suffix trees.
pub fn suffix_levels(roots: Vec<Dg>) -> Vec<Vec<Dg>> { let d = roots.len().ilog2() as usize; levels("gx", roots, d, &[Z; 16]) }
pub fn aux(r: &Dg, suffix_root: &Dg) -> Dg { kh("gx", &[r, suffix_root]) }

/// What an init needs: that cm was recorded in its epoch and that nf of that epoch was not.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Birth { /** T of the epoch before */ pub prev: Dg, /** siblings of the all-ones path */ pub ones: Path, /** path of cm in r */ pub at: Path,
    /** root of the suffix tree of cm's sub-period, and its path to the suffix root */ pub suffix: (Dg, Path), /** gap is in the epoch tree, not the suffix tree */ pub whole: bool, pub gap: Exclusion }
impl Birth {
    /// The link T that the evidence proves, by the tests of an init.
    pub fn link(&self, p: &Params, cm: &Dg, nf: &Dg) -> Option<Dg> {
        let sides = self.suffix.1.iter().map(|x| x.0).eq(self.at[self.at.len().saturating_sub(p.sx)..].iter().map(|x| x.0));
        if *cm == Z || self.at.len() != p.dr() || self.ones.len() != p.dg || !self.ones.iter().all(|x| x.0) || self.suffix.1.len() != p.sx || !sides { return None; }
        let sr = if p.sx == 0 { Z } else { climb("gx", &self.suffix.0, &self.suffix.1) };
        let s = climb("gn", &gap_leaf(&MAX_DIGEST, &aux(&climb("nt", cm, &self.at), &sr)), &self.ones);
        (self.gap.excludes(nf, p.dg)? == if self.whole || p.sx == 0 { s } else { self.suffix.0 }).then(|| values::chain_step(&self.prev, &s))
    }
    pub fn bytes(&self) -> usize { 32 * (1 + self.ones.len() + self.at.len()) + 8 + self.gap.bytes() + if self.suffix.1.is_empty() { 0 } else { 32 * (1 + self.suffix.1.len()) + 1 } }
}

/// A closed epoch, as a node that keeps its values holds it.
#[derive(Clone, Debug, PartialEq)]
pub struct Closed { pub r: AppendTree, pub s: EpochTree, pub suffix: Vec<EpochTree>, /** T_{j-1} */ pub prev: Dg, /** T_j */ pub t: Dg }
impl Closed {
    /// Sort the epoch and extend the chain. None if the values do not fit.
    pub fn new(p: &Params, sw: usize, r: AppendTree, prev: Dg) -> Option<Closed> {
        let suffix = (0..if p.sx == 0 { 0 } else { 1usize << p.sx }).map(|u| EpochTree::new(p.dg, sw, r.values(u << (SLOT_BITS - p.sx)), Z)).collect::<Option<Vec<_>>>()?;
        let sr = if p.sx == 0 { Z } else { suffix_levels(suffix.iter().map(|t| t.root()).collect())[p.sx][0] };
        let s = EpochTree::new(p.dg, sw, r.values(0), aux(&r.root(), &sr))?;
        Some(Closed { t: values::chain_step(&prev, &s.root()), r, s, suffix, prev })
    }
    /// What full nodes serve: the list of the epoch tree, then those of the suffix trees.
    pub fn lists(&self) -> Vec<Vec<Dg>> { [&self.s].into_iter().chain(&self.suffix).map(|t| t.top.list().to_vec()).collect() }
    pub fn birth(&self, p: &Params, cm: &Dg, nf: &Dg, whole: bool) -> Option<Birth> {
        let (slot, i) = self.r.find(cm)?; let (u, whole) = (slot >> (SLOT_BITS - p.sx), whole || p.sx == 0);
        let suffix = if p.sx == 0 { (Z, vec![]) } else { (self.suffix[u].root(), suffix_path(self.suffix.iter().map(|t| t.root()).collect(), u)) };
        Some(Birth { prev: self.prev, ones: self.s.top.ones(), at: self.r.path(slot, i), suffix, whole, gap: if whole { &self.s } else { &self.suffix[u] }.exclusion(nf)? })
    }
}
pub fn suffix_path(roots: Vec<Dg>, u: usize) -> Path { path_in(&suffix_levels(roots), u, &[Z; 16]) }

/// The ring W of the last 256 anchors; the anchor of block h sits at leaf (h + 1) mod 256.
#[derive(Clone, Debug, PartialEq)]
pub struct Ring(Vec<Vec<Dg>>);
impl Default for Ring { fn default() -> Ring { Ring(levels("wn", vec![Z; 256], 8, &[Z; 8])) } }
impl Ring {
    /// h is -1 for the first anchor.
    pub fn leaf(h: i64) -> usize { (h + 1) as usize % 256 }
    /// Returns the value that was there, to undo with.
    pub fn set(&mut self, leaf: usize, x: Dg) -> Dg { let old = std::mem::replace(&mut self.0[0][leaf], x);
        for l in 0..8 { let i = leaf >> l & !1; self.0[l + 1][i / 2] = kh("wn", &[&self.0[l][i], &self.0[l][i + 1]]); } old }
    pub fn root(&self) -> Dg { self.0[8][0] }
    pub fn path(&self, leaf: usize) -> Path { path_in(&self.0, leaf, &[Z; 8]) }
    /// The path of an anchor, if the ring holds it.
    pub fn find(&self, x: &Dg) -> Option<Path> { Some(self.path(self.0[0].iter().position(|y| y == x)?)) }
}

#[cfg(test)] mod tests { use super::*; use base::Rng;
    fn dense(g: &'static str, mut v: Vec<Dg>) -> Dg { while v.len() > 1 { v = v.chunks(2).map(|p| kh(g, &[&p[0], &p[1]])).collect(); } v[0] }
    #[test] fn epoch_tree_is_the_dense_tree() { let mut r = Rng::new(1);
        for (n, sw) in [(0, 2), (1, 0), (3, 2), (40, 3), (119, 3), (126, 0), (95, 5)] { let v: Vec<Dg> = (0..n).map(|_| r.dg()).collect(); let a = r.dg(); let t = EpochTree::new(7, sw, v.clone(), a).unwrap();
            let mut l: Vec<Dg> = t.ys.windows(2).map(|w| gap_leaf(&w[0], &w[1])).collect(); l.resize(127, gap_leaf(&Z, &Z)); l.push(gap_leaf(&MAX_DIGEST, &a));
            assert!(t.root() == dense("gn", l) && t.top.list().len() == list_len(n, sw) && climb("gn", &gap_leaf(&MAX_DIGEST, &a), &t.top.ones()) == t.root());
            for x in &v { assert!(t.contains(x) && t.exclusion(x).is_none()); } for _ in 0..20 { let x = r.dg(); assert_eq!(t.exclusion(&x).unwrap().excludes(&x, 7), Some(t.root())); } }
        assert!(EpochTree::new(7, 3, (0..120).map(|_| r.dg()).collect(), Z).is_none()); }
    #[test] fn sorting() { let mut r = Rng::new(2); let mut v: Vec<Dg> = (0..70000).map(|_| r.dg()).collect(); for i in 0..999 { v[i][3] = 5; v[i + 999][3] = !0; } let s = sort(v.clone()); v.sort_by(|a, b| a.iter().rev().cmp(b.iter().rev())); assert!(s == v); }
    #[test] fn append_tree_and_ring() { let p = Params { tier: 2, ..Params::SMALL }; let (mut r, mut t) = (Rng::new(3), AppendTree::new(&p)); let mut l = vec![Z; 4 << 13]; let e = t.clone();
        for s in [62, 63, 190, 4286] { let v: Vec<Dg> = (0..1 + s % 4).map(|_| r.dg()).collect(); l[4 * s..4 * s + v.len()].copy_from_slice(&v); t.push(s, &v); assert_eq!(climb("nt", &v[0], &t.path(s, 0)), t.root()); }
        assert_eq!(t.root(), dense("nt", l)); for s in [4286, 190, 63, 62] { t.pop(s); } assert!(t == e);
        let mut w = Ring::default(); let (x, o) = (r.dg(), w.root()); let old = w.set(7, x); assert_eq!(climb("wn", &x, &w.find(&x).unwrap()), w.root()); w.set(7, old); assert_eq!(w.root(), o);
        assert_eq!([block_cap(&Params::SMALL), block_cap(&Params::LARGE)], [62_600, 16_029_720]); }
    #[test] fn births() { for sx in [0, 3, 6] { let p = Params { sx, ..Params::SMALL }; let (mut r, mut t) = (Rng::new(4), AppendTree::new(&p)); let v: Vec<Dg> = (0..60).map(|_| r.dg()).collect();
        for (i, c) in v.chunks(20).enumerate() { t.push(100 + 1500 * i, c); } let c = Closed::new(&p, 11, t, [1; 4]).unwrap(); let x = r.dg();
        for whole in [false, true] { assert_eq!(c.birth(&p, &v[25], &x, whole).unwrap().link(&p, &v[25], &x), Some(c.t)); assert!(c.birth(&p, &v[25], &v[45], whole).is_none()); }
        assert_eq!(c.birth(&p, &v[25], &v[5], false).is_some(), sx > 0); } }
}
