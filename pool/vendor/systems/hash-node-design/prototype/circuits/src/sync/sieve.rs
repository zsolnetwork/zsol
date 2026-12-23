//! Mode W (Sections A.8 and BS.2): exclusion paths from the stream and one public level of each tree.
use facts::{epoch::*, values::{chain_step, less}, *};

struct Interval { n: usize, kept: Vec<Dg>, /** values strictly between are only counted */ drop: (Dg, Dg) }
/// For each interval between targets: a count, and the 2^sw least and greatest values.
pub struct Sieve { sw: usize, targets: Vec<Dg>, iv: Vec<Interval>, /** by the top 16 bits: the interval, if all such values are only counted */ quick: Vec<u16> }
const SLOW: u16 = u16::MAX;
impl Sieve {
    pub fn new(sw: usize, targets: &[Dg]) -> Sieve { let targets = sort(targets.to_vec()); assert!(targets.len() < SLOW as usize);
        Sieve { sw, iv: (0..=targets.len()).map(|_| Interval { n: 0, kept: vec![], drop: (MAX_DIGEST, Z) }).collect(), targets, quick: vec![SLOW; 1 << 16] } }
    pub fn feed(&mut self, vals: &[Dg]) { for v in vals { match self.quick[(v[3] >> 48) as usize] { SLOW => self.slow(v), i => self.iv[i as usize].n += 1 } } }
    fn slow(&mut self, v: &Dg) { let (i, w) = (self.targets.partition_point(|t| !less(v, t)), 1 << self.sw); let x = &mut self.iv[i]; x.n += 1;
        if less(&x.drop.0, v) && less(v, &x.drop.1) { return; } x.kept.push(*v);
        if x.kept.len() == 3 * w { let cmp = |a: &Dg, b: &Dg| a.iter().rev().cmp(b.iter().rev());
            x.kept.select_nth_unstable_by(w - 1, cmp); let lo = x.kept[w - 1]; x.kept[w..].select_nth_unstable_by(w, cmp); x.drop = (lo, x.kept[2 * w]); x.kept.drain(w..2 * w);
            for p in (x.drop.0[3] >> 48) + 1..x.drop.1[3] >> 48 { self.quick[p as usize] = i as u16; } } }
    /// Values fed.
    pub fn count(&self) -> usize { self.iv.iter().map(|x| x.n).sum() }
    pub fn bytes(&self) -> usize { self.iv.iter().map(|x| 32 * x.kept.capacity()).sum::<usize>() + 2 * self.quick.len() }
    /// The exclusion path of each target, in sorted order; None for one that was recorded.
    pub fn paths(mut self, top: &Top) -> Vec<(Dg, Option<Exclusion>)> { for x in &mut self.iv { x.kept = sort(std::mem::take(&mut x.kept)); }
        let mut start = vec![0]; for x in &self.iv { start.push(start.last().unwrap() + x.n); } let (n, w) = (self.count(), 1 << self.sw);
        // y_r of the sorted list, if it was kept
        let y = |r: usize| { if r == 0 { return Some(Z); } if r == n + 1 { return Some(MAX_DIGEST); }
            let i = start.partition_point(|s| *s < r) - 1; let (x, o) = (&self.iv[i], r - 1 - start[i]);
            if o < w { Some(x.kept[o]) } else if x.n - o <= w { Some(x.kept[x.kept.len() - (x.n - o)]) } else { None } };
        self.targets.iter().map(|t| { let g = start[self.targets.partition_point(|u| less(u, t)) + 1]; let a = g / w * w;
            let ys: Option<Vec<Dg>> = (a..=(n + 1).min(a + w)).map(y).collect();
            (*t, ys.and_then(|ys| exclusion_in(top, g / w, &ys, g - a)).filter(|e| e.excludes(t, top.dg).is_some())) }).collect() }
}

/// The digest lists of one epoch, once they have passed the wallet's tests.
pub struct Lists { pub s: Top, pub suffix: Vec<Top> }
/// counts: the wallet's own count of values, for the epoch tree and each suffix tree; r: the root from its own scan.
pub fn accept(p: &Params, sw: usize, lists: &[Vec<Dg>], counts: &[usize], r: &Dg, prev: &Dg, t: &Dg) -> Option<Lists> {
    if lists.len() != counts.len() || !base::need("list.length", lists.iter().zip(counts).all(|(l, n)| l.len() == list_len(*n, sw))) { return None; }
    let suffix = lists[1..].iter().map(|l| Top::new(p.dg, sw, l.clone(), Z)).collect::<Option<Vec<_>>>()?;
    let sr = if p.sx == 0 { Z } else { suffix_levels(suffix.iter().map(|t| t.root()).collect())[p.sx][0] };
    let s = Top::new(p.dg, sw, lists[0].clone(), aux(r, &sr))?;
    base::need("list.link", chain_step(prev, &s.root()) == *t).then_some(Lists { s, suffix })
}

/// What a wallet does with the values of one epoch as they stream by.
pub struct Reader { p: Params, sw: usize, mn: usize, pad: Dg, pub r: AppendTree, counts: Vec<usize>, /** values of the open sub-period */ buffer: Vec<Dg>, /** values before the epoch begins */ early: Vec<Dg>, period: usize,
    old: Vec<Dg>, main: Option<Sieve>, /** notes born in this epoch: (cm, nf, slot, path in the block) */ born: Vec<(Dg, Dg, usize, values::Path)>, late: Vec<(usize, Sieve)>, pub peak: usize }
/// The first slot of a block that lies in the epoch.
const OPEN: usize = 191;
impl Reader {
    /// mn: every sieve is padded to this number of targets, drawn from the key pad.
    pub fn new(p: &Params, sw: usize, mn: usize, pad: Dg) -> Reader { Reader { p: *p, sw, mn, pad, r: AppendTree::new(p), counts: vec![0; 1 << p.sx], buffer: vec![], early: vec![], period: 0, old: vec![], main: None, born: vec![], late: vec![], peak: 0 } }
    fn sieve(&self, mut t: Vec<Dg>, n: u64, past: &[Dg]) -> Sieve { for i in t.len()..self.mn { t.push(values::h2d("sieve pad", &[&self.pad, &[n, i as u64]])); } let mut s = Sieve::new(self.sw, &t); s.feed(past); s }
    fn of(&self, slot: usize) -> usize { slot >> (SLOT_BITS - self.p.sx) }
    /// The nullifier of an older note. It must come before the first block of the epoch itself.
    pub fn watch(&mut self, nf: Dg) -> bool { self.old.push(nf); self.main.is_none() }
    fn open(&mut self) { if self.main.is_none() { self.main = Some(self.sieve(self.old.clone(), 0, &self.early)); self.early = vec![]; } }
    /// Register the sieve for the notes born in the sub-period that ends, and empty the buffer.
    fn turn(&mut self) { let t = self.born.iter().filter(|b| self.of(b.2) == self.period).map(|b| b.1).collect(); let s = self.sieve(t, 1 + self.period as u64, &self.buffer); self.late.push((self.period, s)); self.buffer.clear(); }
    /// One block's values; mine lists the wallet's new notes among them, as (index, nf of this epoch).
    pub fn feed(&mut self, slot: usize, vals: &[Dg], mine: &[(usize, Dg)]) {
        if slot >= OPEN { self.open(); } if self.of(slot) > self.period { self.turn(); self.period = self.of(slot); }
        self.r.push(slot, vals); self.r.blocks.remove(&slot); let u = self.of(slot); self.counts[u] += vals.len();
        for (i, nf) in mine { self.born.push((vals[*i], *nf, slot, block_path(self.p.tier, vals, *i))); }
        for s in self.main.iter_mut().chain(self.late.iter_mut().map(|x| &mut x.1)) { s.feed(vals); }
        self.buffer.extend(vals); if self.main.is_none() { self.early.extend(vals); } self.peak = self.peak.max(self.buffer.len() + self.early.len()); }
    /// Test the lists. Returns the paths of the watched values and the evidence of each birth, by cm.
    pub fn close(mut self, lists: &[Vec<Dg>], prev: &Dg, t: &Dg) -> Option<(Vec<(Dg, Option<Exclusion>)>, Vec<(Dg, Option<Birth>)>)> { self.open(); self.turn();
        let from = |u: usize| self.counts[u..].iter().sum::<usize>(); let counts: Vec<usize> = [from(0)].into_iter().chain((0..if self.p.sx == 0 { 0 } else { 1 << self.p.sx }).map(from)).collect();
        let l = accept(&self.p, self.sw, lists, &counts, &self.r.root(), prev, t)?; let roots: Vec<Dg> = l.suffix.iter().map(|t| t.root()).collect();
        let old = self.main.take().unwrap().paths(&l.s).into_iter().filter(|x| self.old.contains(&x.0)).collect();
        let late: Vec<_> = std::mem::take(&mut self.late).into_iter().flat_map(|(u, s)| s.paths(if self.p.sx == 0 { &l.s } else { &l.suffix[u] }).into_iter().map(move |x| (u, x))).collect();
        let born = self.born.iter().map(|(cm, nf, slot, low)| { let u = self.of(*slot);
            (*cm, late.iter().find(|x| x.0 == u && x.1 .0 == *nf).and_then(|x| x.1 .1.clone()).map(|gap| Birth { prev: *prev, ones: l.s.ones(), at: [low.clone(), self.r.slot_path(*slot)].concat(),
                suffix: if self.p.sx == 0 { (Z, vec![]) } else { (roots[u], suffix_path(roots.clone(), u)) }, whole: self.p.sx == 0, gap })) }).collect();
        Some((old, born)) }
}
