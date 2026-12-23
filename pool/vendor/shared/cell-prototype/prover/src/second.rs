//! The region's table M2 and the sumcheck that folds claims on it.
//! Variables, in order: row lane (6), column lane (6), row (nr), block (s), word (8), matrix (2: A', B', C', product lane).
use crate::fast::{bind, dot8, msg, F8, W8}; use crate::field::*; use crate::lane::{Phi, Rows}; use crate::product::{gatew, ByLeaf}; use crate::region::Region; use crate::verify::{bil, dot};
use rayon::prelude::*; use std::sync::OnceLock;

/// Row variables of the bit lane and of the product lane.
fn rows(q: &Region) -> (usize, usize) { (8 + q.s, q.x.as_ref().map_or(0, |x| x.e() + 2)) }
pub fn nr(q: &Region) -> usize { let (a, b) = rows(q); a.max(b) }
pub fn vars(q: &Region) -> usize { 22 + nr(q) + q.s }
/// Vectors of eight words that hold a block's part of the region.
fn width(q: &Region) -> usize { q.pos.iter().fold(0, |m, p| m.max(*p as usize & 255)) / 8 + 1 }
fn hi(p: &[F]) -> F { p.iter().fold(F::ONE, |s, x| s * (F::ONE + *x)) }
fn eq(p: &[F]) -> Vec<F> { eq_table(p, F::ONE) }

/// The weight lr x lc x eq(row) x eq(blk) x eq(word) x sel. kept: node weights and lane table of the bit rows, if known; product: the lane table of the product rows.
#[derive(Clone)] pub struct Weight { pub lr: Vec<F>, pub lc: Vec<F>, pub row: Vec<F>, pub blk: Vec<F>, pub word: Vec<F>, pub sel: [F; 4], pub kept: Option<(Vec<F>, Vec<F>)>, pub product: Option<Vec<F>> }
impl Weight {
    /// eq(point, .)
    pub fn at(q: &Region, p: &[F]) -> Weight { let (n, s) = (12 + nr(q), q.s);
        Weight { lr: eq(&p[..6]), lc: eq(&p[6..12]), row: p[12..n].to_vec(), blk: p[n..n + s].to_vec(), word: p[n + s..n + s + 8].to_vec(), sel: eq(&p[n + s + 8..n + s + 10]).try_into().unwrap(), kept: None, product: None } }
    fn bits(&self) -> Option<[F; 3]> { let c = [self.sel[0], self.sel[1], self.sel[2]]; c.iter().any(|x| !x.is_zero()).then_some(c) }
    fn column(&self) -> Vec<F> { [&self.word[..], &self.blk].concat() }
    fn keep(&mut self, q: &Region) { if let (None, Some(c)) = (&self.kept, self.bits()) { let x = &self.row[..rows(q).0]; let a = q.pl.back(c, x); let g = q.pl.lanes(&a, x, &self.column()); self.kept = Some((a, g)); } }
    /// M2 summed over all but the lanes
    fn lanes(&mut self, q: &Region) -> Vec<F> { self.row.resize(nr(q), F::ZERO); self.keep(q); let (a, b) = rows(q);
        let mut g = self.kept.as_mut().map_or(vec![F::ZERO; 4096], |k| { let (h, g) = (hi(&self.row[a..]), std::mem::take(&mut k.1)); if h == F::ONE { g } else { g.iter().map(|x| *x * h).collect() } });
        if let (Some(t), false) = (&q.x, self.sel[3].is_zero()) { let h = self.sel[3] * hi(&self.row[b..]);
            for (o, x) in g.iter_mut().zip(self.product.take().filter(|_| h == F::ONE).unwrap_or_else(|| t.lanes(h, &self.row, &eq(&self.word), &eq(&self.blk)))) { *o += x; } } g }
}
/// M2 at a point.
pub fn value(q: &Region, p: &[F]) -> F { let mut w = Weight::at(q, p); let (a, b) = rows(q); w.keep(q);
    let bits = w.kept.as_ref().map_or(F::ZERO, |k| bil(&k.1, &w.lr, &w.lc) * hi(&w.row[a..]));
    bits + q.x.as_ref().map_or(F::ZERO, |t| crate::verify::product_value(t, &p[..6], &w.row[..b], &w.column(), &w.lc) * w.sel[3] * hi(&w.row[b..])) }
/// M2 at a point, summed entry by entry over the constraints that the region's digest covers.
pub fn value_by_entries(q: &Region, p: &[F]) -> F { let w = Weight::at(q, p); let (er, ec) = (eq(&w.row), eq(&w.column())); let mut s = [Wide::zero(); 3];
    let lanes: Vec<F> = w.lc.iter().flat_map(|c| w.lr.iter().map(move |r| *r * *c)).collect(); let (mut last, mut u) = ((!0, !0), F::ZERO);
    q.entries(|k, a, i, b, j| { if last != (a, b) { (last, u) = ((a, b), er[a] * ec[b]); } s[k].acc(u.wide(&lanes[i + 64 * j])); });
    let mut v = (0..3).fold(F::ZERO, |v, k| v + s[k].red() * w.sel[k]);
    if let Some(t) = &q.x { let (es, eg, gw) = (eq(&w.row[..4]), eq(&w.row[8..]), gatew(&w.row[4..8])); let mut s = F::ZERO;
        t.entries(&q.pos, |grp, gate, slot, i, b, j, c| s += c * eg[grp] * gw[gate] * es[slot] * ec[b] * lanes[i + 64 * j]); v += s * w.sel[3]; } v }
/// M2 at a point, from the items of the region's text alone: the evaluator test compares value with this.
pub fn value_from_text(q: &Region, p: &[F]) -> F { use crate::{product::Leaf, region::Node};
    let w = Weight::at(q, p); let (er, ej, eb) = (eq(&w.row), eq(&w.word), eq(&w.blk)); let ec: Vec<F> = q.pos.iter().map(|p| ej[*p as usize & 255] * eb[*p as usize >> 8]).collect();
    let mask: Vec<F> = q.tau.iter().map(|&(m, r)| (0..64).filter(|l| m >> l & 1 == 1).fold(F::ZERO, |s, l| s + w.lr[(l + r as usize) % 64] * w.lc[l])).collect();
    let mut n: Vec<F> = vec![];
    for x in &q.nodes { n.push(match *x { Node::Id(i) => ec[i as usize] * mask[0], Node::Xor(a, b) => n[a as usize] + n[b as usize],
        Node::Sum(a, b) => q.lf[a as usize..b as usize].iter().fold(F::ZERO, |s, l| s + ec[l.0 as usize] * mask[l.1 as usize]) }); }
    let bits = q.rows.iter().zip(&q.rpos).fold(F::ZERO, |s, (r, at)| s + er[256 * (q.base + *at as usize / 192) + *at as usize % 192] * dot(&w.sel[..3], &r.map(|x| n[x as usize])));
    let Some(t) = &q.x else { return bits }; let (es, eg, gw, one) = (eq(&w.row[..4]), eq(&w.row[8..]), gatew(&w.row[4..8]), ec[0] * w.lc[0]);
    // per class: the lanes' weight on the constant, and on monomial m of group g
    let class: Vec<[[F; 8]; 4]> = t.cls.iter().map(|c| { let mut o = [[F::ZERO; 8]; 4];
        for (l, &(g, i, k)) in c.l.iter().enumerate() { let a = &t.tab[k as usize].a; o[0][0] += w.lr[l] * a[0]; for m in 1..1 << c.n { o[g as usize][m] += w.lr[l] * a[m] * w.lc[i as usize]; } } o }).collect();
    let power: Vec<F> = (0..64).map(|b| (0..64).fold(F::ZERO, |s, i| s + w.lc[i].mulk((0..b).fold(1 << i, |x, _| kmul(x, x))))).collect();
    let words = |x: u32| dot(&w.lr, &ec[x as usize..]);
    bits + w.sel[3] * t.rows.iter().zip(&eg).fold(F::ZERO, |s, (row, e)| s + *e * (0..90).fold(F::ZERO, |s, i| s + gw[i / 9] * es[i % 9] * match row[i / 9][i % 9] { Leaf::Z => F::ZERO,
        Leaf::D(c, x) => (0..4).fold(class[c as usize][0][0] * one, |s, g| { let [a, b] = x[g]; let at = [a, a + 1, b, a + 2, b + 1, b + 2, b + 3];
            (1..1 << t.cls[c as usize].n).filter(|m| !class[c as usize][g][*m].is_zero()).fold(s, |s, m| s + class[c as usize][g][m] * ec[at[m - 1] as usize]) }),
        Leaf::Fr(x, b, o) => words(x) * power[b as usize] + if o { one } else { F::ZERO },
        Leaf::Fw(x) => (words(x) + F::Y * words(x + 64) + F::Y2 * words(x + 128)) * power[0] })) }

type Pairs = Vec<(Vec<F>, Vec<F>)>;
/// A table in rows of 64, under weights lo x hi: six rounds run on the sum of the rows, and the rest on each row's fold.
struct Split { m: Vec<F8>, hi: Vec<F> }
impl Split {
    fn low(m: &[F], lo: Vec<F>, hi: Vec<F>) -> (Split, (Vec<F>, Vec<F>)) { let (m, mut w) = (F8::pack(m), [W8::zero(); 8]);
        for (r, e) in m.chunks(8).zip(&hi) { let e = F8::all(e); for (w, x) in w.iter_mut().zip(r) { w.fma(*x, e); } } let s = w.iter().flat_map(|w| w.red().un()).collect(); (Split { m, hi }, (lo, s)) }
    fn high(&self, k: F, e: &[F8]) -> (Vec<F>, Vec<F>) { let mut m: Vec<F> = self.m.chunks(8).map(|r| dot8(r, e)).collect(); m.resize(self.hi.len(), F::ZERO); (self.hi.iter().map(|x| *x * k).collect(), m) }
}
/// Tables that the rounds after the lanes share.
#[derive(Default)] pub struct Shared(OnceLock<Phi>);
/// The prover's side: call msg, then bind with the challenge, for each round. After the last variable it goes on with the factor 1 + x.
pub struct Prover<'a> { q: &'a Region, sh: &'a Shared, cl: Vec<Weight>, /** each claim's factor from the finished groups of variables */ k: Vec<F>, r: Vec<F>, ps: Pairs, split: Vec<Split>,
    rows: Vec<(usize, Rows<'a>)>, px: Option<[Vec<F>; 4]>, leaf: Vec<(usize, ByLeaf)>, /** pairs of the product rows */ lo: Pairs, left: Vec<Vec<F8>>, pm: Vec<Vec<F>>, tail: F }
impl<'a> Prover<'a> {
    pub fn new(q: &'a Region, sh: &'a Shared, mut cl: Vec<Weight>, mu: &[F]) -> Prover<'a> {
        let (split, ps) = cl.par_iter_mut().zip(mu).map(|(w, m)| { let g = w.lanes(q); Split::low(&g, w.lr.iter().map(|x| *x * *m).collect(), w.lc.clone()) }).unzip();
        Prover { q, sh, cl, k: vec![], r: vec![], ps, split, rows: vec![], px: None, leaf: vec![], lo: vec![], left: vec![], pm: vec![], tail: F::ZERO } }
    /// The batch of the true values.
    pub fn sum(&self) -> F { assert!(self.r.is_empty()); self.ps.iter().fold(F::ZERO, |s, p| s + dot(&p.0, &p.1)) }
    pub fn msg(&self) -> [F; 2] { if self.r.len() >= vars(self.q) { return [self.tail, F::ZERO]; }
        [msg(&self.ps), msg(&self.lo)].into_iter().chain(self.rows.iter().map(|x| x.1.msg())).fold([F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]) }
    /// M2 at the challenges, once they are all drawn.
    pub fn value(&self) -> F { self.ps[0].1[0] }
    fn high(&mut self, from: usize) { let e = F8::pack(&eq(&self.r[from..])); self.ps = std::mem::take(&mut self.split).par_iter().zip(&self.ps).map(|(s, p)| s.high(p.0[0], &e)).collect(); }
    pub fn bind(&mut self, x: F) { let (q, n) = (self.q, nr(self.q)); self.r.push(x); let i = self.r.len();
        if i > vars(q) { self.tail = self.tail * (F::ONE + x); return; }
        bind(&mut self.ps, x); bind(&mut self.lo, x); self.rows.par_iter_mut().for_each(|p| p.1.fold(x));
        if i == 6 { self.high(0) }
        if i == 12 { self.start_rows() }
        if i == 18 { let e = |w: &Weight| w.row[..6].iter().zip(&self.r[12..]).fold(F::ONE, |s, (a, b)| s * (F::ONE + *a + *b));
            (self.split, self.ps) = std::mem::take(&mut self.rows).into_par_iter().map(|(j, mut p)| { let w = &self.cl[j]; Split::low(&p.ps.pop().unwrap().1, eq_table(&w.row[6..12], self.k[j] * e(w)), eq(&w.row[12..])) }).unzip(); }
        if i == 20 { let (es, gw) = (eq(&self.r[12..16]), gatew(&self.r[16..20])); let e: Vec<F> = gw.iter().flat_map(|g| es[..9].iter().map(move |s| *g * *s)).collect();
            self.lo = std::mem::take(&mut self.leaf).par_iter().zip(&self.lo).map(|((j, v), p)| { let mut m = v.in_groups(&e); m.resize(1 << (n - 8), F::ZERO); (eq_table(&self.cl[*j].row[8..], p.0[0]), m) }).collect(); }
        if i == 24 { self.high(18) }
        if i == 12 + n { self.start_blocks() }
        if i == 12 + n + q.s { let eb = eq(&self.r[12 + n..]); self.k = self.ps.iter().map(|p| p.0[0]).collect();
            self.pm = std::mem::take(&mut self.left).par_iter().map(|l| { let mut w = vec![W8::zero(); width(q)]; for (c, e) in l.chunks(w.len()).zip(&eb[q.base..]) { let e = F8::all(e); for (w, c) in w.iter_mut().zip(c) { w.fma(*c, e); } }
                let mut o: Vec<F> = w.iter().flat_map(|w| w.red().un()).collect(); o.resize(256, F::ZERO); o }).collect();
            self.ps = self.cl.iter().zip(&self.k).map(|(w, k)| (eq_table(&w.word, *k), (0..256).map(|j| dot(&w.sel, &[0, 1, 2, 3].map(|m| self.pm[m][j]))).collect())).collect(); }
        if i == 20 + n + q.s { let ew = eq(&self.r[12 + n + q.s..]);
            self.ps = vec![((0..4).map(|m| self.cl.iter().zip(&self.ps).fold(F::ZERO, |s, (w, p)| s + w.sel[m] * p.0[0])).collect(), self.pm.iter().map(|m| dot(m, &ew)).collect())]; }
        if i == vars(q) { self.tail = self.ps[0].0[0] * self.ps[0].1[0]; } }
    fn start_rows(&mut self) { let q = self.q; let (a, _) = rows(q); let (lr, lc) = (eq(&self.r[..6]), eq(&self.r[6..12])); self.k = self.ps.iter().map(|p| p.0[0]).collect(); self.ps = vec![];
        let ph = self.sh.0.get_or_init(|| q.pl.phi(&lr, &lc)); self.px = q.x.as_ref().map(|t| t.phi(&lr, &lc)); let (cl, k, px) = (&self.cl, &self.k, &self.px);
        self.rows = (0..cl.len()).into_par_iter().filter_map(|j| { let w = &cl[j]; Some((j, Rows::new(&q.pl, ph, w.bits()?, &w.row[..a], &w.column(), &w.kept.as_ref()?.0, k[j] * hi(&w.row[a..])))) }).collect();
        self.leaf = (0..cl.len()).into_par_iter().filter(|j| !cl[*j].sel[3].is_zero()).filter_map(|j| Some((j, q.x.as_ref()?.right_by_leaf(px.as_ref()?, &eq(&cl[j].word), &eq(&cl[j].blk))))).collect();
        self.lo = self.leaf.par_iter().map(|(j, v)| { let w = &cl[*j]; let s = v.over_groups(&eq(&w.row[8..]));
            (eq_table(&w.row[..8], k[*j] * w.sel[3]), (0..256).map(|i| { let g = i >> 4; if i & 15 > 8 { F::ZERO } else { s[9 * if g < 8 { g } else { 8 + g % 2 } + (i & 15)] } }).collect()) }).collect();
        for w in &mut self.cl { w.kept = None; } }
    fn start_blocks(&mut self) { let q = self.q; let ((a, b), pr) = (rows(q), &self.r[12..]); let ph = self.sh.0.get().unwrap(); self.lo = vec![]; let nv = width(q);
        self.left = (0..4).into_par_iter().map(|m| { let o = if m < 3 { let mut c = [F::ZERO; 3]; c[m] = hi(&pr[a..]); q.pl.left(c, &pr[..a], ph) }
                else { q.x.as_ref().map_or(vec![F::ZERO; 256 * (q.base + q.nblk)], |t| t.left_dense(hi(&pr[b..]), pr, self.px.as_ref().unwrap())) };
            o.chunks(256).skip(q.base).take(q.nblk).flat_map(|r| F8::pack(&r[..8 * nv])).collect() }).collect();
        let e: Vec<(F, Vec<(usize, Vec<F8>)>)> = self.cl.iter().zip(&self.k).map(|(w, k)| (w.row.iter().zip(pr).fold(*k, |s, (a, b)| s * (F::ONE + *a + *b)),
            (0..4).filter(|m| !w.sel[*m].is_zero()).map(|m| (m, F8::pack(&eq_table(&w.word, w.sel[m])[..8 * nv]))).collect())).collect();
        // eight blocks at a time, so that their rows stay in cache across the claims
        let left = &self.left; let n: Vec<Vec<F>> = (0..q.nblk.div_ceil(8)).into_par_iter().map(|g| e.iter().flat_map(|e| (8 * g..8 * g + 8).map(move |b| { let mut w = W8::zero();
            if b < q.nblk { for (m, e) in &e.1 { for (x, y) in left[*m][nv * b..nv * b + nv].iter().zip(e) { w.fma(*x, *y); } } } w.sum() })).collect()).collect();
        self.ps = self.cl.iter().zip(&e).enumerate().map(|(j, (w, e))| { let mut m = vec![F::ZERO; q.base]; m.extend(n.iter().flat_map(|g| &g[8 * j..8 * j + 8])); m.resize(1 << q.s, F::ZERO); (eq_table(&w.blk, e.0), m) }).collect(); }
}
