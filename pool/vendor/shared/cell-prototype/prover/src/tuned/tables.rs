//! The glue matrices of several circuits as one structure, for claims about the matrix table.
//!
//! An entry of `fast::Comp` is a group (row, block, pattern). Circuits that verify the same kind of child begin with the
//! same groups, so we sort the groups into *classes* by the set of circuits that have them, and visit each class once.
//! At a selector point the weight of a group is a factor for its class times a factor for its slot, so all classes read
//! one table of patterns. Within a class, the groups of one row and block are merged under the sum of their patterns.
use super::packed::*;
use super::vector::{load, store};
use crate::circuit::*;
use crate::fast::{Comp, F8, W8};
use crate::field::*;
use crate::verify::dot;
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::Arc;

/// Rows of the copies on blocks of the same copy; rows of the copies on fixed blocks; single rows on fixed blocks.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Local,
    Global,
    Top,
}
/// Lists of pairs of 16-bit indices, one list for each key. Among neighbours, lists of equal length are adjacent, so that loops run evenly.
#[derive(Default)]
struct Lists {
    keys: Vec<u32>,
    /// (length, number of lists)
    runs: Vec<(u32, u32)>,
    pairs: Vec<[u16; 2]>,
}
impl Lists {
    fn new(mut v: Vec<(u32, u16, u16)>) -> Lists {
        v.sort_unstable();
        let mut c: Vec<_> = v.chunk_by(|a, b| a.0 == b.0).collect();
        c.chunks_mut(512).for_each(|c| c.sort_by_key(|x| x.len()));
        Lists {
            keys: c.iter().map(|x| x[0].0).collect(),
            runs: c.chunk_by(|a, b| a.len() == b.len()).map(|x| (x[0].len() as u32, x.len() as u32)).collect(),
            pairs: c.iter().flat_map(|x| x.iter().map(|x| [x.1, x.2])).collect(),
        }
    }
    /// f(key, sum of a[i] b[j] over the list)
    #[inline(always)]
    fn sums(&self, a: &[K], b: &[K], mut f: impl FnMut(usize, K)) {
        let (mut p, mut k) = (self.pairs.as_ptr(), self.keys.as_ptr());
        for &(len, n) in &self.runs {
            for _ in 0..n {
                unsafe {
                    let at = |p: *const [u16; 2]| (*a.get_unchecked((*p)[0] as usize), *b.get_unchecked((*p)[1] as usize));
                    let (mut s, e) = (Sum::zero(), p.add(len as usize));
                    if len & 1 == 1 {
                        let x = at(p);
                        s.fma(x.0, x.1);
                        p = p.add(1);
                    }
                    while p < e {
                        let (x, y) = (at(p), at(p.add(1)));
                        s.fma2(x.0, x.1, y.0, y.1);
                        p = p.add(2);
                    }
                    f(*k as usize, s.red());
                    k = k.add(1);
                }
            }
        }
    }
}
struct Part {
    kb: usize,
    kind: Kind,
    /// (block, pattern) by row, (row, pattern) by block, (row, block) by pattern. Pairs index tables of factors; the keys
    /// of rows and blocks are positions in the spaces named here.
    rows: Lists,
    blocks: Lists,
    patterns: Lists,
    spaces: [usize; 2],
    /// the block factors that rows reads
    span: (usize, usize),
}
struct Class {
    ids: Vec<usize>,
    /// the entries of the common table in use, and the terms of the sums that follow it, in runs as in Lists
    take: Vec<u32>,
    runs: Vec<(u32, u32)>,
    terms: Vec<u16>,
    parts: Vec<Part>,
}
/// The positions of a vector over rows or blocks. Index i stands for the 2^kb indices i 2^kb + c, with a factor by c if
/// copied. Positions below dense are their own indices.
struct Space {
    kb: usize,
    copied: bool,
    dense: usize,
    sparse: Vec<u32>,
    /// the class, if only one writes here; then its weight is applied last
    only: Option<usize>,
}
impl Space {
    fn new(kb: usize, copied: bool, mut v: Vec<(u32, usize)>) -> Space {
        let only = Some(v[0].1).filter(|c| v.iter().all(|x| x.1 == *c));
        v.sort_unstable();
        v.dedup_by_key(|x| x.0);
        let n = if kb > 5 { 0 } else { (0..v.len()).rev().find(|&i| (v[i].0 as usize) < 2 * (i + 1)).map_or(0, |i| i + 1) };
        let dense = if n > 0 { (v[n - 1].0 as usize + 1).next_multiple_of(256 >> kb) } else { 0 };
        Space { kb, copied, dense, sparse: v.iter().map(|x| x.0).filter(|x| *x as usize >= dense).collect(), only }
    }
    fn position(&self, i: u32) -> u32 {
        if (i as usize) < self.dense { i } else { (self.dense + self.sparse.binary_search(&i).unwrap()) as u32 }
    }
    fn zero(&self) -> Vec<F> {
        vec![F::ZERO; self.dense + self.sparse.len()]
    }
    /// o[l] += w sum over h of uh[h] v[256 h + l]; p gives the factors of the copies
    fn low(&self, v: &[F], w: F, uh: &[F], p: &[F], o: &mut [F]) {
        let (kb, q) = (self.kb, 256 >> self.kb);
        let mut col = vec![F::ZERO; q];
        if self.dense > 0 {
            for (j, c) in col.chunks_mut(8).enumerate() {
                let mut s = W8::zero();
                for (x, u) in v[..self.dense].chunks(q).zip(uh) {
                    s.fma(unsafe { load(x.as_ptr().add(8 * j)) }, F8::all(u));
                }
                unsafe { store(c.as_mut_ptr(), s.red()) };
            }
        }
        if !self.sparse.is_empty() {
            let mut s = vec![Sum::zero(); q];
            for (i, x) in self.sparse.iter().zip(&v[self.dense..]) {
                s[*i as usize & (q - 1)].fma(K::of(x), K::of(&uh[*i as usize >> (8 - kb)]));
            }
            col.iter_mut().zip(s).for_each(|(c, s)| *c += s.red().get());
        }
        let el = eq_table(&p[..kb * self.copied as usize], w);
        for (i, o) in o.iter_mut().enumerate() {
            *o += col[i >> kb] * el[i & (el.len() - 1)];
        }
    }
    /// o[h] += w sum over l of e[l] v[256 h + l]
    fn high(&self, v: &[F], w: F, e: &[F], p: &[F], o: &mut [F]) {
        let (kb, q) = (self.kb, 256 >> self.kb);
        let el = eq_table(&p[..kb * self.copied as usize], w);
        let f: Vec<F> = e.chunks(1 << kb).map(|c| if self.copied { dot(c, &el) } else { w * c.iter().fold(F::ZERO, |s, x| s + *x) }).collect();
        if self.dense > 0 {
            let f = F8::pack(&f);
            for (x, o) in v[..self.dense].chunks(q).zip(o.iter_mut()) {
                let mut s = W8::zero();
                for (j, f) in f.iter().enumerate() {
                    s.fma(unsafe { load(x.as_ptr().add(8 * j)) }, *f);
                }
                *o += s.sum();
            }
        }
        let mut x = v[self.dense..].iter();
        for c in self.sparse.chunk_by(|a, b| a >> (8 - kb) == b >> (8 - kb)) {
            let mut s = Sum::zero();
            c.iter().zip(&mut x).for_each(|(i, x)| s.fma(K::of(x), K::of(&f[*i as usize & (q - 1)])));
            o[c[0] as usize >> (8 - kb)] += s.red().get();
        }
    }
}
/// Which entries of the tables eq(p[kb..], .) are read: a prefix for each kb, and for kb = 0 some further indices.
#[derive(Default)]
struct Axis {
    len: [usize; 9],
    more: Vec<u32>,
}
struct Factors(Vec<K>, [usize; 9]);
impl Factors {
    fn of(&self, kb: usize) -> &[K] {
        &self.0[self.1[kb]..]
    }
}
impl Axis {
    fn index(&self, kb: usize, i: u32) -> Option<u16> {
        (if kb > 0 || (i as usize) < self.len[0] { i as usize } else { self.len[0] + self.more.binary_search(&i).unwrap() }).try_into().ok()
    }
    fn at(&self, p: &[F]) -> Factors {
        let (mut t, mut off) = (Vec::with_capacity(self.len.iter().sum::<usize>() + self.more.len() + 80), [0; 9]);
        for kb in 0..9 {
            off[kb] = t.len();
            if self.len[kb] > 0 {
                eq8(&p[kb.min(p.len())..], F::ONE, self.len[kb]).into_iter().for_each(|x| t.extend(K::unpack(x)));
                t.truncate(off[kb] + self.len[kb]);
            }
            if let (0, Some(last)) = (kb, self.more.last()) {
                let un = |v: Vec<F8>| -> Vec<K> { v.into_iter().flat_map(K::unpack).collect() };
                let (l, h) = (un(eq8(&p[..8], F::ONE, 256)), un(eq8(&p[8..], F::ONE, (*last as usize >> 8) + 1)));
                t.extend(self.more.iter().map(|&i| l[i as usize & 255].mul(h[i as usize >> 8])));
            }
        }
        Factors(t, off)
    }
}
pub struct Union {
    tab: Vec<(u8, u8, u8)>,
    ends: Vec<(u32, u32)>,
    unit: Vec<u32>,
    scaled: Vec<(u32, u64)>,
    classes: Vec<Class>,
    rows: Axis,
    blocks: Axis,
    /// over rows, over blocks
    spaces: [Vec<Space>; 2],
}
#[inline(always)]
fn times_y(a: F) -> F {
    let [x, y, z] = a.0;
    F([z, x ^ z, y])
}

impl Union {
    /// None for more than 64 circuits, or if an index does not fit in 16 bits.
    fn new(cs: &[(usize, &Comp)]) -> Option<Union> {
        if cs.len() > 64 {
            return None;
        }
        let mut u = Union { tab: vec![], ends: vec![], unit: vec![], scaled: vec![], classes: vec![], rows: Axis::default(), blocks: Axis::default(), spaces: Default::default() };
        let (mut tab, mut pat) = (HashMap::new(), HashMap::new());
        let tabs: Vec<Vec<u32>> = cs.iter().map(|(_, c)| c.tab.iter().map(|t| *tab.entry(*t).or_insert_with(|| { u.tab.push(*t); u.tab.len() as u32 - 1 })).collect()).collect();
        let mut all: Vec<(u64, u8)> = vec![];
        for (n, ((_, c), tabs)) in cs.iter().zip(&tabs).enumerate() {
            let (mut map, mut a, mut b) = (tabs.clone(), 0, 0);
            for &(x, y) in &c.pp {
                let un: Vec<u32> = c.un[a..x as usize].iter().map(|i| tabs[*i as usize]).collect();
                let tm: Vec<(u32, u64)> = c.tm[b..y as usize].iter().map(|e| (tabs[e.0 as usize], e.1)).collect();
                (a, b) = (x as usize, y as usize);
                map.push(*pat.entry((un.clone(), tm.clone())).or_insert_with(|| {
                    u.unit.extend(un);
                    u.scaled.extend(tm);
                    u.ends.push((u.unit.len() as u32, u.scaled.len() as u32));
                    (u.tab.len() + u.ends.len() - 1) as u32
                }));
            }
            let top: Vec<usize> = c.seg.iter().flat_map(|s| s.0..s.0 + s.1).collect();
            let mut i = 0;
            for (r, &e) in c.gp.iter().enumerate() {
                let (kind, kb, row) = if r < c.r { (Kind::Local, c.kb, r) } else if r < 2 * c.r { (Kind::Global, c.kb, r - c.r) } else { (Kind::Top, 0, top[r - 2 * c.r]) };
                for g in &c.g[i..e as usize] {
                    let blk = if (g.0 as usize) < c.nl { g.0 } else { c.fb[g.0 as usize - c.nl] };
                    assert!(row < 1 << 21 && blk < 1 << 19 && map[g.1 as usize] < 1 << 18);
                    all.push(((kind as u64) << 62 | (kb as u64) << 58 | (row as u64) << 37 | (blk as u64) << 18 | map[g.1 as usize] as u64, n as u8));
                }
                i = e as usize;
            }
        }
        all.par_sort_unstable();
        let mut sets: HashMap<u64, Vec<u64>> = HashMap::new();
        for c in all.chunk_by(|a, b| a.0 == b.0) {
            sets.entry(c.iter().fold(0, |m, x| m | 1 << x.1)).or_default().push(c[0].0);
        }
        for m in sets.keys().copied().collect::<Vec<_>>() {
            if m.count_ones() > 1 && sets[&m].len() * (m.count_ones() as usize - 1) < 3000 {
                let v = sets.remove(&m).unwrap();
                (0..64).filter(|i| m >> i & 1 == 1).for_each(|i| sets.entry(1 << i).or_default().extend(&v));
            }
        }
        let field = |x: u64| ([Kind::Local, Kind::Global, Kind::Top][(x >> 62) as usize], (x >> 58 & 15) as usize, (x >> 37 & 0x1fffff) as u32, (x >> 18 & 0x7ffff) as u32);
        for x in sets.values().flatten() {
            let (kind, kb, row, blk) = field(*x);
            if kind != Kind::Top {
                u.rows.len[kb] = u.rows.len[kb].max(row as usize + 1);
            }
            if kind == Kind::Local {
                u.blocks.len[kb] = u.blocks.len[kb].max(blk as usize + 1);
            }
        }
        for x in sets.values().flatten() {
            let (kind, _, row, blk) = field(*x);
            if kind == Kind::Top && row as usize >= u.rows.len[0] {
                u.rows.more.push(row);
            }
            if kind != Kind::Local && blk as usize >= u.blocks.len[0] {
                u.blocks.more.push(blk);
            }
        }
        for a in [&mut u.rows, &mut u.blocks] {
            a.more.sort_unstable();
            a.more.dedup();
        }
        let mut sets: Vec<(u64, Vec<u64>)> = sets.into_iter().collect();
        sets.sort_unstable_by_key(|x| x.0);
        // spaces are named by (kb, copied)
        let name = |axis: usize, kind: Kind, kb: usize| if axis == 0 { (kb, kind == Kind::Local && kb > 0) } else if kind == Kind::Local { (kb, kb > 0) } else { (0, false) };
        for axis in 0..2 {
            let mut m: std::collections::BTreeMap<_, Vec<_>> = Default::default();
            for (c, (_, v)) in sets.iter().enumerate() {
                for x in v {
                    let (kind, kb, row, blk) = field(*x);
                    m.entry(name(axis, kind, kb)).or_default().push(([row, blk][axis], c));
                }
            }
            u.spaces[axis] = m.into_iter().map(|((kb, copied), v)| Space::new(kb, copied, v)).collect();
        }
        let common = u.tab.len() + u.ends.len();
        u.classes = sets.into_par_iter().map(|(m, mut v)| {
            v.sort_unstable();
            let pattern = |x: &u64| (x & 0x3ffff) as u16;
            let mut sums: Vec<Vec<u16>> = v.chunk_by(|a, b| a >> 18 == b >> 18).filter(|q| q.len() > 1).map(|q| q.iter().map(pattern).collect()).collect();
            sums.sort_unstable_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
            sums.dedup();
            if common + sums.len() > 1 << 16 {
                return None;
            }
            let mut c = Class {
                ids: (0..64).filter(|i| m >> i & 1 == 1).map(|i| cs[i].0).collect(),
                take: v.iter().map(|x| pattern(x) as u32).collect(),
                runs: sums.chunk_by(|a, b| a.len() == b.len()).map(|x| (x[0].len() as u32, x.len() as u32)).collect(),
                terms: sums.concat(),
                parts: vec![],
            };
            c.take.sort_unstable();
            c.take.dedup();
            let sums: HashMap<Vec<u16>, usize> = sums.into_iter().enumerate().map(|(i, s)| (s, common + i)).collect();
            for p in v.chunk_by(|a, b| a >> 58 == b >> 58) {
                let (kind, kb, ..) = field(p[0]);
                let spaces = [0, 1].map(|a| u.spaces[a].iter().position(|s| (s.kb, s.copied) == name(a, kind, kb)).unwrap());
                let mut g = [vec![], vec![], vec![]];
                for q in p.chunk_by(|a, b| a >> 18 == b >> 18) {
                    let (_, _, row, blk) = field(q[0]);
                    let t = if q.len() == 1 { pattern(&q[0]) } else { sums[&q.iter().map(pattern).collect::<Vec<_>>()] as u16 };
                    let (r, b) = (u.rows.index(kb, row)?, u.blocks.index(if kind == Kind::Local { kb } else { 0 }, blk)?);
                    g[0].push((u.spaces[0][spaces[0]].position(row), b, t));
                    g[1].push((u.spaces[1][spaces[1]].position(blk), r, t));
                    g[2].push((t as u32, r, b));
                }
                let span = g[0].iter().fold((usize::MAX, 0), |s, x| (s.0.min(x.1 as usize), s.1.max(x.1 as usize + 1)));
                let [rows, blocks, patterns] = g.map(Lists::new);
                c.parts.push(Part { kb, kind, rows, blocks, patterns, spaces, span });
            }
            Some(c)
        }).collect::<Option<_>>()?;
        Some(u)
    }
    /// (circuits, groups, patterns) of each class
    pub fn sizes(&self) -> Vec<(Vec<usize>, usize, usize)> {
        self.classes.iter().map(|c| (c.ids.clone(), c.parts.iter().map(|p| p.rows.pairs.len()).sum(), c.take.len() + c.sums())).collect()
    }
    /// The union of one circuit.
    pub fn one(c: &Circuit) -> Option<Arc<Union>> {
        // built outside the cell: Union::new runs parallel jobs, and a thread that waits for them may take up another call of this
        if c.cache.2.get().is_none() {
            let _ = c.cache.2.set(Union::new(&[(0, c.comp())]).map(Arc::new));
        }
        c.cache.2.get().unwrap().clone()
    }
    /// The union of the circuits with ids below n, kept with the first of them under their ids and serial numbers.
    pub fn all(r: &[Option<Circuit>], n: usize) -> Option<Arc<Union>> {
        let cs: Vec<(usize, &Circuit)> = r[..n].iter().enumerate().skip(1).filter_map(|(i, c)| Some((i, c.as_ref()?))).collect();
        let Some(first) = cs.first() else { return Union::new(&[]).map(Arc::new) };
        let name: Vec<usize> = cs.iter().flat_map(|(i, c)| [*i, c.comp().serial]).collect();
        let find = || first.1.cache.3.lock().unwrap().iter().find(|x| x.0 == name).map(|x| x.1.clone());
        find().unwrap_or_else(|| {
            let u = Union::new(&cs.iter().map(|(i, c)| (*i, c.comp())).collect::<Vec<_>>()).map(Arc::new);
            find().unwrap_or_else(|| { first.1.cache.3.lock().unwrap().push((name.clone(), u.clone())); u })
        })
    }
    /// The common table for slot coefficients and word factors.
    fn patterns(&self, coef: &[F], ej: &[F]) -> Vec<K> {
        let coef: Vec<K> = coef.iter().map(K::of).collect();
        let mut t = Vec::with_capacity(1 << 16);
        t.extend(self.tab.iter().map(|&(s, k, j)| {
            let (e, j) = (ej[j as usize], j as usize);
            coef[s as usize].mul(K::of(&match k { 0 => e, 1 => times_y(e), 2 => times_y(times_y(e)), _ => e + times_y(ej[j + 1] + times_y(ej[j + 2])) }))
        }));
        let (mut a, mut b) = (0, 0);
        for &(u, v) in &self.ends {
            let mut s = K::zero();
            if b < v as usize {
                let mut w = Small::zero();
                for x in &self.scaled[b..v as usize] {
                    w.fma(unsafe { *t.get_unchecked(x.0 as usize) }, x.1);
                }
                s = w.red();
            }
            for x in &self.unit[a..u as usize] {
                s = s.add(unsafe { *t.get_unchecked(*x as usize) });
            }
            (a, b) = (u as usize, v as usize);
            t.push(s);
        }
        t
    }
}
impl Class {
    fn sums(&self) -> usize {
        self.runs.iter().map(|x| x.1 as usize).sum()
    }
    /// Write the class's sums after the first n entries, the common table.
    fn extend(&self, t: &mut Vec<K>, n: usize) {
        t.truncate(n);
        let mut p = self.terms.as_ptr();
        for &(len, count) in &self.runs {
            for _ in 0..count {
                let s = (0..len as usize).fold(K::zero(), |s, i| s.add(unsafe { *t.get_unchecked(*p.add(i) as usize) }));
                p = unsafe { p.add(len as usize) };
                t.push(s);
            }
        }
    }
    fn weight(&self, ids: &[F]) -> F {
        self.ids.iter().fold(F::ZERO, |s, i| s + ids[*i])
    }
}
impl Part {
    fn block_bits(&self) -> usize {
        if self.kind == Kind::Local { self.kb } else { 0 }
    }
}

/// A vector over rows or blocks, by space.
pub struct Vector(Vec<Vec<F>>);
/// The glue part of a claim: M v by rows, with what the later rounds need.
pub struct Glue {
    u: Arc<Union>,
    /// factors by class
    w: Vec<F>,
    blk: Vec<F>,
    t: Vec<F>,
    n: Vector,
}
/// Row factors at the fold's row point.
pub struct Rows(Vec<(Arc<Union>, Factors)>, Vec<F>);

impl Union {
    fn common(&self) -> usize {
        self.tab.len() + self.ends.len()
    }
    fn by_row(&self, w: &[F], t: &mut Vec<K>, b: &Factors) -> Vector {
        let (mut n, mut scaled): (Vec<_>, _) = (self.spaces[0].iter().map(Space::zero).collect(), vec![]);
        for (c, w) in self.classes.iter().zip(w) {
            c.extend(t, self.common());
            for p in &c.parts {
                let (n, mut b) = (&mut n[p.spaces[0]], b.of(p.block_bits()));
                if self.spaces[0][p.spaces[0]].only.is_none() {
                    let w = K::of(w);
                    scaled.resize(scaled.len().max(p.span.1), K::zero());
                    (p.span.0..p.span.1).for_each(|i| scaled[i] = b[i].mul(w));
                    b = &scaled;
                }
                p.rows.sums(b, t, |i, x| x.add_to(unsafe { n.get_unchecked_mut(i) }));
            }
        }
        Vector(n)
    }
    fn by_block(&self, w: &[F], t: &mut Vec<K>, r: &Factors) -> Vector {
        let mut n: Vec<_> = self.spaces[1].iter().map(Space::zero).collect();
        for (c, w) in self.classes.iter().zip(w) {
            c.extend(t, self.common());
            for p in &c.parts {
                let (n, w) = (&mut n[p.spaces[1]], K::of(w));
                if self.spaces[1][p.spaces[1]].only.is_none() {
                    p.blocks.sums(r.of(p.kb), t, |i, x| x.mul(w).add_to(unsafe { n.get_unchecked_mut(i) }));
                } else {
                    p.blocks.sums(r.of(p.kb), t, |i, x| x.add_to(unsafe { n.get_unchecked_mut(i) }));
                }
            }
        }
        Vector(n)
    }
    fn each<'a>(&'a self, axis: usize, w: &'a [F], v: &'a Vector) -> impl Iterator<Item = (&'a Space, &'a [F], F)> {
        self.spaces[axis].iter().zip(&v.0).map(|(s, v)| (s, &v[..], s.only.map_or(F::ONE, |c| w[c])))
    }
    fn weights(&self, ids: &[F]) -> Vec<F> {
        self.classes.iter().map(|c| c.weight(ids)).collect()
    }
}
impl Glue {
    /// ids and coef are the factors by circuit and by slot. Adds the collapse over uh to lo.
    pub fn new(u: Arc<Union>, ids: &[F], coef: &[F], ej: &[F], blk: &[F], uh: &[F], lo: &mut [F]) -> Glue {
        let (mut t, w) = (u.patterns(coef, ej), u.weights(ids));
        let n = u.by_row(&w, &mut t, &u.blocks.at(blk));
        u.each(0, &w, &n).for_each(|(s, v, w)| s.low(v, w, uh, blk, lo));
        Glue { t: t[..u.common()].iter().map(|x| x.get()).collect(), u, w, blk: blk.to_vec(), n }
    }
    /// The value at a point alone. Lists by block are the longest, so we use them.
    pub fn value(u: &Union, ids: &[F], coef: &[F], ej: &[F], blk: &[F], row: &[F]) -> F {
        let w = u.weights(ids);
        let n = u.by_block(&w, &mut u.patterns(coef, ej), &u.rows.at(row));
        let (m, mut e) = (blk.len().min(8), eq_table(&blk[..blk.len().min(8)], F::ONE));
        let mut o = vec![F::ZERO; 1 << (blk.len() - m)];
        e.resize(256, F::ZERO);
        u.each(1, &w, &n).for_each(|(s, v, w)| s.high(v, w, &e, row, &mut o));
        dot(&o, &eq_table(&blk[m..], F::ONE))
    }
    /// o[h] += sum over l of e[l] (M v)[256 h + l]
    pub fn hi(&self, e: &[F], o: &mut [F]) {
        self.u.each(0, &self.w, &self.n).for_each(|(s, v, w)| s.high(v, w, e, &self.blk, o));
    }
    /// The matrices at the row point, by block; adds the collapse over uh to lo.
    pub fn left(&self, rows: &Rows, uh: &[F], lo: &mut [F]) -> Vector {
        let r = &rows.0.iter().find(|x| Arc::ptr_eq(&x.0, &self.u)).unwrap().1;
        let mut t = Vec::with_capacity(1 << 16);
        t.extend(self.t.iter().map(K::of));
        let n = self.u.by_block(&self.w, &mut t, r);
        self.u.each(1, &self.w, &n).for_each(|(s, v, w)| s.low(v, w, uh, &rows.1, lo));
        n
    }
    pub fn left_hi(&self, rows: &Rows, v: &Vector, e: &[F], o: &mut [F]) {
        self.u.each(1, &self.w, v).for_each(|(s, v, w)| s.high(v, w, e, &rows.1, o));
    }
}
impl Rows {
    pub fn new<'a>(all: &Arc<Union>, claims: impl Iterator<Item = &'a Glue>, p: &[F]) -> Rows {
        let mut u = vec![all.clone()];
        for g in claims {
            if !u.iter().any(|x| Arc::ptr_eq(x, &g.u)) {
                u.push(g.u.clone());
            }
        }
        Rows(u.into_par_iter().map(|u| { let f = u.rows.at(p); (u, f) }).collect(), p.to_vec())
    }
    /// For each of n ids, M at the row and block points, at index 256 slot + word.
    pub fn words(&self, n: usize, blk: &[F]) -> Vec<Vec<F>> {
        let (u, r) = (&self.0[0].0, &self.0[0].1);
        let b = u.blocks.at(blk);
        let copies: Vec<K> = (0..9).map(|kb| K::of(&(0..kb.min(blk.len())).fold(F::ONE, |s, i| s * (F::ONE + blk[i] + self.1[i])))).collect();
        let by_class: Vec<Vec<F>> = u.classes.par_iter().map_init(|| vec![K::zero(); u.common()], |w, c| {
            w.resize(u.common() + c.sums(), K::zero());
            for p in &c.parts {
                let k = p.block_bits();
                p.patterns.sums(r.of(p.kb), b.of(k), |t, x| w[t] = w[t].add(if k > 0 { x.mul(copies[k]) } else { x }));
            }
            let (mut i, mut terms) = (u.common(), c.terms.iter());
            for &(len, count) in &c.runs {
                for _ in 0..count {
                    let x = w[i];
                    terms.by_ref().take(len as usize).for_each(|t| w[*t as usize] = w[*t as usize].add(x));
                    i += 1;
                }
            }
            let (n1, mut unit, mut scaled) = (u.tab.len(), vec![K::zero(); u.tab.len()], vec![Small::zero(); u.tab.len()]);
            for &i in &c.take {
                let x = std::mem::replace(&mut w[i as usize], K::zero());
                let Some(i) = (i as usize).checked_sub(n1) else { unit[i as usize] = unit[i as usize].add(x); continue };
                let ((a, b), (e, f)) = (if i > 0 { u.ends[i - 1] } else { (0, 0) }, u.ends[i]);
                u.unit[a as usize..e as usize].iter().for_each(|t| unit[*t as usize] = unit[*t as usize].add(x));
                u.scaled[b as usize..f as usize].iter().for_each(|t| scaled[t.0 as usize].fma(x, t.1));
            }
            w.truncate(u.common());
            let mut o = vec![F::ZERO; NS * 256];
            for ((x, y), &(s, k, j)) in unit.iter().zip(&scaled).zip(&u.tab) {
                let (x, i) = (x.add(y.red()).get(), s as usize * 256 + j as usize);
                for l in if k < 3 { k..k + 1 } else { 0..3 } {
                    o[i + if k < 3 { 0 } else { l as usize }] += (0..l).fold(x, |x, _| times_y(x));
                }
            }
            o
        }).collect();
        let mut o = vec![vec![]; n];
        for (c, v) in u.classes.iter().zip(by_class) {
            for &i in &c.ids {
                if o[i].is_empty() { o[i] = v.clone() } else { o[i].iter_mut().zip(&v).for_each(|(a, b)| *a += *b) }
            }
        }
        o
    }
}
