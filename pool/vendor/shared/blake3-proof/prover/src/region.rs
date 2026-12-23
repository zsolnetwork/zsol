//! A run of blocks with its own bit relation: rows are words, a & b = c, with a, b, c XORs of masked, rotated committed words.
use crate::block::*; use crate::circuit::Shape; use crate::lane::*; use std::collections::{BTreeMap, HashMap};
pub type N = u32;
#[derive(Clone, Copy)] pub enum Node { Id(u32), Sum(u32, u32), Xor(N, N) }
#[derive(Clone)] pub enum Step { And(u32, N, N, N), Add(u32, Vec<N>, Vec<N>) }
/// source of one bit: lane of a committed word, with complement
#[derive(Clone, Copy)] pub enum B { W(u32, u8, bool) }
impl B { pub fn not(self) -> B { let B::W(w, l, n) = self; B::W(w, l, !n) } }
#[derive(Clone, Default)] pub struct Region { pub base: usize, /** address bits of the blocks */ pub s: usize, pub nblk: usize, pub nodes: Vec<Node>, pub steps: Vec<(usize, Step)>, pub rows: Vec<[N; 3]>, pub io: Vec<bool>, /** block * 256 + column */ pub pos: Vec<u32>, /** 192 (block - base) + row */ pub rpos: Vec<u32>, pub one: N,
    pub lf: Vec<(u32, u32)>, pub tau: Vec<(u64, u8)>, tid: HashMap<(u64, u8), u32>, pub x: Option<crate::product::Xl>, segs: Vec<[u32; 5]>, open: bool, pub unused: Vec<u32>, pub pl: Plan, pub dg: [u64; 4] }
/// Tag of segments that multiply digit bits; they are batched only if the product lane reads their words alike.
pub const DIGITS: u32 = !0;
pub fn anf(mut t: u32, n: usize) -> u32 { for b in 0..n { let m = [0x55555555u32, 0x33333333, 0x0f0f0f0f, 0x00ff00ff, 0x0000ffff][b]; t ^= (t & m) << (1 << b); } t }
impl Region {
    /// word 0 is all ones
    pub fn new() -> Region { let mut r = Region::default(); r.nodes.push(Node::Sum(0, 0)); r.tau.push((!0, 0)); r.tid.insert((!0, 0), 0); r.word(true); r.one = r.id(0); r }
    /// Segments with one tag and one shape are evaluated together; this changes the layout only.
    pub fn begin(&mut self, tag: u32) { assert!(!self.open); self.open = true; self.segs.push([tag, self.nodes.len() as u32, 0, self.rows.len() as u32, 0]); }
    pub fn end(&mut self) { assert!(self.open); self.open = false; let s = self.segs.last_mut().unwrap(); (s[2], s[4]) = (self.nodes.len() as u32, self.rows.len() as u32); }
    pub fn seg<T>(&mut self, tag: u32, f: impl FnOnce(&mut Region) -> T) -> T { self.begin(tag); let o = f(self); self.end(); o }
    pub fn word(&mut self, io: bool) -> u32 { self.io.push(io); self.io.len() as u32 - 1 }
    pub fn leaf(&mut self, w: u32, m: u64, r: u8) -> N { self.sum(vec![(w, m, r)]) }
    pub fn sum(&mut self, mut v: Vec<(u32, u64, u8)>) -> N { v.retain(|x| x.1 != 0); if v.is_empty() { return 0; } let s = self.lf.len() as u32;
        if v.len() == 1 && v[0].1 == !0 && v[0].2 == 0 { self.nodes.push(Node::Id(v[0].0)); } else { for (w, m, r) in v { assert!(r < 64); let n = self.tau.len() as u32; let t = *self.tid.entry((m, r)).or_insert(n); if t == n { self.tau.push((m, r)); } self.lf.push((w, t)); }
            self.nodes.push(Node::Sum(s, self.lf.len() as u32)); } self.nodes.len() as N - 1 }
    pub fn id(&mut self, w: u32) -> N { self.leaf(w, !0, 0) }
    pub fn xor(&mut self, a: N, b: N) -> N { if a == 0 { return b; } if b == 0 { return a; } self.nodes.push(Node::Xor(a, b)); self.nodes.len() as N - 1 }
    pub fn not(&mut self, a: N) -> N { self.xor(a, self.one) }
    pub fn and(&mut self, a: N, b: N, c: N) -> u32 { let w = self.word(false); self.steps.push((self.nodes.len(), Step::And(w, a, b, c))); let o = self.id(w); let c = self.xor(o, c); self.rows.push([a, b, c]); w }
    pub fn row(&mut self, a: N, b: N, c: N) { self.rows.push([a, b, c]); }
    pub fn zero(&mut self, a: N) { self.rows.push([0, 0, a]); }
    pub fn fa(&mut self, a: N, b: N, c: N) -> (N, N) { let (p, q) = (self.xor(a, c), self.xor(b, c)); let w = self.and(p, q, c); (self.xor(p, b), self.id(w)) }
    /// x + y mod 2^n, sum bits committed
    pub fn add(&mut self, x: &[N], y: &[N]) -> u32 { let (w, n) = (self.io.len() as u32, x.len()); for _ in 0..n { self.word(false); } self.steps.push((self.nodes.len(), Step::Add(w, x.to_vec(), y.to_vec())));
        let t: Vec<[N; 3]> = (0..n).map(|i| { let o = self.id(w + i as u32); let (a, b) = (self.xor(o, y[i]), self.xor(o, x[i])); [a, b, self.xor(a, x[i])] }).collect();
        self.zero(t[0][2]); for i in 0..n - 1 { let c = self.xor(t[i][2], t[i + 1][2]); self.rows.push([t[i][0], t[i][1], c]); } w }
    pub fn gather1(&mut self, b: impl Iterator<Item = B>) -> N { let mut m: BTreeMap<(u32, u8), u64> = BTreeMap::new();
        for (l, B::W(w, s, n)) in b.enumerate() { *m.entry((w, (l as u8 + 64 - s) % 64)).or_default() ^= 1 << s; if n { *m.entry((0, 0)).or_default() ^= 1 << l; } }
        self.sum(m.into_iter().map(|((w, r), k)| (w, k, r)).collect()) }
    /// one bit per column; maxv bounds the represented integer
    pub fn columns(&mut self, mut c: Vec<Vec<N>>, maxv: u64) -> Vec<N> { let n = 64 - maxv.leading_zeros() as usize; c.resize(n + 1, vec![]); let mut o = vec![];
        for k in 0..n { let mut i = 0; while c[k].len() - i > 1 { let (a, b, z) = (c[k][i], c[k][i + 1], *c[k].get(i + 2).unwrap_or(&0)); i = (i + 3).min(c[k].len());
            if k + 1 == n { let u = self.xor(a, b); let u = self.xor(u, z); c[k].push(u); } else { let (s, m) = self.fa(a, b, z); c[k].push(s); c[k + 1].push(m); } } o.push(*c[k].last().unwrap_or(&0)); } o }
    /// fill the derived words; (a, b) per row, and whether all rows hold
    pub fn run(&self, w: &mut [u64]) -> (Vec<(u64, u64)>, bool) { let mut v = vec![0u64; self.nodes.len()]; let mut k = 0;
        for (i, x) in self.nodes.iter().enumerate() { while k < self.steps.len() && self.steps[k].0 == i { match &self.steps[k].1 { Step::And(o, a, b, c) => w[*o as usize] = v[*a as usize] & v[*b as usize] ^ v[*c as usize],
                Step::Add(o, x, y) => { let mut c = 0; for j in 0..x.len() { let (a, b) = (v[x[j] as usize], v[y[j] as usize]); w[*o as usize + j] = a ^ b ^ c; c = (a ^ c) & (b ^ c) ^ c; } } } k += 1; }
            v[i] = match *x { Node::Id(j) => w[j as usize], Node::Sum(a, b) => self.lf[a as usize..b as usize].iter().fold(0, |s, &(j, t)| { let (m, r) = self.tau[t as usize]; s ^ (w[j as usize] & m).rotate_left(r as u32) }), Node::Xor(a, b) => v[a as usize] ^ v[b as usize] }; }
        (self.rows.iter().map(|r| (v[r[0] as usize], v[r[1] as usize])).collect(), self.rows.iter().all(|r| v[r[0] as usize] & v[r[1] as usize] == v[r[2] as usize])) }
    /// run, then also the product rows (the prover checks these itself)
    pub fn check(&self, w: &mut [u64]) -> bool { self.run(w).1 && self.x.as_ref().map_or(true, |x| x.ok(w)) }
    fn lin(&self, n: N) -> Option<Vec<(u32, u32)>> { match self.nodes[n as usize] { Node::Id(w) => Some(vec![(w, 0)]), Node::Sum(a, b) => Some(self.lf[a as usize..b as usize].to_vec()), _ => None } }
    /// Lay out rows and words and compile the evaluation plan.
    pub fn place(&mut self, sh: &Shape) { assert!(!self.open); let (n, words, base) = (self.io.len(), sh.words(), sh.zb() + 1); if let Some(x) = &mut self.x { x.finish(n); }
        let mut gs: HashMap<Vec<u32>, usize> = HashMap::new(); let mut grp: Vec<Vec<[u32; 5]>> = vec![];
        for s in self.segs.iter().filter(|s| s[4] > s[3]) { let op = |x: N| if x == 0 { 0 } else if x >= s[1] { 2 + x - s[1] } else { 1 }; let mut k = vec![s[0], s[2] - s[1]];
            for x in &self.nodes[s[1] as usize..s[2] as usize] { if let Node::Xor(a, b) = *x { k.extend([op(a), op(b)]); } else { k.push(0); }
                if let (DIGITS, Node::Id(w), Some(l)) = (s[0], *x, &self.x) { k.extend(l.sig(w as usize).iter().flat_map(|u| [u.0, (u.1 as u32) << 8 | u.2 as u32])); k.push(!0); } } for r in &self.rows[s[3] as usize..s[4] as usize] { k.extend(r.map(op)); }
            let l = grp.len(); let g = *gs.entry(k).or_insert(l); if g == l { grp.push(vec![]); } grp[g].push(*s); }
        let mut bt: Vec<&[[u32; 5]]> = vec![]; for g in &grp { let mut g = &g[..]; while g.len() > 1 { let k = 1 << g.len().min(64).ilog2(); bt.push(&g[..k]); g = &g[k..]; } } bt.sort_by_key(|b| 64 - b.len());
        // template nodes of all batches, then the flat unit; cells collect leaves by word tuple
        let mut p = Plan::default(); let (mut nn, mut need, mut slot) = (1u32, vec![0u32; self.nodes.len()], 0); let mut rpos = vec![!0; self.rows.len()]; let mut cells: Vec<(Vec<u32>, Vec<(u32, u32)>)> = vec![];
        for b in &bt { let s = b[0]; let (mut u, mut id) = (Unit { kb: b.len().ilog2() as usize, slot, c0: cells.len(), ..Default::default() }, vec![0u32; (s[2] - s[1]) as usize]); let (mut cm, mut em): (HashMap<Vec<u32>, usize>, HashMap<Vec<N>, u32>) = Default::default();
            let mut live = vec![false; id.len()]; for r in &self.rows[s[3] as usize..s[4] as usize] { for &x in r { if x >= s[1] { live[(x - s[1]) as usize] = true; } } }
            for i in (0..id.len()).rev() { if let (true, Node::Xor(x, y)) = (live[i], self.nodes[s[1] as usize + i]) { for x in [x, y] { if x >= s[1] { live[(x - s[1]) as usize] = true; } } } }
            let mut leaf = |t: Vec<N>, nn: &mut u32, ext: &mut Vec<u32>| { if let Some(&x) = em.get(&t) { return x; } let o = *nn; *nn += 1; let l: Option<Vec<_>> = t.iter().map(|&x| self.lin(x)).collect();
                match l.filter(|l| l.iter().all(|x| x.len() == l[0].len() && x.iter().zip(&l[0]).all(|(a, b)| a.1 == b.1))) {
                    Some(l) => for i in 0..l[0].len() { let mut w: Vec<u32> = l.iter().map(|x| x[i].0).collect(); if w.iter().all(|x| *x == w[0]) { w.truncate(1); } let k = cells.len(); let c = *cm.entry(w.clone()).or_insert(k); if c == k { cells.push((w, vec![])); } cells[c].1.push((l[0][i].1, o)); },
                    None => { ext.push(o); ext.extend(&t); for &x in &t { need[x as usize] = 1; } } } em.insert(t, o); o };
            for i in 0..id.len() { if live[i] { let at = |c: &[u32; 5]| self.nodes[c[1] as usize + i]; id[i] = if let Node::Xor(x, y) = at(&s) { let mut o = [0; 2];
                    for (k, x) in [x, y].into_iter().enumerate() { o[k] = if x >= s[1] { id[(x - s[1]) as usize] } else { leaf(b.iter().map(|c| if let Node::Xor(x, y) = at(c) { [x, y][k] } else { 0 }).collect(), &mut nn, &mut u.ext) }; }
                    u.xs.push([nn, o[0], o[1]]); nn += 1; nn - 1 } else { leaf(b.iter().map(|c| c[1] + i as u32).collect(), &mut nn, &mut u.ext) }; } }
            for r in 0..(s[4] - s[3]) as usize { u.rows.push(std::array::from_fn(|k| { let x = self.rows[s[3] as usize + r][k]; if x == 0 { 0 } else if x >= s[1] { id[(x - s[1]) as usize] } else { leaf(b.iter().map(|c| self.rows[c[3] as usize + r][k]).collect(), &mut nn, &mut u.ext) } }));
                for c in b.iter() { rpos[c[3] as usize + r] = slot as u32; slot += 1; } }
            u.c1 = cells.len(); p.units.push(u); }
        let mut u = Unit { slot, c0: cells.len(), ..Default::default() }; let mut cm = vec![!0usize; n]; self.rpos = rpos;
        for (r, q) in self.rows.iter().zip(&self.rpos) { if *q == !0 { for &x in r { need[x as usize] = 1; } } } need[0] = 0;
        for i in (1..need.len()).rev() { if let (1, Node::Xor(x, y)) = (need[i], self.nodes[i]) { (need[x as usize], need[y as usize]) = (1, 1); } } let mut ids = vec![0u32; n];
        for i in 1..need.len() { if need[i] == 1 { if let Node::Id(w) = self.nodes[i] { if ids[w as usize] > 0 { need[i] = ids[w as usize]; continue; } ids[w as usize] = nn; } need[i] = nn; nn += 1;
            if let Node::Xor(x, y) = self.nodes[i] { u.xs.push([need[i], need[x as usize], need[y as usize]]); } else { for (w, t) in self.lin(i as N).unwrap() { if cm[w as usize] == !0 { cm[w as usize] = cells.len(); cells.push((vec![w], vec![])); } cells[cm[w as usize]].1.push((t, need[i])); } } } }
        for (r, q) in self.rows.iter().zip(self.rpos.iter_mut()) { if *q == !0 { *q = slot as u32; slot += 1; u.rows.push(r.map(|x| need[x as usize])); } } u.c1 = cells.len();
        for g in &mut p.units { for e in g.ext.chunks_mut(1 + (1 << g.kb)) { for x in &mut e[1..] { *x = need[*x as usize]; } } } p.units.push(u);
        // words: a tuple takes one column of consecutive aligned blocks when it fits; masked uses choose first
        self.nblk = n.div_ceil(words).max(slot.div_ceil(RW)).max(self.io.iter().filter(|x| **x).count().div_ceil(words - J_IO)); let end = base + self.nblk; (self.base, self.s) = (base, (end.next_power_of_two().ilog2() as usize).max(6));
        let mut ord: Vec<usize> = (0..cells.len()).collect(); ord.sort_by_key(|&c| (cells[c].1.iter().all(|x| x.0 == 0), 64 - cells[c].0.len())); let (mut took, mut job) = (vec![false; n], vec![]);
        let mut xu = self.x.as_ref().map_or(vec![], |x| x.used());
        for c in ord { let w = &cells[c].0; let mut d = w.clone(); d.sort(); d.dedup(); let hv = cells[c].1.iter().any(|x| x.0 != 0);
            if !hv && w.len() < 4 { for io in [true, false] { for t in xu.iter().cloned().filter(|&x| !took[x as usize] && self.io[x as usize] == io).collect::<Vec<_>>().chunks_exact(8) { job.push((false, t.to_vec())); for x in t { took[*x as usize] = true; } } } xu.clear(); }
            if d.len() == w.len() && w.iter().all(|&x| !took[x as usize] && self.io[x as usize] == self.io[w[0] as usize]) { job.push((hv, w.clone())); } else if hv { job.extend(d.iter().filter(|x| !took[**x as usize]).map(|x| (hv, vec![*x]))); } else { continue; } for x in d { took[x as usize] = true; } }
        job.extend((0..n as u32).filter(|x| !took[*x as usize]).map(|x| (false, vec![x]))); job.sort_by_key(|j| (!self.io[j.1[0] as usize], !j.0, 64 - j.1.len())); self.pos = vec![!0; n]; let mut used = vec![false; end * 256]; let mut cur: HashMap<_, usize> = HashMap::new(); let mut i = 0;
        while i < job.len() { let w = job[i].1.clone(); i += 1; let (k, io) = (w.len(), self.io[w[0] as usize]);
            let ok = [RW, words].iter().any(|&hi| { let (lo, hi) = if io { (J_IO, words) } else { (0, hi) }; let c = cur.entry((k, lo, hi)).or_insert(base.div_ceil(k) * (hi - lo));
                loop { let (b, j) = (*c / (hi - lo) * k, lo + *c % (hi - lo)); if b + k > end { return false; } *c += 1; if (0..k).all(|q| !used[(b + q) * 256 + j]) { for q in 0..k { used[(b + q) * 256 + j] = true; self.pos[w[q] as usize] = ((b + q) * 256 + j) as u32; } return true; } } });
            if !ok { assert!(k > 1); let at = if io { i } else { job.len() }; job.splice(at..at, w.iter().map(|x| (false, vec![*x]))); } }
        self.unused = (base * 256..end * 256).filter(|&q| !used[q] && (J_IO..words).contains(&(q & 255))).map(|q| q as u32).collect();
        for c in &mut cells { c.1.sort(); } let mut tn = vec![!0u32; self.tau.len()];
        for (w, l) in &cells { let q: Vec<u32> = w.iter().map(|x| self.pos[*x as usize]).collect(); let k = q.len() as u32; let kind = if k == 1 { 0 } else if (q[0] >> 8) % k == 0 && (0..k).all(|i| q[i as usize] == q[0] + 256 * i) { 1 } else { 2 };
            let rare = |x: &&(u32, u32)| x.0 != 0 && self.tau[x.0 as usize].1 == 0; let sc: Vec<_> = l.iter().filter(rare).collect(); let big = sc.len() >= 12;
            if big { for b in sc.chunks(8) { let m = std::array::from_fn(|i| b.get(i).map_or(0, |x| self.tau[x.0 as usize].0)); p.bn.push(std::array::from_fn(|i| b.get(i).map_or(0, |x| 3 * x.1 as i32))); p.bt.push(tr8(&m)); p.bm.push(m); } }
            let s = p.tl.len(); for x in l { if x.0 == 0 { p.sc.push(x.1); } else if !big || !rare(&x) { if tn[x.0 as usize] == !0 { tn[x.0 as usize] = p.tau.len() as u32; p.tau.push(self.tau[x.0 as usize]); } p.tl.push((tn[x.0 as usize], x.1)); } } p.tl[s..].sort_by_key(|x| (p.tau[x.0 as usize].1, *x));
            p.cells.push(Cell { kind, p: if kind == 2 { p.lst.len() as u32 } else { q[0] }, e: [p.sc.len() as u32, p.tl.len() as u32, p.bn.len() as u32] }); if kind == 2 { p.lst.extend(q); } }
        (p.nn, p.base, p.end, p.s) = (nn as usize, base, end, self.s); self.pl = p; if let Some(x) = &mut self.x { x.index(&self.pos, end, words); } self.dg = self.digest(); }
    pub fn digest(&self) -> [u64; 4] { crate::hash::region_digest(&self.text()) }
    /// The words that the digest covers.
    pub fn text(&self) -> Vec<u64> { let mut v = self.encode(); if let Some(x) = &self.x { v.extend(x.encode(&self.pos)); } v }
    /// The matrices entry by entry: f(matrix 0..3 for a, b, c, row address, row lane, column address, column lane); slow, for tests.
    pub fn entries(&self, mut f: impl FnMut(usize, usize, usize, usize, usize)) { for (r, q) in self.rows.iter().zip(&self.rpos) { let q = *q as usize; for k in 0..3 { let mut st = vec![r[k]];
        while let Some(x) = st.pop() { if let Node::Xor(a, b) = self.nodes[x as usize] { st.extend([a, b]); } else { for (w, t) in self.lin(x).unwrap() { let (m, o) = self.tau[t as usize]; for l in 0..64 { if m >> l & 1 == 1 { f(k, (self.base + q / RW) * 256 + q % RW, (l + o as usize) % 64, self.pos[w as usize] as usize, l); } } } } } } } }
    pub fn stats(&self) -> String { let p = &self.pl; let mut k = [[0; 3]; 7]; for u in &p.units { for c in &p.cells[u.c0..u.c1] { k[u.kb][c.kind as usize] += 1; } }
        format!("blocks {} words {} rows {} unused {} | nodes {} plain {} shared {} masks {} batches {} listed {} imports {} | units (kb, rows) {:?} | cells by kb, kind {:?}", self.nblk, self.io.len(), self.rows.len(), self.unused.len(), p.nn, p.sc.len(), p.tl.len(), p.tau.len(), p.bn.len(), p.lst.len(), p.units.iter().map(|u| u.ext.len()).sum::<usize>(), p.units.iter().map(|u| (u.kb, u.rows.len())).collect::<Vec<_>>(), k) }
    fn encode(&self) -> Vec<u64> { let mut v = vec![self.base as u64, self.nblk as u64, self.nodes.len() as u64, self.rows.len() as u64, self.lf.len() as u64];
        for n in &self.nodes { v.push(match *n { Node::Id(w) => 1 << 63 | self.pos[w as usize] as u64, Node::Sum(a, b) => 1 << 62 | (a as u64) << 31 | b as u64, Node::Xor(a, b) => (a as u64) << 31 | b as u64 }); } for &(w, t) in &self.lf { let t = self.tau[t as usize]; v.extend([(self.pos[w as usize] as u64) << 8 | t.1 as u64, t.0]); }
        for (r, q) in self.rows.iter().zip(&self.rpos) { v.extend([(r[0] as u64) << 32 | r[1] as u64, (r[2] as u64) << 32 | *q as u64]); } v }
}
