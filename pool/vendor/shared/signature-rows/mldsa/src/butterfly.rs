//! A z - c t 2^d = w mod q on the region lane: fused butterflies with implicit quotients. Needs only word, sum, xor, not, and, fa, zero and raw rows.
use prover::region::*; use std::collections::BTreeMap;
pub const Q: i64 = 8380417; const H: i64 = (Q + 1) / 2; const M: i64 = (1 << 23) - 1; const KK: i64 = M * H % Q; pub type P = Vec<i64>; type Lf = Vec<(u32, u64, u8)>;
pub fn pw(mut b: i64, mut e: usize) -> i64 { let mut r = 1; b = b.rem_euclid(Q); while e > 0 { if e & 1 == 1 { r = r * b % Q; } b = b * b % Q; e >>= 1; } r }
fn inv(x: i64) -> i64 { pw(x, Q as usize - 2) }
const ORD: [[usize; 8]; 4] = [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7, 4, 5], [0, 1, 4, 5, 6, 7, 2, 3], [2, 3, 4, 5, 6, 7, 0, 1]];
fn ix(o: usize, p: usize) -> usize { (0..8).fold(0, |s, b| s | (p >> b & 1) << ORD[o][b]) }
fn ex(v: usize, n: usize) -> usize { (0..n).fold(256, |e, b| e / 2 + 256 * (v >> (7 - b) & 1)) }
fn wd(m: i64) -> usize { 64 - m.leading_zeros() as usize }
/// evaluation at the root of index i (FIPS 204 order)
pub fn ntt(x: &P) -> P { let mut x = x.clone(); for l in 0..8 { let t = 1 << (7 - l); for i in 0..256 { if i & t == 0 { let y = x[i | t] * pw(1753, ex(i, l) / 2) % Q; (x[i], x[i | t]) = ((x[i] + y).rem_euclid(Q), (x[i] - y).rem_euclid(Q)); } } } x }
pub fn intt(x: &P) -> P { let mut x = x.clone(); for l in (0..8).rev() { let t = 1 << (7 - l); for i in 0..256 { if i & t == 0 { let (a, b) = (x[i], x[i | t]); (x[i], x[i | t]) = ((a + b) * H % Q, (a - b + Q) * H % Q * pw(1753, 512 - ex(i, l) / 2) % Q); } } } x }
/// one value: lane l of group g (n planes), complemented if neg; it equals s * (true value) + o mod q and lies in [lo, hi] for honest inputs
#[derive(Clone, Copy)] pub struct El { g: u32, l: u8, n: u8, neg: bool, s: i64, o: i64, lo: i64, hi: i64 }
impl El { fn not(self) -> El { let m = (1i64 << self.n) - 1; El { neg: !self.neg, s: (Q - self.s) % Q, o: (m - self.o).rem_euclid(Q), lo: m - self.hi, hi: m - self.lo, ..self } } }
type E64 = Vec<El>;
enum Term { Lin(E64, usize), Tab(Vec<(E64, usize)>, Vec<P>), Tri(Vec<(u8, [i64; 5])>), Mul(E64, usize, usize, E64, usize, usize, usize, bool), K(i64) }
#[derive(Clone)] enum Out { Red(i64, i64), Plain, Zero(P) }
struct Op { t: Vec<Term>, out: Out, g: u32 }
struct Heap { c: Vec<Vec<N>>, t: Vec<Term>, o: P, lo: P, hi: P }
struct Dig { b: Vec<(E64, usize)>, lf: Vec<Lf>, m: Vec<u32> }
#[derive(Default)] pub struct Ring { grp: Vec<(u32, u8)>, ops: Vec<Op>, pub z: Vec<u32>, pub x: Vec<u32>, pub w1: Vec<u32>, pub flag: Vec<N>, pub key: Vec<u32>, ks: Vec<P>, c: u32, cm: Vec<u32>, zb: i64, pub parts: Vec<(String, usize, usize)>, at: (usize, usize) }
fn row(r: &mut Region, a: N, b: N, c: N) { r.rows.push([a, b, c]); }
fn and(r: &mut Region, a: N, b: N) -> N { let w = r.and(a, b, 0); r.id(w) }
fn or(r: &mut Region, a: N, b: N) -> N { let c = r.xor(a, b); let w = r.and(a, b, c); r.id(w) }
fn msk(f: impl Fn(usize) -> bool) -> u64 { (0..64).fold(0, |s, l| s | (f(l) as u64) << l) }
fn split(n: usize, d: usize) -> Vec<usize> { let k = n.div_ceil(d); (0..k).map(|i| (n + i) / k).collect() }
impl Heap { fn new() -> Heap { Heap { c: vec![vec![]; 64], t: vec![], o: vec![0; 64], lo: vec![0; 64], hi: vec![0; 64] } } }
impl Ring {
    fn mark(&mut self, r: &Region, n: &str) { let d = (r.io.len() - self.at.0, r.rows.len() - self.at.1); self.at = (r.io.len(), r.rows.len()); match self.parts.iter_mut().find(|p| p.0 == n) { Some(p) => { p.1 += d.0; p.2 += d.1; } None => self.parts.push((n.into(), d.0, d.1)) } }
    fn group(&mut self, r: &mut Region, n: usize, io: bool) -> u32 { self.grp.push((r.io.len() as u32, n as u8)); for _ in 0..n { r.word(io); } self.grp.len() as u32 - 1 }
    pub fn first(&self, g: u32) -> u32 { self.grp[g as usize].0 }
    fn poly(&self, g: u32, n: usize, s: i64, o: i64, lo: i64, hi: i64) -> E64 { (0..256).map(|i| El { g: g + i / 64, l: (i % 64) as u8, n: n as u8, neg: false, s, o, lo, hi }).collect() }
    fn lf(&self, e: &[El], b: usize) -> Lf { let mut m: BTreeMap<(u32, u8), u64> = BTreeMap::new(); for (l, x) in e.iter().enumerate() { if b < x.n as usize { *m.entry((self.first(x.g) + b as u32, (l as u8 + 64 - x.l) % 64)).or_default() ^= 1 << x.l; if x.neg { *m.entry((0, 0)).or_default() ^= 1 << l; } } } m.into_iter().map(|((w, r), k)| (w, k, r)).collect() }
    fn bit(&self, r: &mut Region, e: &[El], b: usize) -> N { r.sum(self.lf(e, b)) }
    fn lin(&self, r: &mut Region, h: &mut Heap, e: &[El], sh: usize) { for b in 0..e.iter().map(|x| x.n).max().unwrap() as usize { let x = self.bit(r, e, b); h.c[sh + b].push(x); } for l in 0..64 { h.o[l] += (e[l].o << sh) % Q; h.lo[l] += e[l].lo << sh; h.hi[l] += e[l].hi << sh; } h.t.push(Term::Lin(e.to_vec(), sh)); }
    fn dig(&self, r: &mut Region, b: Vec<(E64, usize)>) -> Dig { let n = b.len() - 1; let lf: Vec<Lf> = b.iter().map(|(e, i)| self.lf(e, *i)).collect(); let t = r.sum(lf[n].clone()); let (mut y, mut m) = (vec![0; 1 << n], vec![0; 1 << n]);
        for j in 1..1usize << n { let k = j & (j - 1); if k == 0 { let u = r.sum(lf[j.trailing_zeros() as usize].clone()); y[j] = r.xor(u, t); } else { m[j] = r.and(y[k], y[j ^ k], 0); y[j] = r.id(m[j]); } } Dig { b, lf, m } }
    fn digs(&self, r: &mut Region, b: Vec<(E64, usize)>, d: usize) -> Vec<Dig> { let mut p = 0; split(b.len(), d).into_iter().map(|n| { p += n; self.dig(r, b[p - n..p].to_vec()) }).collect() }
    /// h += sum of w[i][lane] * bit i, as one 23-bit table
    fn tab(&self, r: &mut Region, h: &mut Heap, d: &Dig, w: Vec<P>, sh: usize) { assert!(sh == 0); let n = d.b.len() - 1; let mut m = vec![vec![0u64; 1 << n]; 23];
        for l in 0..64 { let a = (KK - w.iter().map(|x| x[l]).sum::<i64>() % Q * H).rem_euclid(Q); let mut v: P = (0..1usize << n).map(|y| ((0..n).map(|i| (y >> i & 1) as i64 * w[i][l]).sum::<i64>() + a - 4095).rem_euclid(Q) + 4095).collect();
            let x = v.iter().map(|x| (*x).max(M - x)).max().unwrap(); h.o[l] += a; h.lo[l] += M - x; h.hi[l] += x; for b in 0..n { for j in 0..1 << n { if j >> b & 1 == 1 { v[j] ^= v[j ^ 1 << b]; } } }
            for j in 0..1 << n { for i in 0..23 { m[i][j] |= (v[j] as u64 >> i & 1) << l; } } }
        for (i, m) in m.iter().enumerate() { let mut s = vec![]; let mut k = m[0]; for b in 0..=n { let a = if b < n { m[1 << b] } else { (0..n).fold(!0, |s, b| s ^ m[1 << b]) }; for &(w, x, q) in &d.lf[b] { if w == 0 { k ^= x & a; } else { s.push((w, x & a.rotate_right(q as u32), q)); } } }
            s.push((0, k, 0)); s.extend((1..1usize << n).filter(|j| j & (j - 1) != 0).map(|j| (d.m[j], m[j], 0))); let x = r.sum(s); h.c[i].push(x); } h.t.push(Term::Tab(d.b.clone(), w)); }
    /// h += k * (true value of y), k per lane, y given by digits over its planes; top = weight of the top plane if not a power of two
    fn cmul(&self, r: &mut Region, h: &mut Heap, dg: &[Dig], k: impl Fn(&El, usize) -> i64, top: i64) { for d in dg { let w = d.b.iter().map(|(e, i)| (0..64).map(|l| { let a = k(&e[l], l) * inv(e[l].s) % Q; if *i == 0 { h.o[l] += a * e[l].o % Q; } a * (if top > 0 && *i + 1 == e[l].n as usize { top } else { (1 << i) % Q }) % Q }).collect()).collect(); self.tab(r, h, d, w, 0); } }
    /// table on the four coefficients of c in lane q[l].0: sum of q[l].1[a] * c_a, plus q[l].1[4]
    fn tri(&self, r: &mut Region, h: &mut Heap, q: Vec<(u8, [i64; 5])>) { let mut m: Vec<BTreeMap<(u32, u8), u64>> = vec![BTreeMap::new(); 23];
        for (l, (s, w)) in q.iter().enumerate() { let mut v: P = (0..81i64).map(|y| ((0..4).map(|a| (y / 3i64.pow(a) % 3 - 1) * w[a as usize]).sum::<i64>() + w[4]).rem_euclid(Q)).collect(); h.lo[l] += v.iter().min().unwrap(); h.hi[l] += Q - 1;
            for a in [1, 3, 9, 27] { for j in 0..81 { if j / a % 3 > 0 { v[j] ^= v[j - j / a % 3 * a]; } } }
            for j in 0..81 { for i in 0..23 { if v[j] >> i & 1 == 1 { if j == 0 { *m[i].entry((0, 0)).or_default() ^= 1 << l; } else { *m[i].entry((self.cm[j], (l as u8 + 64 - s) % 64)).or_default() ^= 1 << s; } } } } }
        for (i, m) in m.into_iter().enumerate() { let x = r.sum(m.into_iter().map(|((w, r), k)| (w, k, r)).collect()); h.c[i].push(x); } h.t.push(Term::Tri(q)); }
    /// h += 2^sh sum 2^(i+j) (a_i xor b_j xor neg) = 2^sh (ma mb -+ (2a - ma)(2b - mb)) / 2
    fn mul(&self, r: &mut Region, h: &mut Heap, a: &[El], a0: usize, na: usize, b: &[El], b0: usize, nb: usize, sh: usize, neg: bool) { let x: Vec<N> = (0..na).map(|i| { let u = self.bit(r, a, a0 + i); if neg { r.not(u) } else { u } }).collect(); let mm = ((1i64 << na) - 1) * ((1 << nb) - 1);
        for j in 0..nb { let y = self.bit(r, b, b0 + j); for i in 0..na { let u = r.xor(x[i], y); h.c[sh + i + j].push(u); } } for l in 0..64 { h.o[l] += mm % Q * H % Q * pw(2, sh) % Q; h.hi[l] += mm << sh; } h.t.push(Term::Mul(a.to_vec(), a0, na, b.to_vec(), b0, nb, sh, neg)); }
    fn kon(&self, r: &mut Region, h: &mut Heap, k: i64) { for i in 0..wd(k) { if k >> i & 1 == 1 { h.c[i].push(r.one); } } for l in 0..64 { h.o[l] += k; h.lo[l] += k; h.hi[l] += k; } h.t.push(Term::K(k)); }
    fn fin(&mut self, r: &mut Region, mut h: Heap, mut out: Out, s: &[i64]) -> E64 { let mx = |h: &Heap| h.c.iter().enumerate().map(|(k, c)| (c.len() as i64) << k).sum::<i64>(); let hi = *h.hi.iter().max().unwrap(); let (g, mut o, nv): (u32, Vec<N>, usize);
        if let Out::Plain = out { nv = wd(hi); g = self.group(r, nv, false); o = (0..nv).map(|i| r.id(self.first(g) + i as u32)).collect(); }
        else { let red = matches!(out, Out::Red(..)); let mut km = if red { (0..).find(|k| hi + k - k * Q <= M).unwrap() } else { hi / (Q - 2) }; if km > 5 { km = (1 << wd(km)) - 1; } let kb = wd(km);
            nv = 23; g = self.group(r, if red { 23 } else { 0 } + kb, false); o = (0..self.grp[g as usize].1).map(|i| r.id(self.first(g) + i as u32)).collect(); let b = o[o.len() - kb..].to_vec();
            let low: Vec<(usize, N)> = match km { 2 => { row(r, b[0], b[1], 0); vec![(0, r.xor(b[0], b[1])), (0, b[1])] } 4 => { row(r, b[0], b[2], 0); row(r, b[1], b[2], 0); vec![(0, r.xor(b[0], b[2])), (0, b[2]), (1, r.xor(b[1], b[2]))] }
                5 => { row(r, b[1], b[2], 0); vec![(0, b[0]), (1, r.xor(b[1], b[2])), (1, b[2])] } _ => b.iter().cloned().enumerate().collect() };
            for (k, x) in low { let x = r.not(x); h.c[k].push(x); } for (k, x) in b.iter().enumerate() { h.c[13 + k].push(*x); } h.t.push(Term::K(km)); for l in 0..64 { h.o[l] += km; h.lo[l] += km; h.hi[l] += km; }
            match &mut out { Out::Red(a, k) => { *k = km; for l in 0..64 { h.hi[l] = h.hi[l].min(*a + Q - 1).max(h.hi[l] - km * Q); h.lo[l] = if km == 0 { h.lo[l] } else { h.lo[l].min(*a) }; assert!(h.hi[l] <= M); } }
                Out::Zero(k) => { *k = h.o.iter().map(|x| x.rem_euclid(Q)).collect(); let k = k.clone(); o = (0..23).map(|i| r.leaf(0, msk(|l| k[l] >> i & 1 == 1), 0)).chain(o).collect(); } _ => () } }
        let n = wd(mx(&h)).max(o.len()); o.resize(n, 0); let mut prev = [0; 3];
        for k in 0..n { let mut i = 0; while h.c[k].len() - i > 2 + (k == 0) as usize { let (a, b, z) = (h.c[k][i], h.c[k][i + 1], h.c[k][i + 2]); i += 3; if k + 1 == n { let u = r.xor(a, b); let u = r.xor(u, z); h.c[k].push(u); } else { let (s, m) = r.fa(a, b, z); h.c[k].push(s); h.c[k + 1].push(m); } }
            let e = |j: usize| *h.c[k].get(i + j).unwrap_or(&0); let (a, b) = (r.xor(o[k], e(1)), r.xor(o[k], e(0))); let c = r.xor(a, e(0)); if k == 0 { prev[2] = e(2); } let u = r.xor(prev[2], c); row(r, prev[0], prev[1], u); prev = [a, b, c]; }
        self.ops.push(Op { t: h.t, out, g }); (0..64).map(|l| El { g, l: l as u8, n: nv as u8, neg: false, s: s[l], o: h.o[l].rem_euclid(Q), lo: h.lo[l], hi: h.hi[l] }).collect() }
    fn pair(&mut self, r: &mut Region, mut h: Heap, x: &[El]) -> (E64, E64) { let s: P = x.iter().map(|e| e.s).collect(); self.lin(r, &mut h, x, 0); let u: E64 = self.fin(r, h, Out::Red(8191, 0), &s).iter().map(|e| e.not()).collect(); let mut h = Heap::new(); self.lin(r, &mut h, x, 1); self.lin(r, &mut h, &u, 0);
        let a = if x[0].n == 23 && x[0].lo > 0 { 8191 } else { 0 }; let v = self.fin(r, h, Out::Red(a, 0), &s); (u, if a > 0 { v.iter().map(|e| e.not()).collect() } else { v }) }
    /// layers l0..8; if open, the last layer returns (x, t) unadded
    fn layers(&mut self, r: &mut Region, mut e: E64, l0: usize, top: i64, open: bool) -> E64 { for l in l0..8 { r.begin(100 + l as u32); let (t, hb) = (1 << (7 - l), 1 - l % 2); for u in 0..4 { if u >> hb & 1 == 0 { let id: Vec<usize> = (0..64).map(|p| ix(l / 2, 64 * u + p)).collect();
            let (x, y): (E64, E64) = id.iter().map(|i| (e[*i], e[i | t])).unzip(); let dg = self.digs(r, (0..y[0].n as usize).map(|b| (y.clone(), b)).collect(), 5); let mut h = Heap::new(); self.cmul(r, &mut h, &dg, |_, p| pw(1753, ex(id[p], l) / 2) * x[p].s % Q, if l == 0 { top } else { 0 });
            let (a, b) = if open && l == 7 { let s: P = x.iter().map(|e| e.s).collect(); let b = self.fin(r, h, Out::Plain, &s); (x, b) } else { self.pair(r, h, &x) }; for (p, i) in id.iter().enumerate() { e[*i] = a[p]; e[i | t] = b[p]; } } } r.end(); } e }
    fn chat(&mut self, r: &mut Region, d: &P, cl: usize) -> E64 { let (t, st) = (256 >> cl, 1 << (cl - 2)); let mut e = vec![]; let ids: Vec<usize> = (0..256).filter(|i| i & t == 0).collect(); let z = El { g: 0, l: 0, n: 0, neg: false, s: 0, o: 0, lo: 0, hi: 0 }; e.resize(256, z);
        for id in ids.chunks(64) { let q = |b: usize| -> Vec<(u8, [i64; 5])> { id.iter().map(|i| { let (g, s) = (pw(1753, ex(*i, cl)), i % t + t * b); let mut w = [0; 5]; for a in 0..4 { w[a] = pw(g, b + st * a); w[4] = (w[4] + w[a] * d[s + 64 * a]) % Q; } (s as u8, w) }).collect() };
            let (mut h, mut o) = (Heap::new(), Heap::new()); for b in 0..st { self.tri(r, if b % 2 == 0 { &mut h } else { &mut o }, q(b)); } let x = self.fin(r, h, Out::Red(0, 0), &[1; 64]); let (a, b) = self.pair(r, o, &x); for (p, i) in id.iter().enumerate() { e[*i] = a[p]; e[i | t] = b[p]; } }
        self.layers(r, e, cl, 0, false) }
    /// a = NTT-domain matrix; c = first words of the planes of c + 1 (two per quarter, never both set); zb = largest |z|; nd = digit size of the pointwise tables; cl = layers folded into the tables of the transform of c; the product of c and the key takes one Karatsuba step
    pub fn build(r: &mut Region, a: &[Vec<P>], c: [u32; 4], zb: i64, nd: usize, cl: usize) -> Ring { let (k, l) = (a.len(), a[0].len()); let mut s = Ring::default(); s.at = (r.io.len(), r.rows.len()); s.zb = zb; let top = 2 * zb + 1 - (1 << 19);
        let mut zh = vec![]; for _ in 0..l { let g = s.group(r, 20, false); for _ in 0..3 { s.group(r, 20, false); } s.z.push(g);
            for u in 0..2 { r.begin(50); let (w, kk) = (s.first(g + u), (1 << 20) - 1 - 2 * zb); let mut c = r.id(w); assert!(kk & 1 == 1); for i in 1..19 { let x = r.id(w + i); c = if kk >> i & 1 == 1 { or(r, c, x) } else { and(r, c, x) }; } let x = r.id(w + 19); row(r, c, x, 0); r.end(); } s.mark(r, "z in");
            let e = s.poly(g, 20, 1, zb, 0, 2 * zb); zh.push(s.layers(r, e, 0, top, false)); s.mark(r, "z ntt"); }
        s.c = s.grp.len() as u32; s.grp.extend(c.map(|w| (w, 2))); s.cm = vec![0; 81]; for j in 1..81usize { let a = (0..4).rev().find(|a| j >= 3usize.pow(*a)).unwrap(); let (p, w) = (3usize.pow(a), c[a as usize] + (j / 3usize.pow(a)) as u32 - 1); s.cm[j] = if j % p == 0 { w } else { let (x, y) = (r.id(s.cm[j % p]), r.id(w)); r.and(x, y, 0) }; }
        let (n0, n1) = (s.grp.len(), s.ops.len()); let mut r2 = Region::new(); r2.io = r.io.clone(); let e = s.chat(&mut r2, &(0..256).map(|j| pw(3, j + 50)).collect(), cl); s.grp.truncate(n0); s.ops.truncate(n1);
        let dh: P = e.iter().map(|e| (KK - e.o + Q) * inv(e.s) % Q).collect(); let ch = s.chat(r, &intt(&dh), cl); for i in 0..256 { assert!(ch[i].o == e[i].o && ch[i].s == e[i].s); } s.mark(r, "c ntt");
        let id: Vec<Vec<usize>> = (0..4).map(|u| (0..64).map(|p| ix(3, 64 * u + p)).collect()).collect(); let at = |e: &E64, u: usize| -> E64 { id[u].iter().map(|i| e[*i]).collect() };
        let half = |s: &mut Ring, r: &mut Region, e: &E64| -> E64 { let (w, g) = (s.first(e[0].g), s.grp.len() as u32); s.grp.extend([(w, 12), (w + 12, 11)]); s.ops.push(Op { t: vec![], out: Out::Plain, g: e[0].g }); let mut h = Heap::new(); for j in 0..2 { let p: E64 = e.iter().map(|x| El { g: g + j, n: 12 - j as u8, lo: 0, hi: (4096 >> j) - 1, ..*x }).collect(); s.lin(r, &mut h, &p, j as usize); } s.kon(r, &mut h, 1); s.fin(r, h, Out::Plain, &[1; 64]) };
        let cd: Vec<E64> = (0..4).map(|u| half(&mut s, r, &at(&ch, u))).collect(); s.mark(r, "product");
        let zg: Vec<Vec<u32>> = (0..4).map(|u| zh.iter().map(|z| z[id[u][0]].g).collect()).collect(); let zd: Vec<Vec<Dig>> = (0..4).map(|u| r.seg(51, |r| s.digs(r, (0..23 * l).map(|j| (at(&zh[j % l], u), j / l)).collect(), nd))).collect(); s.mark(r, "z digits");
        for i in 0..k { let g = s.group(r, 23, false); for _ in 0..3 { s.group(r, 23, false); } s.x.push(g); let f = s.group(r, 4, false); for _ in 0..3 { s.group(r, 4, false); } s.w1.push(f);
            for u in 0..4 { r.begin(52); let (x, w) = (s.first(g + u), s.first(f + u)); let sg = r.id(x + 22); let d: Vec<N> = (0..4).map(|j| { let (a, b) = (r.id(x + j), r.id(w + j)); r.xor(a, b) }).collect(); for j in 0..3 { let a = r.id(x + j as u32); let a = r.xor(a, sg); row(r, d[j], a, d[j + 1]); }
                let ns = r.not(sg); let m: Vec<N> = (12..22).map(|j| { let a = r.id(x + j); r.xor(a, ns) }).collect(); let p = (1..10).fold(m[0], |a, j| and(r, a, m[j])); let p = or(r, p, d[0]); s.flag.push(p); r.end(); } s.mark(r, "w in");
            let e = s.poly(g, 23, Q - 16, 1 << 22, 4095, 4094 + Q);
            let e = s.layers(r, e, 0, 0, true); s.mark(r, "w ntt"); let mut ks = vec![0; 256]; let kg = s.grp.len() as u32; for _ in 0..4 { s.group(r, 23, true); } s.key.push(kg); s.mark(r, "key");
            for u in 0..4 { r.begin(53); let (x, mut t) = (at(&e, u & 2), at(&e, u | 1)); if u & 1 == 1 { t = t.iter().map(|e| e.not()).collect(); } let mut h = Heap::new(); s.lin(r, &mut h, &x, 0); s.lin(r, &mut h, &t, 0);
                s.cmul(r, &mut h, &zd[u], |e, p| (Q - x[p].s) * a[i][zg[u].iter().position(|g| *g == e.g).unwrap()][id[u][p]] % Q, 0);
                let (t, cc) = (&s.poly(kg, 23, 0, 0, 0, M)[64 * u..64 * u + 64], at(&ch, u)); for p in 0..64 { ks[64 * u + p] = (Q - x[p].s) * inv(cc[p].s) % Q * 4096 % Q; }
                let td = half(&mut s, r, &t.to_vec()); let mut g = Heap::new(); s.mul(r, &mut g, t, 0, 12, &cc, 0, 12, 0, true); s.mul(r, &mut g, t, 12, 11, &cc, 12, 11, 13, false); let g = s.fin(r, g, Out::Plain, &[0; 64]); s.mark(r, "product");
                let gn: E64 = g.iter().map(|e| e.not()).collect(); s.lin(r, &mut h, &g, 12); s.lin(r, &mut h, &gn, 1); s.mul(r, &mut h, &td, 0, 13, &cd[u], 0, 13, 12, false);
                s.fin(r, h, Out::Zero(vec![]), &[0; 64]); s.mark(r, "row sums"); r.end(); } s.ks.push(ks); } s }
    /// the key as stored: th = NTT(t1)
    pub fn export(&self, th: &[P]) -> Vec<P> { th.iter().zip(&self.ks).map(|(t, k)| (0..256).map(|p| (t[ix(3, p)] * k[p] + M) % Q * H % Q).collect()).collect() }
    fn put(&self, w: &mut [u64], g: usize, v: &[i64; 64]) { let (f, n) = self.grp[g]; for b in 0..n as usize { w[f as usize + b] = msk(|l| v[l] >> b & 1 == 1); } }
    /// n = -16 w' mod q as the integer in [-q, q) with n mod 16 = w1; key = export(..)
    pub fn fill(&self, w: &mut [u64], z: &[P], c: &P, n: &[P], key: &[P]) { let mut v = vec![[0i64; 64]; self.grp.len()]; let top = 2 * self.zb + 1 - (1 << 19);
        let mut set = |g: u32, wr: bool, f: &dyn Fn(usize) -> i64| for u in 0..4 { let g = g as usize + u; v[g] = std::array::from_fn(|l| f(64 * u + l)); if wr { self.put(w, g, &v[g]); } };
        for (g, z) in self.z.iter().zip(z) { set(*g, true, &|j| { let x = z[j] + self.zb; (if j >= 128 && x >= 1 << 19 { x - top + (1 << 19) } else { x }) & 0xfffff }); } set(self.c, false, &|j| c[j] + 1);
        for (i, n) in n.iter().enumerate() { set(self.x[i], true, &|j| (n[j] + H).rem_euclid(Q) + 4095); set(self.w1[i], true, &|j| n[j] & 15); set(self.key[i], true, &|j| key[i][j]); }
        for (i, op) in self.ops.iter().enumerate() { let g = op.g as usize; if op.t.is_empty() { let p = self.ops[i + 1].g as usize - 2; let n = self.grp[p].1; v[p] = v[g].map(|x| x & ((1 << n) - 1)); v[p + 1] = v[g].map(|x| x >> n); continue; }
            let get = |e: &El| { let (x, m) = (v[e.g as usize][e.l as usize], (1i64 << e.n) - 1); if e.neg { m - (x & m) } else { x & m } }; let mut s = [0i64; 64];
            for t in &op.t { for l in 0..64 { s[l] += match t { Term::K(k) => *k, Term::Lin(e, sh) => get(&e[l]) << sh,
                Term::Tab(b, w) => { let n = b.len() - 1; let t = get(&b[n].0[l]) >> b[n].1 & 1; let mut a = -w[n][l]; for j in 0..n { a += w[j][l] * (2 * (get(&b[j].0[l]) >> b[j].1 & 1 ^ t) - 1); } let a = (a * H + KK - 4095).rem_euclid(Q) + 4095; if t == 1 { M - a } else { a } }
                Term::Tri(q) => ((0..4).map(|a| (v[self.c as usize + a][q[l].0 as usize] - 1) * q[l].1[a]).sum::<i64>() + q[l].1[4]).rem_euclid(Q),
                Term::Mul(a, a0, na, b, b0, nb, sh, neg) => { let (ma, mb) = ((1i64 << na) - 1, (1i64 << nb) - 1); let p = (2 * (get(&a[l]) >> a0 & ma) - ma) * (2 * (get(&b[l]) >> b0 & mb) - mb); (ma * mb + if *neg { p } else { -p }) / 2 << sh } }; } }
            for l in 0..64 { s[l] = match &op.out { Out::Plain => s[l], Out::Red(a, km) => { let k = (s[l] - a).div_euclid(Q).clamp(0, *km); s[l] - k * Q + (k << 23) } Out::Zero(k) => (s[l] - k[l]).div_euclid(Q) }; } v[g] = s; self.put(w, g, &s); } }
}
