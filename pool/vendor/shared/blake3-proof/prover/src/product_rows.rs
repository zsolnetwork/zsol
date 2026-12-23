//! A z + c t' = 2 g2 w1 + e mod q on the product lane (t' = -2^d t1 and, if hidden, A in the NTT domain).
use crate::{field::*, region::*, product::*}; use std::collections::HashMap;
pub const Q: i64 = 8380417; pub const G2: i64 = 523776; pub type P = Vec<i64>; pub type Ex = [i64; 4];
pub fn pw(mut b: i64, mut e: usize) -> i64 { let mut r = 1; while e > 0 { if e & 1 == 1 { r = r * b % Q; } b = b * b % Q; e >>= 1; } r }
const ORD: [[usize; 8]; 4] = [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7, 4, 5], [0, 1, 4, 5, 6, 7, 2, 3], [2, 3, 4, 5, 6, 7, 0, 1]];
pub fn ix(o: usize, p: usize) -> usize { (0..8).fold(0, |s, b| s | (p >> b & 1) << ORD[o][b]) }
pub fn ex(v: usize, n: usize) -> usize { (0..n).fold(256, |e, b| e / 2 + 256 * (v >> (7 - b) & 1)) }
fn wd(m: i64) -> usize { 64 - m.leading_zeros() as usize }
fn fpow(g: F, e: &[u64]) -> F { (0..64 * e.len()).rev().fold(F::ONE, |s, i| if e[i / 64] >> (i % 64) & 1 == 1 { s.sq() * g } else { s.sq() }) }
/// least generator of F* (n = 3) or K* (n = 1)
pub fn prim(n: usize) -> F { let ps: &[u128] = if n == 1 { &[3, 5, 17, 257, 641, 65537, 6700417] } else { &[3, 5, 7, 13, 17, 97, 193, 241, 257, 641, 673, 65537, 6700417, 22253377, 18446744069414584321] };
    let div = |e: &[u64], p: u128| { let mut r = 0; let mut o = e.to_vec(); for x in o.iter_mut().rev() { let t = r << 64 | *x as u128; *x = (t / p) as u64; r = t % p; } assert!(r == 0); o };
    let mut e = vec![!0u64; n]; for &p in ps { e = div(&e, p); } assert!(e[0] == n as u64 && e[1..].iter().all(|x| *x == 0));
    (2..).map(|a| F([a, (n > 1) as u64, 0])).find(|g| ps.iter().all(|&p| fpow(*g, &div(&vec![!0; n], p)) != F::ONE)).unwrap() }
/// 256 integers; digits (first bit, bits, first word per group); value = stored - off
#[derive(Clone)] pub struct V { id: usize, pub d: Vec<(usize, usize, [[u32; 2]; 4])>, off: i64 }
#[derive(Clone)] struct In { v: usize, sh: usize, n: usize, c: u32, neg: bool }
enum Out { Var(Vec<(usize, Vec<usize>)>), Base(usize, usize, u32, usize), Link(u32, bool), Quo(usize, usize) }
struct St { i: Vec<In>, t: Vec<(usize, usize, usize, i64)>, carry: bool, o: Out }
pub struct Gen { pub r: Region, x: Xl, pub e: Vec<[Ex; 8]>, tid: HashMap<([Ex; 8], usize, bool), u32>, pt: [Vec<F>; 2], vars: Vec<V>, st: Vec<St>, nb: usize, pub z: Vec<V>, pub ev: Vec<V>, pub key: Vec<Vec<(V, i64)>>, /** first of 92 words per key polynomial */ pub hashed: Vec<u32> }
#[derive(Default)] struct Row { l: [Vec<Leaf>; 2], g: [Vec<Gate>; 2], i: Vec<In>, m: [Ex; 2] }
impl Gen {
    fn exp(&self, e: &Ex, k: bool) -> F { let v = e.iter().rev().fold(0i128, |s, x| (s << 32) + *x as i128); let v = if v < 0 { v - 1 } else { v };
        if k { F::k((0..8).fold(1, |s, i| kmul(s, self.pt[1][256 * i + (v >> (8 * i) & 255) as usize].0[0]))) } else { (0..16).fold(if v < 0 { self.pt[0][4096] } else { F::ONE }, |s, i| s * self.pt[0][256 * i + (v >> (8 * i) & 255) as usize]) } }
    fn var(&mut self, n: usize, nd: usize, io: bool, off: i64) -> V { let w = std::array::from_fn(|_| { let w = self.r.io.len() as u32; for _ in 0..n { self.r.word(io); } w }); self.wrap(w, n, nd, off) }
    /// digits over existing planes: bit i of group g is word pl[g] + i
    fn wrap(&mut self, pl: [u32; 4], n: usize, nd: usize, off: i64) -> V { let nd = nd.min(n); let (mut p, r) = (0, &mut self.r); assert!(n <= 3 * nd); r.begin(DIGITS);
        let d = (0..nd).map(|i| { let b = n / nd + (i < n % nd) as usize; p += b; (p - b, b, pl.map(|w| { let (w, o) = (w + (p - b) as u32, r.io.len() as u32);
            for (x, y) in [(w, w + 1), (w, w + 2), (w + 1, w + 2), (o, w + 2)].into_iter().take([0, 0, 1, 4][b]) { let (x, y) = (r.id(x), r.id(y)); r.and(x, y, 0); } [w, o] })) }).collect(); r.end();
        self.vars.push(V { id: self.vars.len(), d, off }); self.vars.last().unwrap().clone() }
    /// digits ds of v at positions at(row) with coefficients co(row); red: reduce mod q (negated on side 1) and count in the solver's sum
    fn put(&mut self, r: &mut Row, side: usize, v: &V, ds: std::ops::Range<usize>, at: &dyn Fn(usize) -> usize, co: &dyn Fn(usize) -> Ex, red: bool, add: i64, k: bool) { for d in ds.clone() { let (sh, n, w) = v.d[d]; let mut mx = [0; 4];
        let l = (0..64).map(|l| { let c = co(l); let e: [Ex; 8] = std::array::from_fn(|y| c.map(|c| if c == 0 || y >> n > 0 { 0 } else { let u = ((y as i64) << sh) - if d == 0 { v.off } else { 0 }; (if red { (u % Q * c * (1 - 2 * side as i64)).rem_euclid(Q) } else { u * c }) + if d == ds.start { add } else { 0 } }));
            for y in e { for i in 0..4 { assert!(y[i] >= 0); mx[i] = mx[i].max(y[i]); } }
            let t = if let Some(t) = self.tid.get(&(e, n, k)) { *t } else { let t = self.x.table(&e[..1 << n].iter().map(|e| self.exp(e, k)).collect::<Vec<_>>()); self.tid.insert((e, n, k), t); self.e.resize(t as usize + 1, e); t }; ((at(l) / 64) as u8, (at(l) % 64) as u8, t) }).collect();
        let c = self.x.class(n as u8, l); r.l[side].push(Leaf::D(c, w)); for i in 0..4 { r.m[side][i] += mx[i]; } if red { r.i.push(In { v: v.id, sh, n, c, neg: side == 1 }); } } }
    /// largest sum of side 0 over the 64 rows
    fn tight(&self, r: &Row) -> i64 { (0..256).map(|j| r.i.iter().filter(|i| !i.neg).map(|i| self.e[self.x.cls[i.c as usize].l[j / 4].2 as usize].iter().map(|e| e[j % 4]).max().unwrap()).sum()).max().unwrap() }
    fn end(&mut self, mut r: Row, t: Vec<(usize, usize, usize, i64)>, carry: bool, o: Out, k: bool) { let one = self.x.one(); let mut g = [[Leaf::Z; 9]; 10]; assert!(r.m.iter().flatten().all(|m| *m < if k { 1 << 56 } else { 1 << 31 }));
        for s in 0..2 { for c in r.l[s].chunks(8) { r.g[s].push(std::array::from_fn(|i| if i == 8 { Leaf::Z } else { *c.get(i).unwrap_or(&one) })); } assert!(r.g[s].len() <= 5); for j in 0..5 { if let Some(x) = r.g[s].get(j) { g[s + 2 * j] = *x; } else { g[s + 2 * j][8] = one; } } }
        self.x.rows.push(g); self.st.push(St { i: r.i, t, carry, o }); }
    fn words(&mut self, n: usize) -> u32 { let w = self.r.io.len() as u32; for _ in 0..n { self.r.word(false); } w }
    /// transform of sum coef * var; as digits, or as group elements (first word, solver id)
    fn ntt(&mut self, mut x: Vec<(V, i64)>, base: bool) -> (Option<V>, u32, usize) { for s in 0..4 { let m: Vec<[Ex; 4]> = (0..64).map(|l| std::array::from_fn(|u| { let mut a = [0; 4]; a[u] = 1;
                for h in [2, 1] { for j in 0..4 { if j & h == 0 { let t = a[j | h] * pw(1753, ex(ix(s, 64 * j + l), 2 * s + 2 - h) / 2) % Q; (a[j], a[j | h]) = ((a[j] + t) % Q, (a[j] + Q - t) % Q); } } } a })).collect();
            if s == 3 && base { let (w, k) = (self.words(256), self.var(6, 6, false, 0)); self.nb += 1; for j in 0..4 { let mut r = Row::default(); for u in 0..4 { let v = &x[0].0; self.put(&mut r, 0, v, 0..v.d.len(), &|l| 64 * u + l, &|l| [m[l][u][j], 0, 0, 0], true, 0, true); }
                self.put(&mut r, 1, &k, 0..6, &|l| 64 * j + l, &|_| [Q, 0, 0, 0], false, 0, true); r.l[1].push(Leaf::Fr(w + 64 * j as u32, 0, false)); self.end(r, vec![], false, Out::Base(k.id, j, w, self.nb - 1), true); } return (None, w, self.nb - 1); }
            let mut r = Row::default(); for u in 0..4 { for (v, c) in &x { self.put(&mut r, 0, v, 0..v.d.len(), &|l| 64 * u + l, &|l| m[l][u].map(|a| a * c % Q), true, 0, false); } }
            let y = self.var(wd(self.tight(&r)), 10, false, 0); let mut at = vec![0; 256]; for p in 0..256 { at[ix((s + 1).min(3), p)] = p; } let mut o = vec![];
            for j in 0..4 { let a: Vec<usize> = (0..64).map(|l| at[ix(s, 64 * j + l)]).collect(); self.put(&mut r, 1, &y, 0..10, &|l| a[l], &|_| std::array::from_fn(|i| (i == j) as i64), false, 0, false); o.push((y.id, a)); }
            self.end(r, vec![], false, Out::Var(o), false); x = vec![(y, 1)]; } (Some(x.pop().unwrap().0), 0, 0) }
    /// z: planes of z + 2^19 (20 bits), last c + 1 (2 bits); nv: planes of v + 2^23 (24 bits), v = -16 w; a in slot order ix(3, .), None if hidden
    pub fn new(r: Region, z: &[[u32; 4]], nv: &[[u32; 4]], a: Option<&Vec<Vec<P>>>) -> Gen { let (k, l) = (nv.len(), z.len() - 1); let tb = |g: F, n: usize| (0..n).flat_map(|i| { let b = g.frob(8 * i); (0..256).scan(F::ONE, move |s, _| { let o = *s; *s = o * b; Some(o) }) }).collect::<Vec<F>>();
        let gf = prim(3); let mut pf = tb(gf, 16); pf.push(fpow(gf, &[0, 0, !0]));
        let mut s = Gen { r, x: Xl::new(), e: vec![], tid: HashMap::new(), pt: [pf, tb(prim(1), 8)], vars: vec![], st: vec![], nb: 0, z: vec![], ev: vec![], key: vec![], hashed: vec![] };
        let zn: Vec<_> = (0..=l).map(|j| { let v = if j < l { s.wrap(z[j], 20, 10, 1 << 19) } else { s.wrap(z[j], 2, 2, 1) }; s.z.push(v.clone()); s.ntt(vec![(v, 1)], j == l || a.is_none()) }).collect();
        let mut vv: Vec<V> = vec![];
        if let Some(a) = a { let h = k / 2; for i0 in [0, h] { let rows: Vec<Row> = (0..4).map(|u| { let mut r = Row::default(); for j in 0..l { s.put(&mut r, j / 4, zn[j].0.as_ref().unwrap(), 0..10, &|p| 64 * u + p, &|p| std::array::from_fn(|i| if i < h { a[i0 + i][j][64 * u + p] + Q } else { 0 }), true, if j == 0 { 10 * (l as i64 - 4) * Q } else { 0 }, false); } r }).collect();
            let n = wd(rows.iter().map(|r| s.tight(r)).max().unwrap()); let y: Vec<V> = (0..h).map(|_| s.var(n, 10, false, 0)).collect();
            for (u, mut r) in rows.into_iter().enumerate() { let two = l + h > 8; if two { let w = s.words(192); r.l[1].push(Leaf::Fw(w)); s.end(r, vec![], false, Out::Link(w, false), false); r = Row::default(); r.l[0].push(Leaf::Fw(w)); }
                for i in 0..h { s.put(&mut r, 1, &y[i], 0..10, &|p| 64 * u + p, &|_| std::array::from_fn(|x| (x == i) as i64), false, 0, false); } s.end(r, vec![], two, Out::Var(y.iter().map(|y| (y.id, (64 * u..64 * u + 64).collect())).collect()), false); } vv.extend(y); } }
        let bit = s.x.class(1, (0..64).map(|l| (0, l, 2)).collect()); let one = s.x.one();
        for i in 0..k { let e = s.wrap(nv[i], 24, 10, 1 << 23); s.ev.push(e.clone()); let wh = s.ntt(vec![(e, G2)], false).0.unwrap();
            let js: Vec<usize> = (if a.is_some() { l } else { 0 }..=l).collect(); let ng = 6 * js.len(); let full = ng / 9 * 9; assert!(full <= 45); let side = |g: usize| if g < full { (g % 9 >= 5) as usize } else { (2 * (g - full) >= ng - full) as usize };
            let key: Vec<(V, i64)> = (0..js.len()).map(|c| (s.var(23, 23, true, 0), (0..23).filter(|b| side(6 * c + b / 4) == 1).map(|b| 1 << b).sum())).collect(); for (v, _) in &key { s.hashed.push(v.d[0].2[0][0]); }
            let off = key.iter().map(|x| x.1).sum::<i64>() + 10; let nk = wd(((js.len() as i64) << 23) + 30); let (tl, tr) = ((ng - full + 1) / 2, (ng - full) / 2); let fl = 8 * (5 - tl) - full / 9 - 10 * a.is_some() as usize; let wl = fl.min(10); let kq = s.var(nk, 8 * (5 - tr) - (10 - wl), false, 0);
            for u in 0..4 { let mut links = vec![]; let mut r = Row::default(); let mut t = vec![];
                for g in 0..ng { let (c, b) = (g / 6, g % 6 * 4); r.g[side(g)].push(std::array::from_fn(|y| if y == 8 { one } else if b + y / 2 > 22 { Leaf::Z } else if y % 2 == 0 { Leaf::D(bit, [key[c].0.d[b + y / 2].2[u]; 4]) } else { Leaf::Fr(zn[js[c]].1 + 64 * u as u32, (b + y / 2) as u8, true) }));
                    t.push((key[c].0.id, zn[js[c]].2, u, (15 << b) * (1 - 2 * side(g) as i64))); r.m[side(g)][0] += 64 * Q * (15 << b);
                    if g % 9 == 8 { let w = s.words(64); links.push(Leaf::Fr(w, 0, false)); r.l[1].push(Leaf::Fr(w, 0, false)); s.end(std::mem::take(&mut r), std::mem::take(&mut t), g > 8, Out::Link(w, true), true); } }
                r.l[0].extend(links); let at = |p| 64 * u + p; if a.is_some() { s.put(&mut r, 0, &vv[i], 0..10, &at, &|_| [1, 0, 0, 0], true, 0, true); }
                s.put(&mut r, 0, &wh, 0..wl, &at, &|_| [-1, 0, 0, 0], true, off * Q, true); s.put(&mut r, 1, &wh, wl..10, &at, &|_| [-1, 0, 0, 0], true, 0, true); s.put(&mut r, 1, &kq, 0..kq.d.len(), &at, &|_| [Q, 0, 0, 0], false, 0, true);
                s.end(r, t, full > 0, Out::Quo(kq.id, u), true); } s.key.push(key); }
        let c = s.x.cls.clone(); s.r.x = Some(std::mem::take(&mut s.x)); (s.x.cls, s.tid) = (c, HashMap::new()); s }
    /// inputs as (variable, values); export takes residues in standard NTT order
    pub fn export(&self, key: &[P]) -> Vec<P> { self.key.iter().flatten().zip(key).map(|((_, n), y)| (0..256).map(|p| (y[ix(3, p)] + n) % Q ^ n).collect()).collect() }
    pub fn fill(&self, w: &mut [u64], z: &[P], e: &[P], key: &[P]) { let mut v = vec![[0i64; 256]; self.vars.len()]; let mut ge = vec![[0i64; 256]; self.nb];
        for (x, y) in self.z.iter().chain(&self.ev).zip(z.iter().chain(e)) { for p in 0..256 { v[x.id][p] = y[p] + x.off; } }
        for ((x, _), y) in self.key.iter().flatten().zip(key) { v[x.id].copy_from_slice(y); }
        let mut tot = [[0i64; 4]; 64];
        for s in &self.st { let mut a = [[0i64; 4]; 64]; for i in &s.i { let (x, m) = (&v[i.v], (1 << i.n) - 1); for (a, c) in a.iter_mut().zip(&self.x.cls[i.c as usize].l) { let e = &self.e[c.2 as usize][(x[64 * c.0 as usize + c.1 as usize] >> i.sh & m) as usize]; for k in 0..4 { if i.neg { a[k] -= e[k] } else { a[k] += e[k] } } } }
            for &(x, g, u, m) in &s.t { for l in 0..64 { a[l][0] += (v[x][64 * u + l] & m.abs()) * ge[g][64 * u + l] * m.signum(); } }
            for l in 0..64 { for k in 0..4 { tot[l][k] = a[l][k] + if s.carry { tot[l][k] } else { 0 }; } }
            match &s.o { Out::Var(o) => for (k, (y, at)) in o.iter().enumerate() { for l in 0..64 { v[*y][at[l]] = tot[l][k]; } }
                &Out::Base(k, j, x, g) => for l in 0..64 { let p = 64 * j + l; let (d, o) = D.with(|x| x.get()); let d = if o == 1 && (p != 5 || g != 0) { 0 } else { d }; v[k][p] = a[l][0] / Q + d; ge[g][p] = a[l][0] % Q - d * Q; w[x as usize + p] = self.exp(&[ge[g][p], 0, 0, 0], true).0[0]; }
                &Out::Link(x, k) => for l in 0..64 { let y = self.exp(&a[l], k); for i in 0..if k { 1 } else { 3 } { w[x as usize + 64 * i + l] = y.0[i]; } }
                &Out::Quo(k, u) => for l in 0..64 { v[k][64 * u + l] = tot[l][0] / Q; } } }
        for x in &self.vars { for &(sh, n, g) in &x.d { for u in 0..4 { for b in 0..n { w[g[u][0] as usize + b] = v[x.id][64 * u..64 * u + 64].chunks(8).rev().fold(0, |s, c| unsafe { use crate::arch::*; s << 8 | _mm512_test_epi64_mask(_mm512_loadu_si512(c.as_ptr() as _), _mm512_set1_epi64(1 << (sh + b))) as u64 }); } } } } }
}

// Test hook (d, one), off when d = 0. It adds d to the quotients of Out::Base and takes d q from their remainders: everywhere, or at a single position if one = 1.
thread_local! { pub static D: std::cell::Cell<(i64, i64)> = std::cell::Cell::new((0, 0)); }
