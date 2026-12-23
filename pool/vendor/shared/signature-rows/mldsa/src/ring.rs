//! Ring equation over Z/q on bit planes.
use crate::native::{pw, Key, Set, P, Q}; use prover::region::*;
const H: i64 = (Q + 1) / 2; type Cols = Vec<Vec<N>>;
const ORD: [[usize; 8]; 4] = [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7, 4, 5], [0, 1, 4, 5, 6, 7, 2, 3], [2, 3, 4, 5, 6, 7, 0, 1]];
fn ix(o: usize, p: usize) -> usize { (0..8).fold(0, |s, b| s | (p >> b & 1) << ORD[o][b]) }
fn ex(v: usize, n: usize) -> usize { (0..n).fold(256, |e, b| e / 2 + 256 * (v >> (7 - b) & 1)) }
fn wd(m: u64) -> usize { 64 - m.leading_zeros() as usize }
/// 64 values: first word, bound, represented minus true value
#[derive(Clone)] pub struct V { pub w: u32, pub m: u64, pub o: P }
#[derive(Default)] struct S { c: Cols, m: u64, o: P }
impl S { fn new() -> S { S { c: vec![vec![]; 64], m: 0, o: vec![0; 64] } } fn put(&mut self, b: &[N], at: usize, m: u64) { for (i, &x) in b.iter().enumerate() { if x != 0 { self.c[at + i].push(x); } } self.m += m << at; }
    fn val(&mut self, r: &mut Region, v: &V, neg: bool) { let n = wd(v.m); let b: Vec<N> = (0..n).map(|i| { let x = r.id(v.w + i as u32); if neg { r.not(x) } else { x } }).collect(); self.put(&b, 0, if neg { (1 << n) - 1 } else { v.m }); for l in 0..64 { self.o[l] += if neg { (1 << n) - 1 - v.o[l] } else { v.o[l] }; } }
    fn exact(&mut self, r: &mut Region) { let k: P = self.o.iter().map(|x| Q - x.rem_euclid(Q)).collect(); let b: Vec<N> = (0..23).map(|i| r.leaf(0, (0..64).fold(0, |s, l| s | (k[l] as u64 >> i & 1) << l), 0)).collect(); self.put(&b, 0, Q as u64); self.o = vec![0; 64]; }
    fn fin(mut self, r: &mut Region) -> V { let n = wd(self.m); let (mut x, mut y) = (vec![], vec![]);
        for k in 0..n { let mut i = 0; while self.c[k].len() - i > 2 { let (a, b, z) = (self.c[k][i], self.c[k][i + 1], self.c[k][i + 2]); i += 3; if k + 1 == n { let u = r.xor(a, b); let u = r.xor(u, z); self.c[k].push(u); } else { let (s, m) = r.fa(a, b, z); self.c[k].push(s); self.c[k + 1].push(m); } }
            x.push(*self.c[k].get(i).unwrap_or(&0)); y.push(*self.c[k].get(i + 1).unwrap_or(&0)); }
        V { w: r.add(&x, &y), m: self.m, o: self.o.iter().map(|x| x.rem_euclid(Q)).collect() } } }
type Dg_ = Vec<(usize, usize, [u32; 8])>;
fn digits(r: &mut Region, w: u32, lo: usize, hi: usize) -> Dg_ { (lo..hi).step_by(4).map(|p| { let n = 4.min(hi - p); let x = w + p as u32; let t = r.id(x + n as u32 - 1); let y: Vec<N> = (0..n - 1).map(|i| { let u = r.id(x + i as u32); r.xor(u, t) }).collect(); let mut m = [x + n as u32 - 1, x, x + 1, 0, x + 2, 0, 0, 0];
    if n > 2 { m[3] = r.and(y[0], y[1], 0); } if n > 3 { m[5] = r.and(y[0], y[2], 0); m[6] = r.and(y[1], y[2], 0); let u = r.id(m[3]); m[7] = r.and(u, y[2], 0); } (p, n, m) }).collect() }
/// s += k * (the integer held by the digits)
fn cmul(r: &mut Region, s: &mut S, dg: &Dg_, k: &[i64]) { let kk = ((1 << 23) - 1) * H % Q; for &(p, n, w) in dg { let mut m = [[0u64; 8]; 23];
    for l in 0..64 { let a = k[l] * pw(2, p) % Q * H % Q; let v: P = (0..8).map(|y| ((2 * (y & ((1 << (n - 1)) - 1)) + 1 - (1 << n)) * a + kk).rem_euclid(Q)).collect(); s.o[l] += kk - ((1 << n) - 1) * a;
        for i in 0..23 { let t = anf((0..8).fold(0, |s, y| s | (v[y] as u32 >> i & 1) << y), 3); for j in 0..8 { m[i][j] |= (t as u64 >> j & 1) << l; } } }
    let b: Vec<N> = m.iter().map(|m| r.sum((0..8).map(|j| (w[j], if j == 0 { !(m[1] ^ m[2] ^ m[4]) } else { m[j] }, 0)).chain([(0, m[0], 0)]).collect())).collect(); s.put(&b, 0, (1 << 23) - 1); } }
fn ntt(r: &mut Region, mut x: Vec<V>) -> Vec<V> { for l in 0..8 { r.begin(10 + l as u32); let (t, oi, oo) = (7 - l, l / 2, ((l + 1) / 2).min(3)); let hb = 1 - l % 2; let mut at = vec![(0, 0); 256]; for p in 0..256 { at[ix(oi, p)] = (p / 64, p % 64); }
        for u in 0..4 { if u >> hb & 1 == 1 { let k: P = (0..64).map(|p| pw(1753, ex(ix(oi, 64 * u + p), l) / 2)).collect(); let dg = digits(r, x[u].w, 0, wd(x[u].m)); let mut s = S::new(); cmul(r, &mut s, &dg, &k); for p in 0..64 { s.o[p] += k[p] * x[u].o[p] % Q; } x[u] = s.fin(r); } }
        let (ma, nt) = (x[0].m, wd(x[3].m)); x = (0..4).map(|u| { let id: Vec<usize> = (0..64).map(|p| ix(oo, 64 * u + p)).collect(); let mut s = S::new();
            let a: Vec<N> = (0..wd(ma)).map(|b| r.gather1(id.iter().map(|i| { let q = at[i & !(1 << t)]; B::W(x[q.0].w + b as u32, q.1 as u8, false) }))).collect(); let c: Vec<N> = (0..nt).map(|b| r.gather1(id.iter().map(|i| { let q = at[i | 1 << t]; B::W(x[q.0].w + b as u32, q.1 as u8, i >> t & 1 == 1) }))).collect();
            s.put(&a, 0, ma); s.put(&c, 0, (1 << nt) - 1); for (p, i) in id.iter().enumerate() { let (q, v) = (at[i & !(1 << t)], at[i | 1 << t]); s.o[p] = x[q.0].o[q.1] + if i >> t & 1 == 1 { (1 << nt) - 1 - x[v.0].o[v.1] } else { x[v.0].o[v.1] }; } if l == 0 && s.m > 1 << 24 { s.m = s.m.max((1 << 26) + (1 << 24) - 2); } s.fin(r) }).collect(); r.end(); } x }
fn red(r: &mut Region, v: &V) -> V { let mut s = S::new(); s.val(r, &V { m: (1 << 23) - 1, ..v.clone() }, false); let dg = digits(r, v.w, 23, wd(v.m)); cmul(r, &mut s, &dg, &[1; 64]); s.exact(r); s.fin(r) }
fn tri(r: &mut Region, z: &V) -> (Vec<N>, Vec<N>) { let mut s = S::new(); s.val(r, z, false); let b: Vec<N> = (0..wd(z.m)).map(|i| r.id(z.w + i as u32)).collect(); s.put(&b, 1, z.m); let t = s.fin(r); let t: Vec<N> = (0..wd(t.m)).map(|i| r.id(t.w + i as u32)).collect(); ((0..t.len()).map(|i| r.xor(t[i], *b.get(i).unwrap_or(&0))).collect(), t) }
/// s += (2a + 1 - 4^g) z, a of n <= 2g bits
fn vmul(r: &mut Region, s: &mut S, a: u32, n: usize, z: &(Vec<N>, Vec<N>)) { let m = z.1.len(); for g in (0..n).step_by(2) { let (b0, b1) = (r.id(a + g as u32), if g + 1 < n { r.id(a + g as u32 + 1) } else { 0 }); let (x, ng) = (r.xor(b0, b1), r.not(b1));
    let mut p: Vec<N> = (0..m).map(|i| { let o = if i == 0 { z.1[0] } else { let w = r.and(x, z.0[i], z.1[i]); r.id(w) }; r.xor(o, ng) }).collect(); p.push(b1); s.put(&p, g, (2 << m) - 1); s.put(&[ng], g, 1); for l in 0..64 { s.o[l] += pw(2, g + m); } } }
pub fn inp(r: &mut Region, n: usize, io: bool, o: i64) -> Vec<V> { (0..4).map(|_| { let w = r.io.len() as u32; for _ in 0..n { r.word(io); } V { w, m: (1 << n) - 1, o: vec![o; 64] } }).collect() }
pub fn put(w: &mut [u64], v: &[V], x: &P) { for j in 0..256 { let (b, y) = (&v[j / 64], x[j] + v[0].o[0]); assert!(y >= 0 && y as u64 <= b.m); for i in 0..wd(b.m) { w[b.w as usize + i] |= ((y >> i & 1) as u64) << (j % 64); } } }
fn perm(x: &P) -> P { (0..256).map(|p| x[((ex(ix(3, p), 8) / 2) as u8).reverse_bits() as usize] * 16 % Q).collect() }
/// the polynomials hashed into ak
pub fn export(s: &Set, var: usize, k: &Key) -> Vec<P> { let l = s.l; k.a.iter().flat_map(|r| { let mut v: Vec<P> = r[if var > 0 { 0 } else { l }..].iter().map(|x| perm(x).iter().map(|x| (x + if var == 2 { 0 } else { (1 << 24) - 1 }) % Q * H % Q).collect()).collect();
    if var == 2 { let x = (0..256).map(|j| (0..l).step_by(2).map(|c| (2 * v[c + 1][j] + 1 - (1 << 26)) % Q * v[c][j] % Q).sum::<i64>().rem_euclid(Q)).collect(); v.push(x); } v }).collect() }
/// 16 [A | -2^13 t1] (z, c) + v = 0; returns the key inputs. var 0: public matrix, 1: hidden, 2: hidden with paired products
pub fn ring(r: &mut Region, st: &Set, var: usize, a: &[Vec<P>], zc: Vec<Vec<V>>, v: Vec<Vec<V>>) -> Vec<Vec<V>> { let (l, mut key) = (st.l, vec![]);
    let zn: Vec<Vec<V>> = zc.into_iter().map(|v| ntt(r, v)).collect();
    let zr: Vec<Vec<V>> = zn.iter().enumerate().map(|(c, v)| if var > 0 || c == l { v.iter().map(|v| { r.begin(20); let o = red(r, v); r.end(); o }).collect() } else { vec![] }).collect();
    let zt: Vec<Vec<_>> = zr.iter().enumerate().map(|(c, v)| if var == 2 && c % 2 == 0 { vec![] } else { v.iter().map(|v| { r.begin(21); let o = tri(r, v); r.end(); o }).collect() }).collect(); let zd: Vec<Vec<Dg_>> = zn[..if var > 0 { 0 } else { l }].iter().map(|v| v.iter().map(|v| { r.begin(22); let o = digits(r, v.w, 0, wd(v.m)); r.end(); o }).collect()).collect();
    let eta: Vec<V> = (0..if var == 2 { 4 } else { 0 }).map(|u| { let mut s = S::new(); for c in (0..l).step_by(2) { assert!((wd(zr[c][u].m) + 1) / 2 == 13); vmul(r, &mut s, zr[c][u].w, wd(zr[c][u].m), &zt[c + 1][u]); } s.fin(r) }).collect();
    for (i, x) in v.into_iter().enumerate() { let wh = ntt(r, x); let ia: Vec<Vec<V>> = (0..[1, l + 1, l + 2][var]).map(|_| inp(r, 23, true, 0)).collect();
        for u in 0..4 { r.begin(23); let mut s = S::new(); s.val(r, &wh[u], false);
            if var == 2 { for c in (0..l).step_by(2) { let mut ad = |x: &V, y: &V| { let mut t = S::new(); t.val(r, x, false); t.val(r, y, false); t.fin(r) }; let (p, q) = (ad(&ia[c + 1][u], &zr[c][u]), ad(&ia[c][u], &zr[c + 1][u])); let q = tri(r, &q); assert!(wd(p.m) == 26); vmul(r, &mut s, p.w, 26, &q); } s.val(r, &eta[u], true); s.val(r, &ia[l + 1][u], true); }
            else { for (c, v) in ia.iter().rev().enumerate() { vmul(r, &mut s, v[u].w, 23, &zt[l - c][u]); } }
            for (c, d) in zd.iter().enumerate() { let k = &perm(&a[i][c])[64 * u..]; cmul(r, &mut s, &d[u], k); for p in 0..64 { s.o[p] += k[p] * zn[c][u].o[p] % Q; } }
            let t = s.fin(r); let t = red(r, &t); assert!(wd(t.m) == 27); let mut m = vec![r.one; 16]; for j in 1..16usize { m[j] = if j & (j - 1) == 0 { r.id(t.w + 23 + j.trailing_zeros()) } else { let w = r.and(m[j & (j - 1)], m[j & j.wrapping_neg()], 0); r.id(w) }; }
            for b in 0..23 { let a = anf((0..16).fold(0, |s, h| s | (((h + 1) * Q >> b & 1) as u32) << h), 4); let mut o = r.id(t.w + b); for j in 0..16 { if a >> j & 1 == 1 { o = r.xor(o, m[j]); } } r.zero(o); } r.end(); } key.extend(ia); } key }
