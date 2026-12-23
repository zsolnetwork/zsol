//! Line signature, native sign and verify: set Four (4-ary trees, 192-bit labels) and set Three (ternary trees, 256-bit labels). A signature with its key opening is a flat list of words:
//! kappa 20 | per tree: v 55, siblings | R 4 | A 8 | n2 | n3 | x 15 | address salt.
use crate::*; use prover::field::kmul as km; use std::sync::OnceLock; use std::array::from_fn as ar;
pub type E = [u64; 2]; pub const CZ: u64 = 1 << 61; pub const TAU: usize = 15;
pub const G2: u32 = 6; pub const G3: u32 = 12; const TH: u64 = 0x33ce8beddc8a656; pub const NC: [u8; 5] = [0x35, 0x8e, 0x0e, 1, 1]; pub const MC: [u8; 5] = [0xcd, 0x70, 0x4b, 0x0a, 0xcc];
const LC: [u8; 8] = [5, 9, 0xf9, 0x25, 0xf4, 1, 0xb5, 0x8f]; pub const IM: [u8; 4] = [14, 11, 13, 9];
pub fn ea(a: E, b: E) -> E { [a[0] ^ b[0], a[1] ^ b[1]] } pub fn es(k: u64, a: E) -> E { [km(k, a[0]), km(k, a[1])] }
pub fn em(a: E, b: E) -> E { let t = km(a[1], b[1]); [km(a[0], b[0]) ^ km(CZ, t), km(a[0], b[1]) ^ km(a[1], b[0]) ^ t] }
pub fn ef(mut a: E, i: usize) -> E { for _ in 0..i { a = em(a, a); } a } pub fn kf(mut a: u64, i: usize) -> u64 { for _ in 0..i { a = km(a, a); } a }
pub fn einv(a: E) -> E { let c = [a[0] ^ a[1], a[1]]; es(prover::field::kinv(em(a, c)[0]), c) } pub fn esum(l: impl Iterator<Item = E>) -> E { l.fold([0; 2], ea) }
pub fn be(p: usize) -> E { if p < 8 { [1 << p, 0] } else { [0, 1 << (p - 8)] } } pub fn pw(a: E, n: usize) -> Vec<E> { let mut p = vec![[1, 0]]; for i in 0..n { p.push(em(p[i], a)); } p }
pub fn mul(mut a: u8, b: u8) -> u8 { let mut r = 0; for i in 0..8 { r ^= a & 0u8.wrapping_sub(b >> i & 1); a = a << 1 ^ 0x1b & 0u8.wrapping_sub(a >> 7); } r }
pub fn inv(a: u8) -> u8 { let (mut r, mut s) = (1, a); for _ in 1..8 { s = mul(s, s); r = mul(r, s); } r } fn ev(c: &[u8], mut a: u8) -> u8 { let mut r = 0; for x in c { r ^= mul(*x, a); a = mul(a, a); } r }
pub struct Tb { pub io: [u64; 256], un: Vec<[u64; 256]>, pub dl: [u64; 8] }
pub fn tb() -> &'static Tb { static T: OnceLock<Tb> = OnceLock::new(); T.get_or_init(|| { let mut io = [0; 256]; let mut t = 1; for k in 0..8 { for b in 0..1 << k { io[b + (1 << k)] = io[b] ^ t; } t = km(t, TH); }
    let solve = |mut r: Vec<(u64, u64)>| { for c in 0..64 { let p = (c..64).find(|&i| r[i].0 >> c & 1 == 1).unwrap(); r.swap(c, p); let q = r[c]; for i in 0..64 { if i != c && r[i].0 >> c & 1 == 1 { r[i].0 ^= q.0; r[i].1 ^= q.1; } } } r };
    let r = solve((0..64).map(|i| (km(io[1 << (i & 7)], 1 << (i >> 3)), 1 << i)).collect()); let un = (0..8).map(|g| ar(|v| (0..8).fold(0, |s, b| s ^ if v >> b & 1 == 1 { r[8 * g + b].1 } else { 0 }))).collect();
    let tr = |a: u64| { let t = (0..8).fold(0, |s, i| s ^ kf(a, 8 * i)); io.iter().position(|&x| x == t).unwrap() as u64 };
    let d = solve((0..64).map(|i| ((0..8).map(|j| tr(km(1 << i, 1 << j)) << 8 * j).sum(), 1 << i)).collect()); Tb { io, un, dl: ar(|j| d[8 * j].1) } }) }
pub fn io(a: u8) -> u64 { tb().io[a as usize] } fn pk8(c: &[u8]) -> u64 { (0..8).fold(0, |s, j| s ^ km(io(c[j]), 1 << j)) } pub fn pk16(c: &[u8]) -> E { [pk8(c), pk8(&c[8..])] }
fn un8(w: u64) -> [u8; 8] { (0..8).fold(0, |s, g| s ^ tb().un[g][(w >> 8 * g & 255) as usize]).to_le_bytes() }
type St = [u8; 16]; pub fn sr(i: usize) -> usize { 5 * i % 16 } fn mix(c: [u8; 4], s: &St) -> St { ar(|i| (0..4).fold(0, |a, d| a ^ mul(c[d], s[i / 4 * 4 + (i + d) % 4]))) } fn xo(a: &St, b: &St) -> St { ar(|i| a[i] ^ b[i]) }
fn sb(a: u8) -> u8 { ev(&LC, inv(a)) ^ 0x63 }
fn ks(k: &St) -> Vec<St> { let (mut rk, mut rc) = (vec![*k], 1); for r in 0..10 { let (p, mut n) = (rk[r], [0; 16]); for i in 0..16 { n[i] = p[i] ^ if i < 4 { sb(p[12 + (i + 1) % 4]) ^ if i == 0 { rc } else { 0 } } else { n[i - 4] }; } rk.push(n); rc = mul(rc, 2); } rk }
fn aes(rk: &[St], x: &St) -> (St, Vec<St>) { let (mut s, mut v) = (xo(x, &rk[0]), vec![]); for r in 0..10 { v.push(s); let u: St = ar(|i| sb(s[sr(i)])); s = xo(&if r < 9 { mix([2, 3, 1, 1], &u) } else { u }, &rk[r + 1]); } (s, v) }
fn sw(seed: &[u8]) -> Vec<u64> { let mut b = seed.to_vec(); b.resize(32, 0); words(&b) }
#[derive(Clone)] pub struct Key { pub s: Vec<St>, pub t: Vec<St>, pub kap: Vec<u64>, pub seed: Vec<u8> }
pub fn gen(z: Set, seed: &[u8]) -> Key { (0..=255).find_map(|c| { let o = bytes(&z.hn(6, 15, 0, c, &[&sw(seed)[..], &z.st0()].concat())); let (rk, x): (_, St) = (ks(&ar(|i| o[i])), ar(|i| o[16 + i])); let (ct, s) = aes(&rk, &x); if s.iter().flatten().any(|&a| a == 0) { return None; }
    Some(Key { t: s.iter().map(|r| r.map(inv)).collect(), s, seed: seed.into(), kap: (0..10).flat_map(|r| pk16(&if r < 9 { mix(IM, &rk[r + 1]) } else { xo(&xo(&rk[0], &rk[10]), &xo(&ct, &x)) }.map(|a| ev(&NC, a ^ 0x63)))).collect() }) }).unwrap() }
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Set { Four, Three } use Set::*; pub const M36: u64 = (1 << 36) - 1; type Lb = Vec<u64>;
impl Set { pub fn ar(self) -> &'static [usize] { match self { Four => &[4, 4, 4, 4, 1], Three => &[3, 3, 3, 3, 3, 1] } } pub fn ht(self) -> usize { self.ar().len() - 1 } pub fn pw(self, l: usize) -> usize { self.ar()[..l].iter().product() }
    pub fn n(self) -> usize { self.pw(self.ht() + 1) } pub fn lw(self) -> usize { 3 + (self == Three) as usize } pub fn tl(self) -> usize { self.vl() + self.lw() * self.ar().iter().map(|a| a - 1).sum::<usize>() }
    pub fn o_r(self) -> usize { 20 + TAU * self.tl() } pub fn len(self) -> usize { self.o_r() + 30 } pub fn vl(self) -> usize { self.ord().len() } /// gid = h(K_net; format, set, tau, g2..g5, type, 0): start of the ak chain and block of Gen
    pub fn gid(self, net: &Dg, ty: u64) -> Dg { self.h(10, 15, 0, &[&net[..], &[1, self as u64, TAU as u64, (G2 | G3 << 8 | 5 << 16 | 7 << 24) as u64, ty, 0]].concat()) }
    pub fn st0(self) -> Dg { self.gid(&[1, 2, 3, 4], 0) } pub fn dg(self, x: usize, l: usize) -> usize { x / self.pw(l) % self.ar()[l] }
    /// counter word of address (l, e, 0, 0); the index sits at bit 38
    pub fn ad(self, l: usize, e: usize) -> u64 { (self as u64) << 36 | 13 << 54 | (l as u64) << 50 | (e as u64) << 46 }
    pub fn h(self, l: usize, e: usize, i: usize, w: &[u64]) -> Dg { self.hn(l, e, i, 0, w) }
    /// n: nonce of at most 36 bits in the tweak
    pub fn hn(self, l: usize, e: usize, i: usize, n: u64, w: &[u64]) -> Dg { let a = self.ad(l, e) | n | (i as u64) << 38; NH.set(NH.get() + 1); let g = |i: usize| *w.get(i).unwrap_or(&0);
        prover::hash::compress(&ar(g), &ar(|i| g(4 + i)), a, prover::hash::LF) }
    pub fn chn(self, l: usize, st: Dg, w: &[u64]) -> Dg { self.chf(l, 0, st, w) } fn chf(self, l: usize, n: u64, mut st: Dg, w: &[u64]) -> Dg { for (i, c) in w.chunks(8).enumerate() { st = self.hn(l, 15, i, n, &[&st[..], c].concat()); } st } pub fn akof(self, kap: &[u64]) -> Dg { self.chn(0, self.st0(), &kap[..20]) }
    /// leaf words in hashing order; 52..55 = salt
    pub fn ord(self) -> Vec<usize> { (52..55).chain(0..52).collect() }
    fn leaf(self, e: usize, x: usize, v: &[u64], n: u64) -> Lb { let v: Vec<u64> = self.ord().iter().map(|&i| v[i]).collect(); let mut o = self.hn(0, e, x, n, &v[..12]); for (j, c) in v[12..].chunks(12 - self.lw()).enumerate() { o = self.hn(j + 1, e, x, n, &[&o[..self.lw()], c].concat()); } o[..self.lw()].to_vec() }
    /// level, constant index part, and shift of digit i >= l in the index of a level-l node
    pub fn nad(self, l: usize, i: usize) -> (usize, usize, usize) { match self { Four => (15, 256 >> 2 * l, 2 * (i - l)), Three => (6 + l, 0, 2 * (i - 1)) } }
    fn node(self, e: usize, x: usize, l: usize, c: &[Lb], n: u64) -> Lb { let a = self.nad(l, l); self.hn(a.0, e, a.1 + (l..=self.ht()).map(|i| self.dg(x, i) << self.nad(l, i).2).sum::<usize>(), n, &c.concat())[..self.lw()].to_vec() } }
thread_local!(/** hash calls so far */ pub static NH: std::cell::Cell<u64> = const { std::cell::Cell::new(0) });
fn off(j: usize) -> usize { if j == 0 { 0 } else { 2 + 10 * j } } pub fn pt(r: usize) -> usize { off(r / 2) + 4 * (r & 1) } pub fn ps(r: usize) -> usize { pt((r + 9) % 10) + 2 } pub fn pu(i: usize) -> usize { off(i + 1) + 8 }
/// position of the k-th hashed word pair
pub fn py(k: usize) -> usize { if k < 4 { 2 * k } else { 2 * k + 4 } }
fn gg(ch: &Dg, v: &[u64]) -> Dg { let f = |h: usize| ea((0..24).rev().fold([0; 2], |s, k| em(ea(s, [v[py(k)], v[py(k) + 1]]), [ch[2 * h], ch[2 * h + 1]])), [v[8 + 2 * h], v[9 + 2 * h]]); let (a, b) = (f(0), f(1)); [a[0], a[1], b[0], b[1]] }
fn gp(ch: &Dg, w: &Dg) -> [u64; 3] { ar(|i| w[i] ^ km(ch[i], w[3])) }
pub type Q = Vec<[E; 16]>;
pub fn merge(v: &[&[u64]]) -> (Q, Q, Vec<E>) { let f = |p: usize| { let b: Vec<[[u8; 8]; 2]> = v.iter().map(|v| [un8(v[p]), un8(v[p + 1])]).collect(); ar(|j| pk16(&ar::<u8, 16, _>(|e| b.get(e).map_or(0, |x| x[j / 8][j % 8])))) };
    ((0..10).map(|r| f(ps(r))).collect(), (0..10).map(|r| f(pt(r))).collect(), (0..4).map(|i| esum((0..TAU).map(|e| em(be(e), [v[e][pu(i)], v[e][pu(i) + 1]])))).collect()) }
fn lin(al: &[E], qs: &Q, qt: &Q) -> [E; 5] { let mut o = [[0; 2]; 5]; for r in 0..10 { let mut acc = [[0; 2]; 5];
    for p in 0..16 { let (mut a, mut b) = (if r == 9 { qs[0][p] } else { esum((0..4).map(|d| es(io(IM[d]), qs[r + 1][p / 4 * 4 + (p + d) % 4]))) }, qt[r][sr(p)]);
        for i in 0..5 { acc[i] = ea(acc[i], em(be(p), ea(es(io(NC[i]), a), es(io(MC[i]), b)))); a = em(a, a); b = em(b, b); } } for i in 0..5 { o[i] = ea(o[i], em(al[r], acc[i])); } } o }
fn dec(n: usize, ch: &Dg) -> Option<Vec<usize>> { let b = bytes(&ch[..2]); (b[15] == 0 && ch[0] | ch[1] != 0 && (ch[2] & (1 << G3 - 8) - 1 == 0) == hint("ls.g3", &[]).is_empty() && b.iter().all(|&a| (a as usize) < n)).then(|| b[..15].iter().map(|&a| a as usize).collect()) }
/// 16 rows of 56 words; bid = build hash, a constant here; rho = TRNG words or zero
pub fn coins(z: Set, seed: &[u8], bid: &[u64], rho: &Dg, ak: &Dg, m: &Dg) -> Vec<u64> { let s = sw(seed); let w = [z.h(7, 15, 0, &[&s[..], ak, bid].concat()), *m, *rho].concat(); (0..224).flat_map(|i| z.hn(8, 15, 0, i / 14 * 16 + i % 14, &w)).collect() }
/// tamper(e, x, leaf): attack hook
pub fn sign_t(z: Set, k: &Key, m: &Dg, tamper: &dyn Fn(usize, usize, &mut [u64])) -> Vec<u64> { sign_r(z, k, m, &Z, tamper) }
pub fn sign_r(z: Set, k: &Key, m: &Dg, rho: &Dg, tamper: &dyn Fn(usize, usize, &mut [u64])) -> Vec<u64> { let (ak, h): (Dg, _) = (hint("ls.akv", &z.akof(&k.kap)).try_into().unwrap(), z.ht()); let co = coins(z, &k.seed, &[1, 2, 3, z as u64], rho, &ak, m); let n0 = co[55] & M36; let mut u = co[..z.vl()].to_vec(); let rr: Vec<&[u64]> = co.chunks(co.len() / 16).skip(1).collect();
    for r in 0..10 { u[ps(r)..ps(r) + 2].copy_from_slice(&pk16(&k.s[r])); u[pt(r)..pt(r) + 2].copy_from_slice(&pk16(&k.t[r])); }
    let xu: Vec<Vec<u64>> = (0..z.n()).map(|x| u.iter().map(|&a| km(io(x as u8), a)).collect()).collect(); let lv = |e: usize, x: usize| { let mut v: Vec<u64> = (0..z.vl()).map(|i| rr[e][i] ^ xu[x][i]).collect(); tamper(e, x, &mut v); v };
    let tr: Vec<Vec<Vec<Lb>>> = (0..TAU).map(|e| { let mut l: Vec<Vec<Lb>> = vec![(0..z.n()).map(|x| z.leaf(e, x, &lv(e, x), n0)).collect()]; for h in 1..=h { let up = l[h - 1].chunks(z.ar()[h - 1]).enumerate().map(|(i, c)| z.node(e, i * z.pw(h), h, c, n0)).collect(); l.push(up); } l }).collect();
    let c1 = z.chf(1, n0, ak, &m.iter().copied().chain(tr.iter().flat_map(|l| l[h].concat())).collect::<Vec<_>>()); let r = gg(&c1, &u);
    let (n2, c2) = (0..).map(|n| (n, z.chn(2, c1, &[&r[..], &[n]].concat()))).find(|c| c.1[0] | c.1[1] != 0 && (c.1[3] & (1 << G2) - 1 == 0) == hint("ls.g2", &[]).is_empty()).unwrap(); let al = pw(ef([c2[0], c2[1]], 4), 19); let (rs, rt, ru) = merge(&rr); let mut a = lin(&al, &rs, &rt);
    for r in 0..10 { a[0] = ea(a[0], em(al[10 + r], esum((0..16).map(|p| em(be(p), ea(es(io(k.s[r][p]), rt[r][p]), es(io(k.t[r][p]), rs[r][p]))))))); a[1] = ea(a[1], em(al[10 + r], esum((0..16).map(|p| em(be(p), em(rs[r][p], rt[r][p])))))); }
    for i in 0..4 { a[i] = ea(a[i], ef([u[pu(i)], u[pu(i) + 1]], i)); a[i + 1] = ea(a[i + 1], ef(ru[i], i)); }
    let w: Vec<u64> = rr.iter().flat_map(|v| gp(&c2, &gg(&c1, v))).chain(a.concat()).collect(); let q = 48; let st = z.chn(3, c2, &w[..q]);
    let (n3, x) = (0..).find_map(|n| dec(z.n(), &z.h(3, 15, 6, &[&st[..], &w[q..], &[n]].concat())).map(|x| (n, x))).unwrap(); let mut s = k.kap.clone();
    for e in 0..TAU { s.extend(lv(e, x[e])); for l in 0..=h { let b = x[e] / z.pw(l + 1) * z.ar()[l]; for i in 0..z.ar()[l] { if i != z.dg(x[e], l) { s.extend(&tr[e][l][b + i]); } } } }
    s.extend(r); s.extend(a[..4].concat()); s.extend([n2, n3]); s.extend(x.iter().map(|&a| a as u64)); s.push(n0); s }
pub fn sign(z: Set, k: &Key, m: &Dg) -> Vec<u64> { sign_t(z, k, m, &|_, _, _| ()) }
pub fn verify(y: Set, ak: &Dg, m: &Dg, s: &[u64]) -> bool { let o_r = y.o_r(); if s.len() != y.len() || y.akof(s) != *ak || s[o_r + 14..o_r + 29].iter().any(|&x| x >= y.n() as u64) { return false; } let x: Vec<usize> = s[o_r + 14..o_r + 29].iter().map(|&x| x as usize).collect();
    let v: Vec<&[u64]> = s[20..o_r].chunks(y.tl()).collect(); let mut w = m.to_vec(); let n0 = s[o_r + 29]; if n0 > M36 { return false; }
    for e in 0..TAU { let (mut c, mut sb) = (y.leaf(e, x[e], v[e], n0), v[e][y.vl()..].chunks(y.lw())); for l in 0..=y.ht() { let ch: Vec<Lb> = (0..y.ar()[l]).map(|i| if i == y.dg(x[e], l) { c.clone() } else { sb.next().unwrap().to_vec() }).collect();
        if l < y.ht() { c = y.node(e, x[e], l + 1, &ch, n0) } else { w.extend(ch.concat()) } } }
    let (r, a) = (&s[o_r..o_r + 4], &s[o_r + 4..o_r + 12]); let c1 = y.chf(1, n0, *ak, &w); let c2 = y.chn(2, c1, &[r, &[s[o_r + 12]]].concat()); if c2[0] | c2[1] == 0 || c2[3] & (1 << G2) - 1 != 0 { return false; }
    let al = pw(ef([c2[0], c2[1]], 4), 19); let p = pw(esum((0..TAU).map(|e| es(io(x[e] as u8), be(e)))), 16); let (qs, qt, qu) = merge(&v); let o = lin(&al, &qs, &qt);
    let mut z = em(p[14], esum((0..10).map(|r| em(al[10 + r], ea(esum((0..16).map(|j| em(be(j), em(qs[r][j], qt[r][j])))), em([255, 255], p[2])))))); z = ea(z, em(p[16], esum((0..10).map(|r| em(al[r], [s[2 * r], s[2 * r + 1]])))));
    for i in 0..5 { z = ea(z, em(o[i], p[16 - (1 << i)])); } for i in 0..4 { z = ea(z, ea(em(ef(qu[i], i), p[16 - (2 << i)]), em([a[2 * i], a[2 * i + 1]], p[16 - (1 << i)]))); }
    let w: Vec<u64> = (0..TAU).flat_map(|e| { let g = gg(&c1, v[e]); gp(&c2, &ar(|i| g[i] ^ km(io(x[e] as u8), r[i]))) }).chain(a.iter().copied()).chain(z).chain([s[o_r + 13]]).collect(); dec(y.n(), &y.chn(3, c2, &w)) == Some(x) }
#[test] fn native() { assert_eq!(aes(&ks(&ar(|i| i as u8)), &ar(|i| 17 * i as u8)).0[..4], [0x69, 0xc4, 0xe0, 0xd8]);
    for l in include_str!("../line_vectors.txt").lines() { let mut t = l.split(' '); let z = if t.next() == Some("Four") { Four } else { Three }; let k = gen(z, t.next().unwrap().as_bytes()); let w: Vec<u64> = t.map(|x| x.parse().unwrap()).collect(); let m: Dg = ar(|i| w[i]); assert_eq!(sign(z, &k, &m), w[4..]); assert!(verify(z, &z.akof(&k.kap), &m, &w[4..])); }
    for z in [Four, Three] { let k = gen(z, b"a"); let ak = z.akof(&k.kap); let mut n: Vec<u64> = (0..200).map(|i| { NH.set(0); let s = sign(z, &k, &[i; 4]); let n = NH.get(); assert!(verify(z, &ak, &[i; 4], &s) && !verify(z, &ak, &[i + 1; 4], &s)); n }).collect(); n.sort();
    println!("{z:?} sign hashes mean {} p99 {}", n.iter().sum::<u64>() / 200, n[197]);
    let (s, mut r) = (sign(z, &k, &Z), Rng::new(1)); for i in 0..z.len() { for _ in 0..3 { let mut f = s.clone(); f[i] ^= 1 << r.below(64); assert!(!verify(z, &ak, &Z, &f)); } }
    let mut o = gen(z, b"o"); o.kap = k.kap.clone(); assert!(!verify(z, &ak, &Z, &sign(z, &o, &Z)));
    for i in 0..40 { let mut o = k.clone(); if i & 1 == 0 { o.t[i / 4][i % 16] ^= 1 } else { o.s[i / 4][i % 16] ^= 1; o.t[i / 4][i % 16] = inv(o.s[i / 4][i % 16]) } assert!(!verify(z, &ak, &Z, &sign(z, &o, &Z))); }
    for p in 0..52 { assert!(!verify(z, &ak, &Z, &sign_t(z, &k, &Z, &|e, x, v| if e == p % 15 { v[p] ^= km(io(x as u8), 77) | (x == 0) as u64 }))); } } }
/// prints line_vectors.txt: set, seed, message, signature
#[test] #[ignore] fn print_vectors() { for z in [Four, Three] { for (s, m) in [("seed0", [1, 2, 3, 4]), ("seed1", [18446744073709551615, 0, 7, 9223372036854775808])] { println!("{z:?} {s} {}", m.iter().chain(&sign(z, &gen(z, s.as_bytes()), &m)).map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); } } }
