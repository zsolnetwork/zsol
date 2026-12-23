//! ML-DSA.Verify (FIPS 204, pure, 6-byte context, 32-byte message) as one region of the binary prover.
pub mod native; pub mod ring; pub mod butterfly; pub mod stock;
use prover::region::*; use native::*; use ring::*;
pub const CTX: &[u8; 6] = b"pqsig\x01"; pub const SEED_TAG: &[u8; 32] = b"pq shielded ML-DSA matrix seed 0";
/// The shared matrix seed: the tag itself or, with the feature hashed-seed, its BLAKE3 digest.
pub const RHO0: [u8; 32] = if cfg!(feature = "hashed-seed") { [72, 178, 152, 155, 13, 52, 217, 23, 239, 63, 165, 7, 7, 97, 250, 124, 206, 133, 108, 23, 190, 54, 140, 240, 223, 169, 62, 209, 43, 253, 161, 96] } else { *SEED_TAG };
/// context for use 0 (approval), 1 (certificate); lane 8 of the mu block
pub fn ctx(u: u8) -> [u8; 6] { let mut c = *CTX; c[5] = u; c } pub fn ctx_lane(u: u8) -> u64 { u64::from_le_bytes([&[0, 6], &ctx(u)[..]].concat().try_into().unwrap()) }
pub fn region() -> Region { Region::new() }
fn and(r: &mut Region, a: N, b: N) -> N { let w = r.and(a, b, 0); r.id(w) }
fn or(r: &mut Region, a: N, b: N) -> N { let c = r.xor(a, b); let w = r.and(a, b, c); r.id(w) }
fn never(r: &mut Region, a: N, b: N) { r.rows.push([a, b, 0]); }
fn kon(r: &mut Region, f: impl Fn(usize) -> bool) -> N { r.leaf(0, (0..64).fold(0, |s, l| s | (f(l) as u64) << l), 0) }
/// lane = committed word (0: none) xor constant
pub type Lane = (u32, u64);
fn rot(x: Lane, k: u8) -> [(u32, u64, u8); 2] { [(x.0, if x.0 == 0 { 0 } else { !0 }, k % 64), (0, x.1.rotate_left(k as u32), 0)] }
/// Keccak-f; returns the first n lanes, lane i xored with next[i]. par: commit the column parities.
pub fn keccak(r: &mut Region, mut a: Vec<Lane>, n: usize, next: &[N], par: bool) -> Vec<Lane> { for t in 0..24 { let m = if t == 23 { n } else { 25 }; r.begin(if a.iter().all(|x| x.0 != 0 && x.1 == 0) { 1 } else { 5 });
    let col = |x: usize, k: u8| -> Vec<_> { (0..5).flat_map(|y| [rot(a[(x + 4) % 5 + 5 * y], k), rot(a[(x + 1) % 5 + 5 * y], k + 1)].concat()).collect() };
    let d: Vec<u32> = (0..5 * par as usize).map(|x| { let s = r.sum(col(x, 0)); r.and(0, 0, s) }).collect(); let mut b = [0; 25];
    for i in 0..25 { if pi(i) / 5 * 5 < m { b[pi(i)] = r.sum([rot(a[i], RHO[i]).to_vec(), if par { vec![(d[i % 5], !0, RHO[i])] } else { col(i % 5, RHO[i]) }].concat()); } }
    a = (0..m).map(|i| { let (u, mut c) = (r.not(b[i / 5 * 5 + (i + 1) % 5]), b[i]); if t == 23 { c = r.xor(c, *next.get(i).unwrap_or(&0)); } if i == 0 { let k = r.leaf(0, rc(t), 0); c = r.xor(c, k); } (r.and(u, b[i / 5 * 5 + (i + 2) % 5], c), 0) }).collect(); r.end(); } a }
fn padded(mut a: Vec<Lane>) -> Vec<Lane> { a.push((0, 31)); a.resize(25, (0, 0)); a[16].1 ^= 1 << 63; a }
/// 128-lane right shift of two committed words
fn shr(r: &mut Region, w: [u32; 2], k: u32) -> [N; 2] { if k == 64 { [r.id(w[1]), 0] } else { [r.sum(vec![(w[0], !0 << k, 64 - k as u8), (w[1], !(!0 << k), 64 - k as u8)]), r.leaf(w[1], !0 << k, 64 - k as u8)] } }
fn spread(r: &mut Region, f: impl Fn(usize) -> (u32, usize)) -> N { r.gather1((0..64).map(|l| { let (w, s) = f(l); B::W(w, s as u8, false) })) }
/// SampleInBall on 17 committed lanes; rej = two input words marking rejected bytes. Returns c + 1 as planes.
pub fn ball_in(r: &mut Region, tau: usize, s: &[u32], rej: [u32; 2]) -> Vec<V> { let by: Vec<[N; 2]> = (0..8).map(|b| [0, 1].map(|u| spread(r, |l| (s[1 + 8 * u + l / 8], l % 8 * 8 + b)))).collect();
    let mut m = rej.map(|w| { let x = r.id(w); r.not(x) }); let mut x: Vec<[N; 2]> = by.iter().map(|b| [and(r, b[0], m[0]), and(r, b[1], m[1])]).collect(); let (mut mk, mut d) = (rej, vec![]);
    // mk marks the rejections whose rank is a multiple of 2^k; p = parity of the marks below a lane = bit k of the number of earlier rejections
    for k in 0..7 { let p = [0, 1].map(|u| r.sum((1..64).map(|j| (mk[u], !0 >> j, j)).chain((0..64 * u as u8).map(|j| (mk[0], !0, j))).collect())); let p = p.map(|x| { let w = r.and(0, 0, x); r.id(w) }); d.push(p);
        let mv = [r.and(p[0], m[0], 0), r.and(p[1], m[1], 0)]; let g = mv.map(|w| r.id(w));
        for y in [&mut m].into_iter().chain(&mut x).enumerate() { let t = if y.0 == 0 { mv } else { [r.and(y.1[0], g[0], 0), r.and(y.1[1], g[1], 0)] }; let h = shr(r, t, 1 << k); for u in 0..2 { let e = r.id(t[u]); let e = r.xor(e, h[u]); y.1[u] = r.xor(y.1[u], e); } }
        if k < 6 { mk = [0, 1].map(|u| { let e = r.id(mk[u]); r.and(e, p[u], 0) }); } }
    for u in 0..2 { let c = (0..9).map(|i| { let mut v = vec![kon(r, |l| (255 + tau - 64 * u - l) >> i & 1 == 1)]; if i < 8 { v.push(by[i][u]); } if i < 7 { v.push(d[i][u]); } v }).collect(); let o = r.columns(c, 1023)[9]; let e = r.id(rej[u]); let e = r.xor(o, e); r.zero(e); }
    let (e, k) = (r.not(m[0]), kon(r, |l| l < tau)); never(r, e, k);
    let ind: Vec<Vec<u32>> = (0..2).map(|h| { let q: Vec<[N; 4]> = (0..2).map(|g| { let (a, b) = (x[4 * h + 2 * g][0], x[4 * h + 2 * g + 1][0]); let p = and(r, a, b); let (a, b) = (r.xor(a, p), r.xor(b, p)); let n = r.xor(a, b); let n = r.xor(n, p); [r.not(n), a, b, p] }).collect(); (0..16).map(|v| r.and(q[0][v % 4], q[1][v / 4], 0)).collect() }).collect();
    let (mut nz, mut sg) = ([0; 4], [0; 4]);
    for t in 0..tau { let e = r.gather1((0..33).map(|l| B::W(if l < 32 { ind[l / 16][l % 16] } else { s[0] }, t as u8, false))); let x: Vec<N> = nz.iter().map(|&x| r.not(x)).collect();
        r.begin(4); let e = r.and(0, 0, e); let (a, sn, mut p, mut o) = (spread(r, |l| (e, l % 16)), spread(r, |_| (e, 32)), vec![(0, 1, 0), (e, 1 << 32, 33)], vec![]);
        for u in 0..4 { let b = spread(r, |l| (e, 16 + 4 * u + l / 16)); let (on, y) = (and(r, a, b), r.xor(sg[u], sn)); let (x, y) = (r.and(on, x[u], 0), r.and(on, y, 0));
            for l in 0..64 { p.push((x, 1 << l, (64 - l) % 64)); p.push((y, 1 << l, (65 - l) % 64)); } o.push((x, y)); }
        let p = r.sum(p); let p = r.and(0, 0, p); r.end(); let i = (64 - tau + t) as u8;
        for u in 0..4 { let m = (u == 3) as u64; let (x, y) = (r.sum(vec![(o[u].0, !0, 0), (p, m, i)]), r.sum(vec![(o[u].1, !0, 0), (p, 2 * m, i - 1)])); nz[u] = r.xor(nz[u], x); sg[u] = r.xor(sg[u], y); } }
    (0..4).map(|u| { let (a, b) = (r.not(nz[u]), r.xor(nz[u], sg[u])); let w = r.and(0, 0, a); r.and(0, 0, b); V { w, m: 2, o: vec![1; 64] } }).collect() }
/// (sign, magnitude bits) of an offset-binary value: x >= 0 gives x, x < 0 gives -x - 1
fn mag(r: &mut Region, w: u32, n: u32) -> (N, Vec<N>) { let t = r.id(w + n); let s = r.not(t); (s, (0..n).map(|i| { let x = r.id(w + i); r.xor(x, s) }).collect()) }
/// |z| <= b for 20 planes
pub fn z_in(r: &mut Region, w: u32, b: i64) { let (mut c, m) = mag(r, w, 19); let k = G1 - 1 - b; for i in 0..18 { c = if k >> i & 1 == 1 { or(r, c, m[i]) } else { and(r, c, m[i]) }; } never(r, c, m[18]); }
/// -q <= v < q for 24 planes; returns [|v| > (q-1)/2]
pub fn v_in(r: &mut Region, w: u32) -> N { let (s, m) = mag(r, w, 23); let (p, t) = ((14..22).fold(m[13], |a, i| and(r, a, m[i])), (1..12).fold(m[0], |a, i| or(r, a, m[i])));
    let (a, b) = (and(r, p, m[22]), or(r, t, m[12])); never(r, a, b); let (a, b) = (and(r, p, m[12]), or(r, t, s)); let a = and(r, a, b); or(r, a, m[22]) }
pub fn weight_in(r: &mut Region, h: Vec<N>, om: usize) { let mut mx = h.len() as u64; let mut s = r.columns(vec![h], mx);
    for g in [16u8, 4, 1] { mx *= 4; let c = s.iter().map(|&x| { let w = r.and(0, 0, x); (0..4).map(|q| r.leaf(w, ((1u64 << g) - 1) << (q * g), (64 - q * g) % 64)).collect() }).collect(); s = r.columns(c, mx); }
    let k = s.len(); let a = (1u64 << k) - 1 - om as u64; let c = (0..k).map(|i| if a >> i & 1 == 1 { vec![s[i], r.leaf(0, 1, 0)] } else { vec![s[i]] }).collect(); let s = r.columns(c, 1 << k); r.zero(s[k]); }
pub struct Gad { pub s: Set, pub var: usize, pub r: Region, pub tr: u32, pub msg: u32, pub rej: u32, pub z: Vec<Vec<V>>, pub v: Vec<Vec<V>>, pub key: Vec<Vec<V>>, /** words per signature */ pub span: usize, pub c: u32, pub q: Option<butterfly::Ring>, /** var 5 (shared), 6 (hidden matrix): product lane */ pub x: Option<prover::product_rows::Gen>, pub parts: Vec<(&'static str, usize, usize)> }
impl Gad { pub fn new(s: Set, var: usize, par: bool) -> Gad { Gad::rows(s, var, par, 1) }
    /// n signatures; word i of row j is i + j * span
    pub fn rows(s: Set, var: usize, par: bool, n: usize) -> Gad { let mut g = Gad::more(region(), s, var, par); let mut x = g.r.x.take(); let mut y = vec![]; for _ in 1..n { g.r = Gad::more(g.r, s, var, par).r; y.extend(g.r.x.take().into_iter().flat_map(|v| v.rows.into_iter().skip(1))); } if let Some(x) = &mut x { let k = x.rows.len(); x.repeat(n - 1, g.span as u32); assert!(x.rows[k..] == y[..]); } g.r.x = x; g }
    fn more(mut g: Region, s: Set, var: usize, par: bool) -> Gad { let r = &mut g; let mut parts = vec![]; let mut at = (0, 0); let mut mark = |r: &Region, n| { parts.push((n, r.io.len() - at.0, r.rows.len() - at.1)); at = (r.io.len(), r.rows.len()); };
        let tr = r.io.len() as u32; let (msg, rej) = (tr + 8, tr + 12); for i in 0..15 { r.word(i < 12 || i == 14); } let o = (var < 3 || var > 4) as usize; let (z, mut v): (Vec<_>, Vec<_>) = ((0..s.l * o).map(|_| inp(r, 20, false, G1)).collect(), (0..s.k * o).map(|_| inp(r, 24, false, 1 << 23)).collect()); let cw = r.io.len() as u32; for _ in 0..8 - 8 * o { r.word(false); } mark(r, "inputs");
        let q = (o == 0).then(|| butterfly::Ring::build(r, &expand_a(&s, &RHO0), [cw, cw + 2, cw + 4, cw + 6], s.zmax(), var + 2, 4 + (var > 3) as usize)); let vs = |q: &butterfly::Ring, g: &[u32], m| -> Vec<Vec<V>> { g.iter().map(|g| (0..4).map(|u| V { w: q.first(g + u), m, o: vec![0; 64] }).collect()).collect() };
        for x in z.iter().flatten() { r.begin(2); z_in(r, x.w, s.zmax()); r.end(); } let h = v.iter().flatten().map(|x| { r.begin(3); let o = v_in(r, x.w); r.end(); o }).collect(); let h = q.as_ref().map_or(h, |q| { v = vs(q, &q.w1, 15); q.flag.clone() }); weight_in(r, h, s.om); mark(r, "ranges, hints");
        let mu = keccak(r, padded((0..8).map(|i| (tr + i, 0)).chain([(tr + 14, 0)]).chain((0..4).map(|i| (msg + i, 0))).collect()), 8, &[], par);
        let mut w: Vec<N> = (0..16 * s.k).map(|j| spread(r, |l| (v[j / 16][j % 16 / 4].w + l as u32 % 4, j % 4 * 16 + l / 4))).collect(); w.push(r.leaf(0, 31, 0)); w.resize((w.len() + 8).div_ceil(17) * 17 - 8, 0); let (e, n) = (r.leaf(0, 1 << 63, 0), w.len() - 1); w[n] = r.xor(w[n], e);
        let mut a: Vec<Lane> = mu.into_iter().chain(w[..9].iter().map(|x| (r.and(0, 0, *x), 0))).collect(); a.resize(25, (0, 0)); for c in w[9..].chunks(17) { a = keccak(r, a, 25, c, par); } let ct = keccak(r, a, s.ct / 8, &[], par);
        let st: Vec<u32> = keccak(r, padded(ct), 17, &[], par).iter().map(|x| x.0).collect(); mark(r, "keccak"); let c = ball_in(r, s.tau, &st, [rej, rej + 1]); mark(r, "ball");
        let mut xg = None; let key = if var > 4 { let pl = |v: &Vec<V>| -> [u32; 4] { std::array::from_fn(|u| v[u].w) }; let a = expand_a(&s, &RHO0).iter().map(|r| r.iter().map(|p| (0..256).map(|j| p[prover::product_rows::ix(3, j)]).collect()).collect()).collect();
            let mut x = prover::product_rows::Gen::new(std::mem::take(r), &z.iter().chain([&c]).map(pl).collect::<Vec<_>>(), &v.iter().map(pl).collect::<Vec<_>>(), (var == 5).then_some(&a)); *r = std::mem::take(&mut x.r);
            let k = x.hashed.iter().map(|w| (0..4).map(|u| V { w: w + 23 * u, m: (1 << 23) - 1, o: vec![0; 64] }).collect()).collect(); xg = Some(x); k } else if let Some(q) = &q { for i in 0..8 { let e = r.sum(vec![(cw + i, !0, 0), (c[0].w + i, !0, 0)]); r.zero(e); } vs(q, &q.key, (1 << 23) - 1) } else { ring(r, &s, var, &expand_a(&s, &RHO0), z.iter().cloned().chain([c]).collect(), v.clone()) }; mark(r, "ring"); Gad { s, var, span: g.io.len() - 1, r: g, c: cw, q, x: xg, tr, msg, rej, z, v, key, parts } }
    /// region words hashed into ak, in order
    pub fn hashed(&self) -> Vec<u32> { (self.tr..self.tr + 8).chain(self.key.iter().flat_map(|v| v[0].w..v[0].w + 92)).collect() }
    /// io word holding ctx_lane(use); the caller fixes it
    pub fn usew(&self) -> u32 { self.tr + 14 }
    pub fn blank(&self) -> Vec<u64> { let mut w = vec![0; self.span + 1]; w[0] = !0; w[self.usew() as usize] = ctx_lane(1); w }
    pub fn put_key(&self, w: &mut [u64], k: &Key) { for (i, c) in k.tr.chunks(8).enumerate() { w[self.tr as usize + i] = u64::from_le_bytes(c.try_into().unwrap()); } for (v, x) in self.key.iter().zip(self.export(k)) { put(w, v, &x); } }
    pub fn shared(&self) -> bool { self.var == 0 || self.var > 2 && self.var != 6 }
    pub fn export(&self, k: &Key) -> Vec<P> { if let Some(x) = &self.x { return x.export(&k.a.iter().flat_map(|r| r[if self.var == 5 { self.s.l } else { 0 }..].to_vec()).collect::<Vec<_>>()); } match &self.q { None => export(&self.s, self.var, k), Some(q) => { let i = pw(Q - 8192, Q as usize - 2); q.export(&k.a.iter().map(|r| r[self.s.l].iter().map(|x| x * i % Q).collect()).collect::<Vec<P>>()) } } }
    pub fn key_words(&self, k: &Key) -> Vec<u64> { let mut w = self.blank(); self.put_key(&mut w, k); self.hashed().iter().map(|i| w[*i as usize]).collect() }
    /// input words; w0 = blank with the key put. No validity check here.
    pub fn wit(&self, w0: &[u64], k: &Key, m: &[u64; 4], g: &Sg) -> Option<Vec<u64>> { let mut w = w0.to_vec(); w[self.msg as usize..][..4].copy_from_slice(m); let (c, acc) = ball(self.s.tau, &h(&g.ct, 272))?; (w[self.rej as usize], w[self.rej as usize + 1]) = (!acc as u64, (!acc >> 64) as u64);
        if g.z.concat().iter().any(|x| *x >= G1) { return None; } for (v, x) in self.z.iter().zip(&g.z) { put(&mut w, v, x); }
        let n: Vec<P> = wapprox(k, &g.z, &c).iter().zip(&g.h).map(|(x, h)| (0..256).map(|j| vrep(h[j], x[j])).collect()).collect();
        if let Some(x) = &self.x { x.fill(&mut w, &[&g.z[..], &[c]].concat(), &n, &self.export(k)); } else if let Some(q) = &self.q { put(&mut w, &(0..4).map(|u| V { w: self.c + 2 * u, m: 2, o: vec![1] }).collect::<Vec<_>>(), &c); q.fill(&mut w, &g.z, &c, &n, &self.export(k)); } else { for (v, x) in self.v.iter().zip(&n) { put(&mut w, v, x); } } Some(w) } }
