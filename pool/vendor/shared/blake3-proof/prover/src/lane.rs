//! Evaluation plan of a region: 2^kb copies share their rows and XOR nodes; 8-wide field kernels.
use crate::block::RW; use crate::field::*; use crate::hash::V; use crate::prove::{fold1, sc_msg}; use rayon::prelude::*; use crate::arch::*;
/// ext: (node, flat node per copy)*; xs: (out, a, b); row t of copy c is at slot + (t << kb) + c
#[derive(Clone, Default)] pub struct Unit { pub kb: usize, pub slot: usize, pub c0: usize, pub c1: usize, pub xs: Vec<[u32; 3]>, pub rows: Vec<[u32; 3]>, pub ext: Vec<u32> }
/// kind 0: one word for all copies, 1: copy c at p + 256 c, 2: listed; e = ends in (sc, tl, bn)
#[derive(Clone)] pub struct Cell { pub kind: u8, pub p: u32, pub e: [u32; 3] }
#[derive(Clone, Default)] pub struct Plan { pub nn: usize, pub base: usize, pub end: usize, pub s: usize, pub units: Vec<Unit>, pub cells: Vec<Cell>, pub lst: Vec<u32>, pub sc: Vec<u32>, pub tl: Vec<(u32, u32)>, pub tau: Vec<(u64, u8)>, pub bn: Vec<[i32; 8]>, pub bt: Vec<[u64; 8]>, pub bm: Vec<[u64; 8]> }
type V3 = [V; 3]; type P = [V3; 8]; const Z: V = unsafe { std::mem::zeroed() }; const Z3: V3 = [Z; 3]; const ZP: P = [Z3; 8];
#[inline(always)] unsafe fn x2(a: V, b: V) -> V { _mm512_xor_si512(a, b) } #[inline(always)] unsafe fn x3(a: V, b: V, c: V) -> V { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
#[inline(always)] unsafe fn add(a: &V3, b: &V3) -> V3 { [x2(a[0], b[0]), x2(a[1], b[1]), x2(a[2], b[2])] }
#[cfg(target_feature = "vpclmulqdq")] #[inline(always)] pub unsafe fn clm<const I: i32>(a: V, b: V) -> V { _mm512_clmulepi64_epi128::<I>(a, b) }
#[cfg(not(target_feature = "vpclmulqdq"))] #[inline(always)] pub unsafe fn clm<const I: i32>(a: V, b: V) -> V { let (a, b): ([__m128i; 4], [__m128i; 4]) = (std::mem::transmute(a), std::mem::transmute(b)); std::mem::transmute([0, 1, 2, 3].map(|i| _mm_clmulepi64_si128::<I>(a[i], b[i]))) }
#[inline(always)] unsafe fn half<const I: i32>(s: &mut V3, a: &V3, b: &V3) { let (p0, p1, p2) = (clm::<I>(a[0], b[0]), clm::<I>(a[1], b[1]), clm::<I>(a[2], b[2])); let q = |i: usize, j: usize| clm::<I>(x2(a[i], a[j]), x2(b[i], b[j])); let u = x2(p0, q(1, 2));
    *s = [x3(s[0], u, x2(p1, p2)), x3(s[1], u, q(0, 1)), x3(s[2], q(0, 2), x2(p0, p1))]; }
/// unreduced s += a * b, lane by lane
#[inline(always)] unsafe fn mac(s: &mut [V3; 2], a: &V3, b: &V3) { half::<0>(&mut s[0], a, b); half::<0x11>(&mut s[1], a, b); }
#[inline(always)] unsafe fn red(s: &[V3; 2]) -> V3 { [0, 1, 2].map(|k| { let (lo, hi) = (_mm512_unpacklo_epi64(s[0][k], s[1][k]), _mm512_unpackhi_epi64(s[0][k], s[1][k])); let h = x3(hi, _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi)); x3(lo, h, x3(_mm512_slli_epi64::<1>(h), _mm512_slli_epi64::<3>(h), _mm512_slli_epi64::<4>(h))) }) }
#[inline(always)] unsafe fn mul(a: &V3, b: &V3) -> V3 { let mut s = [Z3; 2]; mac(&mut s, a, b); red(&s) }
#[inline(always)] unsafe fn bc(a: &F) -> V3 { a.0.map(|x| _mm512_set1_epi64(x as i64)) }
#[inline(always)] unsafe fn un(a: &V3) -> [F; 8] { let w: &[[u64; 8]; 3] = std::mem::transmute(a); std::array::from_fn(|i| F([w[0][i], w[1][i], w[2][i]])) }
#[inline(always)] unsafe fn pk(a: &[F]) -> V3 { let w: [[u64; 8]; 3] = std::array::from_fn(|k| std::array::from_fn(|i| a.get(i).map_or(0, |x| x.0[k]))); std::mem::transmute(w) }
unsafe fn pkp(a: impl Fn(usize) -> F) -> P { std::array::from_fn(|g| pk(&std::array::from_fn::<F, 8, _>(|i| a(8 * g + i)))) }
unsafe fn hs(s: &[V3; 2]) -> F { un(&red(s)).iter().fold(F::ZERO, |a, b| a + *b) }
#[inline(always)] unsafe fn ga(a: &[F], i: &[i32; 8]) -> V3 { let i = _mm256_loadu_si256(i.as_ptr() as _); [0, 1, 2].map(|k| _mm512_i32gather_epi64::<8>(i, (a.as_ptr() as *const i64).add(k) as _)) }
#[inline(always)] unsafe fn mx(s: &mut P, m: u64, a: &V3) { for g in 0..8 { for k in 0..3 { s[g][k] = _mm512_mask_xor_epi64(s[g][k], (m >> (8 * g)) as u8, s[g][k], a[k]); } } }
#[inline(always)] unsafe fn fold(a: &V3, b: &V3, r: &V3) -> V3 { add(a, &mul(r, &add(a, b))) }
// scat: s[lane] += sum_n bit(word n, lane) a_n (s in an internal form until fin); lin8: <m, bits of word n> for 8 words
#[cfg(all(target_feature = "gfni", target_feature = "avx512vbmi"))] mod k { use super::*; pub type Acc = V3; pub const A0: Acc = Z3;
    const fn ix(rev: bool) -> V { let mut t = [0u8; 64]; let mut i = 0; while i < 64 { t[i] = (8 * if rev { 7 - i % 8 } else { i % 8 } + i / 8) as u8; i += 1; } unsafe { std::mem::transmute(t) } } const T: V = ix(false); const R: V = ix(true);
    #[inline(always)] pub unsafe fn prep(a: &V3) -> V3 { a.map(|x| _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x0102040810204080), _mm512_permutexvar_epi8(R, x))) }
    #[inline(always)] pub unsafe fn tr(w: &[u64; 8]) -> [u64; 8] { std::mem::transmute(_mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x8040201008040201u64 as i64), _mm512_permutexvar_epi8(R, std::mem::transmute(*w)))) }
    #[inline(always)] pub unsafe fn scat(s: &mut P, a: &V3, t: &[u64; 8]) { for g in 0..8 { let x = _mm512_set1_epi64(t[g] as i64); for k in 0..3 { s[g][k] = x2(s[g][k], _mm512_gf2p8affine_epi64_epi8::<0>(x, a[k])); } } }
    #[inline(always)] pub unsafe fn fin(s: &mut P) { for g in s { *g = out(g); } }
    #[inline(always)] pub unsafe fn lin8(s: &mut Acc, m: &P, w: &[u64; 8]) { let t: [u64; 8] = std::mem::transmute(_mm512_permutexvar_epi8(T, std::mem::transmute(*w))); for g in 0..8 { let x = _mm512_set1_epi64(t[g] as i64); for k in 0..3 { s[k] = x2(s[k], _mm512_gf2p8affine_epi64_epi8::<0>(x, m[g][k])); } } }
    #[inline(always)] pub unsafe fn out(s: &Acc) -> V3 { s.map(|x| _mm512_permutexvar_epi8(T, x)) } }
#[cfg(not(all(target_feature = "gfni", target_feature = "avx512vbmi")))] mod k { use super::*; pub type Acc = P; pub const A0: Acc = ZP;
    #[inline(always)] pub unsafe fn prep(a: &V3) -> V3 { *a } pub unsafe fn tr(w: &[u64; 8]) -> [u64; 8] { *w } pub unsafe fn fin(_: &mut P) {}
    #[inline(always)] pub unsafe fn scat(s: &mut P, a: &V3, t: &[u64; 8]) { for (m, a) in t.iter().zip(un(a)) { mx(s, *m, &bc(&a)); } }
    #[inline(always)] pub unsafe fn lin8(s: &mut Acc, m: &P, w: &[u64; 8]) { for n in 0..8 { for g in 0..8 { for k in 0..3 { s[n][k] = _mm512_mask_xor_epi64(s[n][k], (w[n] >> (8 * g)) as u8, s[n][k], m[g][k]); } } } }
    pub unsafe fn out(s: &Acc) -> V3 { pk(&s.map(|x| un(&x).iter().fold(F::ZERO, |a, b| a + *b))) } }
use k::*; pub fn tr8(w: &[u64; 8]) -> [u64; 8] { unsafe { tr(w) } }
fn eqp(a: &[F], b: &[F]) -> F { a.iter().zip(b).fold(F::ONE, |s, (x, y)| s * (F::ONE + *x + *y)) }
fn sum2(a: [F; 2], b: [F; 2]) -> [F; 2] { [a[0] + b[0], a[1] + b[1]] }
/// lane weights of the masks: all lanes, per shared mask, per batch
pub struct Phi(F, Vec<F>, Vec<V3>);
impl Plan {
    fn rg(&self, c: usize, k: usize) -> std::ops::Range<usize> { (if c == 0 { 0 } else { self.cells[c - 1].e[k] as usize })..self.cells[c].e[k] as usize }
    fn at(&self, u: &Unit, t: usize) -> (usize, usize) { let q = u.slot + (t << u.kb); (self.base + q / RW, q % RW) }
    fn word(&self, c: &Cell, i: usize) -> usize { match c.kind { 0 => c.p as usize, 1 => c.p as usize + 256 * i, _ => self.lst[c.p as usize + i] as usize } }
    /// node weights for the row point x (8 + s coordinates), without the copy factor
    pub fn back(&self, c: [F; 3], x: &[F]) -> Vec<F> { let mut a = vec![F::ZERO; self.nn]; let eb = c.map(|k| eq_table(&x[6..8 + self.s], k));
        for u in &self.units { let (ej, lo) = (eq_table(&x[u.kb..6], F::ONE), eq_table(&x[..u.kb], F::ONE));
            for (t, r) in u.rows.iter().enumerate() { let (b, j) = self.at(u, t); let e = ej[(j & 63) >> u.kb]; for k in 0..3 { if r[k] != 0 { a[r[k] as usize] += e * eb[k][4 * b + j / 64]; } } }
            for n in u.xs.iter().rev() { let v = a[n[0] as usize]; a[n[1] as usize] += v; a[n[2] as usize] += v; }
            for e in u.ext.chunks(1 + lo.len()) { let v = a[e[0] as usize]; for (f, l) in e[1..].iter().zip(&lo) { a[*f as usize] += v * *l; } } } a }
    /// column weight of the cells of u, summed over copies; y = column point (8 + s), t = tables(y)
    fn tw(&self, u: &Unit, lo: &[F], y: &[F], t: &[Vec<F>]) -> Vec<F> { let (k, e) = (eqp(lo, &y[8..]), eq_table(lo, F::ONE)); let ej: Vec<F> = t[7].iter().map(|x| *x * k).collect();
        self.cells[u.c0..u.c1].iter().map(|c| { let p = c.p as usize; match c.kind { 0 => t[7][p & 255] * t[0][p >> 8], 1 => ej[p & 255] * t[u.kb][p >> 8 >> u.kb],
            _ => { let mut s = Wide::zero(); for (q, e) in self.lst[p..].iter().zip(&e) { s.acc((t[7][*q as usize & 255] * t[0][*q as usize >> 8]).wide(e)); } s.red() } } }).collect() }
    fn tables(&self, y: &[F]) -> Vec<Vec<F>> { let mut t = vec![eq_table(&y[8..8 + self.s], F::ONE)]; for k in 0..6 { t.push(t[k].chunks(2).map(|p| p[0] + p[1]).collect()); } t.push(eq_table(&y[..8], F::ONE)); t }
    fn ssum(&self, c: usize, a: &[F]) -> F { self.sc[self.rg(c, 0)].iter().fold(F::ZERO, |s, n| s + a[*n as usize]) }
    unsafe fn dense(&self, c: usize, a: &[F]) -> P { let mut d = ZP; for b in self.rg(c, 2) { scat(&mut d, &prep(&ga(a, &self.bn[b])), &self.bt[b]); } fin(&mut d); d }
    /// the matrix with words summed out, index row lane + 64 column lane
    pub fn lanes(&self, a: &[F], x: &[F], y: &[F]) -> Vec<F> { unsafe { let (t, mut w, mut id, mut g0) = (self.tables(y), vec![Wide::zero(); self.tau.len()], Wide::zero(), [[Z3; 2]; 8]);
        for u in &self.units { for (c, v) in (u.c0..u.c1).zip(self.tw(u, &x[..u.kb], y, &t)) { id.acc(self.ssum(c, a).wide(&v)); for e in &self.tl[self.rg(c, 1)] { w[e.0 as usize].acc(a[e.1 as usize].wide(&v)); }
            if !self.rg(c, 2).is_empty() { let (d, v) = (self.dense(c, a), bc(&v)); for g in 0..8 { mac(&mut g0[g], &d[g], &v); } } } }
        let mut g = vec![ZP; 64]; g[0] = g0.map(|x| red(&x)); mx(&mut g[0], !0, &bc(&id.red())); for (t, w) in self.tau.iter().zip(&w) { mx(&mut g[t.1 as usize], t.0, &bc(&w.red())); }
        let mut o = vec![F::ZERO; 4096]; for r in 0..64 { for (l, e) in g[r].iter().flat_map(|x| un(x)).enumerate() { o[(l + r) % 64 + 64 * l] = e; } } o } }
    pub fn phi(&self, lr: &[F], lc: &[F]) -> Phi { unsafe { let le: Vec<F> = (0..4096).map(|i| lc[i % 64] * lr[(i % 64 + i / 64) % 64]).collect(); let m = pkp(|l| le[l]).map(|x| prep(&x));
        Phi(le[..64].iter().fold(F::ZERO, |s, x| s + *x), self.tau.iter().map(|&(m, r)| (0..64).filter(|l| m >> l & 1 == 1).fold(F::ZERO, |s, l| s + le[64 * r as usize + l])).collect(), self.bm.iter().map(|w| { let mut s = A0; lin8(&mut s, &m, w); out(&s) }).collect()) } }
    fn cellw(&self, c: usize, a: &[F], ph: &Phi) -> F { unsafe { let mut s = self.ssum(c, a).wide(&ph.0); for e in &self.tl[self.rg(c, 1)] { s.acc(a[e.1 as usize].wide(&ph.1[e.0 as usize])); } let r = self.rg(c, 2); if r.is_empty() { return s.red(); }
        let mut v = [Z3; 2]; for b in r { mac(&mut v, &ga(a, &self.bn[b]), &ph.2[b]); } s.red() + hs(&v) } }
    /// the row of weights over (block, word) at a row point and lane weights
    pub fn left(&self, c: [F; 3], x: &[F], ph: &Phi) -> Vec<F> { let (a, mut o) = (self.back(c, x), vec![F::ZERO; 256 * self.end]);
        for u in &self.units { let lo = eq_table(&x[..u.kb], F::ONE); for c in u.c0..u.c1 { let (v, q) = (self.cellw(c, &a, ph), &self.cells[c]); if q.kind == 0 { o[q.p as usize] += v; } else { for (i, l) in lo.iter().enumerate() { o[self.word(q, i)] += v * *l; } } } } o }
    fn fwd(&self, u: &Unit, c: &[F; 3], lo: &[F], y: &[F], t: &[Vec<F>], ph: &Phi, v: &mut [F]) -> Vec<F> { unsafe {
        for (c, w) in (u.c0..u.c1).zip(self.tw(u, lo, y, t)) { let s = w * ph.0; for n in &self.sc[self.rg(c, 0)] { v[*n as usize] += s; } for e in &self.tl[self.rg(c, 1)] { v[e.1 as usize] += w * ph.1[e.0 as usize]; }
            let w = bc(&w); for b in self.rg(c, 2) { for (n, e) in self.bn[b].iter().zip(un(&mul(&w, &ph.2[b]))) { v[*n as usize / 3] += e; } } }
        let lo = eq_table(lo, F::ONE); for e in u.ext.chunks(1 + lo.len()) { let mut s = Wide::zero(); for (f, l) in e[1..].iter().zip(&lo) { s.acc(v[*f as usize].wide(l)); } v[e[0] as usize] = s.red(); }
        for n in &u.xs { v[n[0] as usize] = v[n[1] as usize] + v[n[2] as usize]; }
        u.rows.iter().map(|r| { let mut s = Wide::zero(); for k in 0..3 { s.acc(c[k].wide(&v[r[k] as usize])); } s.red() }).collect() } }
    /// Prover's rounds over the block bits. w: committed words with zone blocks read as zero, mm: block matrix row, val: <mm, z> of ordinary blocks, x: row point.
    /// Returns the folded matrix and witness over the 14 remaining variables.
    pub fn rounds(&self, c: [F; 3], x: &[F], lz: &[F], mm: &[F], mut val: Vec<F>, w: &[u64], st: usize, nw: usize, zb: usize, used: usize, xl: Option<(&crate::product::Xl, (Vec<F>, Vec<[crate::product::F8; 8]>))>, mut send: impl FnMut([F; 2]) -> F) -> (Vec<F>, Vec<F>, Vec<F>) { unsafe {
        let nb = x.len() - 8; let hi = eqp(&x[8 + self.s..], &vec![F::ZERO; nb]); let a = self.back(c.map(|k| k * hi), x); let (n8, nv) = (used.div_ceil(64) * 64, st / 8);
        let col = |b: usize, j: usize, n: usize| -> [u64; 8] { std::array::from_fn(|i| if i < n && b + i >= zb && b + i < used { *w.get_unchecked((b + i) * st + j) } else { 0 }) };
        let mut e = eq_table(&x[8..], F::ONE); e[self.base..self.end].fill(F::ZERO); val.resize(e.len(), F::ZERO);
        let mp: Vec<P> = (0..nw).map(|j| pkp(|l| mm[256 * l + j]).map(|x| prep(&x))).collect();
        val[self.base..self.end].par_chunks_mut(8).enumerate().for_each(|(g, o)| { let mut s = A0; for j in 0..nw { lin8(&mut s, &mp[j], &col(self.base + 8 * g, j, 8)); } for (o, v) in o.iter_mut().zip(un(&out(&s))) { *o = v; } });
        let lr: Vec<P> = (0..64).map(|r| pkp(|l| lz[(l + r) % 64])).collect(); let l0 = lr[0].map(|x| prep(&x));
        let mut ze: Vec<V3> = (0..n8 * nv).into_par_iter().with_min_len(512).map(|i| if i < zb * nv || i >= used * nv { Z3 } else { let mut s = A0; lin8(&mut s, &l0, &*(w.as_ptr().add(8 * i) as *const [u64; 8])); out(&s) }).collect();
        let mut id = vec![Z3; self.end.div_ceil(2) * 2 * nv]; let mut join: Vec<Vec<Vec<(u32, P)>>> = vec![vec![]; 7]; let mut sm: Vec<(Vec<F>, Vec<F>)> = (0..7).map(|k| (eq_table(&x[..k], F::ONE), vec![F::ZERO; 1 << k])).collect();
        for u in &self.units { let (n, ip) = (1 << u.kb, id.as_mut_ptr() as *mut u64); for c in u.c0..u.c1 { if !self.rg(c, 0).is_empty() { let (v, q) = (self.ssum(c, &a), &self.cells[c]);
                for i in 0..if q.kind == 0 { 1 } else { n } { let (p, y) = (self.word(q, i), if q.kind == 0 { v } else { v * sm[u.kb].0[i] }); for k in 0..3 { *ip.add(24 * ((p >> 8) * nv + (p & 255) / 8) + 8 * k + p % 8) ^= y.0[k]; } } } }
            let hv: Vec<usize> = (u.c0..u.c1).filter(|&c| self.rg(c, 1).len() + self.rg(c, 2).len() > 0).collect(); let r: Vec<_> = hv.par_chunks(32).map(|cs| { let mut o = (Vec::with_capacity(32), Vec::with_capacity(32), [A0; 8]); for &c in cs { let (l, q) = (&self.tl[self.rg(c, 1)], &self.cells[c]);
                let (mut d, mut m, mut r, mut any) = (self.dense(c, &a), [[Z3; 2]; 8], 0, if self.rg(c, 2).is_empty() { 0 } else { !0u64 });
                for x in l.iter().map(Some).chain([None]) { let t = x.map_or((0, 64), |x| self.tau[x.0 as usize]); if t.1 != r { for g in 0..8 { if any >> (8 * g) & 255 != 0 { mac(&mut m[g], &d[g], &lr[r as usize][g]); d[g] = Z3; } } (r, any) = (t.1, 0); } if let Some(x) = x { mx(&mut d, t.0, &bc(&a[x.1 as usize])); any |= t.0; } }
                let m = m.map(|x| red(&x)); match q.kind { 0 => o.0.push((q.p, m)), 2 => for i in 0..n { let l = bc(&sm[u.kb].0[i]); o.0.push((self.word(q, i) as u32, m.map(|x| mul(&x, &l)))); }
                    _ => { let t = m.map(|x| prep(&x)); for g in 0..n.div_ceil(8) { lin8(&mut o.2[g], &t, &col((q.p as usize >> 8) + 8 * g, q.p as usize & 255, n)); } o.1.push((q.p >> 8 >> u.kb << 8 | q.p & 255, m)); } } } o }).collect();
            for o in r { join[0].push(o.0); join[u.kb].push(o.1); for (x, y) in sm[u.kb].1.iter_mut().zip(o.2.iter().flat_map(|s| un(&out(s)))) { *x += y; } } }
        let (mut rs, mut cur, mut zd): (Vec<F>, Vec<(u32, P)>, Vec<P>) = Default::default();
        let mut gm = xl.as_ref().map_or(vec![], |x| x.0.gram(&x.1, nw, |b, j| col(b, j, 1)[0]));
        for b in 0..=nb { let mut jn = vec![]; let et: Vec<V3> = eq_table(&rs[..b.min(6)], F::ONE).chunks(8).map(|x| prep(&pk(x))).collect();
            let zf = |q: usize, j: usize| { let mut s = ZP; for (g, t) in et.iter().enumerate() { scat(&mut s, t, &tr(&col((q << b) + 8 * g, j, 1 << b))); } fin(&mut s); s };
            if b <= 6 { let (k, mut j) = (bc(&sm[b].0[0]), std::mem::take(&mut join[b])); if b > 0 { j.par_iter_mut().for_each(|v| for x in v { for y in &mut x.1 { *y = mul(y, &k); } }); } jn = j; }
            if let (3, Some(x)) = (b, &xl) { cur.extend(x.0.folded(&x.1, &rs).into_iter().map(|y| (y.0, y.1.map(|v| v.0)))); }
            if b == 6 { zd = (0..n8 / 64 * nw).into_par_iter().with_min_len(64).map(|i| zf(i / nw, i % nw)).collect(); } if b == nb { cur.extend(jn.into_iter().flatten()); break; } let all: Vec<&(u32, P)> = cur.iter().chain(jn.iter().flatten()).collect();
            let mut ks: Vec<u64> = all.iter().enumerate().map(|(i, x)| ((x.0 >> 9 << 9 | (x.0 & 255) << 1 | x.0 >> 8 & 1) as u64) << 32 | i as u64).collect(); ks.sort_unstable(); let gr: Vec<&[u64]> = ks.chunk_by(|p, q| p >> 33 == q >> 33).collect();
            let two = |g: &[u64], i: usize| { let mut m = [Z3; 2]; for k in g { let x = &all[*k as u32 as usize].1[i]; m[1] = add(&m[1], x); if k >> 32 & 1 == 0 { m[0] = add(&m[0], x); } } m }; // (m0, m0 + m1)
            let h1 = gr.par_chunks(32).map(|gs| { let mut s = [[Z3; 2]; 2]; for g in gs { let (q, j) = (2 * (g[0] >> 41) as usize, (g[0] >> 33 & 255) as usize); let (u, v); let z = if b < 6 { (u, v) = (zf(q, j), zf(q + 1, j)); [&u, &v] } else { [&zd[q * nw + j], zd.get((q + 1) * nw + j).unwrap_or(&ZP)] };
                for i in 0..8 { let m = two(g, i); if g[0] >> 32 & 1 == 0 { mac(&mut s[0], &m[0], &z[0][i]); } mac(&mut s[1], &m[1], &add(&z[0][i], &z[1][i])); } } [hs(&s[0]), hs(&s[1])] }).reduce(|| [F::ZERO; 2], sum2);
            for v in [&mut id, &mut ze] { v.resize(v.len().div_ceil(2 * nv) * 2 * nv, Z3); } zd.resize(zd.len().div_ceil(2 * nw) * 2 * nw, ZP);
            let h2 = id.par_chunks(2 * nv).zip(ze.par_chunks(2 * nv)).with_min_len(16).map(|(p, q)| { let mut s = [[Z3; 2]; 2]; for i in 0..nv { mac(&mut s[0], &p[i], &q[i]); mac(&mut s[1], &add(&p[i], &p[i + nv]), &add(&q[i], &q[i + nv])); } [hs(&s[0]), hs(&s[1])] }).reduce(|| [F::ZERO; 2], sum2);
            let (mut h2, n) = (h2, if gm.len() > 1 { 8 >> b } else { 0 }); for p in (0..n).step_by(2) { h2[0] += gm[p * n + p]; h2[1] += gm[p * n + p] + gm[p * n + p + 1] + gm[(p + 1) * n + p] + gm[(p + 1) * n + p + 1]; }
            let r = send(sm.iter().skip(b + 1).fold(sum2(sum2(h1, h2), sc_msg(&e, &val)), |h, p| sum2(h, sc_msg(&p.0, &p.1)))); rs.push(r); let rv = bc(&r); if n > 0 { let (u, m) = (fold1(&gm, r), n / 2); gm = (0..m * m).map(|i| { let (a, c) = (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]); a + r * (a + c) }).collect(); }
            for p in sm.iter_mut().skip(b + 1) { *p = (fold1(&p.0, r), fold1(&p.1, r)); } (e, val) = (fold1(&e, r), fold1(&val, r));
            for v in [&mut id, &mut ze] { *v = (0..v.len() / 2).into_par_iter().with_min_len(512).map(|i| { let o = i + i / nv * nv; fold(&v[o], &v[o + nv], &rv) }).collect(); }
            zd = (0..zd.len() / 2).into_par_iter().with_min_len(64).map(|i| { let o = i + i / nw * nw; std::array::from_fn(|g| fold(&zd[o][g], &zd[o + nw][g], &rv)) }).collect();
            cur = gr.par_iter().with_min_len(32).map(|g| ((g[0] >> 33) as u32, std::array::from_fn(|i| { let m = two(g, i); add(&m[0], &mul(&rv, &m[1])) }))).collect(); }
        let (mut m, mut z): (Vec<F>, _) = (mm.iter().map(|x| *x * e[0]).collect(), vec![F::ZERO; 1 << 14]);
        for (j, v) in id.iter().flat_map(|x| un(x)).enumerate().take(nw) { for (l, y) in zd[j].iter().flat_map(|x| un(x)).enumerate() { z[256 * l + j] = y; m[256 * l + j] += v * lz[l]; } }
        for (j, v) in &cur { for (l, y) in v.iter().flat_map(|x| un(x)).enumerate() { m[256 * l + *j as usize] += y; } } (rs, m, z) } }
}
/// One claim's part of the row rounds of an accumulation: sum over rows of eq(x, row) M(row; ph, y).
pub struct Rows<'a> { p: &'a Plan, ph: &'a Phi, c: [F; 3], x: Vec<F>, y: Vec<F>, t: Vec<Vec<F>>, v: Vec<F>, el: Vec<F>, rv: Vec<Vec<F>>, r: Vec<F>, pub ps: Vec<(Vec<F>, Vec<F>)> }
impl<'a> Rows<'a> {
    /// a = back(c, x); ps[k] covers the units with kb = k until round k, ps[0] those that have joined
    pub fn new(p: &'a Plan, ph: &'a Phi, c: [F; 3], x: &[F], y: &[F], a: &[F], mu: F) -> Rows<'a> { let mut o = Rows { p, ph, c, x: x.to_vec(), y: y.to_vec(), t: p.tables(y), v: vec![F::ZERO; p.nn], el: eq_table(&x[6..8 + p.s], F::ONE), rv: vec![vec![]; p.units.len()], r: vec![], ps: (0..7).map(|k| { let e = eq_table(&x[..(k + 5) % 6 + 1], mu); let n = e.len(); (e, vec![F::ZERO; n]) }).collect() };
        o.join(); let t = &o.t; for u in p.units.iter().filter(|u| u.kb > 0) { let (mut n, mut s) = (vec![Wide::zero(); 1 << u.kb], [Wide::zero(); 2]);
            for c in u.c0..u.c1 { let (w, q) = (p.cellw(c, a, ph), &p.cells[c]); let k = q.p as usize; if q.kind < 2 { let h = u.kb * q.kind as usize; s[q.kind as usize].acc((w * t[7][k & 255]).wide(&t[h][k >> 8 >> h])); } else { for (n, k) in n.iter_mut().zip(&p.lst[k..]) { n.acc((w * t[7][*k as usize & 255]).wide(&t[0][*k as usize >> 8])); } } }
            for e in u.ext.chunks(1 + n.len()) { for (n, f) in n.iter_mut().zip(&e[1..]) { n.acc(a[e[0] as usize].wide(&o.v[*f as usize])); } }
            for ((x, n), e) in o.ps[u.kb].1.iter_mut().zip(n).zip(eq_table(&y[8..8 + u.kb], s[1].red())) { *x += n.red() + e + s[0].red(); } } o }
    fn join(&mut self) { let (b, p) = (self.r.len(), self.p); let mut n = vec![Wide::zero(); 64 >> b];
        for (i, u) in p.units.iter().enumerate().filter(|u| u.1.kb == b) { self.rv[i] = p.fwd(u, &self.c, &self.r, &self.y, &self.t, self.ph, &mut self.v); if b < 6 { for (t, v) in self.rv[i].iter().enumerate() { let (q, j) = p.at(u, t); n[(j & 63) >> b].acc(v.wide(&self.el[4 * q + j / 64])); } } }
        for (x, n) in self.ps[0].1.iter_mut().zip(n) { *x += n.red(); } }
    pub fn msg(&self) -> [F; 2] { self.ps.iter().fold([F::ZERO; 2], |h, p| if p.0.is_empty() { h } else { sum2(h, sc_msg(&p.0, &p.1)) }) }
    /// after six rounds ps is one pair over the remaining coordinates of x
    pub fn fold(&mut self, r: F) { self.r.push(r); for p in &mut self.ps { *p = (fold1(&p.0, r), fold1(&p.1, r)); } let b = self.r.len(); self.ps[b] = Default::default(); self.join();
        if b == 6 { let mut n = vec![F::ZERO; self.el.len()]; for (u, v) in self.p.units.iter().zip(&self.rv) { let e = eq_table(&self.r[u.kb..], F::ONE); for (t, v) in v.iter().enumerate() { let (q, j) = self.p.at(u, t); n[4 * q + j / 64] += *v * e[(j & 63) >> u.kb]; } }
            self.ps = vec![(eq_table(&self.x[6..8 + self.p.s], self.ps[0].0[0]), n)]; } }
}
