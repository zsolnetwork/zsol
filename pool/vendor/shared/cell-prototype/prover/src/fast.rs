//! Native evaluation of the public matrices without full eq tables: compiled glue matrices, 8-lane kernels for the block matrices.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::verify::dot;
use crate::arch::*; use std::collections::HashMap; use crate::tuned::{self, Glue, Rows, Union}; use std::sync::Arc;
#[derive(Clone, Copy)] #[repr(C)] pub struct F8(pub [V; 3]); unsafe impl crate::field::Zeroable for F8 {}
#[derive(Clone, Copy)] pub struct W8(pub [V; 6]);
#[cfg(target_feature = "vpclmulqdq")] #[inline(always)] unsafe fn cl<const M: i32>(a: V, b: V) -> V { _mm512_clmulepi64_epi128::<M>(a, b) }
#[cfg(not(target_feature = "vpclmulqdq"))] #[inline(always)] unsafe fn cl<const M: i32>(a: V, b: V) -> V { let (a, b): ([__m128i; 4], [__m128i; 4]) = (std::mem::transmute(a), std::mem::transmute(b));
    std::mem::transmute([_mm_clmulepi64_si128::<M>(a[0], b[0]), _mm_clmulepi64_si128::<M>(a[1], b[1]), _mm_clmulepi64_si128::<M>(a[2], b[2]), _mm_clmulepi64_si128::<M>(a[3], b[3])]) }
#[inline(always)] fn x2(a: V, b: V) -> V { unsafe { _mm512_xor_si512(a, b) } }
#[inline(always)] fn x3(a: V, b: V, c: V) -> V { unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) } }
impl F8 { #[inline(always)] pub fn zero() -> F8 { unsafe { F8([_mm512_setzero_si512(); 3]) } }
    #[inline(always)] pub fn all(a: &F) -> F8 { unsafe { F8([_mm512_set1_epi64(a.0[0] as i64), _mm512_set1_epi64(a.0[1] as i64), _mm512_set1_epi64(a.0[2] as i64)]) } }
    /// elements at the word offsets ix from p, in the lanes of mask m (zero elsewhere)
    #[inline(always)] pub unsafe fn gather(p: *const u64, ix: V, m: u8) -> F8 { F8(std::array::from_fn(|l| _mm512_mask_i64gather_epi64::<8>(_mm512_setzero_si512(), m, ix, p.add(l) as _))) }
    #[inline(always)] pub fn mulk(self, k: V) -> F8 { unsafe { W8([cl::<0>(self.0[0], k), cl::<0>(self.0[1], k), cl::<0>(self.0[2], k), cl::<0x11>(self.0[0], k), cl::<0x11>(self.0[1], k), cl::<0x11>(self.0[2], k)]).red() } }
    pub fn pack(v: &[F]) -> Vec<F8> { v.chunks(8).map(|c| { let mut o = [[0u64; 8]; 3]; for (i, e) in c.iter().enumerate() { for l in 0..3 { o[l][i] = e.0[l]; } } unsafe { std::mem::transmute(o) } }).collect() }
    #[inline(always)] pub fn un(self) -> [F; 8] { let o: [[u64; 8]; 3] = unsafe { std::mem::transmute(self) }; std::array::from_fn(|i| F([o[0][i], o[1][i], o[2][i]])) }
    #[inline(always)] pub fn add(self, o: F8) -> F8 { F8([x2(self.0[0], o.0[0]), x2(self.0[1], o.0[1]), x2(self.0[2], o.0[2])]) }
    #[inline(always)] pub fn mask(self, m: u8) -> F8 { unsafe { F8([_mm512_maskz_mov_epi64(m, self.0[0]), _mm512_maskz_mov_epi64(m, self.0[1]), _mm512_maskz_mov_epi64(m, self.0[2])]) } }
    #[inline(always)] pub fn al<const N: i32>(h: &F8, l: &F8) -> F8 { unsafe { F8([_mm512_alignr_epi64::<N>(h.0[0], l.0[0]), _mm512_alignr_epi64::<N>(h.0[1], l.0[1]), _mm512_alignr_epi64::<N>(h.0[2], l.0[2])]) } }
    #[inline(always)] pub fn mul(self, o: F8) -> F8 { let mut w = W8::zero(); w.fma(self, o); w.red() } }
impl W8 { #[inline(always)] pub fn zero() -> W8 { unsafe { W8([_mm512_setzero_si512(); 6]) } }
    #[inline(always)] pub fn fma(&mut self, a: F8, b: F8) { unsafe { let ([p, q, r], [x, y, z]) = (a.0, b.0); let (pq, pr, qr, xy, xz, yz) = (x2(p, q), x2(p, r), x2(q, r), x2(x, y), x2(x, z), x2(y, z)); let s = &mut self.0;
        macro_rules! h { ($m:expr, $o:expr) => { let (p0, p1) = (cl::<$m>(p, x), cl::<$m>(q, y)); let u = x2(p0, cl::<$m>(qr, yz));
            s[$o] = x3(s[$o], u, x2(p1, cl::<$m>(r, z))); s[$o + 1] = x3(s[$o + 1], u, cl::<$m>(pq, xy)); s[$o + 2] = x3(s[$o + 2], x2(p0, p1), cl::<$m>(pr, xz)); } }
        h!(0, 0); h!(0x11, 3); } }
    #[inline(always)] pub fn red(self) -> F8 { unsafe { let f = |e: V, o: V| { let (lo, hi) = (_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o)); let u = x3(hi, _mm512_srli_epi64::<60>(hi), _mm512_srli_epi64::<61>(hi));
        x3(x3(lo, u, _mm512_add_epi64(u, u)), _mm512_slli_epi64::<3>(u), _mm512_slli_epi64::<4>(u)) }; F8([f(self.0[0], self.0[3]), f(self.0[1], self.0[4]), f(self.0[2], self.0[5])]) } }
    /// sum of the lanes
    #[inline(always)] pub fn sum(self) -> F { unsafe { let f = |e: V, o: V| { let t = x2(e, o); let t = _mm256_xor_si256(_mm512_castsi512_si256(t), _mm512_extracti64x4_epi64::<1>(t)); _mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256::<1>(t)) };
        Wide(f(self.0[0], self.0[3]), f(self.0[1], self.0[4]), f(self.0[2], self.0[5])).red() } } }
#[inline(always)] pub fn dot8(a: &[F8], b: &[F8]) -> F { let mut w = W8::zero(); for (x, y) in a.iter().zip(b) { w.fma(*x, *y); } w.sum() }
/// y_j = sum_i moore[j][i] s_i
pub fn moore_mul(s: &[F]) -> Vec<F> { let s = F8::pack(s); moore().iter().map(|m| unsafe { let mut w = W8::zero(); for (s, m) in s.iter().zip(m.chunks(8)) { let m = _mm512_loadu_si512(m.as_ptr() as *const _); for l in 0..3 { w.0[l] = x3(w.0[l], cl::<0>(s.0[l], m), cl::<0x11>(s.0[l], m)); } } w.sum() }).collect() }
fn lanes(v: &[&[F]], i: usize) -> F8 { let mut o = [[0u64; 8]; 3]; for (k, e) in v.iter().enumerate() { for l in 0..3 { o[l][k] = e[i].0[l]; } } unsafe { std::mem::transmute(o) } }
/// the first n entries of s * eq(r, .)
pub fn eq_pre(r: &[F], mut s: F, n: usize) -> Vec<F> { let m = (n.next_power_of_two().trailing_zeros() as usize).min(r.len()); for x in &r[m..] { s = s * (F::ONE + *x); }
    if m < 2 || n >= 1 << m { let mut t = eq_table(&r[..m], s); t.resize(n, F::ZERO); return t; }
    let mut t = eq_table(&r[..m - 1], s); let h = t.len(); for i in 0..h { let p = t[i] * r[m - 1]; if i + h < n { t.push(p); } t[i] += p; } t }
pub fn batch_inv(v: &[F]) -> Vec<F> { if v.iter().any(|x| x.is_zero()) { return v.iter().map(|x| x.inv()).collect(); } let mut p = Vec::with_capacity(v.len()); let mut a = F::ONE; for x in v { p.push(a); a = a * *x; } a = a.inv(); for i in (0..v.len()).rev() { p[i] = p[i] * a; a = a * v[i]; } p }

/// (c0 A + c1 B + c2 C)(ej x eb), word-major: entry 8 * word + bit / 8
pub fn block_right(ej: &[F], eb: &[F], c: &[F]) -> Vec<F8> { if c[2] == F::ONE { br::<false>(ej, eb, c) } else { br::<true>(ej, eb, c) } }
fn br<const G: bool>(ej: &[F], eb: &[F], c: &[F]) -> Vec<F8> { type W = [F8; 4]; let mut out = zeroed::<F8>(191 * 8); let z = F8::zero(); let e8 = F8::pack(&eb[..64]); let (c0, c1, c2) = (F8::all(&c[0]), F8::all(&c[1]), F8::all(&c[2]));
    let w32 = |q: usize| -> W { let e = F8::all(&ej[q / 2]); std::array::from_fn(|i| e.mul(e8[4 * (q & 1) + i])) }; let x = |a: &W, b: &W| -> W { std::array::from_fn(|i| a[i].add(b[i])) };
    let cb = |a: F8, b: F8, u: F8| { let mut s = W8::zero(); s.fma(a, c0); s.fma(b, c1); if G { s.fma(u, c2); s.red() } else { s.red().add(u) } }; let cc = |u: F8| if G { u.mul(c2) } else { u };
    let one = F8::all(&(ej[J_LF] * eb[CTL])); let m: [W; 16] = std::array::from_fn(|i| w32(2 * J_M + i)); let ow: [W; 8] = std::array::from_fn(|i| w32(2 * J_OUT + i));
    let mut v: [W; 16] = std::array::from_fn(|i| if i < 8 { w32(2 * J_K + i) } else if i < 12 { std::array::from_fn(|b| one.mask((IV[i - 8] >> (8 * b)) as u8)) } else { let mut w = w32(2 * J_T + i - 12); if i >= 14 { w[1..].fill(z); } w });
    for j in 0..3 { for w in 0..4 { let e = F8::all(&(ej[J_LF] * eb[CTL + 1 + 2 * j + w / 2] * c[0])); let u = F8::all(&((ej[J_CUR + w] + ej[child(j) + w]) * c[1])); for i in 0..8 { out[(168 + 4 * j + w) * 8 + i] = e.add(u.mul(e8[i])); } } }
    let add = |out: &mut [F8], s: &W, y: &W, o: &W| { let k = x(&x(s, y), o); for i in 0..4 { let f = if i == 3 { 0x7f } else { 0xff }; out[i] = cb(o[i].add(y[i]).mask(f), o[i].add(s[i]).mask(f), k[i].mask(f).add(F8::al::<1>(&k[(i + 1) & 3], &k[i]))); } };
    let mut q = 0; for r in 0..7 { for g in 0..8 { let [ia, ib, ic, id] = GI[g]; for hf in 0..2 { let mm = &m[SCHED[r][2 * g + hf]]; let mj = w32(zq(q)); let a = x(&v[ia], mm);
        for i in 0..4 { out[4 * q + i] = cb(a[i], v[ib][i].add(mm[i]), mj[i].add(mm[i])); } let s = x(&a, &v[ib]); let y: W = std::array::from_fn(|i| F8::al::<7>(&mj[i], if i > 0 { &mj[i - 1] } else { &z }));
        let o = w32(zq(q + 1)); add(&mut out[4 * q + 4..4 * q + 8], &s, &y, &o); let t = x(&v[id], &o); v[id] = std::array::from_fn(|i| t[(i + 2 - hf) & 3]); v[ia] = o;
        let o = if gone(q + 2) { x(&w32(zq(312 + 6 * (ic - 8) + 4)), &ow[ic - 8]) } else { w32(zq(q + 2)) }; add(&mut out[4 * q + 8..4 * q + 12], &v[ic], &v[id], &o);
        let t = x(&v[ib], &o); v[ib] = if hf == 0 { std::array::from_fn(|i| F8::al::<4>(&t[(i + 2) & 3], &t[(i + 1) & 3])) } else { std::array::from_fn(|i| F8::al::<7>(&t[(i + 1) & 3], &t[i])) }; v[ic] = o; q += 3; } } }
    for i in 0..8 { for k in 0..4 { out[(360 + i) * 4 + k] = cc(ow[i][k].add(v[i][k]).add(v[i + 8][k])); } }
    let e = F8::all(&(ej[J_LF] * eb[63] * c[0])); for i in 0..8 { let u = F8::all(&(ej[J_CUR + i / 2] + ej[J_K + i / 2])); for k in 0..4 { out[(374 + i) * 4 + k] = e.add(u.mul(e8[4 * (i & 1) + k]).add(v[8 + i][k]).mul(c1)); } }
    let w = |j: usize| -> [F8; 8] { let e = F8::all(&ej[j]); std::array::from_fn(|i| e.mul(e8[i])) }; let (xx, y, k, co, an) = (w(J_X), w(J_Y), w(J_C), w(J_CO), w(J_AND));
    for i in 0..8 { out[184 * 8 + i] = cb(xx[i].add(k[i]), y[i].add(k[i]), k[i].add(F8::al::<1>(if i < 7 { &k[i + 1] } else { &co[0] }, &k[i])));
        out[185 * 8 + i] = cc(if i == 0 { co[0].mask(0xfe).add(F8::al::<7>(&k[0], &z).mask(2)) } else { co[i] }); out[186 * 8 + i] = cb(xx[i], y[i], an[i]); } out }
/// Block matrices live in slots 3k..3k+3 of id 0; (right product, left product) per kind.
pub const KINDS: [(fn(&[F], &[F], &[F]) -> Vec<F8>, fn([F; 3], &[F], &[F]) -> Vec<F>); 2] = [(block_right, left_mul), (crate::wide::right2, crate::wide::left2)];

/// The narrow block of a table's circuits, which all share it.
fn narrow(r: &[Option<Circuit>]) -> &'static Kind { let k = r.iter().flatten().next().map_or(&BLAKE3, |c| c.sh.block); assert!(r.iter().flatten().all(|c| c.sh.block == k)); k }
fn kinds(r: &[Option<Circuit>]) -> [(fn(&[F], &[F], &[F]) -> Vec<F8>, fn([F; 3], &[F], &[F]) -> Vec<F>); 2] { let k = narrow(r); [(k.right, k.left), KINDS[1]] }
/// Glue matrices as groups (row, block, pattern). Rows: r local sums | r global sums | top segments; blocks: nl local | fixed. A pattern is a K-combination of table entries coef[slot] * y^kind * ej[word] (kind 3: a packed triple).
#[derive(Default)] pub struct Comp { /** different for each value made in this process */ pub(crate) serial: usize, pub(crate) kb: usize, pub(crate) nl: usize, pub(crate) fb: Vec<u32>, pub(crate) r: usize, pub(crate) seg: Vec<(usize, usize)>, pub(crate) rows: usize, pub(crate) tab: Vec<(u8, u8, u8)>, pub(crate) n1: usize, pub(crate) pp: Vec<(u32, u32)>, pub(crate) un: Vec<u32>, pub(crate) tm: Vec<(u32, u64)>, pub(crate) gp: Vec<u32>, pub(crate) g: Vec<(u32, u32)>, pub(crate) bi: Vec<u32>, pub(crate) bp: Vec<u32>, pub(crate) bq: Vec<u32> }
#[derive(Default)] pub struct Cache(std::sync::OnceLock<Comp>, pub std::sync::Mutex<Vec<Vec<u64>>>, pub(crate) std::sync::OnceLock<Option<Arc<Union>>>, pub(crate) std::sync::Mutex<Vec<(Vec<usize>, Option<Arc<Union>>)>>);
impl Clone for Cache { fn clone(&self) -> Cache { Cache::default() } }
impl Circuit { pub fn comp(&self) -> &Comp { self.cache.0.get_or_init(|| { let kb = self.kb; assert!(kb <= 8); let flat = self.tb == 0; let mx = |m: &[Csr]| m.iter().map(|x| x.ptr.len()).max().unwrap();
    static SERIAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let mut c = Comp { serial: SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed), kb, nl: self.sh.cap() >> kb, r: mx(if flat { &self.top } else { &self.rep }), ..Default::default() }; c.rows = if flat { c.r } else { 2 * c.r }; let mut off = [0; NS];
    if !flat { let mut b: Vec<usize> = (0..NS).filter(|s| !self.top[*s].ptr.is_empty()).map(|s| self.base(s)).collect(); b.sort(); b.dedup();
        for b in b { let mut n = 0; for s in 0..NS { if self.base(s) == b { off[s] = c.rows; n = n.max(self.top[s].ptr.len()); } } c.seg.push((b, n)); c.rows += n; } }
    let (mut tab, mut pat, mut fb, mut g) = (HashMap::new(), HashMap::new(), HashMap::new(), vec![]); let mut ps: Vec<Vec<(u32, u64)>> = vec![];
    for s in 0..NS { for (top, m) in [(false, &self.rep[s]), (true, &self.top[s])] { for n in 0..m.ptr.len() { for e in m.row(n).chunk_by(|a, b| a.0 >> 8 == b.0 >> 8) { let b = e[0].0 >> 8; let mut p = vec![]; let mut i = 0;
        let mut t = |k: usize, j: u32| { let l = c.tab.len() as u32; *tab.entry((s, k, j & 255)).or_insert_with(|| { c.tab.push((s as u8, k as u8, j as u8)); l }) };
        while i < e.len() { let k = e[i].1 .0[0]; if i + 2 < e.len() && e[i + 2].0 == e[i].0 + 2 && [e[i].1 .0, e[i + 1].1 .0, e[i + 2].1 .0] == [[k, 0, 0], [0, k, 0], [0, 0, k]] { p.push((t(3, e[i].0), k)); i += 3; }
            else { for l in 0..3 { if e[i].1 .0[l] != 0 { p.push((t(l, e[i].0), e[i].1 .0[l])); } } i += 1; } }
        let pi = if p.len() == 1 && p[0].1 == 1 { p[0].0 } else { let l = ps.len() as u32; 1 << 31 | *pat.entry(p.clone()).or_insert_with(|| { ps.push(p); l }) };
        let loc = flat || (!top && b as usize >= self.tb); let bi = if loc { b >> kb } else { let l = c.fb.len() as u32; c.nl as u32 + *fb.entry(b).or_insert_with(|| { c.fb.push(b); l }) };
        g.push((if loc { n } else if top { off[s] + n } else { c.r + n }, bi, pi)); } } } }
    c.n1 = c.tab.len(); for p in &ps { c.un.extend(p.iter().filter(|x| x.1 == 1).map(|x| x.0)); c.tm.extend(p.iter().filter(|x| x.1 != 1)); c.pp.push((c.un.len() as u32, c.tm.len() as u32)); }
    g.sort(); c.gp = vec![0; c.rows]; for (i, x) in g.iter().enumerate() { c.gp[x.0] = i as u32 + 1; } for i in 1..c.rows { c.gp[i] = c.gp[i].max(c.gp[i - 1]); }
    c.g = g.iter().map(|x| (x.1, if x.2 >> 31 == 1 { (x.2 ^ 1 << 31) + c.n1 as u32 } else { x.2 })).collect();
    // distinct (block, pattern) pairs by block: bi per group, bp ends per block, bq patterns
    let mut d = c.g.clone(); d.sort(); d.dedup(); c.bi = c.g.iter().map(|x| d.binary_search(x).unwrap() as u32).collect(); c.bq = d.iter().map(|x| x.1).collect();
    c.bp = vec![0; c.nl + c.fb.len()]; for (i, x) in d.iter().enumerate() { c.bp[x.0 as usize] = i as u32 + 1; } for i in 1..c.bp.len() { c.bp[i] = c.bp[i].max(c.bp[i - 1]); } c }) } }
#[inline(always)] fn ym(a: F) -> F { let [x, y, z] = a.0; F([z, x ^ z, y]) }
impl Comp { pub fn size(&self) -> [usize; 7] { [self.bq.len(), self.rows, self.n1, self.pp.len(), self.un.len(), self.tm.len(), self.g.len()] }
    fn pats(&self, coef: &[F], ej: &[F]) -> Vec<F> { let mut t = Vec::with_capacity(self.n1 + self.pp.len());
        t.extend(self.tab.iter().map(|&(s, k, j)| { let (e, j) = (ej[j as usize], j as usize); coef[s as usize] * match k { 0 => e, 1 => ym(e), 2 => ym(ym(e)), _ => e + ym(ej[j + 1] + ym(ej[j + 2])) } }));
        let (mut a, mut b) = (0, 0); for &(u, v) in &self.pp { let mut s = F::ZERO; unsafe { while a < u as usize { s += *t.get_unchecked(*self.un.get_unchecked(a) as usize); a += 1; }
            if b < v as usize { let mut w = Wide::zero(); while b < v as usize { let x = self.tm.get_unchecked(b); w.acc(t.get_unchecked(x.0 as usize).widek(x.1)); b += 1; } s += w.red(); } } t.push(s); } t }
    /// block factors at the point p (local ones without their copy factor el), and el
    fn blocks(&self, p: &[F]) -> (Vec<F>, Vec<F>) { let el = eq_table(&p[..self.kb], F::ONE); let mut b = eq_pre(&p[self.kb..], F::ONE, self.nl); for &f in &self.fb { b.push(b[f as usize >> self.kb] * el[f as usize & (el.len() - 1)]); } (b, el) }
    /// row factors at the point p summed per (block, pattern) pair, and the copy factor
    pub fn rowsat(&self, p: &[F]) -> (Vec<F>, Vec<F>) { let mut r = eq_pre(&p[self.kb..], F::ONE, self.r); if self.rows > self.r { r.extend_from_within(..);
        let (l, h) = (eq_table(&p[..8], F::ONE), eq_pre(&p[8..], F::ONE, self.seg.iter().map(|s| (s.0 + s.1 >> 8) + 1).max().unwrap_or(1))); for &(b, n) in &self.seg { r.extend((b..b + n).map(|i| l[i & 255] * h[i >> 8])); } }
        let mut u = vec![F::ZERO; self.bq.len()]; let mut i = 0; for (&e, x) in self.gp.iter().zip(&r) { for &b in &self.bi[i..e as usize] { u[b as usize] += *x; } i = e as usize; } (u, eq_table(&p[..self.kb], F::ONE)) }
    /// sum_slot coef M (blk x ej), and the pattern values
    fn right(&self, coef: &[F], ej: &[F], blk: &[F]) -> (Sv, Vec<F>) { let t = self.pats(coef, ej); let (b, el) = self.blocks(blk); let mut i = 0;
        let n = self.gp.iter().map(|&e| unsafe { if i == e as usize { return F::ZERO; } let mut w = Wide::zero(); while i < e as usize { let g = self.g.get_unchecked(i); w.acc(b.get_unchecked(g.0 as usize).wide(t.get_unchecked(g.1 as usize))); i += 1; } w.red() }).collect();
        (Sv { el, n, r: self.r, two: self.rows > self.r, seg: self.seg.clone() }, t) }
    /// up to 8 claims, one per lane
    fn left(&self, t: &[&[F]], rw: &(Vec<F>, Vec<F>)) -> Vec<Sv> { let mut n: Vec<Vec<F>> = t.iter().map(|_| Vec::with_capacity(self.bp.len())).collect();
        if t.len() < 3 { for (n, t) in n.iter_mut().zip(t) { let mut i = 0; for &e in &self.bp { let mut w = Wide::zero(); while i < e as usize { w.acc(rw.0[i].wide(&t[self.bq[i] as usize])); i += 1; } n.push(w.red()); } } }
        else { let t: Vec<F8> = (0..t[0].len()).map(|i| lanes(t, i)).collect(); let mut i = 0; for &e in &self.bp { let mut w = W8::zero(); while i < e as usize { w.fma(F8::all(&rw.0[i]), t[self.bq[i] as usize]); i += 1; } for (n, x) in n.iter_mut().zip(w.red().un()) { n.push(x); } } }
        n.into_iter().map(|n| Sv { el: rw.1.clone(), n, r: self.nl, two: false, seg: self.fb.iter().map(|&b| (b as usize, 1)).collect() }).collect() }
    /// pm[slot * 256 + word] at row factors rw and block point blk
    fn words(&self, rw: &(Vec<F>, Vec<F>), blk: &[F]) -> Vec<F> { let (mut b, el) = self.blocks(blk); let u = dot(&el, &rw.1); if self.kb > 0 { for x in &mut b[..self.nl] { *x = *x * u; } } let mut w = vec![Wide::zero(); self.n1 + self.pp.len()]; let mut i = 0;
        for (&e, u) in self.bp.iter().zip(&b) { while i < e as usize { w[self.bq[i] as usize].acc(u.wide(&rw.0[i])); i += 1; } }
        let (mut a, mut c) = (0, 0); for (p, &(u, v)) in self.pp.iter().enumerate() { let x = w[self.n1 + p]; while a < u as usize { w[self.un[a] as usize].acc(x); a += 1; } if c < v as usize { let x = x.red(); while c < v as usize { w[self.tm[c].0 as usize].acc(x.widek(self.tm[c].1)); c += 1; } } }
        let mut o = vec![F::ZERO; NS * 256]; for (x, &(s, k, j)) in w.iter().zip(&self.tab) { let (x, i) = (x.red(), s as usize * 256 + j as usize); match k { 0 => o[i] += x, 1 => o[i] += ym(x), 2 => o[i] += ym(ym(x)), _ => { o[i] += x; o[i + 1] += ym(x); o[i + 2] += ym(ym(x)); } } } o } }
/// The vector v[i * k + c] = n[i] el[c] (+ n[r + i]) plus segments (base, length) holding the rest of n.
#[derive(Default)] pub struct Sv { el: Vec<F>, n: Vec<F>, r: usize, two: bool, seg: Vec<(usize, usize)> }
impl Sv {
    /// o[l] += sum_h u[h] v[256 h + l]
    fn lo(&self, u: &[F], o: &mut [F]) { let q = 256 / self.el.len(); let col = |n: &[F]| { let mut w = vec![Wide::zero(); q]; for (c, u) in n.chunks(q).zip(u) { for (w, x) in w.iter_mut().zip(c) { w.acc(x.wide(u)); } } w };
        for (o, a) in o.chunks_mut(self.el.len()).zip(col(&self.n[..self.r])) { let a = a.red(); if q == 256 { o[0] += a } else { for (o, e) in o.iter_mut().zip(&self.el) { *o += a * *e; } } }
        let mut i = self.r; if self.two { for (o, a) in o.chunks_mut(self.el.len()).zip(col(&self.n[i..2 * i])) { let a = a.red(); for o in o { *o += a; } } i *= 2; }
        if !self.seg.is_empty() { let mut w = [Wide::zero(); 256]; for &(b, n) in &self.seg { for x in b..b + n { w[x & 255].acc(self.n[i].wide(&u[x >> 8])); i += 1; } } for (o, w) in o.iter_mut().zip(w) { *o += w.red(); } } }
    /// o[h] += sum_l e[l] v[256 h + l], e = eq(p, .)
    fn hi(&self, e: &[F], o: &mut [F]) { let k = self.el.len(); let q = 256 / k; let own: Vec<F>; let f = if k == 1 { e } else { own = e.chunks(k).map(|c| dot(c, &self.el)).collect(); &own };
        for (o, c) in o.iter_mut().zip(self.n[..self.r].chunks(q)) { *o += dot(c, f); }
        let mut i = self.r; if self.two { let f: Vec<F> = e.chunks(k).map(|c| c.iter().fold(F::ZERO, |s, x| s + *x)).collect(); for (o, c) in o.iter_mut().zip(self.n[i..2 * i].chunks(q)) { *o += dot(c, &f); } i *= 2; }
        for &(b, n) in &self.seg { let mut x = b; while x < b + n { let y = (b + n).min((x | 255) + 1); o[x >> 8] += dot(&self.n[i..i + y - x], &e[x & 255..]); i += y - x; x = y; } } } }
/// One claim u^T M v with u = uh x ul (8 low variables), v = sel x blk x ej: the parts of M v and their collapse lo over uh.
#[derive(Default)] pub struct Pv { pub ul: Vec<F>, pub uh: Vec<F>, pub lo: Vec<F>, sel: (usize, Vec<F>), ej: Vec<F>, blk: Vec<F>, raw: Vec<F>, b: Vec<(usize, [F; 3], Vec<F8>)>, g: Vec<(usize, Vec<F>, Sv, Vec<F>)>, /** in place of g, with the tuned kernels */ t: Option<Glue> }
impl Pv { pub fn new(ul: Vec<F>, uh: Vec<F>, word: &[F], blk: &[F]) -> Pv { Pv { ul, uh, lo: vec![F::ZERO; 256], ej: eq_table(word, F::ONE), blk: blk.to_vec(), ..Default::default() } }
    pub fn at(row: &[F], word: &[F], blk: &[F]) -> Pv { Pv::new(eq_table(&row[..8], F::ONE), eq_table(&row[8..], F::ONE), word, blk) }
    /// the block factor is this table on the first 64 blocks
    pub fn raw(mut self, s: Vec<F>) -> Pv { self.raw = s; self }
    pub fn block(self, kind: usize, c: [F; 3]) -> Pv { self.block_by(kind, KINDS[kind].0, c) }
    pub fn block_by(mut self, kind: usize, right: fn(&[F], &[F], &[F]) -> Vec<F8>, c: [F; 3]) -> Pv { let n = right(&self.ej, &if self.raw.is_empty() { eq_pre(&self.blk, F::ONE, 64) } else { self.raw.clone() }, &c); let u = F8::pack(&self.uh[..64]); for (o, r) in self.lo.iter_mut().zip(n.chunks(8)) { *o += dot8(r, &u); } self.b.push((kind, c, n)); self.sel = (3 * kind, c.to_vec()); self }
    pub fn glue(mut self, id: usize, c: &Circuit, coef: &[F]) -> Pv { if let Some(u) = tuned::on().then(|| Union::one(c)).flatten() { self.t = Some(Glue::new(u, &[F::ONE], &coef[..NS], &self.ej, &self.blk, &self.uh, &mut self.lo)); self.sel = (NS * id, coef[..NS].to_vec()); return self; }
        let (s, t) = c.comp().right(coef, &self.ej, &self.blk); s.lo(&self.uh, &mut self.lo); self.g.push((id, coef[..NS].to_vec(), s, t)); self.sel = (NS * id, coef[..NS].to_vec()); self }
    /// all circuits of the table r under the selector point
    pub fn all(mut self, r: &[Option<Circuit>], sel: &[F]) -> Pv { let es = eq_table(sel, F::ONE); for k in 0..KINDS.len() { self = self.block_by(k, kinds(r)[k].0, es[3 * k..3 * k + 3].try_into().unwrap()); }
        if let Some(u) = tuned::on().then(|| Union::all(r, es.len() / NS)).flatten() { self.t = Some(Glue::new(u, &eq_table(&sel[5..], F::ONE), &eq_table(&sel[..5], F::ONE), &self.ej, &self.blk, &self.uh, &mut self.lo)); self.sel = (0, es); return self; }
        for (i, c) in es.chunks(NS).enumerate().skip(1) { if let Some(ci) = &r[i] { let (s, t) = ci.comp().right(c, &self.ej, &self.blk); s.lo(&self.uh, &mut self.lo); self.g.push((i, c.to_vec(), s, t)); } } self.sel = (0, es); self }
    /// all(r, sel).val(), without the tables
    pub fn value(mut self, row: &[F], r: &[Option<Circuit>], sel: &[F]) -> F { let Some(u) = tuned::on().then(|| Union::all(r, 1 << (sel.len() - 5))).flatten() else { return self.all(r, sel).val() };
        let (ids, slots) = (eq_table(&sel[5..], F::ONE), eq_table(&sel[..5], F::ONE)); for k in 0..KINDS.len() { self = self.block_by(k, kinds(r)[k].0, std::array::from_fn(|i| ids[0] * slots[3 * k + i])); }
        self.val() + Glue::value(&u, &ids, &slots, &self.ej, &self.blk, row) }
    pub fn val(&self) -> F { dot(&self.lo, &self.ul) }
    /// names the circuit of a single glue claim
    pub fn id(mut self, id: usize) -> Pv { for g in &mut self.g { g.0 = id; } self.sel.0 = NS * id; self }
    fn hi(&self, e: &[F]) -> Vec<F> { let mut o = vec![F::ZERO; self.uh.len()]; for g in &self.g { g.2.hi(e, &mut o); } if let Some(t) = &self.t { t.hi(e, &mut o); }
        for b in &self.b { for h in [0, 2, 4, 6] { let (mut w, mut x) = (W8::zero(), W8::zero()); for (r, e) in b.2.chunks_exact(8).zip(e) { let e = F8::all(e); w.fma(r[h], e); x.fma(r[h + 1], e); } for (o, a) in o[8 * h..].iter_mut().zip(w.red().un().into_iter().chain(x.red().un())) { *o += a; } } } o } }
type Ps = Vec<(Vec<F>, Vec<F>)>;
pub fn msg(ps: &Ps) -> [F; 2] { let (mut s, mut t) = (Wide::zero(), Wide::zero()); for (a, b) in ps { if a.len() == 1 { let w = a[0].wide(&b[0]); s.acc(w); t.acc(w); } else { for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) { s.acc(p[0].wide(&q[0])); t.acc((p[0] + p[1]).wide(&(q[0] + q[1]))); } } } [s.red(), t.red()] }
pub fn bind(ps: &mut Ps, x: F) { for (a, b) in ps { for v in [a, b] { let n = v.len(); if n == 1 { v[0] = v[0] + x * v[0]; } else { for i in 0..n / 2 { v[i] = v[2 * i] + x * (v[2 * i] + v[2 * i + 1]); } v.truncate(n / 2); } } } }
/// M(id, slot, pr; br, word) at t[id][256 slot + word]
pub fn table(r: &[Option<Circuit>], pr: &[F], br: &[F]) -> Vec<Vec<F>> { use rayon::prelude::*; let one = F::ONE; (0..r.len()).into_par_iter().map(|i| if i > 0 { r[i].as_ref().map_or(vec![], |c| c.comp().words(&c.comp().rowsat(pr), br)) } else {
    let (eb, ew, e) = (eq_pre(&pr[8..], one, 64), eq_table(&pr[..8], one), eq_pre(br, one, 64)); (0..3 * KINDS.len()).flat_map(|s| { let mut c = [F::ZERO; 3]; c[s % 3] = one; let mut w = [Wide::zero(); 256]; for (u, e) in kinds(r)[s / 3].1(c, &eb, &ew).chunks(256).zip(&e) { for j in 0..208 { w[j].acc(u[j].wide(e)); } } w.map(|x| x.red()) }).collect() }).collect() }
/// Prover side of the accumulation sumcheck (rows, blocks, words, selector); round(message) returns the challenge. Returns M at the final point.
pub fn accumulate(r: &[Option<Circuit>], (ng, ib, nb): (usize, usize, usize), cl: &[&Pv], mu: &[F], mut round: impl FnMut([F; 2]) -> F) -> F { use rayon::prelude::*; let one = F::ONE; let mut t0 = std::time::Instant::now(); let mut lap = |s: &str| { tuned::lap(s, t0.elapsed().as_secs_f64() * 1e3); t0 = std::time::Instant::now(); };
    let mut run = |ps: &mut Ps, n: usize| -> Vec<F> { (0..n).map(|_| { let x = round(msg(ps)); bind(ps, x); x }).collect() }; let sc = |v: &[F], s: F| -> Vec<F> { v.iter().map(|x| *x * s).collect() };
    let mut ps: Ps = cl.iter().zip(mu).map(|(c, m)| (sc(&c.ul, *m), c.lo.clone())).collect(); let mut pr = run(&mut ps, 8); let ew = eq_table(&pr, one);
    ps = cl.par_iter().zip(&ps).map(|(c, p)| (sc(&c.uh, p.0[0]), c.hi(&ew))).collect(); lap("~hi"); pr.extend(run(&mut ps, ng - 8));
    let rows = tuned::on().then(|| Union::all(r, 1 << ib)).flatten().or_else(|| cl.iter().any(|c| c.t.is_some()).then(|| Union::all(r, 1).unwrap())).map(|u| Rows::new(&u, cl.iter().filter_map(|c| c.t.as_ref()), &pr));
    let plain = rows.is_none() || Union::all(r, 1 << ib).is_none() || cl.iter().any(|c| !c.g.is_empty());
    let rw: Vec<_> = r[..1 << ib].par_iter().map(|c| c.as_ref().filter(|_| plain).map(|c| c.comp().rowsat(&pr))).collect(); let eb = eq_pre(&pr[8..], one, 64);
    let fast = tuned::lanes() && *narrow(r) == BLAKE3; let ub: Vec<Vec<F8>> = if fast { let e = tuned::blocks::outer(&eb, &ew); (0..KINDS.len()).into_par_iter().flat_map_iter(|k| tuned::blocks::left(k, &e)).collect() } else { vec![] };
    let nz: Vec<Vec<usize>> = ub.iter().map(|u| (0..208).filter(|j| u[8 * j..8 * j + 8].iter().any(|x| x.un() != [F::ZERO; 8])).collect()).collect();
    let u: Vec<Vec<F8>> = (0..3 * KINDS.len() * !fast as usize).into_par_iter().map(|s| { let mut c = [F::ZERO; 3]; c[s % 3] = one; kinds(r)[s / 3].1(c, &eb, &ew).chunks(256).flat_map(|x| F8::pack(&x[..208])).collect() }).collect();
    lap("~rowsat,u"); let mut jb: Vec<(usize, usize, &[F])> = cl.iter().enumerate().flat_map(|(i, c)| c.g.iter().map(move |g| (g.0, i, &g.3[..]))).collect(); jb.sort_by_key(|x| x.0); let jb: Vec<_> = jb.chunk_by(|a, b| a.0 == b.0).flat_map(|c| c.chunks(8)).collect();
    let mut sg: Vec<Vec<Sv>> = cl.iter().map(|_| vec![]).collect(); for (j, o) in jb.iter().zip(jb.par_iter().map(|j| r[j[0].0].as_ref().unwrap().comp().left(&j.iter().map(|x| x.2).collect::<Vec<_>>(), rw[j[0].0].as_ref().unwrap())).collect::<Vec<_>>()) { for (j, o) in j.iter().zip(o) { sg[j.1].push(o); } }
    let sv: Vec<(Vec<F>, Vec<Sv>)> = cl.par_iter().zip(sg).map(|(c, mut s)| {
        if !c.b.is_empty() && fast { let mut n = vec![F::ZERO; 64]; let e: Vec<(usize, Vec<F>)> = c.b.iter().flat_map(|b| (0..3).map(move |k| (3 * b.0 + k, b.1[k]))).map(|(s, a)| (s, nz[s].iter().map(|j| c.ej[*j] * a).collect())).collect();
            for h in [0, 2, 4, 6] { let (mut w, mut x) = (W8::zero(), W8::zero()); for (s, e) in &e { for (j, e) in nz[*s].iter().zip(e) { let e = F8::all(e); w.fma(ub[*s][8 * j + h], e); x.fma(ub[*s][8 * j + h + 1], e); } } n[8 * h..8 * h + 16].copy_from_slice(&[w.red().un(), x.red().un()].concat()); }
            s.push(Sv { el: vec![one], n, r: 64, ..Default::default() }); }
        else if !c.b.is_empty() { let mut w = vec![W8::zero(); 64]; let ej = F8::pack(&c.ej[..208]); for b in &c.b { for k in 0..3 { let a = F8::all(&b.1[k]); let e: Vec<F8> = ej.iter().map(|x| x.mul(a)).collect();
            for (w, u) in w.iter_mut().zip(u[3 * b.0 + k].chunks_exact(26)) { let mut t = *w; for i in 0..26 { t.fma(u[i], e[i]); } *w = t; } } }
            s.push(Sv { el: vec![one], n: w.iter().map(|w| w.sum()).collect(), r: 64, ..Default::default() }); }
        (eq_table(&c.blk[c.blk.len().min(8)..], one), s) }).collect();
    lap("~sv"); let (mut ps, bb): (Ps, Vec<_>) = cl.par_iter().zip(&ps).zip(&sv).map(|((c, p), s)| { let a = if c.raw.is_empty() { eq_pre(&c.blk[..c.blk.len().min(8)], p.0[0], 256 >> (8 - c.blk.len().min(8))) } else { sc(&c.raw, p.0[0]) }; let mut o = vec![F::ZERO; 256]; for v in &s.1 { v.lo(&s.0, &mut o); } let b = c.t.as_ref().map(|t| t.left(rows.as_ref().unwrap(), &s.0, &mut o)); o.truncate(a.len()); ((a, o), b) }).unzip();
    lap("~left"); let mut br = run(&mut ps, nb.min(8));
    if nb > 8 { let e = eq_table(&br, one); ps = ps.par_iter().zip(&sv).zip(cl).zip(&bb).map(|(((p, s), c), b)| { if s.0.len() == 1 { return p.clone(); } let mut o = vec![F::ZERO; s.0.len()]; for v in &s.1 { v.hi(&e, &mut o); } if let Some(b) = b { c.t.as_ref().unwrap().left_hi(rows.as_ref().unwrap(), b, &e, &mut o); } (sc(&s.0, p.0[0]), o) }).collect(); br.extend(run(&mut ps, nb - 8)); }
    lap("~lefthi"); let mut wd = if plain { vec![] } else { rows.unwrap().words(1 << ib, &br) }; wd.resize(1 << ib, vec![]);
    let pm: Vec<Vec<F>> = wd.into_par_iter().enumerate().map(|(i, wd)| if i == 0 && fast { let e = F8::pack(&eq_pre(&br, one, 64)); ub.iter().flat_map(|u| u.chunks(8).map(|u| dot8(u, &e)).chain([F::ZERO; 48])).collect() } else if i == 0 { let e = eq_pre(&br, one, 64); u.iter().flat_map(|u| { let mut w = [W8::zero(); 32]; for (u, e) in u.chunks(26).zip(&e) { for (w, u) in w.iter_mut().zip(u) { w.fma(*u, F8::all(e)); } } w.into_iter().flat_map(|w| w.red().un()) }).collect() }
        else if !plain { wd } else { r[i].as_ref().map_or(vec![], |c| c.comp().words(rw[i].as_ref().unwrap(), &br)) }).collect();
    lap("~words"); let p8: Vec<Vec<F8>> = pm.iter().map(|p| F8::pack(p)).collect();
    ps = cl.par_iter().zip(&ps).map(|(c, p)| { let mut w = [W8::zero(); 32]; let mut f = |m: &[F8], e: &[F], lo: usize| for (m, e) in m.chunks(32).zip(e) { if !e.is_zero() { let e = F8::all(e); for j in lo..32 { w[j].fma(m[j], e); } } };
        for b in &c.b { f(&p8[0][96 * b.0..], &b.1, 0); } for g in &c.g { f(&p8[g.0], &g.1, narrow(r).io / 8); } if c.t.is_some() { for (i, e) in c.sel.1.chunks(NS).enumerate() { let id = c.sel.0 / NS + i; if id > 0 { f(&p8[id], e, narrow(r).io / 8); } } } (sc(&c.ej, p.0[0]), w.iter().flat_map(|w| w.red().un()).collect()) }).collect();
    lap("~byword"); let wr = run(&mut ps, 8); let ew = F8::pack(&eq_table(&wr, one)); let (mut v, mut m) = (vec![F::ZERO; NS << ib], vec![F::ZERO; NS << ib]);
    for (c, p) in cl.iter().zip(&ps) { for (a, e) in v[c.sel.0..].iter_mut().zip(&c.sel.1) { *a += *e * p.0[0]; } } for (m, p) in m.chunks_mut(NS).zip(&p8) { for (m, p) in m.iter_mut().zip(p.chunks(32)) { *m = dot8(p, &ew); } }
    ps = vec![(v, m)]; run(&mut ps, 5 + ib); ps[0].1[0] }
