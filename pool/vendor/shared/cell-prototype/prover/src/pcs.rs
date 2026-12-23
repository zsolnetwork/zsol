//! Interleaved Reed-Solomon encoding over K (Cantor basis) and stratified Merkle commitment.
use crate::field::*; use crate::hash::*;
use rayon::prelude::*;
use crate::arch::*;

/// dl = sl + tw*sh ; dh = dl + sh, over n words
#[inline(always)]
unsafe fn bfly(dl: *mut u64, dh: *mut u64, sl: *const u64, sh: *const u64, n: usize, tw: u64) {
    let t = _mm_cvtsi64_si128(tw as i64); let mut i = 0;
    #[cfg(target_feature = "vpclmulqdq")] { let t = _mm512_set1_epi64(tw as i64); while i + 8 <= n { let h = _mm512_loadu_si512(sh.add(i) as _); let r = mul8(h, t, _mm512_loadu_si512(sl.add(i) as _));
        _mm512_storeu_si512(dl.add(i) as _, r); _mm512_storeu_si512(dh.add(i) as _, _mm512_xor_si512(r, h)); i += 8; } }
    while i + 4 <= n { let r = _mm256_xor_si256(mul4(sh.add(i), t), _mm256_loadu_si256(sl.add(i) as *const _)); let s = _mm256_xor_si256(r, _mm256_loadu_si256(sh.add(i) as *const _));
        _mm256_storeu_si256(dl.add(i) as *mut _, r); _mm256_storeu_si256(dh.add(i) as *mut _, s); i += 4; }
    while i < n { let h = *sh.add(i); let r = *sl.add(i) ^ kmul(h, tw); *dl.add(i) = r; *dh.add(i) = r ^ h; i += 1; }
}
/// l + h t
#[cfg(target_feature = "vpclmulqdq")] #[inline(always)]
unsafe fn mul8(h: V, t: V, l: V) -> V { let (a, b) = (_mm512_clmulepi64_epi128::<0>(h, t), _mm512_clmulepi64_epi128::<1>(h, t)); let (lo, hi) = (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
    let u = _mm512_ternarylogic_epi64::<0x96>(hi, _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi)); let v = _mm512_xor_si512(u, _mm512_add_epi64(u, u)); _mm512_ternarylogic_epi64::<0x96>(_mm512_xor_si512(l, lo), v, _mm512_slli_epi64::<3>(v)) }
#[inline(always)]
unsafe fn mul4(p: *const u64, t: __m128i) -> __m256i {
    let (x0, x1) = (_mm_loadu_si128(p as *const __m128i), _mm_loadu_si128(p.add(2) as *const __m128i));
    let a = _mm256_set_m128i(_mm_clmulepi64_si128::<0>(x1, t), _mm_clmulepi64_si128::<0>(x0, t)); let b = _mm256_set_m128i(_mm_clmulepi64_si128::<1>(x1, t), _mm_clmulepi64_si128::<1>(x0, t));
    let (lo, hi) = (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b));
    let h = _mm256_ternarylogic_epi64::<0x96>(hi, _mm256_srli_epi64::<61>(hi), _mm256_srli_epi64::<60>(hi));
    _mm256_ternarylogic_epi64::<0x96>(_mm256_ternarylogic_epi64::<0x96>(lo, h, _mm256_add_epi64(h, h)), _mm256_slli_epi64::<3>(h), _mm256_slli_epi64::<4>(h))
}
/// Evaluate on points [x0, x0 + 2^m), skipping blocks at or beyond lim; tw = omega(x0 >> (m-1)) by table lookup.
pub unsafe fn ntt(dst: *mut u64, src: *const u64, w: usize, m: usize, x0: u64, lim: u64, nz: usize) {
    if m == 0 { if dst as *const u64 != src { std::ptr::copy_nonoverlapping(src, dst, w << m); } return; }
    let h = w << (m - 1);
    let (n2, n1) = (nz.saturating_sub(h), nz.min(h)); // only the first nz words are nonzero (and readable)
    bfly(dst, dst.add(h), src, src.add(h), n2, omega_fast(x0 >> (m - 1)));
    if n2 < n1 { std::ptr::copy_nonoverlapping(src.add(n2), dst.add(h + n2), n1 - n2); if dst as *const u64 != src { std::ptr::copy_nonoverlapping(src.add(n2), dst.add(n2), n1 - n2); } }
    if m == 1 { return; }
    let x1 = x0 + (1 << (m - 1));
    if h >= 1 << 19 && x1 < lim { let (a, b) = (dst as usize, dst.add(h) as usize); rayon::join(|| ntt(a as _, a as _, w, m - 1, x0, lim, n1), || ntt(b as _, b as _, w, m - 1, x1, lim, n1)); return; }
    ntt(dst, dst, w, m - 1, x0, lim, n1); if x1 < lim { ntt(dst.add(h), dst.add(h), w, m - 1, x1, lim, n1); }
}
#[inline(always)]
pub fn omega_fast(x: u64) -> u64 { static T: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    let t = T.get_or_init(|| (0..3 * 1024u64).map(|i| omega((i & 1023) << (10 * (i >> 10)))).collect());
    t[x as usize & 1023] ^ t[1024 + (x as usize >> 10 & 1023)] ^ t[2048 + (x as usize >> 20 & 1023)] }
/// prod_b s_b(x)^(p_b) for p < 2^m
pub fn tensor(x: u64, m: usize) -> Vec<u64> { let mut t = vec![1u64; 1 << m];
    for b in 0..m { let s = omega(x >> b); if b < 2 { for i in 0..1 << b { t[i + (1 << b)] = kmul(t[i], s); } } else { unsafe { let (s, p) = (_mm_cvtsi64_si128(s as i64), t.as_mut_ptr());
        for i in (0..1 << b).step_by(4) { _mm256_storeu_si256(p.add(i + (1 << b)) as *mut _, mul4(p.add(i), s)); } } } } t }

/// Leaf format: w data words, plain or with ns coset words s (hashed string s | data + T s); the chain starts from the tree key.
#[derive(Clone, Copy)] pub struct Fmt { pub level: u64, pub w: usize, pub ns: usize, pub sid: u64, /** the tree key, if it is not that of sid */ pub mk: Option<Dg> }
impl Fmt { pub fn total(&self) -> usize { self.w + self.ns }
    pub fn blocks(&self) -> usize { self.total() / 8 + 1 } /* data, then the word (tree, index) */ pub fn key(&self) -> Dg { self.mk.unwrap_or_else(|| keys(tweak(T_TR, GEN, 0, self.sid))[0]) } }
/// The hashed string of a level-0 leaf; T[q][k] = a[q + k].
#[inline(always)] pub unsafe fn dress(f: Fmt, a: &[u64], s: &[u64; 8], data: *const u64, o: *mut u64) { let n = f.ns; std::ptr::copy_nonoverlapping(s.as_ptr(), o, n);
    if f.ns == 0 { std::ptr::copy_nonoverlapping(data, o.add(n), f.w); return; }
    #[cfg(target_feature = "vpclmulqdq")] if f.ns == 8 { for q in (0..f.w).step_by(8) { let mk = if f.w - q >= 8 { 0xff } else { (1u8 << (f.w - q)) - 1 }; let (mut x, mut y) = (_mm512_setzero_si512(), _mm512_setzero_si512());
        for k in (0..8).step_by(2) { let (h, g, t) = (_mm512_maskz_loadu_epi64(mk, a.as_ptr().add(q + k) as _), _mm512_maskz_loadu_epi64(mk, a.as_ptr().add(q + k + 1) as _), _mm512_broadcast_i32x4(_mm_loadu_si128(s.as_ptr().add(k) as _)));
            x = _mm512_ternarylogic_epi64::<0x96>(x, _mm512_clmulepi64_epi128::<0>(h, t), _mm512_clmulepi64_epi128::<0x10>(g, t)); y = _mm512_ternarylogic_epi64::<0x96>(y, _mm512_clmulepi64_epi128::<1>(h, t), _mm512_clmulepi64_epi128::<0x11>(g, t)); }
        let (lo, hi) = (_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y)); let u = _mm512_ternarylogic_epi64::<0x96>(hi, _mm512_srli_epi64::<63>(hi), _mm512_xor_si512(_mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi))); let v = _mm512_xor_si512(u, _mm512_add_epi64(u, u));
        _mm512_mask_storeu_epi64(o.add(n + q) as _, mk, _mm512_ternarylogic_epi64::<0x96>(_mm512_xor_si512(_mm512_maskz_loadu_epi64(mk, data.add(q) as _), lo), v, _mm512_slli_epi64::<3>(v))); } return; }
    let mut s = *s; for k in f.ns..8 { s[k] = 0; } let sv: [__m128i; 4] = std::mem::transmute(s);
    for q in 0..f.w { let mut u = _mm_setzero_si128(); for k in 0..4 { let x = _mm_loadu_si128(a.as_ptr().add(q + 2 * k) as *const _); u = _mm_ternarylogic_epi64::<0x96>(u, _mm_clmulepi64_si128::<0>(x, sv[k]), _mm_clmulepi64_si128::<0x11>(x, sv[k])); }
        *o.add(n + q) = *data.add(q) ^ kred(u); } }
/// Coefficients from the values on points x0..x0+len.
pub fn intt(v: &mut [u64], x0: u64) { let h = v.len() / 2; if h == 0 { return; } let (a, b) = v.split_at_mut(h); intt(a, x0); intt(b, x0 + h as u64); let t = omega_fast(x0 / h as u64);
    for (x, y) in a.iter_mut().zip(b) { *y ^= *x; *x ^= kmul(*y, t); } }
/// Values of w interleaved polynomials on the first 2^m points.
pub fn evals(msg: &[u64], w: usize, m: usize) -> Vec<u64> { let mut v = msg[..msg.len().min(w << m) / w * w].to_vec(); v.resize(w << m, 0); unsafe { ntt(v.as_mut_ptr(), v.as_ptr(), w, m, 0, 1 << m, w << m); } v }
pub struct Commit { pub root: Dg, pub tr: Vec<Vec<Vec<Dg>>>, pub d: usize, pub kept: Vec<Vec<u64>>, /** then tr starts at height 6 */ pub tuned: Option<crate::tuned::Kept> }
pub fn salts(seed: &Dg, x: u64) -> [u64; 8] { unsafe { let (a, b) = tw16(tweak(T_PRG, 0, 0, x)); let r = compress16(&bcast(seed), &fill(), a, b);
    let v: [u32; 16] = std::array::from_fn(|i| _mm512_cvtsi512_si32(r[i]) as u32); std::mem::transmute(v) } }
pub(crate) unsafe fn put16(o: &[V; 16], dst: *mut Dg) { let ix = _mm512_setr_epi32(0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120);
    for i in 0..8 { _mm512_i32scatter_epi32::<4>((dst as *mut i32).add(i) as *mut _, ix, o[i]); } }
unsafe fn leaves(buf: *const u64, f: Fmt, a: &[u64], seed: &Dg, tape: &[u64], x0: u64, out: &mut [Dg]) { if f.keyed() { return crate::keyed::leaves(buf, f, a, seed, tape, x0, out); }
    let z = _mm512_setzero_si512(); let sk = bcast(seed); let tw = f.total(); let kk = bcast(&kx(&f.key(), 0)); let mut tmp = vec![0u64; 16 * tw + 16];
    for p in (0..out.len()).step_by(16) { let x = x0 + p as u64; let mut src = buf.add(p * f.w);
        if tw > f.w { let (l, h) = tw16(tweak(T_PRG, 0, 0, x)); let mut s: [V; 16]; if !tape.is_empty() { s = std::array::from_fn(|l| _mm512_loadu_si512(tape[8 * (x as usize + l)..][..8].as_ptr() as *const _)); } else { s = compress16(&sk, &fill(), l, h); transpose16(&mut s); }
            for l in 0..16 { dress(f, a, &std::mem::transmute(s[l]), src.add(l * f.w), tmp.as_mut_ptr().add(l * tw)); } src = tmp.as_ptr(); }
        if f.sponge() { crate::sponge::leaves(src, f, x, &mut out[p..p + 16]); continue; }
        let ld = |o: usize, n: usize| { let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
            let mut m: [V; 16] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, src.add(l * tw + o) as *const i64)); transpose16(&mut m); m };
        let mut st: [V; 16] = std::array::from_fn(|i| kk[i % 8]);
        for c in 0..f.blocks() { let mut m = ld(8 * c, tw - 8 * c); if c == tw / 8 { (m[tw % 8 * 2], m[tw % 8 * 2 + 1]) = tw16(f.level << 40 | x); } st = compress16l(&std::array::from_fn(|i| st[i]), &m, z, z, lfk(c, tw + 1)); }
        put16(&st, out.as_mut_ptr().add(p)); }
}
/// out[i] = keyed_hash(k, c[2i] || c[2i+1])
fn nodes(k: &Dg, c: &[Dg], out: &mut [Dg]) {
    if out.len() < 16 { for i in 0..out.len() { out[i] = h3(0, k, &c[2 * i], &c[2 * i + 1]); } return; }
    unsafe { let (k, z) = (bcast(k), _mm512_setzero_si512()); for p in (0..out.len()).step_by(16) { let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512(c.as_ptr().add(2 * (p + l)) as *const _)); transpose16(&mut m);
        put16(&compress16(&k, &m, z, z), out.as_mut_ptr().add(p)); } }
}
/// the tree of stratum j
pub fn tree_at(l0: Vec<Dg>, f: Fmt, d: usize, j: u64) -> Vec<Vec<Dg>> { if f.sponge() { crate::sponge::tree(l0, f, d, j) } else if f.keyed() { crate::keyed::tree(l0, f, d, j, 0) } else { tree(l0, f, d) } }
pub fn tree(l0: Vec<Dg>, f: Fmt, d: usize) -> Vec<Vec<Dg>> { tree_from(l0, f, d, 0) }
/// the levels from height h on
pub fn tree_from(l0: Vec<Dg>, f: Fmt, d: usize, h: usize) -> Vec<Vec<Dg>> { let mut lv = vec![l0]; let k = f.key();
    for r in (1..d - h).rev() { let mut up = zeroed(1 << r); nodes(&kx(&k, d - r), lv.last().unwrap(), &mut up); lv.push(up); } lv }
/// msg: 2^m positions of f.w words (plus 8 words of slack). Domain: t strata of 2^d points.
pub fn commit(msg: &[u64], f: Fmt, m: usize, d: usize, t: usize, a: &[u64], seed: &Dg, tape: &[u64]) -> Commit {
    assert!(d >= 4 && msg.len() >= f.w + 8); let nz = (msg.len() - 8).min(f.w << m); 
    #[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))] if crate::tuned::on() && crate::tuned::commit::fits(f, m, d, t) { return crate::tuned::commit::commit(msg, nz / f.w, f, d, t, a, seed, tape); }
    let u = m.max(d); let lim = (t as u64) << d; let units = (lim as usize + (1 << u) - 1) >> u;
    let tw = if m >= 3 && lim <= 1 << 24 && crate::wide::have() { crate::wide::tower(msg) } else { vec![] };
    let keep = m >= d + 3; // high-rate codewords are kept for opening, low-rate ones are re-evaluated
    let (tr, kept): (Vec<_>, Vec<_>) = (0..units).into_par_iter().map_init(|| zeroed::<u64>((f.w << m.max(4)) + 16), |buf, un| unsafe {
        let x0 = (un as u64) << u; let n = ((lim - x0) as usize).min(1 << u); let mut l0: Vec<Dg> = zeroed(n); let ch = m.max(4);
        for c in (0..n).step_by(1 << ch) { for s in (0..1 << ch).step_by(1 << m) { let (p, x) = (buf.as_mut_ptr().add(s * f.w), x0 + (c + s) as u64); if tw.is_empty() { ntt(p, msg.as_ptr(), f.w, m, x, lim, nz) } else { crate::wide::ntt(p as _, tw.as_ptr() as _, f.w, m, x, lim, nz) } }
            let e = n.min(c + (1 << ch)); let p = buf.as_ptr() as usize; l0[c..e].par_chunks_mut(4096).enumerate().for_each(|(i, o)| leaves((p as *const u64).add(4096 * i * f.w), f, a, seed, tape, x0 + (c + 4096 * i) as u64, o)); }
        (if n == 1 << d { vec![tree_at(l0, f, d, x0 >> d)] } else { l0.par_chunks(1 << d).enumerate().map(|(i, c)| tree_at(c.to_vec(), f, d, (x0 >> d) + i as u64)).collect::<Vec<_>>() },
         if keep { let l = buf.len(); std::mem::replace(buf, zeroed(l)) } else { vec![] })
    }).unzip(); finish(tr.into_iter().flatten().collect(), f, d, kept) }
pub fn finish(tr: Vec<Vec<Vec<Dg>>>, f: Fmt, d: usize, kept: Vec<Vec<u64>>) -> Commit { if f.sponge() { return Commit { root: crate::sponge::root(&tr, f), tr, d, kept, tuned: None }; } if f.keyed() { return Commit { root: crate::keyed::root(&tr, f), tr, d, kept, tuned: None }; }
    // a top node is not hashed on its own: its two children go straight into the root hash
    let root = kh(&kx(&f.key(), 31), &tr.iter().flat_map(|x| x.last().unwrap().concat()).collect::<Vec<_>>());
    Commit { root, tr, d, kept, tuned: None }
}
impl Commit { pub fn path(&self, j: usize, mut x: usize, out: &mut Vec<u64>) { let lv = &self.tr[j]; if self.tuned.is_none() && lv[0].len() == 4 * lv[1].len() { return crate::sponge::path(lv, x, out); } let mut r = self.d; let mut i = 0;
    if self.tuned.is_none() && lv.len() < self.d { return crate::keyed::path(lv, self.d, x, out); }
    if self.tuned.as_ref().is_some_and(|k| k.ternary(j << self.d | x, out)) { return crate::keyed::path(lv, self.d - 6, x >> 6, out); }
    if let Some(k) = &self.tuned { for h in 0..6 { out.extend(k.node(h, (j << self.d | x) ^ 1 << h)); } x >>= 6; r -= 6; }
    while r > 0 { r -= 1; out.extend(lv[i][x ^ 1]); x >>= 1; i += 1; } } }
pub fn open_columns(c: &Commit, msg: &[u64], w: usize, m: usize, xs: &[u64], dim: usize) -> Vec<Vec<u64>> { if let Some(k) = &c.tuned { return k.columns(xs); }
    if m >= c.d + 3 { return xs.iter().map(|&x| c.kept[x as usize >> m][(x as usize & ((1 << m) - 1)) * w..][..w].to_vec()).collect(); }
    let tn: Vec<Vec<u64>> = xs.par_iter().map(|&x| tensor(x, m)).collect(); columns(msg, w, &tn.iter().map(|t| &t[..]).collect::<Vec<_>>(), dim) }
/// sum_j g[j] * tensor(xs[j], m), sharing the top layers of a coset by transposed butterflies
pub fn weights(xs: &[u64], g: &[F], m: usize, d: usize) -> Vec<F> { let d = d.min(m);
    fn rec(xs: &[u64], g: &[F], m: usize, d: usize, o: &mut [F]) { if xs.is_empty() { return; }
        if m == d { for (e, k) in o.iter_mut().zip(tensor(xs[0], d)) { *e = g[0].mulk(k); } return; }
        let n = xs.len().min(1 << (m - 1 - d)); let (a, b) = o.split_at_mut(1 << (m - 1)); rayon::join(|| rec(&xs[..n], g, m - 1, d, a), || rec(&xs[n..], &g[n..], m - 1, d, b));
        let t = omega(xs[0] >> m << 1); for (x, y) in a.iter_mut().zip(b) { *x += *y; *y += x.mulk(t); } }
    xs.par_chunks(1 << (m - d)).zip(g.par_chunks(1 << (m - d))).map(|(x, g)| { let mut o = vec![F::ZERO; 1 << m]; rec(x, g, m, d, &mut o); o }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x += y; } a }).unwrap() }
/// The codeword columns at the points whose tensors are tn (cache-blocked over positions).
pub fn columns(msg: &[u64], w: usize, tn: &[&[u64]], dim: usize) -> Vec<Vec<u64>> { let ch = tn[0].len().min(64); let n = (dim + ch - 1) / ch * ch; let w8 = (w + 7) & !7;
    let acc = (0..n / ch).into_par_iter().fold(|| vec![0u128; tn.len() * w8], |mut acc, k| unsafe {
        for c in (0..w).step_by(8) { for (j, tj) in tn.iter().enumerate() { let o = acc.as_mut_ptr().add(j * w8 + c) as *mut __m128i; let mut a: [__m128i; 8] = std::array::from_fn(|i| _mm_loadu_si128(o.add(i)));
            for p in k * ch..(k + 1) * ch { let t = _mm_cvtsi64_si128(*tj.get_unchecked(p) as i64); let q = msg.as_ptr().add(p * w + c);
                for i in 0..4 { let x = _mm_loadu_si128(q.add(2 * i) as *const __m128i);
                    a[2 * i] = _mm_xor_si128(a[2 * i], _mm_clmulepi64_si128::<0>(x, t)); a[2 * i + 1] = _mm_xor_si128(a[2 * i + 1], _mm_clmulepi64_si128::<1>(x, t)); } }
            for i in 0..8 { _mm_storeu_si128(o.add(i), a[i]); } } } acc }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x ^= y; } a }).unwrap();
    acc.chunks(w8).map(|c| c[..w].iter().map(|&x| kred(unsafe { std::mem::transmute(x) })).collect()).collect() }
