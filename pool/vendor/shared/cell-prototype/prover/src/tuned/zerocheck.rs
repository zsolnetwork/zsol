//! The trace, the skip round and the first six rounds of the zerocheck.
//!
//! A *group* is 64 words of Az and of Bz in one block, with word index j0..j5. It is kept as eight byte planes each,
//! where word l of a plane is j0 j1 j2 and byte h of that word is j3 j4 j5. The fixed challenges weight word j by X^j.
//! Nothing of the size of the whole table is written in the large field: rounds 0 and 1 come from one pass that
//! evaluates a 3 x 3 grid, and a second pass maps the bits straight to the twice-folded values.
use super::{linear::matrices, tower::*, vector::fma_k};
use crate::block::*;
use crate::fast::{F8, W8};
use crate::field::*;
use crate::hash::*;
use crate::prove::T3;
use crate::verify::dot_w;
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::ops::Range;
use std::sync::OnceLock;

type T8 = [F8; 3];
/// Groups of n entries in registers; the lanes are groups with weights e. In round b, entries a and c of index i carry
/// the factor X^((i >> 1) << (b + 1)), the weight of their pair.
#[derive(Default)]
struct Column {
    v: Vec<T8>,
    e: Vec<F8>,
}
pub struct Zero {
    planes: Vec<V>,
    /// the first block that is not a mask, rounded down to 16, and the end of the blocks
    first: usize,
    end: usize,
    lz: Vec<F>,
    e: Vec<F>,
    grid: [F; 8],
    xs: Vec<F>,
    half: Vec<T8>,
    next: [F; 2],
    main: Column,
    dot: Column,
    rows: usize,
}
unsafe impl Send for Zero {}
unsafe impl Sync for Zero {}

#[derive(Clone, Copy)]
struct Ptr<T>(*mut T);
unsafe impl<T> Send for Ptr<T> {}
unsafe impl<T> Sync for Ptr<T> {}
impl<T> Ptr<T> {
    fn at(self, i: usize) -> *mut T {
        unsafe { self.0.add(i) }
    }
}

/// 64 words to planes
#[inline(always)]
unsafe fn planes_of(w: *const u64, out: *mut V) {
    let mut a: [V; 8] = std::array::from_fn(|k| bytes8(_mm512_loadu_si512(w.add(8 * k) as _)));
    transpose8(&mut a);
    for g in 0..8 {
        *out.add(g) = bytes8(a[g]);
    }
}

/// `block::trace` on 16 blocks. Blocks with keep(l) false are left alone. ab receives Az and Bz, block by block.
unsafe fn trace16(w: *mut u64, st: usize, keep: impl Fn(usize) -> bool, t: &mut [V], ab: &mut [u64]) {
    let load = |j: usize| {
        let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512(w.add(l * st + j) as _));
        transpose16(&mut m);
        m
    };
    let (head, m, key) = (load(160), load(J_M), load(J_K));
    let (zz, rest) = t.split_at_mut(336);
    let (aa, bb) = rest.split_at_mut(336);
    let s1 = |x: u32| _mm512_set1_epi32(x as i32);
    let one = _mm512_srai_epi32::<31>(_mm512_slli_epi32::<7>(head[15]));
    let mut v: [V; 16] = std::array::from_fn(|i| match i {
        0..=7 => key[i],
        8..=11 => _mm512_and_si512(s1(IV[i - 8]), one),
        12 | 13 => head[i],
        _ => _mm512_and_si512(head[i], s1(255)),
    });
    let low = s1(0x7fff_ffff);
    let xand = |a: V, b: V| _mm512_ternarylogic_epi32::<0x28>(a, b, low);
    let mut q = 0;
    macro_rules! half { ($r:expr, $g:expr, $h:expr, $r1:expr, $r2:expr) => {{
        let [ia, ib, ic, id] = GI[$g];
        let mm = m[SCHED[$r][2 * $g + $h]];
        let mj = _mm512_ternarylogic_epi32::<0xe8>(v[ia], v[ib], mm);
        (aa[q], bb[q], zz[zq(q)]) = (x2(v[ia], mm), x2(v[ib], mm), mj);
        let (s, y) = (x3(v[ia], v[ib], mm), _mm512_add_epi32(mj, mj));
        let o = _mm512_add_epi32(s, y);
        (aa[q + 1], bb[q + 1], zz[zq(q + 1)]) = (xand(o, y), xand(o, s), o);
        v[ia] = o;
        v[id] = _mm512_ror_epi32::<$r1>(x2(v[id], o));
        let o = _mm512_add_epi32(v[ic], v[id]);
        (aa[q + 2], bb[q + 2]) = (xand(o, v[id]), xand(o, v[ic]));
        if !gone(q + 2) { zz[zq(q + 2)] = o; }
        v[ic] = o;
        v[ib] = _mm512_ror_epi32::<$r2>(x2(v[ib], o));
        q += 3;
    }} }
    macro_rules! g { ($r:expr, $($g:expr),*) => { $(half!($r, $g, 0, 16, 12); half!($r, $g, 1, 8, 7);)* } }
    for r in 0..7 {
        g!(r, 0, 1, 2, 3, 4, 5, 6, 7);
    }
    for c in 0..21 {
        let (mut z, mut a, mut b): ([V; 16], [V; 16], [V; 16]) = (zz[16 * c..][..16].try_into().unwrap(), aa[16 * c..][..16].try_into().unwrap(), bb[16 * c..][..16].try_into().unwrap());
        transpose16(&mut z);
        transpose16(&mut a);
        transpose16(&mut b);
        for l in 0..16 {
            if keep(l) {
                _mm512_mask_storeu_epi64(w.add(l * st + 8 * c) as _, if c == 20 { 0x3f } else { 0xff }, z[l]);
            }
            _mm512_storeu_si512(ab.as_mut_ptr().add(2 * RW * l + 8 * c) as _, a[l]);
            _mm512_storeu_si512(ab.as_mut_ptr().add(2 * RW * l + RW + 8 * c) as _, b[l]);
        }
    }
    let mut out: [V; 16] = std::array::from_fn(|i| if i < 8 { x2(v[i], v[i + 8]) } else { v[i] });
    transpose16(&mut out);
    for l in (0..16).filter(|&l| keep(l)) {
        let z = std::slice::from_raw_parts_mut(w.add(l * st), J_AUX);
        let (a, b) = ab[2 * RW * l..][..2 * RW].split_at_mut(RW);
        let o: [u64; 8] = std::mem::transmute(out[l]);
        z[J_OUT..J_OUT + 4].copy_from_slice(&o[..4]);
        a[168..].fill(0);
        b[168..].fill(0);
        let bit = |i: usize| 0u64.wrapping_sub(z[J_LF] >> i & 1);
        for i in 0..12 {
            (a[168 + i], b[168 + i]) = (bit(CTL + 1 + i / 2), z[J_CUR + i % 4] ^ z[child(i / 4) + i % 4]);
        }
        for i in 0..4 {
            (a[187 + i], b[187 + i]) = (bit(63), z[J_CUR + i] ^ z[J_K + i] ^ o[4 + i]);
        }
        let (x, y) = (z[J_X], z[J_Y]);
        let s = x as u128 + y as u128 + (z[J_CO] >> 1 & 1) as u128;
        let c = s as u64 ^ x ^ y;
        (z[J_C], z[J_CO], z[J_AND]) = (c, z[J_CO] & 2 | (s >> 64) as u64, x & y);
        (a[184], b[184], a[186], b[186]) = (x ^ c, y ^ c, x, y);
    }
}

/// The matrix that sends input bit k to the byte im(k).
fn matrix(im: impl Fn(usize) -> u8) -> u64 {
    (0..64).fold(0, |m, n| m | ((im(n % 8) >> (n / 8) & 1) as u64) << (8 * (7 - n / 8) + n % 8))
}
/// The extension from the 64 points of D to the coset 64 + D sends byte g of a word to point 8 h + s by a matrix
/// M_s[h ^ g]. For a matrix [A B; B A], A x + B y = P + (A + B) y and B x + A y = P + (A + B) x with P = A (x + y), so three
/// levels take 27 products with the eight sums of M_s over subcubes that are listed here.
fn extension(co: impl Fn(usize) -> u8) -> [[u64; 8]; 8] {
    std::array::from_fn(|s| std::array::from_fn(|t| (0..8).filter(|u| u & !t == 0).fold(0, |m, u| m ^ matrix(|k| co(8 * u + (s ^ k))))))
}
#[inline(always)]
unsafe fn aff(x: V, m: u64) -> V {
    _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_set1_epi64(m as i64))
}
/// The 27 sums of input planes: index a + 3 b + 9 c, where a digit is 0 or 1 for a half and 2 for the sum of both.
#[inline(always)]
unsafe fn sums(x: &[V; 8], o: &mut [V; 27]) {
    for i in 0..8 {
        o[(i & 1) + 3 * (i >> 1 & 1) + 9 * (i >> 2)] = x[i];
    }
    for (s, list) in [(9, &[0, 1, 3, 4][..]), (3, &[0, 1, 9, 10, 18, 19]), (1, &[0, 3, 6, 9, 12, 15, 18, 21, 24])] {
        for &i in list {
            o[i + 2 * s] = x2(o[i], o[i + s]);
        }
    }
}
#[inline(always)]
unsafe fn extend(x: &[V; 27], m: &[u64; 8]) -> [V; 8] {
    let two = |i: usize, t: usize| [aff(x[i + 2], m[t]), aff(x[i + 1], m[t + 1]), aff(x[i], m[t + 1])];
    let four = |i: usize, t: usize| {
        let (p, q0, q1) = (two(i + 6, t), two(i + 3, t + 2), two(i, t + 2));
        let (p0, p1) = (x2(p[0], p[1]), x2(p[0], p[2]));
        [x3(p0, q0[0], q0[1]), x3(p1, q0[0], q0[2]), x3(p0, q1[0], q1[1]), x3(p1, q1[0], q1[2])]
    };
    let (p, q0, q1) = (four(18, 0), four(9, 4), four(0, 4));
    std::array::from_fn(|i| x2(p[i % 4], if i < 4 { q0[i] } else { q1[i - 4] }))
}
/// Word p of the result collects bit p of the 64 bytes.
#[inline(always)]
unsafe fn bits(x: V) -> V {
    bytes8(_mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x8040201008040201u64 as i64), x))
}
#[inline(always)]
unsafe fn cl<const M: i32>(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<M>(a, b)
}

/// Matrices of the map from bits to field elements, [input plane][output byte], with a factor for each word of a plane.
unsafe fn maps(lz: &[F], factor: &[F; 8]) -> Vec<V> {
    let mut o = vec![byte(0); 192];
    let p = o.as_mut_ptr() as *mut u64;
    for (l, f) in factor.iter().enumerate() {
        for g in 0..8 {
            let t: [u64; 24] = std::mem::transmute(matrices(F8::pack(&lz[8 * g..8 * g + 8])[0].mul(F8::all(f))));
            for k in 0..24 {
                *p.add(8 * (24 * g + k) + l) = t[k];
            }
        }
    }
    o
}
#[inline(always)]
unsafe fn reverse(x: V) -> V {
    _mm512_shuffle_epi8(x, _mm512_set4_epi32(0x08090a0b, 0x0c0d0e0f, 0x00010203, 0x04050607))
}
#[inline(always)]
unsafe fn limb_planes(x: &[V; 8], m: *const V, limb: usize) -> [V; 8] {
    std::array::from_fn(|k| {
        let f = |g: usize| _mm512_gf2p8affine_epi64_epi8::<0>(x[g], *m.add(24 * g + 8 * limb + k));
        x3(x3(f(0), f(1), f(2)), x3(f(3), f(4), f(5)), x2(f(6), f(7)))
    })
}
/// The images of the 64 words: register j0 j1 j2, lane j3 j4 j5.
#[inline(never)]
unsafe fn image(x: &[V; 8], m: *const V, o: &mut [F8; 8]) {
    for limb in 0..3 {
        let mut p = limb_planes(x, m, limb);
        transpose8(&mut p);
        for i in 0..8 {
            o[i].0[limb] = bytes8(p[i]);
        }
    }
}
/// The same, summed over j0 and j1.
#[inline(never)]
unsafe fn image_sum(x: &[V; 8], m: *const V) -> [F8; 2] {
    let mut o = [F8::zero(); 2];
    for limb in 0..3 {
        let p = limb_planes(x, m, limb);
        let a: [V; 4] = std::array::from_fn(|i| x2(_mm512_unpacklo_epi64(p[2 * i], p[2 * i + 1]), _mm512_unpackhi_epi64(p[2 * i], p[2 * i + 1])));
        let b: [V; 2] = std::array::from_fn(|i| x2(_mm512_shuffle_i64x2::<0x88>(a[2 * i], a[2 * i + 1]), _mm512_shuffle_i64x2::<0xdd>(a[2 * i], a[2 * i + 1])));
        o[0].0[limb] = bytes8(_mm512_shuffle_i64x2::<0x88>(b[0], b[1]));
        o[1].0[limb] = bytes8(_mm512_shuffle_i64x2::<0xdd>(b[0], b[1]));
    }
    o
}
/// sum over the lanes l of X^(8 l) w[l]
fn lanes_sum(w: W8) -> F {
    w.red().un().iter().enumerate().fold(F::ZERO, |s, (l, x)| s + x.mulk(1 << (8 * l)))
}
fn add_w<const N: usize>(mut a: [W8; N], b: [W8; N]) -> [W8; N] {
    for (x, y) in a.iter_mut().zip(b) {
        for i in 0..6 {
            x.0[i] = unsafe { x2(x.0[i], y.0[i]) };
        }
    }
    a
}
/// The message sums of one pair.
#[inline(always)]
fn pair(p: &T8, q: &T8, s: &mut W8, t: &mut W8, c: &mut F8) {
    s.fma(p[0], p[1]);
    t.fma(p[0].add(q[0]), p[1].add(q[1]));
    *c = c.add(p[2]);
}
/// Fold a pair at x; a and c are also multiplied by k, and kx = k x.
#[inline(always)]
unsafe fn fold_scaled(p: &T8, q: &T8, x: F8, k: V, kx: F8) -> T8 {
    let f = |i: usize| {
        let mut w = W8::zero();
        w.fma(p[i].add(q[i]), kx);
        fma_k(&mut w, p[i], k);
        w.red()
    };
    [f(0), p[1].add(p[1].add(q[1]).mul(x)), f(2)]
}
#[inline(always)]
fn fold_plain(p: &T8, q: &T8, x: F8) -> T8 {
    std::array::from_fn(|i| p[i].add(p[i].add(q[i]).mul(x)))
}
#[inline(always)]
fn message(g: &[T8], e: F8, o: &mut [W8; 2]) {
    let (mut s, mut t, mut c) = (W8::zero(), W8::zero(), F8::zero());
    for p in g.chunks_exact(2) {
        pair(&p[0], &p[1], &mut s, &mut t, &mut c);
    }
    o[0].fma(s.red().add(c), e);
    o[1].fma(t.red(), e);
}
impl Column {
    fn message(&self) -> [F; 2] {
        let n = self.v.len() / self.e.len().max(1);
        let w = self.v.par_chunks(n.max(1)).zip(&self.e).with_min_len(64).fold(|| [W8::zero(); 2], |mut o, (g, e)| { message(g, *e, &mut o); o });
        w.reduce(|| [W8::zero(); 2], add_w).map(|w| w.sum())
    }
    fn fold(&mut self, b: usize, x: F) {
        let k = if b < 5 { kinv(1 << (2 << b)) } else { 1 };
        let (x8, kx) = (F8::all(&x), F8::all(&x.mulk(k)));
        self.v = self.v.par_chunks(2).with_min_len(64).enumerate().map(|(i, p)| unsafe {
            if b < 5 && i & 1 == 1 { fold_scaled(&p[0], &p[1], x8, _mm512_set1_epi64(k as i64), kx) } else { fold_plain(&p[0], &p[1], x8) }
        }).collect();
    }
}

impl Zero {
    /// Fill the derived words of the blocks from zb on, except those of a region, whose rows are given.
    pub fn trace(kind: &Kind, w: &mut [u64], st: usize, used: usize, zb: usize, region: &Range<usize>, rows: &[(u64, u64)]) -> Option<Zero> {
        let (first, end) = (zb / 16 * 16, used.div_ceil(16) * 16);
        assert!(st >= kind.aux && w.len() >= end * st);
        let mut planes: Vec<V> = zeroed(48 * (end - first));
        let p = Ptr(w.as_mut_ptr());
        let scratch = || (zeroed::<V>(3 * 336), vec![0u64; 32 * RW]);
        planes.par_chunks_mut(48 * 16).enumerate().for_each_init(scratch, |(t, ab), (i, o)| unsafe {
            let b0 = first + 16 * i;
            let keep = |l: usize| b0 + l >= zb && !region.contains(&(b0 + l));
            if kind.io == J_IO {
                trace16(p.at(b0 * st), st, keep, t, ab);
            } else {
                for l in (0..16).filter(|&l| keep(l)) {
                    let (a, b) = ab[2 * RW * l..][..2 * RW].split_at_mut(RW);
                    (kind.trace)(std::slice::from_raw_parts_mut(p.at((b0 + l) * st), st), a.try_into().unwrap(), b.try_into().unwrap());
                }
            }
            for l in 0..16 {
                let ab = &mut ab[2 * RW * l..][..2 * RW];
                if !keep(l) {
                    for j in 0..RW {
                        (ab[j], ab[RW + j]) = if b0 + l < zb { (0, 0) } else { rows[(b0 + l - region.start) * RW + j] };
                    }
                }
                for q in 0..3 {
                    planes_of(ab.as_ptr().add(64 * q), o.as_mut_ptr().add(48 * l + 16 * q));
                    planes_of(ab.as_ptr().add(RW + 64 * q), o.as_mut_ptr().add(48 * l + 16 * q + 8));
                }
            }
        });
        Some(Zero { planes, first, end, lz: vec![], e: vec![], grid: [F::ZERO; 8], xs: vec![], half: vec![], next: [F::ZERO; 2], main: Column::default(), dot: Column::default(), rows: 0 })
    }

    /// Sums for the skip round: a b at the points 64 + z, and a b at the points i of D. gp is the basis of GF(2^8) and
    /// co(i) the coordinates of the Lagrange factor i.
    pub fn skip(&mut self, eh: &[F], gp: &[u64; 8], co: impl Fn(usize) -> u8) -> (Vec<F>, Vec<F>) {
        static M: OnceLock<[[u64; 8]; 8]> = OnceLock::new();
        let m = M.get_or_init(|| extension(co));
        self.e = (0..3 * (self.end - self.first)).map(|g| eh[g % 3 + 4 * (self.first + g / 3)]).collect();
        let zero = || vec![unsafe { byte(0) }; 192 + 48];
        let acc = self.planes.par_chunks(16).zip(&self.e).with_min_len(48).fold(zero, |mut acc, (p, e)| unsafe {
            let e = F8::all(e);
            let eg = e.mulk(_mm512_loadu_si512(gp.as_ptr() as _));
            let x: [V; 16] = std::array::from_fn(|i| reverse(bytes8(p[i])));
            let (mut a, mut b) = ([byte(0); 27], [byte(0); 27]);
            sums(x[..8].try_into().unwrap(), &mut a);
            sums(x[8..].try_into().unwrap(), &mut b);
            let o = acc.as_mut_ptr();
            for g in 0..8 {
                let k = bits(_mm512_and_si512(x[g], x[8 + g]));
                for l in 0..3 {
                    let o = o.add(192 + 6 * g + l);
                    *o = x2(*o, cl::<0>(k, e.0[l]));
                    *o.add(3) = x2(*o.add(3), cl::<0x11>(k, e.0[l]));
                }
            }
            for s in 0..8 {
                let (u, v) = (extend(&a, &m[s]), extend(&b, &m[s]));
                for h in 0..8 {
                    let k = bits(gm(u[h], v[h]));
                    for l in 0..3 {
                        let o = o.add(3 * (8 * h + s) + l);
                        *o = x3(*o, cl::<0>(k, eg.0[l]), cl::<0x11>(k, eg.0[l]));
                    }
                }
            }
            acc
        });
        let acc = acc.reduce(zero, |a, b| a.iter().zip(b).map(|(x, y)| unsafe { x2(*x, y) }).collect());
        let z = unsafe { byte(0) };
        (acc[..192].chunks(3).map(|c| W8([c[0], c[1], c[2], z, z, z]).sum()).collect(), acc[192..].chunks(6).flat_map(|c| W8(c.try_into().unwrap()).red().un()).collect())
    }

    /// After the skip challenge, with Lagrange values lz; rows holds the pairs of the dot lane.
    pub fn start(&mut self, lz: &[F], eh: &[F], rows: &[(F, F)]) {
        self.lz = lz.to_vec();
        let (ma, mb) = unsafe { (maps(lz, &std::array::from_fn(|l| F::k(1 << (l & 4)))), maps(lz, &[F::ONE; 8])) };
        // grid points (j0, j1): 00 01 i0 i1 10 0i 1i ii, where i is the leading coefficient
        let start = || ([W8::zero(); 8], [[F8::zero(); 8]; 3]);
        let w = self.planes.par_chunks(16).zip(&self.e).with_min_len(48).fold(start, |(mut acc, mut v), (p, e)| unsafe {
            let (x, y): (&[V; 8], &[V; 8]) = (p[..8].try_into().unwrap(), p[8..].try_into().unwrap());
            let [a, b, c] = &mut v;
            image(x, ma.as_ptr(), a);
            image(y, mb.as_ptr(), b);
            image(&std::array::from_fn(|g| _mm512_and_si512(x[g], y[g])), ma.as_ptr(), c);
            let e = F8::all(e);
            macro_rules! point { ($n:expr, $c:expr, $($i:expr),*) => {{
                let mut w = W8::zero();
                for t in [0, 4] { w.fma(F8::zero()$(.add(a[t + $i]))*, F8::zero()$(.add(b[t + $i]))*); }
                let u = w.red();
                acc[$n].fma(if $c < 4 { u.add(c[$c % 4]).add(c[4 + $c % 4]) } else { u }, e);
            }} }
            point!(0, 0, 0);
            point!(1, 2, 2);
            point!(2, 9, 0, 1);
            point!(3, 9, 2, 3);
            point!(4, 1, 1);
            point!(5, 9, 0, 2);
            point!(6, 9, 1, 3);
            point!(7, 9, 0, 1, 2, 3);
            (acc, v)
        });
        self.grid = w.map(|x| x.0).reduce(|| [W8::zero(); 8], add_w).map(lanes_sum);
        self.next = [self.grid[0] + self.grid[1].mulk(4), self.grid[2] + self.grid[3].mulk(4)];
        // the gathers read a pair as six words
        const { assert!(std::mem::offset_of!((F, F), 1) == 24 && size_of::<(F, F)>() == 48) };
        self.rows = rows.len() / 8;
        let k: [u64; 8] = std::array::from_fn(|i| kmul(dot_w(i), 1 << (16 * (i >> 1))));
        let n = self.rows;
        self.dot.e = F8::pack(&eh[..n]);
        self.dot.v = (0..n.div_ceil(8)).into_par_iter().with_min_len(16).flat_map_iter(|g| unsafe {
            let (ix, live) = (_mm512_setr_epi64(0, 48, 96, 144, 192, 240, 288, 336), ((1u32 << (n - 8 * g).min(8)) - 1) as u8);
            let mut s = W8::zero();
            let mut o: [T8; 8] = std::array::from_fn(|i| {
                let p = rows.as_ptr().add(64 * g + i) as *const u64;
                let (a, b) = (F8::gather(p, ix, live), F8::gather(p.add(3), ix, live));
                s.fma(a, b);
                [a.mulk(_mm512_set1_epi64(k[i] as i64)), b, F8::zero()]
            });
            o[0][2] = s.red().mulk(_mm512_set1_epi64(k[0] as i64));
            o
        }).collect();
    }

    /// The sums (constant, leading) of round b < 6 for the blocks and for the dot lane.
    pub fn message(&self, b: usize) -> [[F; 2]; 2] {
        [self.next, if b < 3 { [F::ZERO; 2] } else { self.dot.message() }]
    }

    pub fn fold(&mut self, b: usize, x: F) {
        self.xs.push(x);
        let g = &self.grid;
        let at = |f0: F, f1: F, lead: F| f0 + x * (f0 + f1 + lead + x * lead);
        match b {
            0 => self.next = [at(g[0], g[4], g[2]), at(g[5], g[6], g[7])],
            1 => unsafe {
                let e = eq_table(&self.xs, F::ONE);
                let m = maps(&self.lz, &std::array::from_fn(|l| e[l & 3]));
                self.half = zeroed(self.planes.len() / 8);
                let w = self.half.par_chunks_mut(2).zip(self.planes.par_chunks(16)).zip(&self.e).with_min_len(48).fold(|| [W8::zero(); 2], |mut acc, ((o, p), e)| {
                    let (x, y): (&[V; 8], &[V; 8]) = (p[..8].try_into().unwrap(), p[8..].try_into().unwrap());
                    let (a, b) = (image_sum(x, m.as_ptr()), image_sum(y, m.as_ptr()));
                    let c = image_sum(&std::array::from_fn(|g| _mm512_and_si512(x[g], y[g])), m.as_ptr());
                    (o[0], o[1]) = ([a[0], b[0], c[0]], [a[1], b[1], c[1]]);
                    message(o, F8::all(e), &mut acc);
                    acc
                });
                self.next = w.reduce(|| [W8::zero(); 2], add_w).map(lanes_sum);
                self.planes = vec![];
            },
            2 => unsafe {
                // fold, and move eight blocks into the lanes
                let k: [u64; 8] = std::array::from_fn(|l| 1 << (16 * (l >> 1)));
                let k = _mm512_loadu_si512(k.as_ptr() as _);
                let (x8, kx) = (F8::all(&x), F8::all(&x).mulk(k));
                let n = self.e.len() / 8;
                self.main.e = (0..n).flat_map(|g| F8::pack(&(0..8).map(|l| self.e[24 * (g / 3) + 3 * l + g % 3]).collect::<Vec<_>>())).collect();
                self.main.v = zeroed(8 * n);
                let half = &self.half;
                let w = self.main.v.par_chunks_mut(8).zip(&self.main.e).enumerate().with_min_len(16).fold(|| [W8::zero(); 2], |mut acc, (g, (o, e))| {
                    for l in 0..8 {
                        let i = 2 * (24 * (g / 3) + 3 * l + g % 3);
                        o[l] = fold_scaled(&half[i], &half[i + 1], x8, k, kx);
                    }
                    for i in 0..9 {
                        let mut t: [V; 8] = std::array::from_fn(|l| o[l][i / 3].0[i % 3]);
                        transpose8(&mut t);
                        for l in 0..8 {
                            o[l][i / 3].0[i % 3] = t[l];
                        }
                    }
                    message(o, *e, &mut acc);
                    acc
                });
                self.next = w.reduce(|| [W8::zero(); 2], add_w).map(|w| w.sum());
                self.half = vec![];
            },
            _ => {
                self.main.fold(b, x);
                self.dot.fold(b, x);
                if b < 5 {
                    self.next = self.main.message();
                }
            }
        }
    }

    /// After round 5: three entries for each of n blocks, and one for each row of the dot lane.
    pub fn finish(self, n: usize) -> (Vec<T3>, Vec<T3>) {
        let un = |t: &T8| -> [T3; 8] {
            let u = t.map(|x| x.un());
            std::array::from_fn(|l| [u[0][l], u[1][l], u[2][l]])
        };
        let mut v = vec![[F::ZERO; 3]; 3 * self.end];
        for (g, t) in self.main.v.iter().enumerate() {
            for (l, x) in un(t).into_iter().enumerate() {
                v[3 * (self.first + 8 * (g / 3) + l) + g % 3] = x;
            }
        }
        v.truncate(3 * n);
        (v, self.dot.v.iter().flat_map(un).take(self.rows).collect())
    }
}
