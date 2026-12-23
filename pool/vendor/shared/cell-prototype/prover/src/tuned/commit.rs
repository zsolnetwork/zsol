//! Encoding and hashing in one pass over units of 2^12 points.
//!
//! The message is kept row by row in byte planes (see `tower`), 64 positions to a register. For each unit and row, one
//! radix-8 pass reads the message, and two more finish the transform in cache. Between them the six low bits of the
//! point move from the lanes to the register index, so every butterfly is between whole registers, and the leaves end
//! up in the lanes of BLAKE3's message words with no transposition. Write x_b for bit b of a point. The lanes hold
//!
//!   x5 x4 x3 x2 x1 x0    in the message and for layers 11 to 6,
//!   x7 x8 x2 x1 x0 x6    for layers 5 to 3,
//!   x7 x8 x0 x6 x11 x10  for layers 2 and 1,
//!   x7 x8 x6 x11 x10 x9  for layer 0,
//!
//! and 16 leaves that differ in x7 x8 x10 x9 are hashed together. Siblings up to height 6 lie in the same lane.
use super::tower::*;
use crate::field::*;
use crate::hash::*;
use crate::keyed::{digits, GROUP, SEAL, T_LEAF, T_NODE};
use crate::pcs::{finish, tree_from, Commit, Fmt};
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::sync::OnceLock;

const UNIT: usize = 4096;
/// registers between the groups of 64 in a row buffer, and between rows
const HI: usize = 72;
const ROW: usize = 8 * HI;
/// registers of a unit's nodes of heights 0 to 5
const LOW: usize = 8 * (512 - 8);
/// ternary trees: where the children and the middle nodes of the two lowest pairs of layers start, in groups of 16
const CHILD: [usize; 2] = [0, 352];
const MIDDLE: [usize; 2] = [256, 384];
const LANES: [[usize; 6]; 6] = [[9, 10, 11, 6, 8, 7], [10, 11, 6, 0, 8, 7], [10, 11, 6, 0, 8, 7], [6, 0, 1, 2, 8, 7], [6, 0, 1, 2, 8, 7], [6, 0, 1, 2, 8, 7]];
const fn leaf_lane(l: usize) -> usize {
    (l >> 3 & 1) << 7 | (l >> 2 & 1) << 8 | (l >> 1 & 1) << 10 | (l & 1) << 9
}
const fn leaf_group(s: usize) -> usize {
    (s & 1) << 6 | (s >> 1) << 11
}

/// The message in planes, and the low levels of the tree in the order in which they are hashed.
pub struct Kept {
    planes: Vec<V>,
    chunks: usize,
    w: usize,
    low: Vec<V>,
    ternary: bool,
}
unsafe impl Send for Kept {}
unsafe impl Sync for Kept {}

pub fn fits(f: Fmt, m: usize, d: usize, t: usize) -> bool {
    m >= 7 && d >= 7 && t << d <= 1 << 20 && (f.ns == 0 || f.ns == 8) && f.total() < 128 && !f.sponge()
}

/// The part of layer j's twiddles that depends on the lane.
fn lane_part() -> &'static [[[u8; 64]; 8]; 6] {
    static T: OnceLock<[[[u8; 64]; 8]; 6]> = OnceLock::new();
    T.get_or_init(|| {
        std::array::from_fn(|j| {
            let e: Vec<Ent> = (0..64).map(|l| tower().omega((0..6).filter(|&b| LANES[j][b] > j).fold(0, |x, b| x | (l >> b & 1) << (LANES[j][b] - j)))).collect();
            std::array::from_fn(|k| std::array::from_fn(|l| e[l][k]))
        })
    })
}
#[inline(always)]
unsafe fn entry(j: usize, e: &Ent, k: usize) -> V {
    if j < 6 && k < 8 {
        x2(_mm512_loadu_si512(lane_part()[j][k].as_ptr() as _), byte(e[k]))
    } else {
        byte(e[k])
    }
}

/// Twiddles of three layers on eight registers: diagonal entries for each butterfly, the others for each layer.
#[derive(Clone, Copy)]
struct Radix8 {
    d: [[V; 2]; 7],
    o: [[V; 2]; 3],
}
impl Radix8 {
    /// layers j, j - 1, j - 2 of the block that starts at x
    unsafe fn new(j: usize, x: u64) -> Radix8 {
        let mut t = Radix8 { d: [[byte(0); 2]; 7], o: [[byte(0); 2]; 3] };
        for l in 0..3 {
            for i in 0..1 << l {
                let e = tower().omega((x >> (j - l)) + 2 * i as u64);
                t.d[(1 << l) - 1 + i] = [entry(j - l, &e, 0), entry(j - l, &e, 1)];
                t.o[l] = [entry(j - l, &e, 4), entry(j - l, &e, 5)];
            }
        }
        t
    }
}
/// l += t h, h += l on two planes
#[inline(always)]
unsafe fn fly<const WIDE: bool>(a: &mut [[V; 2]; 8], l: usize, h: usize, d: &[V; 2], o: &[V; 2]) {
    for p in 0..2 {
        a[l][p] = if WIDE { x3(a[l][p], gm(a[h][p], d[p]), gm(a[h][1 - p], o[p])) } else { x2(a[l][p], gm(a[h][p], d[0])) };
    }
    for p in 0..2 {
        a[h][p] = x2(a[h][p], a[l][p]);
    }
}
#[inline(always)]
unsafe fn radix8<const WIDE: bool, const LAYERS: usize>(a: &mut [[V; 2]; 8], t: &Radix8) {
    macro_rules! f { ($($l:expr, $h:expr, $d:expr, $o:expr);*) => { $(fly::<WIDE>(a, $l, $h, &t.d[$d], &t.o[$o]);)* } }
    f!(0, 4, 0, 0; 1, 5, 0, 0; 2, 6, 0, 0; 3, 7, 0, 0; 0, 2, 1, 1; 1, 3, 1, 1; 4, 6, 2, 1; 5, 7, 2, 1);
    if LAYERS == 3 {
        f!(0, 1, 3, 2; 2, 3, 4, 2; 4, 5, 5, 2; 6, 7, 6, 2);
    }
}
/// l += t h, h += l on four planes, for t in GF(2^16) or, if QUAD, in GF(2^32); d, o, q are entries 0..4, 4..8, 8..16
#[inline(always)]
unsafe fn fly4<const QUAD: bool>(l: &mut [V], h: &mut [V], d: &[V; 4], o: &[V; 4], q: &[V; 8]) {
    for p in 0..4 {
        l[p] = x3(l[p], gm(h[p], d[p]), gm(h[p ^ 1], o[p]));
        if QUAD {
            l[p] = x3(l[p], gm(h[p ^ 2], q[p]), gm(h[p ^ 3], q[4 + p]));
        }
    }
    for p in 0..4 {
        h[p] = x2(h[p], l[p]);
    }
}

/// Sum of the message's blocks with weights; chunk i of block n is chunk n * step + i of the row.
#[inline(always)]
unsafe fn gather<const WIDE: bool>(src: *const V, chunks: usize, step: usize, i: usize, p: usize, w: &[[V; 4]]) -> [V; 2] {
    if i >= chunks {
        return [byte(0); 2];
    }
    let s = src.add(8 * i + p);
    let mut a = [*s, *s.add(1)];
    let (mut n, mut c) = (1, i + step);
    while c < chunks {
        let (s, w) = (src.add(8 * c + p), w.get_unchecked(n));
        let (u, v) = (*s, *s.add(1));
        a = if WIDE { [x3(a[0], gm(u, w[0]), gm(v, w[2])), x3(a[1], gm(v, w[1]), gm(u, w[3]))] } else { [x2(a[0], gm(u, w[0])), x2(a[1], gm(v, w[0]))] };
        n += 1;
        c += step;
    }
    a
}
/// Weights of the blocks of 2^v positions at the point x.
unsafe fn weights(x: u64, v: usize, n: usize) -> Vec<[V; 4]> {
    let mut w = vec![1u64];
    while w.len() < n {
        let s = omega(x >> (v + w.len().trailing_zeros() as usize));
        for i in 0..w.len() {
            w.push(kmul(w[i], s));
        }
    }
    w.iter().map(|&w| { let e = tower().ent(w); [byte(e[0]), byte(e[1]), byte(e[4]), byte(e[5])] }).collect()
}
/// Long messages: read the message and run layers 11 to 9.
#[inline(never)]
unsafe fn read12<const WIDE: bool>(src: *const V, chunks: usize, w: &[[V; 4]], t: &Radix8, row: *mut V) {
    for mid in 0..8 {
        for p in (0..8).step_by(2) {
            let mut a: [[V; 2]; 8] = std::array::from_fn(|h| gather::<false>(src, chunks, 64, 8 * h + mid, p, w));
            radix8::<WIDE, 3>(&mut a, t);
            for h in 0..8 {
                *row.add(HI * h + 8 * mid + p) = a[h][0];
                *row.add(HI * h + 8 * mid + p + 1) = a[h][1];
            }
        }
    }
}
/// Short messages: evaluate the layers from 9 up directly.
#[inline(never)]
unsafe fn read9<const WIDE: bool>(src: *const V, chunks: usize, w: &[Vec<[V; 4]>], row: *mut V) {
    for h in 0..8 {
        for mid in 0..8 {
            for p in (0..8).step_by(2) {
                let a = gather::<WIDE>(src, chunks, 8, mid, p, &w[h]);
                *row.add(HI * h + 8 * mid + p) = a[0];
                *row.add(HI * h + 8 * mid + p + 1) = a[1];
            }
        }
    }
}
/// Layers 8 to 6, the first exchange of lanes and registers, and layers 5, 4 and (LAYERS = 3) 3.
#[inline(never)]
unsafe fn middle<const LAYERS: usize>(row: *mut V, t: &[[Radix8; 2]; 8], next: *const V, lines: usize) {
    for h in 0..8 {
        for p in (0..8).step_by(2) {
            let r = row.add(HI * h + p);
            let mut a: [[V; 2]; 8] = std::array::from_fn(|k| [*r.add(8 * k), *r.add(8 * k + 1)]);
            let n = 4 * h + p / 2;
            for i in n * lines / 32..(n + 1) * lines / 32 {
                _mm_prefetch::<_MM_HINT_T1>(next.add(i) as _);
            }
            radix8::<true, 3>(&mut a, &t[h][0]);
            for p in 0..2 {
                for k in 0..4 {
                    (a[k][p], a[k + 4][p]) = (_mm512_shuffle_i64x2::<0x44>(a[k][p], a[k + 4][p]), _mm512_shuffle_i64x2::<0xee>(a[k][p], a[k + 4][p]));
                }
                for k in [0, 1, 4, 5] {
                    (a[k][p], a[k + 2][p]) = (_mm512_shuffle_i64x2::<0x88>(a[k][p], a[k + 2][p]), _mm512_shuffle_i64x2::<0xdd>(a[k][p], a[k + 2][p]));
                }
                for k in [0, 2, 4, 6] {
                    (a[k][p], a[k + 1][p]) = (_mm512_unpacklo_epi8(a[k][p], a[k + 1][p]), _mm512_unpackhi_epi8(a[k][p], a[k + 1][p]));
                }
            }
            radix8::<true, LAYERS>(&mut a, &t[h][1]);
            for k in 0..8 {
                *r.add(8 * k) = a[k][0];
                *r.add(8 * k + 1) = a[k][1];
            }
        }
    }
}
unsafe fn entries<const N: usize>(j: usize, x: u64, k: usize) -> [V; N] {
    let e = tower().omega(x >> j);
    std::array::from_fn(|i| entry(j, &e, k + i))
}
/// Layer 3 at points from 2^19 on, where its twiddles leave GF(2^16).
#[inline(never)]
unsafe fn layer3(row: *mut V, x0: u64) {
    for h in 0..8 {
        let x = x0 + 512 * h as u64;
        let (o, q) = (entries(3, x, 4), entries(3, x, 8));
        for k in (0..8).step_by(2) {
            let d = entries(3, x + 8 * k as u64, 0);
            let (l, r) = std::slice::from_raw_parts_mut(row.add(HI * h + 8 * k), 16).split_at_mut(8);
            for p in [0, 4] {
                fly4::<true>(&mut l[p..p + 4], &mut r[p..p + 4], &d, &o, &q);
            }
        }
    }
}
/// Twiddles of layers 2, 1 (by x9) and 0 for the points with given x3 x4 x5.
struct Low {
    d2: [[V; 4]; 2],
    o2: [[V; 4]; 2],
    d1: [[[V; 4]; 2]; 2],
    o1: [[V; 4]; 2],
    d0: [[V; 4]; 4],
    o0: [V; 4],
    q: [[V; 8]; 3],
}
impl Low {
    unsafe fn new(x: u64) -> Low {
        let a = std::array::from_fn::<u64, 2, _>(|f| x + 512 * f as u64);
        Low {
            d2: a.map(|x| entries(2, x, 0)),
            o2: a.map(|x| entries(2, x, 4)),
            d1: a.map(|x| [entries(1, x, 0), entries(1, x + 4, 0)]),
            o1: a.map(|x| entries(1, x, 4)),
            d0: std::array::from_fn(|i| entries(0, x + 2 * i as u64, 0)),
            o0: entries(0, x, 4),
            q: std::array::from_fn(|j| entries(j, x, 8)),
        }
    }
}
#[inline(always)]
unsafe fn mix(a: &mut [V], b: &mut [V]) {
    for p in 0..a.len() {
        (a[p], b[p]) = (_mm512_unpacklo_epi8(a[p], b[p]), _mm512_unpackhi_epi8(a[p], b[p]));
    }
}
/// Layers 2 and 1 in place: register x9 + 2 x10 + 4 x11 becomes register x9 + 2 x1 + 4 x2.
#[inline(never)]
unsafe fn layers21<const Q2: bool, const Q1: bool>(r: *mut V, t: &Low) {
    for f in 0..2 {
        for p in [0, 4] {
            let ld = |k: usize| -> [V; 4] { std::array::from_fn(|i| *r.add(HI * (f + 2 * k) + p + i)) };
            let (mut a, mut b, mut c, mut d) = (ld(0), ld(1), ld(2), ld(3));
            mix(&mut a, &mut c);
            mix(&mut b, &mut d);
            mix(&mut a, &mut b);
            mix(&mut c, &mut d);
            fly4::<Q2>(&mut a, &mut c, &t.d2[f], &t.o2[f], &t.q[2]);
            fly4::<Q2>(&mut b, &mut d, &t.d2[f], &t.o2[f], &t.q[2]);
            fly4::<Q1>(&mut a, &mut b, &t.d1[f][0], &t.o1[f], &t.q[1]);
            fly4::<Q1>(&mut c, &mut d, &t.d1[f][1], &t.o1[f], &t.q[1]);
            for (k, v) in [a, b, c, d].iter().enumerate() {
                for i in 0..4 {
                    *r.add(HI * (f + 2 * k) + p + i) = v[i];
                }
            }
        }
    }
}
const MSG: usize = 17;
/// Back to the polynomial basis, as the low and high halves of the words of four groups of 16 leaves.
#[inline(always)]
unsafe fn words(p: &[V; 8], out: *mut V) {
    let m = &tower().from;
    for h in 0..2 {
        let o: [V; 4] = std::array::from_fn(|i| change(&m[4 * h + i], p));
        let (a, b) = (_mm512_unpacklo_epi8(o[0], o[1]), _mm512_unpackhi_epi8(o[0], o[1]));
        let (c, d) = (_mm512_unpacklo_epi8(o[2], o[3]), _mm512_unpackhi_epi8(o[2], o[3]));
        *out.add(h) = _mm512_unpacklo_epi16(a, c);
        *out.add(MSG + h) = _mm512_unpacklo_epi16(b, d);
        *out.add(2 * MSG + h) = _mm512_unpackhi_epi16(a, c);
        *out.add(3 * MSG + h) = _mm512_unpackhi_epi16(b, d);
    }
}
/// Layer 0 for the pair of points number k (x1 + 2 x2), written into eight message blocks.
#[inline(never)]
unsafe fn layer0<const Q: bool>(r: *const V, k: usize, t: &Low, out: *mut V) {
    let ld = |f: usize| -> [V; 8] { std::array::from_fn(|i| *r.add(HI * (f + 2 * k) + i)) };
    let (mut a, mut b) = (ld(0), ld(1));
    mix(&mut a, &mut b);
    for p in [0, 4] {
        fly4::<Q>(&mut a[p..p + 4], &mut b[p..p + 4], &t.d0[k], &t.o0, &t.q[0]);
    }
    words(&a, out);
    words(&b, out.add(4 * MSG));
}

/// The 27 factors of a Hankel matrix of 15 words under three levels of Karatsuba: with halves H0, H1, H2,
/// H0 s0 + H1 s1 = P + (H0 + H1) s0 and H1 s0 + H2 s1 = P + (H1 + H2) s1, where P = H1 (s0 + s1).
fn hankel(a: &[u64], out: &mut Vec<u64>) {
    let h = (a.len() + 1) / 4;
    if h == 0 {
        return out.push(a[0]);
    }
    let sum = |i: usize| -> Vec<u64> { (0..2 * h - 1).map(|k| a[i + k] ^ a[i + h + k]).collect() };
    hankel(&a[h..3 * h - 1], out);
    hankel(&sum(0), out);
    hankel(&sum(h), out);
}
/// Add T s to a message block of 16 leaves. s holds the halves of the eight salt words.
#[inline(never)]
unsafe fn mask(m: *mut V, s: *const V, k: &[u64], rows: usize) {
    let mut r = [[byte(0); 2]; 8];
    for half in 0..2 {
        let s: [V; 8] = std::array::from_fn(|i| if half == 0 { _mm512_unpacklo_epi32(*s.add(2 * i), *s.add(2 * i + 1)) } else { _mm512_unpackhi_epi32(*s.add(2 * i), *s.add(2 * i + 1)) });
        let t: [V; 4] = std::array::from_fn(|i| x2(s[i], s[i + 4]));
        let mut o = [[byte(0); 8]; 2];
        macro_rules! side { ($n:expr) => {{
            let c = |i: usize, v: V| _mm512_clmulepi64_epi128::<$n>(v, _mm512_set1_epi64(*k.get_unchecked(i) as i64));
            let two = |i: usize, a: V, b: V| [c(i, x2(a, b)), c(i + 1, a), c(i + 2, b)];
            // a product of size 4 added to z
            let four = |i: usize, v: &[V], z: [V; 4], first: bool| -> [V; 4] {
                let (p, q0, q1) = (two(i, x2(v[0], v[2]), x2(v[1], v[3])), two(i + 3, v[0], v[1]), two(i + 6, v[2], v[3]));
                let (p0, p1) = (x2(p[0], p[1]), x2(p[0], p[2]));
                let u = [x3(p0, q0[0], q0[1]), x3(p1, q0[0], q0[2]), x3(p0, q1[0], q1[1]), x3(p1, q1[0], q1[2])];
                if first { u } else { std::array::from_fn(|j| x2(u[j], z[j])) }
            };
            let p = four(0, &t, [byte(0); 4], true);
            let (lo, hi) = (four(9, &s[..4], p, false), four(18, &s[4..], p, false));
            for j in 0..4 { o[$n][j] = lo[j]; o[$n][4 + j] = hi[j]; }
        }} }
        side!(0);
        side!(1);
        for q in 0..8 {
            let (lo, hi) = (_mm512_unpacklo_epi64(o[0][q], o[1][q]), _mm512_unpackhi_epi64(o[0][q], o[1][q]));
            let u = x3(hi, _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi));
            let v = x2(u, _mm512_add_epi64(u, u));
            r[q][half] = x3(lo, v, _mm512_slli_epi64::<3>(v));
        }
    }
    for q in 0..8 {
        if q < rows {
            let (a, b) = (_mm512_castsi512_ps(r[q][0]), _mm512_castsi512_ps(r[q][1]));
            *m.add(2 * q) = x2(*m.add(2 * q), _mm512_castps_si512(_mm512_shuffle_ps::<0x88>(a, b)));
            *m.add(2 * q + 1) = x2(*m.add(2 * q + 1), _mm512_castps_si512(_mm512_shuffle_ps::<0xdd>(a, b)));
        }
    }
}
#[inline(never)]
unsafe fn hash(key: *const V, m: *const V, lf: u64, out: *mut V) {
    let z = _mm512_setzero_si512();
    let o = compress16l(&*(key as *const [V; 8]), &*(m as *const [V; 16]), z, z, lf);
    for i in 0..8 {
        *out.add(i) = o[i];
    }
}

/// The keyed-data mode: lane l runs under the tweak t + x[l].
#[inline(never)]
unsafe fn hash_at(key: *const V, m: *const V, t: u64, x: V, out: *mut V) {
    let o = compress16(&*(key as *const [V; 8]), &*(m as *const [V; 16]), _mm512_add_epi32(x, _mm512_set1_epi32(t as i32)), _mm512_set1_epi32((t >> 32) as i32));
    for i in 0..8 {
        *out.add(i) = o[i];
    }
}

/// Position-major words to planes, row by row.
unsafe fn to_planes(msg: &[u64], w: usize, n: usize, chunks: usize) -> Vec<V> {
    let mut out: Vec<V> = zeroed(w * chunks * 8);
    let (o, into) = (out.as_mut_ptr() as usize, &tower().into);
    (0..chunks).into_par_iter().with_min_len(8).for_each(|c| {
        for r in (0..w).step_by(8) {
            let rows = (w - r).min(8);
            let mut t = [[byte(0); 8]; 8];
            for k in 0..8 {
                let mut a: [V; 8] = std::array::from_fn(|i| {
                    let p = 64 * c + 8 * k + i;
                    _mm512_maskz_loadu_epi64(if p < n { ((1u32 << rows) - 1) as u8 } else { 0 }, msg.as_ptr().wrapping_add(p * w + r) as _)
                });
                transpose8(&mut a);
                for i in 0..8 {
                    t[i][k] = bytes8(a[i]);
                }
            }
            for i in 0..rows {
                transpose8(&mut t[i]);
                for j in 0..8 {
                    *(o as *mut V).add(((r + i) * chunks + c) * 8 + j) = change(&into[j], &t[i]);
                }
            }
        }
    });
    out
}

struct Scratch {
    rows: Vec<V>,
    state: Vec<V>,
    salts: Vec<V>,
    msg: Vec<V>,
}
unsafe impl Send for Scratch {}
struct Job<'a> {
    f: Fmt,
    k: &'a Kept,
    keys: [Dg; 7],
    hankel: Vec<u64>,
    seed: &'a Dg,
    tape: &'a [u64],
}

unsafe fn unit(j: &Job, s: &mut Scratch, x0: u64, low: *mut V, top: &mut [Dg]) {
    let (f, w, chunks) = (j.f, j.f.w, j.k.chunks);
    let lanes: [u32; 16] = std::array::from_fn(|l| leaf_lane(l) as u32);
    let lanes = _mm512_loadu_si512(lanes.as_ptr() as _);
    // group 4 p + s holds the leaves x0 + p + leaf_group(s) + leaf_lane(.)
    let index = |g: usize| _mm512_add_epi32(lanes, _mm512_set1_epi32((x0 as usize + g / 4 + leaf_group(g % 4)) as i32));
    let (rows, state, salts, msg) = (s.rows.as_mut_ptr(), s.state.as_mut_ptr(), s.salts.as_mut_ptr(), s.msg.as_mut_ptr());
    let key = bcast(&j.keys[0]);
    let total = f.total();
    if f.ns > 0 {
        let (sk, fl, hi) = (bcast(j.seed), fill(), _mm512_set1_epi32((tweak(T_PRG, 0, 0, 0) >> 32) as i32));
        for g in 0..256 {
            let o = &mut *(salts.add(16 * g) as *mut [V; 16]);
            if j.tape.is_empty() {
                *o = if f.keyed() { crate::keyed::salts16(&sk, index(g)) } else { compress16(&sk, &fl, index(g), hi) };
            } else {
                let x: [u32; 16] = std::mem::transmute(index(g));
                *o = x.map(|x| j.tape.get(8 * x as usize..8 * x as usize + 8).map_or(byte(0), |t| _mm512_loadu_si512(t.as_ptr() as _)));
                transpose16(o);
            }
            if !f.keyed() {
                hash(key.as_ptr(), o.as_ptr(), lfk(0, total + 1), state.add(8 * g));
            }
        }
    }
    let long = chunks > 24;
    let top12 = long.then(|| (weights(x0, 12, chunks.div_ceil(64)), Radix8::new(11, x0)));
    let top9: Vec<_> = (0..if long { 0 } else { 8 }).map(|h| weights(x0 + 512 * h, 9, chunks.div_ceil(8))).collect();
    let mid: [[Radix8; 2]; 8] = std::array::from_fn(|h| [Radix8::new(8, x0 + 512 * h as u64), Radix8::new(5, x0 + 512 * h as u64)]);
    // in the keyed-data mode, pass 0 reads the four words of the first key
    let (first, end) = if f.keyed() { (0, 1 + f.chain()) } else { (f.ns / 8, f.blocks()) };
    for c in first..end {
        let (r0, last) = (if f.keyed() { (8 * c).saturating_sub(4) } else { 8 * (c - first) }, c + 1 == end);
        let n = (w - r0).min(if f.keyed() && c == 0 { 4 } else { 8 });
        for r in 0..n {
            let (src, row) = (j.k.planes.as_ptr().add((r0 + r) * chunks * 8), rows.add(ROW * r));
            match &top12 {
                Some((wt, t)) if x0 >> 17 == 0 => read12::<false>(src, chunks, wt, t, row),
                Some((wt, t)) => read12::<true>(src, chunks, wt, t, row),
                None if x0 >> 17 == 0 => read9::<false>(src, chunks, &top9, row),
                None => read9::<true>(src, chunks, &top9, row),
            }
            let next = j.k.planes.as_ptr().add((r0 + r + 1) % w * chunks * 8);
            if x0 >> 19 == 0 {
                middle::<3>(row, &mid, next, 8 * chunks);
            } else {
                middle::<2>(row, &mid, next, 8 * chunks);
                layer3(row, x0);
            }
        }
        let lf = lfk(c, total + 1);
        for g in 0..8 {
            let t = Low::new(x0 + 8 * g as u64);
            for r in 0..n {
                let p = rows.add(ROW * r + 8 * g);
                match x0 >> 17 {
                    0 => layers21::<false, false>(p, &t),
                    1 => layers21::<false, true>(p, &t),
                    _ => layers21::<true, true>(p, &t),
                }
            }
            for k in 0..4 {
                for r in 0..n {
                    let (p, o) = (rows.add(ROW * r + 8 * g), msg.add(2 * r));
                    if x0 >> 16 == 0 { layer0::<false>(p, k, &t, o) } else { layer0::<true>(p, k, &t, o) }
                }
                for i in 0..8 {
                    let (gi, m) = (32 * g + 8 * k + i, msg.add(MSG * i));
                    if f.keyed() {
                        let st = state.add(8 * gi);
                        if c == 0 {
                            std::ptr::copy_nonoverlapping(m, st, 8);
                            continue;
                        }
                        for q in 2 * n..16 {
                            *m.add(q) = byte(0);
                        }
                        hash_at(st, m, f.tw(T_LEAF, c as u64 - 1, 0), index(gi), st);
                        if last && f.ns > 0 {
                            let shift = bcast(&j.keys[0]);
                            for q in 0..8 {
                                *m.add(q) = x2(*st.add(q), shift[q]);
                            }
                            mask(m, salts.add(16 * gi), &j.hankel, 4);
                            hash_at(m, salts.add(16 * gi), f.tw(T_LEAF, SEAL, 0), index(gi), st);
                        }
                        continue;
                    }
                    if f.ns > 0 && n > 0 {
                        mask(m, salts.add(16 * gi), &j.hankel[27 * (c - 1)..27 * c], n);
                    }
                    if last {
                        for q in 2 * n..16 {
                            *m.add(q) = byte(0);
                        }
                        *m.add(2 * n) = index(gi);
                        *m.add(2 * n + 1) = _mm512_set1_epi32((f.level << 8) as i32);
                    }
                    let st = state.add(8 * gi);
                    hash(if c == 0 { key.as_ptr() } else { st }, m, lf, st);
                }
            }
        }
    }
    let shift = |g: usize, h: usize| _mm512_srlv_epi32(index(g), _mm512_set1_epi32(h as i32));
    for s in 0..if f.ternary() { 2 } else { 0 } {
        let n = 256 >> (3 * s);
        std::ptr::copy_nonoverlapping(state, low.add(8 * CHILD[s]), 8 * n);
        for g in 0..n / 8 {
            let (a, mid) = (state.add(8 * (g / 4 * 32 + g % 4)), low.add(8 * (MIDDLE[s] + 3 * g)));
            let x = shift(4 * (g / 4 << (3 * s + 3)) + g % 4, 3 * s + 3);
            for (hi, c) in GROUP.iter().enumerate() {
                for i in 0..8 {
                    *msg.add(i) = *a.add(32 * c[1] + i);
                    *msg.add(8 + i) = if hi < 2 { *a.add(32 * c[2] + i) } else { byte(0) };
                }
                hash_at(a.add(32 * c[0]), msg, f.tw(T_NODE, (4 * s + hi) as u64, 0), x, mid.add(8 * hi));
            }
            hash_at(mid, mid.add(8), f.tw(T_NODE, 4 * s as u64 + 3, 0), x, state.add(8 * g));
        }
    }
    let mut o = low;
    for h in 1..if f.ternary() { 0 } else { 7 } {
        let (key, n) = (bcast(&j.keys[h]), 512 >> h);
        for i in 0..8 * n {
            _mm512_stream_si512(o.add(i), *state.add(i));
        }
        o = o.add(8 * n);
        for g in 0..n / 2 {
            let a = state.add(8 * (g / 4 * 8 + g % 4));
            for i in 0..8 {
                *msg.add(i) = *a.add(i);
                *msg.add(8 + i) = *a.add(32 + i);
            }
            if f.keyed() {
                hash_at(key.as_ptr(), msg, f.tw(T_NODE, 4 * (h as u64 - 1), 0), shift(4 * (g / 4 << h) + g % 4, h), state.add(8 * g));
            } else {
                hash(key.as_ptr(), msg, LF, state.add(8 * g));
            }
        }
    }
    _mm_sfence();
    for g in 0..4 {
        let d = &*(state.add(8 * g) as *const [[u32; 16]; 8]);
        for l in 0..16 {
            top[(leaf_group(g) + leaf_lane(l)) >> 6] = std::mem::transmute::<[u32; 8], Dg>(std::array::from_fn(|i| d[i][l]));
        }
    }
}

/// As `pcs::commit`, for n positions.
pub fn commit(msg: &[u64], n: usize, f: Fmt, d: usize, t: usize, a: &[u64], seed: &Dg, tape: &[u64]) -> Commit {
    assert!(msg.len() >= n * f.w && n > 0 && fits(f, 7, d, t) && (tape.is_empty() || tape.len() >= 8 * (t << d)));
    unsafe {
        let (chunks, units) = (n.div_ceil(64), (t << d).div_ceil(UNIT));
        let mut k = Kept { planes: to_planes(msg, f.w, n, chunks), chunks, w: f.w, low: vec![], ternary: f.ternary() };
        let scratch = || Scratch { rows: zeroed(8 * ROW), state: zeroed(8 * 256), salts: zeroed(16 * 256), msg: zeroed(8 * MSG) };
        let mut h = vec![];
        let mut low: Vec<V> = zeroed(units * LOW);
        for r in (0..if f.ns > 0 { f.w } else { 0 }).step_by(8) {
            hankel(&(r..r + 15).map(|i| *a.get(i).unwrap_or(&0)).collect::<Vec<_>>(), &mut h);
        }
        h.resize(h.len() + 27, 0);
        let key = f.key();
        // in the keyed-data mode, keys[0] is the shift of the seal and binary nodes have the zero key
        let keys = std::array::from_fn(|i| if !f.keyed() { kx(&key, i) } else if i == 0 && f.ns > 0 { a[11..15].try_into().unwrap() } else { [0; 4] });
        let j = Job { f, k: &k, keys, hankel: h, seed, tape };
        let (mut top, p): (Vec<Dg>, _) = (zeroed(units * 64), low.as_mut_ptr() as usize);
        top.par_chunks_mut(64).enumerate().for_each_init(scratch, |s, (u, top)| unit(&j, s, (u * UNIT) as u64, (p as *mut V).add(u * LOW), top));
        let tr = top.chunks(1 << (d - 6)).take(t).enumerate().map(|(i, c)| if f.keyed() { crate::keyed::tree(c.to_vec(), f, d, i as u64, 6) } else { tree_from(c.to_vec(), f, d, 6) }).collect();
        k.low = low;
        let mut c = finish(tr, f, d, vec![]);
        c.tuned = Some(k);
        c
    }
}

impl Kept {
    /// With ternary trees, the siblings of leaf x up to height 6.
    pub fn ternary(&self, x: usize, out: &mut Vec<u64>) -> bool {
        let (u, b) = (x / UNIT, |i: usize| x >> i & 1);
        let (side, l) = (b(6) + 2 * b(11), 8 * b(7) + 4 * b(8) + 2 * b(10) + b(9));
        let mut put = |g: usize| out.extend(unsafe { std::mem::transmute::<[u32; 8], Dg>(std::array::from_fn(|i| std::mem::transmute::<V, [u32; 16]>(self.low[u * LOW + 8 * g + i])[l])) });
        for s in 0..if self.ternary { 2 } else { 0 } {
            let p = (x & 63) >> (3 * s);
            let (hi, lo) = digits(p);
            (0..3).filter(|&k| k != lo && GROUP[hi][k] < 8).for_each(|k| put(CHILD[s] + 4 * (p / 8 * 8 + GROUP[hi][k]) + side));
            (0..3).filter(|&k| k != hi).for_each(|k| put(MIDDLE[s] + 3 * (p / 8 * 4 + side) + k));
        }
        self.ternary
    }
    /// The node of height h < 6 above leaf x.
    pub fn node(&self, h: usize, x: usize) -> Dg {
        let (u, b) = (x / UNIT, |i: usize| x >> i & 1);
        let g = ((x & 63) >> h) * 4 + b(6) + 2 * b(11);
        let p = u * LOW + 8 * (512 - (512 >> h)) + 8 * g;
        let l = 8 * b(7) + 4 * b(8) + 2 * b(10) + b(9);
        unsafe { std::mem::transmute::<[u32; 8], Dg>(std::array::from_fn(|i| std::mem::transmute::<V, [u32; 16]>(self.low[p + i])[l])) }
    }
    /// The columns of the codeword at the points xs. Where many points share a unit, its first pass is run once for them;
    /// otherwise each point reads the message, and the weight of chunk i + n step is a product of a weight for n in
    /// GF(2^8) and one for i in GF(2^16).
    pub fn columns(&self, xs: &[u64]) -> Vec<Vec<u64>> {
        let (tw, chunks) = (tower(), self.chunks);
        assert!(xs.iter().all(|x| x >> 20 == 0));
        let mut order: Vec<usize> = (0..xs.len()).collect();
        order.sort_by_key(|&i| xs[i] >> 12);
        let units: Vec<&[usize]> = order.chunk_by(|&a, &b| xs[a] >> 12 == xs[b] >> 12).collect();
        let shared = chunks > 24 && units.len() * (chunks + 256) + 16 * xs.len() < xs.len() * (chunks + 32);
        let bits = if shared { 3 } else { (64 - xs.iter().max().unwrap().leading_zeros() as usize).saturating_sub(14) };
        let step = chunks.next_power_of_two().min(1 << bits);
        let terms = if shared { 1 } else { chunks.div_ceil(step) };
        // a byte in each byte of a 32-bit word, to be broadcast by a load
        let spread = |x: u64, v: usize, n: usize, k: &[usize]| -> Vec<u32> {
            let t = crate::pcs::tensor(x >> v, n.next_power_of_two().trailing_zeros() as usize);
            t[..n].iter().flat_map(|&t| { let e = tw.ent(t); k.iter().map(move |&k| e[k] as u32 * 0x0101_0101) }).collect()
        };
        let q: Vec<_> = xs.iter().map(|&x| (spread(x, 6 + bits, terms, &[0]), spread(x, 6, step, &[0, 1, 4, 5]), crate::pcs::tensor(x, 6))).collect();
        struct First(Vec<[V; 4]>, Radix8);
        unsafe impl Sync for First {}
        let first: Vec<First> = units.iter().filter(|_| shared).map(|u| unsafe {
            let x0 = xs[u[0]] >> 12 << 12;
            First(weights(x0, 12, chunks.div_ceil(64)), Radix8::new(11, x0))
        }).collect();
        let rows: Vec<Vec<u64>> = (0..self.w).into_par_iter().map_init(|| (zeroed::<[V; 8]>(xs.len()), zeroed::<V>(ROW)), |(acc, row), r| unsafe {
            let src = self.planes.as_ptr().add(r * chunks * 8);
            acc.fill([byte(0); 8]);
            for (u, t) in units.iter().zip(&first) {
                read12::<true>(src, chunks, &t.0, &t.1, row.as_mut_ptr());
                for &j in *u {
                    for i in 0..8 {
                        weigh(row.as_ptr().add(HI * (xs[j] as usize >> 9 & 7) + 8 * i), 0, &q[j].0, &q[j].1[4 * i..4 * i + 4], &mut acc[j]);
                    }
                }
            }
            for i in 0..if shared { 0 } else { step.min(chunks) } {
                for (q, o) in q.iter().zip(acc.iter_mut()) {
                    weigh(src.add(8 * i), step, &q.0[..(chunks - i).div_ceil(step)], &q.1[4 * i..4 * i + 4], o);
                }
            }
            q.iter().zip(acc.iter()).map(|((_, _, t), p)| {
                let mut o: [V; 8] = std::array::from_fn(|i| change(&tw.from[i], p));
                transpose8(&mut o);
                let mut s = byte(0);
                for k in 0..8 {
                    let (a, b) = (bytes8(o[k]), _mm512_loadu_si512(t.as_ptr().add(8 * k) as _));
                    s = x3(s, _mm512_clmulepi64_epi128::<0>(a, b), _mm512_clmulepi64_epi128::<0x11>(a, b));
                }
                let s: [__m128i; 4] = std::mem::transmute(s);
                kred(_mm_xor_si128(_mm_xor_si128(s[0], s[1]), _mm_xor_si128(s[2], s[3])))
            }).collect()
        }).collect();
        (0..xs.len()).map(|i| rows.iter().map(|r| r[i]).collect()).collect()
    }
}
/// o += lo * (sum over k of hi[k] * chunk k step), with hi[0] = 1
#[inline(always)]
unsafe fn weigh(src: *const V, step: usize, hi: &[u32], lo: &[u32], o: &mut [V; 8]) {
    let b = |w: &u32| _mm512_set1_epi32(*w as i32);
    let mut a = *(src as *const [V; 8]);
    for (k, w) in hi.iter().enumerate().skip(1) {
        let (s, w) = (src.add(8 * k * step), b(w));
        for p in 0..8 {
            a[p] = x2(a[p], gm(*s.add(p), w));
        }
    }
    let w: [V; 4] = std::array::from_fn(|k| b(&lo[k]));
    for p in 0..8 {
        o[p] = x3(o[p], gm(a[p], w[p & 1]), gm(a[p ^ 1], w[2 + (p & 1)]));
    }
}
