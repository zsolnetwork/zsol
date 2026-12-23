//! The rounds over the rows of the committed matrix.
use super::vector::*;
use crate::fast::{F8, W8};
use crate::field::*;
use crate::hash::V;
use rayon::prelude::*;
use crate::arch::*;

/// For eight positions at a time, pairs (weight, witness) of the row groups lo..hi on which the glue weights live.
/// The 64 conjugates of the ring switch are 64 more positions, in e (weights) and u (witness).
pub struct Rows<'a> {
    msg: &'a [u64],
    w: usize,
    glue: &'a [F],
    words: usize,
    shift: usize,
    io: usize,
    n: usize,
    lo: usize,
    hi: usize,
    v: Vec<[F8; 2]>,
    next: [F; 2],
    r: Vec<F>,
    pub e: Vec<F>,
    u: Vec<F>,
}
#[inline(always)]
fn small(k: V) -> F8 {
    let mut o = F8::zero();
    o.0[0] = k;
    o
}
#[inline(always)]
fn sums(c: &[[F8; 2]], s: &mut [W8; 2]) {
    for p in c.chunks(2) {
        let q = *p.get(1).unwrap_or(&[F8::zero(); 2]);
        s[0].fma(p[0][0], p[0][1]);
        s[1].fma(p[0][0].add(q[0]), p[0][1].add(q[1]));
    }
}
fn total(a: [F; 2], b: [F; 2]) -> [F; 2] {
    [a[0] + b[0], a[1] + b[1]]
}

impl<'a> Rows<'a> {
    /// msg: n positions of w words, of which `rows` are witness rows, 2^shift positions to a block. glue: weights of the words
    /// from io on. z: the bit sums by (bit, row). er, s: the row weights and the two challenges of the ring switch.
    pub fn new(msg: &'a [u64], w: usize, rows: usize, n: usize, shift: usize, io: usize, glue: &'a [F], z: &[F], er: &[F], s: [F; 2]) -> Rows<'a> {
        let nr = er.len();
        assert!(nr % 8 == 0 && rows <= nr && rows <= w && z.len() >= 64 * nr && n % 8 == 0 && msg.len() >= n * w);
        assert!(glue.len() >= (n >> shift) * ((rows << shift) - io) && n % (1 << shift) == 0);
        let (mut e, mut u) = (zeroed::<F>(64 * nr), vec![F::ZERO; 64 * nr]);
        for q in (0..nr).step_by(8) {
            unsafe {
                let mut a = s.map(|s| load(er.as_ptr().add(q)).mul(F8::all(&s)));
                for j in 0..64 {
                    store(e.as_mut_ptr().add(j * nr + q), a[j / 32]);
                    a = [if j < 31 { square(a[0]) } else { a[0] }, square(a[1])];
                }
                if q < rows {
                    let z: [F8; 64] = std::array::from_fn(|i| load(z.as_ptr().add(i * nr + q)).mask(((1u32 << (rows - q).min(8)) - 1) as u8));
                    for j in 0..64 {
                        let mut t = W8::zero();
                        for i in 0..64 {
                            fma_k(&mut t, z[i], _mm512_set1_epi64(moore()[j][i] as i64));
                        }
                        store(u.as_mut_ptr().add(j * nr + q), (0..j).fold(t.red(), |x, _| square(x)));
                    }
                }
            }
        }
        let mut r = Rows { msg, w, glue, words: (rows << shift) - io, shift, io, n, lo: (io >> shift) & !1, hi: rows, v: vec![], next: [F::ZERO; 2], r: vec![], e, u };
        r.next = (0..n / 8).into_par_iter().with_min_len(64).fold(|| [W8::zero(); 2], |mut s, g| unsafe {
            for q in (r.lo..r.hi).step_by(2) {
                let ((a, x), (b, y)) = (r.first(g, q), r.first(g, q + 1));
                fma_k(&mut s[0], a, x);
                fma_k(&mut s[1], a.add(b), _mm512_xor_si512(x, y));
            }
            s
        }).map(|s| s.map(|w| w.sum())).reduce(|| [F::ZERO; 2], total);
        r
    }
    /// Row q at the positions 8 g..
    #[inline(always)]
    unsafe fn row(&self, g: usize, q: usize) -> V {
        let ix = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(self.w as i64));
        _mm512_i64gather_epi64::<8>(ix, self.msg.as_ptr().add(8 * g * self.w + q) as _)
    }
    #[inline(always)]
    unsafe fn first(&self, g: usize, q: usize) -> (F8, V) {
        if q >= self.hi {
            return (F8::zero(), _mm512_setzero_si512());
        }
        let s = |x: usize| _mm512_set1_epi64(x as i64);
        let p = _mm512_add_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), s(8 * g));
        let j = _mm512_sub_epi64(_mm512_add_epi64(s(q << self.shift), _mm512_and_si512(p, s((1 << self.shift) - 1))), s(self.io));
        let i = _mm512_add_epi64(_mm512_mul_epu32(_mm512_srlv_epi64(p, s(self.shift)), s(self.words)), j);
        let live = _mm512_cmpge_epi64_mask(j, s(0));
        (F8::gather(self.glue.as_ptr() as _, _mm512_add_epi64(i, _mm512_add_epi64(i, i)), live), self.row(g, q))
    }
    pub fn message(&self) -> [F; 2] {
        total(self.next, crate::prove::sc_msg(&self.e, &self.u))
    }
    pub fn fold(&mut self, x: F) {
        self.r.push(x);
        (self.e, self.u) = (crate::prove::fold1(&self.e, x), crate::prove::fold1(&self.u, x));
        let (b, w0, odd, x) = (self.r.len(), self.hi - self.lo, self.lo / 2 % 2, F8::all(&x));
        let (lo, hi) = (self.lo / 2 - odd, (self.hi + 1) / 2);
        let e: Vec<F8> = eq_table(&self.r, F::ONE).iter().map(F8::all).collect();
        let mut v: Vec<[F8; 2]> = zeroed(self.n / 8 * (hi - lo));
        self.next = v.par_chunks_mut(hi - lo).enumerate().with_min_len(64).fold(|| [W8::zero(); 2], |mut s, (g, o)| unsafe {
            if odd == 1 {
                let mut t = W8::zero();
                for (i, e) in e.iter().enumerate() {
                    fma_k(&mut t, *e, self.row(g, (lo << b) + i));
                }
                o[0] = [F8::zero(), t.red()];
            }
            for (i, o) in o[odd..].iter_mut().enumerate() {
                *o = if b == 1 {
                    let ((a, u), (c, y)) = (self.first(g, self.lo + 2 * i), self.first(g, self.lo + 2 * i + 1));
                    [a.add(a.add(c).mul(x)), x.mulk(_mm512_xor_si512(u, y)).add(small(u))]
                } else {
                    let (p, q) = (self.v[g * w0 + 2 * i], if 2 * i + 1 < w0 { self.v[g * w0 + 2 * i + 1] } else { [F8::zero(); 2] });
                    [0, 1].map(|k| p[k].add(p[k].add(q[k]).mul(x)))
                };
            }
            sums(o, &mut s);
            s
        }).map(|s| s.map(|w| w.sum())).reduce(|| [F::ZERO; 2], total);
        (self.v, self.lo, self.hi) = (v, lo, hi);
    }
    /// (weight, witness) at each position, after the last round
    pub fn finish(&self) -> Vec<[F; 2]> {
        self.v.iter().flat_map(|p| { let (a, b) = (p[0].un(), p[1].un()); (0..8).map(move |l| [a[l], b[l]]) }).collect()
    }
}
