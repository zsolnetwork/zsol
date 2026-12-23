//! One element of GF(2^192) in a register, laid out so that a product takes two carry-less multiplications.
use crate::fast::F8;
use crate::field::*;
use crate::hash::V;
use std::arch::x86_64::*;

/// The lanes (a0, a1 + a2), (a1, a0 + a2), (a2, a0 + a1), (0, 0).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct K(pub V);
/// A sum of products, not reduced.
#[derive(Clone, Copy)]
pub struct Sum(V, V);
unsafe impl Send for K {}
unsafe impl Sync for K {}
unsafe impl Send for Sum {}

#[inline(always)]
unsafe fn spread(x: V, a: V, b: V) -> K {
    K(_mm512_xor_si512(_mm512_maskz_permutexvar_epi64(0x3f, a, x), _mm512_maskz_permutexvar_epi64(0x2a, b, x)))
}
impl K {
    #[inline(always)]
    pub fn zero() -> K {
        unsafe { K(_mm512_setzero_si512()) }
    }
    #[inline(always)]
    pub fn of(a: &F) -> K {
        unsafe { spread(_mm512_maskz_loadu_epi64(7, a.0.as_ptr() as _), _mm512_setr_epi64(0, 1, 1, 0, 2, 0, 0, 0), _mm512_setr_epi64(0, 2, 0, 2, 0, 1, 0, 0)) }
    }
    #[inline(always)]
    pub fn get(self) -> F {
        let mut o = F::ZERO;
        self.put(&mut o);
        o
    }
    #[inline(always)]
    pub fn put(self, o: &mut F) {
        unsafe { _mm512_mask_storeu_epi64(o.0.as_mut_ptr() as _, 7, _mm512_permutexvar_epi64(_mm512_setr_epi64(0, 2, 4, 0, 0, 0, 0, 0), self.0)) }
    }
    #[inline(always)]
    pub fn add_to(self, o: &mut F) {
        unsafe {
            let x = _mm512_permutexvar_epi64(_mm512_setr_epi64(0, 2, 4, 0, 0, 0, 0, 0), self.0);
            _mm512_mask_storeu_epi64(o.0.as_mut_ptr() as _, 7, _mm512_xor_si512(x, _mm512_maskz_loadu_epi64(7, o.0.as_ptr() as _)))
        }
    }
    #[inline(always)]
    pub fn add(self, o: K) -> K {
        unsafe { K(_mm512_xor_si512(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn mul(self, o: K) -> K {
        let mut s = Sum::zero();
        s.fma(self, o);
        s.red()
    }
    /// the eight lanes of x
    #[inline(always)]
    pub fn unpack(x: F8) -> [K; 8] {
        unsafe {
            let [a, b, c] = x.0;
            let (p, q, r, z) = (_mm512_xor_si512(b, c), _mm512_xor_si512(a, c), _mm512_xor_si512(a, b), _mm512_setzero_si512());
            let mut o = [K(z); 8];
            for h in 0..2 {
                let un = |x: V, y: V| if h == 0 { _mm512_unpacklo_epi64(x, y) } else { _mm512_unpackhi_epi64(x, y) };
                let (u, v, w) = (un(a, p), un(b, q), un(c, r));
                let (s, t) = (_mm512_shuffle_i64x2::<0x44>(u, v), _mm512_shuffle_i64x2::<0xee>(u, v));
                o[h] = K(_mm512_maskz_shuffle_i64x2::<0x08>(0x3f, s, w));
                o[2 + h] = K(_mm512_maskz_shuffle_i64x2::<0x1d>(0x3f, s, w));
                o[4 + h] = K(_mm512_maskz_shuffle_i64x2::<0x28>(0x3f, t, w));
                o[6 + h] = K(_mm512_maskz_shuffle_i64x2::<0x3d>(0x3f, t, w));
            }
            o
        }
    }
}
/// Reduce the three 128-bit coefficients in the lanes of d.
#[inline(always)]
unsafe fn reduce(d: V) -> K {
    let h = _mm512_unpackhi_epi64(d, d);
    let u = _mm512_ternarylogic_epi64::<0x96>(h, _mm512_srli_epi64::<61>(h), _mm512_srli_epi64::<60>(h));
    let v = _mm512_xor_si512(u, _mm512_add_epi64(u, u));
    let r = _mm512_ternarylogic_epi64::<0x96>(d, v, _mm512_slli_epi64::<3>(v));
    spread(r, _mm512_setr_epi64(0, 2, 2, 0, 4, 0, 0, 0), _mm512_setr_epi64(0, 4, 0, 4, 0, 2, 0, 0))
}
impl Sum {
    #[inline(always)]
    pub fn zero() -> Sum {
        unsafe { Sum(_mm512_setzero_si512(), _mm512_setzero_si512()) }
    }
    #[inline(always)]
    pub fn fma(&mut self, a: K, b: K) {
        unsafe {
            self.0 = _mm512_xor_si512(self.0, _mm512_clmulepi64_epi128::<0>(a.0, b.0));
            self.1 = _mm512_xor_si512(self.1, _mm512_clmulepi64_epi128::<0x11>(a.0, b.0));
        }
    }
    #[inline(always)]
    pub fn fma2(&mut self, a: K, b: K, c: K, d: K) {
        unsafe {
            self.0 = _mm512_ternarylogic_epi64::<0x96>(self.0, _mm512_clmulepi64_epi128::<0>(a.0, b.0), _mm512_clmulepi64_epi128::<0>(c.0, d.0));
            self.1 = _mm512_ternarylogic_epi64::<0x96>(self.1, _mm512_clmulepi64_epi128::<0x11>(a.0, b.0), _mm512_clmulepi64_epi128::<0x11>(c.0, d.0));
        }
    }
    /// With p_i and q_i the products in lane i, the coefficients are p0 + p1 + p2 + q0, p0 + q0 + q2 and p0 + p1 + q1.
    #[inline(always)]
    pub fn red(self) -> K {
        unsafe {
            let Sum(p, q) = self;
            let a = _mm512_shuffle_i64x2::<0>(p, p);
            let b = _mm512_permutex2var_epi64(p, _mm512_setr_epi64(2, 3, 12, 13, 2, 3, 0, 0), q);
            let c = _mm512_permutex2var_epi64(p, _mm512_setr_epi64(4, 5, 8, 9, 10, 11, 0, 0), q);
            let d = _mm512_ternarylogic_epi64::<0x96>(a, b, c);
            reduce(_mm512_mask_xor_epi64(d, 3, d, q))
        }
    }
}
/// A sum of products with words, not reduced.
#[derive(Clone, Copy)]
pub struct Small(V);
impl Small {
    #[inline(always)]
    pub fn zero() -> Small {
        unsafe { Small(_mm512_setzero_si512()) }
    }
    #[inline(always)]
    pub fn fma(&mut self, a: K, k: u64) {
        unsafe { self.0 = _mm512_xor_si512(self.0, _mm512_clmulepi64_epi128::<0>(a.0, _mm512_set1_epi64(k as i64))) }
    }
    #[inline(always)]
    pub fn red(self) -> K {
        unsafe { reduce(self.0) }
    }
}

/// The first n entries, rounded up to a multiple of 8, of the table of s eq(r, .), eight to an item.
pub fn eq8(r: &[F], s: F, n: usize) -> Vec<F8> {
    let m = (n.max(8).next_power_of_two().trailing_zeros() as usize).min(r.len());
    let s = r[m..].iter().fold(s, |s, x| s + s * *x);
    let mut first = eq_table(&r[..m.min(3)], s);
    first.resize(8, F::ZERO);
    let (mut t, want) = (Vec::with_capacity(n.div_ceil(8).max(1 << m >> 4)), n.div_ceil(8));
    t.push(F8::pack(&first)[0]);
    for x in r[..m].iter().skip(3) {
        let (x, h) = (F8::all(x), t.len());
        for i in 0..h {
            let p = t[i].mul(x);
            t[i] = t[i].add(p);
            if h + i < want {
                t.push(p);
            }
        }
    }
    t.resize(want.max(1), F8::zero());
    t
}

#[test]
fn agrees_with_the_field() {
    let v: Vec<F> = crate::hash::prg(&[1; 4], 0, 48).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
    let k = K::unpack(F8::pack(&v)[0]);
    for i in 0..8 {
        assert!(k[i].get() == v[i] && k[i].mul(K::of(&v[8 + i])).mul(k[0]).get() == v[i] * v[8 + i] * v[0]);
        let mut s = Small::zero();
        s.fma(k[i], v[9].0[1]);
        assert!(s.red().mul(k[1]).get() == v[i].mulk(v[9].0[1]) * v[1]);
    }
    for n in [1, 5, 8, 9, 100, 128, 300] {
        let t: Vec<F> = eq8(&v[..8], v[9], n).iter().flat_map(|x| x.un()).take(n).collect();
        assert!(t == crate::fast::eq_pre(&v[..8], v[9], n));
    }
}
