//! Sumcheck steps on slices of field elements, eight lanes at a time.
use crate::fast::{F8, W8};
use crate::field::*;
use crate::hash::V;
use rayon::prelude::*;
use crate::arch::*;

const fn index(a: [i64; 8]) -> V {
    unsafe { std::mem::transmute(a) }
}
/// Eight consecutive elements.
#[inline(always)]
pub unsafe fn load(p: *const F) -> F8 {
    let r = |i: usize| _mm512_loadu_si512((p as *const V).add(i));
    let (a, b, c) = (r(0), r(1), r(2));
    let f = |u: [i64; 8], v: [i64; 8]| _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(a, index(u), b), index(v), c);
    F8([
        f([0, 3, 6, 9, 12, 15, 0, 0], [0, 1, 2, 3, 4, 5, 10, 13]),
        f([1, 4, 7, 10, 13, 0, 0, 0], [0, 1, 2, 3, 4, 8, 11, 14]),
        f([2, 5, 8, 11, 14, 0, 0, 0], [0, 1, 2, 3, 4, 9, 12, 15]),
    ])
}
/// Store with element i taken from lane l(i).
#[inline(always)]
unsafe fn store_from<const PAIRED: bool>(p: *mut F, v: F8) {
    let l = |i: i64| if PAIRED { i % 4 * 2 + i / 4 } else { i };
    for r in 0..3 {
        let u: [i64; 8] = std::array::from_fn(|k| { let w = 8 * r + k as i64; l(w / 3) + 8 * (w % 3 % 2) });
        let t: [i64; 8] = std::array::from_fn(|k| { let w = 8 * r + k as i64; if w % 3 == 2 { 8 + l(w / 3) } else { k as i64 } });
        let x = _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(v.0[0], index(u), v.0[1]), index(t), v.0[2]);
        _mm512_storeu_si512((p as *mut V).add(r as usize), x);
    }
}
#[inline(always)]
pub unsafe fn store(p: *mut F, v: F8) {
    store_from::<false>(p, v)
}
/// The even and the odd elements among 16; pair i lies in lane 2 (i mod 4) + i / 4.
#[inline(always)]
unsafe fn pairs(p: *const F) -> (F8, F8) {
    let (a, b) = (load(p), load(p.add(8)));
    (F8(std::array::from_fn(|l| _mm512_unpacklo_epi64(a.0[l], b.0[l]))), F8(std::array::from_fn(|l| _mm512_unpackhi_epi64(a.0[l], b.0[l]))))
}
#[inline(always)]
pub fn square(a: F8) -> F8 {
    unsafe {
        macro_rules! h { ($m:expr) => {{
            let c = |x: V| super::vector::clmul::<$m>(x, x);
            let (p, q, r) = (c(a.0[0]), c(a.0[1]), c(a.0[2]));
            (p, r, _mm512_xor_si512(q, r))
        }} }
        let (e, o) = (h!(0), h!(0x11));
        W8([e.0, e.1, e.2, o.0, o.1, o.2]).red()
    }
}
#[cfg(target_feature = "vpclmulqdq")]
#[inline(always)]
pub unsafe fn clmul<const M: i32>(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<M>(a, b)
}
#[cfg(not(target_feature = "vpclmulqdq"))]
#[inline(always)]
pub unsafe fn clmul<const M: i32>(a: V, b: V) -> V {
    let (a, b): ([__m128i; 4], [__m128i; 4]) = (std::mem::transmute(a), std::mem::transmute(b));
    std::mem::transmute(std::array::from_fn::<__m128i, 4, _>(|i| _mm_clmulepi64_si128::<M>(a[i], b[i])))
}
/// w += k a for k in the small field
#[inline(always)]
pub unsafe fn fma_k(w: &mut W8, a: F8, k: V) {
    for l in 0..3 {
        w.0[l] = _mm512_xor_si512(w.0[l], clmul::<0>(a.0[l], k));
        w.0[3 + l] = _mm512_xor_si512(w.0[3 + l], clmul::<0x11>(a.0[l], k));
    }
}

/// As `prove::fold1`, for a multiple of 16 elements.
pub fn fold(v: &[F], x: F) -> Vec<F> {
    assert!(v.len() % 16 == 0);
    let (mut o, x) = (zeroed::<F>(v.len() / 2), F8::all(&x));
    o.par_chunks_mut(8).zip(v.par_chunks(16)).with_min_len(256).for_each(|(o, c)| unsafe {
        let (p, q) = pairs(c.as_ptr());
        store_from::<true>(o.as_mut_ptr(), p.add(p.add(q).mul(x)));
    });
    o
}
/// As `prove::sc_msg`, for a multiple of 16 elements.
pub fn message(a: &[F], b: &[F]) -> [F; 2] {
    assert!(a.len() % 16 == 0 && a.len() == b.len());
    let w = a.par_chunks(16).zip(b.par_chunks(16)).with_min_len(256).fold(|| [W8::zero(); 2], |mut w, (a, b)| unsafe {
        let ((p, q), (r, s)) = (pairs(a.as_ptr()), pairs(b.as_ptr()));
        w[0].fma(p, r);
        w[1].fma(p.add(q), r.add(s));
        w
    });
    w.map(|w| w.map(|x| x.sum())).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
}
pub fn dot(a: &[F], b: &[F]) -> F {
    let n = a.len().min(b.len());
    let mut w = W8::zero();
    for i in (0..n & !7).step_by(8) {
        unsafe { w.fma(load(a.as_ptr().add(i)), load(b.as_ptr().add(i))) };
    }
    (n & !7..n).fold(w.sum(), |s, i| s + a[i] * b[i])
}
/// y = s y, or y += s x
pub fn scale(y: &mut [F], s: F, x: Option<&[F]>) {
    let (n, s8) = (y.len() & !7, F8::all(&s));
    for i in (0..n).step_by(8) {
        unsafe {
            let p = y.as_mut_ptr().add(i);
            store(p, match x { Some(x) => load(p).add(load(x[i..i + 8].as_ptr()).mul(s8)), None => load(p).mul(s8) });
        }
    }
    for i in n..y.len() {
        y[i] = match x { Some(x) => y[i] + s * x[i], None => s * y[i] };
    }
}
/// As `field::eq_table`.
pub fn eq(r: &[F], s: F) -> Vec<F> {
    if r.len() < 6 || !super::lanes() {
        return eq_table(r, s);
    }
    let h = r.len() / 2;
    let (lo, hi) = (F8::pack(&eq_table(&r[..h], s)), eq_table(&r[h..], F::ONE));
    let mut o = zeroed::<F>(1 << r.len());
    for (c, e) in o.chunks_mut(1 << h).zip(&hi) {
        let e = F8::all(e);
        for (i, x) in lo.iter().enumerate() {
            unsafe { store(c.as_mut_ptr().add(8 * i), x.mul(e)) };
        }
    }
    o
}
