//! K = GF(2^64) = F2[X]/(X^64+X^4+X^3+X+1) as u64;  F = K[y]/(y^3+y+1) = GF(2^192).
use crate::arch::*;
use std::ops::{Add, AddAssign, Mul};
use std::sync::OnceLock;

#[inline(always)]
unsafe fn red2(lo: __m128i, hi: __m128i) -> __m128i {
    // products have degree <= 126, so bit 63 of hi is zero
    let h = _mm_ternarylogic_epi64::<0x96>(hi, _mm_srli_epi64::<61>(hi), _mm_srli_epi64::<60>(hi));
    let u = _mm_ternarylogic_epi64::<0x96>(_mm_slli_epi64::<1>(h), _mm_slli_epi64::<3>(h), _mm_slli_epi64::<4>(h));
    _mm_ternarylogic_epi64::<0x96>(lo, h, u)
}
#[inline(always)]
pub fn kred(p: __m128i) -> u64 { unsafe { _mm_cvtsi128_si64(red2(p, _mm_unpackhi_epi64(p, p))) as u64 } }
#[inline(always)]
pub fn kwide(a: u64, b: u64) -> __m128i { unsafe { _mm_clmulepi64_si128::<0>(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64)) } }
#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 { kred(kwide(a, b)) }
pub fn kinv(a: u64) -> u64 { let mut r = 1; let mut s = a; for _ in 1..64 { s = kmul(s, s); r = kmul(r, s); } r }

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct F(pub [u64; 3]);
/// Unreduced accumulator for sums of products.
#[derive(Clone, Copy)]
pub struct Wide(pub __m128i, pub __m128i, pub __m128i);
unsafe impl Send for Wide {}
impl Wide {
    #[inline(always)] pub fn zero() -> Self { unsafe { Wide(_mm_setzero_si128(), _mm_setzero_si128(), _mm_setzero_si128()) } }
    #[inline(always)] pub fn acc(&mut self, o: Wide) { unsafe { self.0 = _mm_xor_si128(self.0, o.0); self.1 = _mm_xor_si128(self.1, o.1); self.2 = _mm_xor_si128(self.2, o.2); } }
    #[inline(always)] pub fn red(self) -> F { unsafe {
        let a = red2(_mm_unpacklo_epi64(self.0, self.1), _mm_unpackhi_epi64(self.0, self.1));
        let b = red2(self.2, _mm_unpackhi_epi64(self.2, self.2));
        let mut o = F([0; 3]);
        _mm_storeu_si128(o.0.as_mut_ptr() as *mut __m128i, a);
        _mm_storel_epi64(o.0.as_mut_ptr().add(2) as *mut __m128i, b);
        o } }
}
impl F {
    pub const ZERO: F = F([0, 0, 0]);
    pub const ONE: F = F([1, 0, 0]);
    pub const Y: F = F([0, 1, 0]);
    pub const Y2: F = F([0, 0, 1]);
    #[inline(always)] pub fn k(a: u64) -> F { F([a, 0, 0]) }
    #[inline(always)] pub fn is_zero(&self) -> bool { self.0 == [0, 0, 0] }
    #[inline(always)] pub fn wide(&self, o: &F) -> Wide { unsafe {
        let a = _mm_loadu_si128(self.0.as_ptr() as *const __m128i);
        let b = _mm_loadu_si128(o.0.as_ptr() as *const __m128i);
        let a2 = _mm_set1_epi64x(self.0[2] as i64);
        let b2 = _mm_set1_epi64x(o.0[2] as i64);
        let p0 = _mm_clmulepi64_si128::<0x00>(a, b);
        let p1 = _mm_clmulepi64_si128::<0x11>(a, b);
        let p2 = _mm_clmulepi64_si128::<0x00>(a2, b2);
        let c1 = _mm_xor_si128(_mm_clmulepi64_si128::<0x01>(a, b), _mm_clmulepi64_si128::<0x10>(a, b));
        let ax = _mm_xor_si128(a, a2); let bx = _mm_xor_si128(b, b2);
        let q02 = _mm_clmulepi64_si128::<0x00>(ax, bx);
        let q12 = _mm_clmulepi64_si128::<0x11>(ax, bx);
        // c2 = q02+p0+p2+p1, c3 = q12+p1+p2, c4 = p2; d0 = c0+c3, d1 = c1+c3+c4, d2 = c2+c4
        let s = _mm_xor_si128(q12, p1);
        Wide(_mm_ternarylogic_epi64::<0x96>(p0, s, p2), _mm_xor_si128(c1, s), _mm_ternarylogic_epi64::<0x96>(q02, p0, p1))
    } }
    #[inline(always)] pub fn widek(&self, k: u64) -> Wide { unsafe {
        let a = _mm_loadu_si128(self.0.as_ptr() as *const __m128i);
        let a2 = _mm_loadl_epi64(self.0.as_ptr().add(2) as *const __m128i);
        let k = _mm_cvtsi64_si128(k as i64);
        Wide(_mm_clmulepi64_si128::<0x00>(a, k), _mm_clmulepi64_si128::<0x01>(a, k), _mm_clmulepi64_si128::<0x00>(a2, k))
    } }
    #[inline(always)] pub fn mulk(&self, k: u64) -> F { self.widek(k).red() }
    #[inline(always)] pub fn sq(&self) -> F { unsafe {
        let a = _mm_loadu_si128(self.0.as_ptr() as *const __m128i);
        let a2 = _mm_loadl_epi64(self.0.as_ptr().add(2) as *const __m128i);
        let p2 = _mm_clmulepi64_si128::<0>(a2, a2);
        Wide(_mm_clmulepi64_si128::<0>(a, a), p2, _mm_xor_si128(_mm_clmulepi64_si128::<0x11>(a, a), p2)).red()
    } }
    pub fn frob(&self, n: usize) -> F { let mut r = *self; for _ in 0..n { r = r.sq(); } r }
    /// Inverse (0 maps to 0), through the norm to K; y^(2^64) = y^2.
    pub fn inv(&self) -> F {
        let c = |a: F| F([a.0[0], a.0[2], a.0[1] ^ a.0[2]]);
        let a1 = c(*self); let t = a1 * c(a1);
        t.mulk(kinv((*self * t).0[0]))
    }
}
impl Add for F { type Output = F; #[inline(always)] fn add(self, o: F) -> F { F([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1], self.0[2] ^ o.0[2]]) } }
impl AddAssign for F { #[inline(always)] fn add_assign(&mut self, o: F) { *self = *self + o; } }
impl Mul for F { type Output = F; #[inline(always)] fn mul(self, o: F) -> F { self.wide(&o).red() } }

/// eq(r, x) for all x, bit b of x against r[b], scaled by s.
pub fn eq_table(r: &[F], s: F) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << r.len()]; t[0] = s;
    for (b, rb) in r.iter().enumerate() { let h = 1 << b; for i in 0..h { let p = t[i] * *rb; t[i + h] = p; t[i] += p; } }
    t
}
/// Cantor basis of K: b_0 = 1, b_i^2 + b_i = b_{i-1}.
pub fn cantor() -> &'static [u64; 64] {
    static C: OnceLock<[u64; 64]> = OnceLock::new();
    C.get_or_init(|| {
        let mut piv: Vec<(u64, u64)> = vec![];
        for i in 0..64 { let mut v = kmul(1 << i, 1 << i) ^ (1 << i); let mut p = 1u64 << i;
            for &(w, q) in &piv { if v ^ w < v { v ^= w; p ^= q; } }
            if v != 0 { piv.push((v, p)); piv.sort_by(|a, b| b.0.cmp(&a.0)); } }
        let mut c = [1u64; 64];
        for i in 1..64 { let mut v = c[i - 1]; let mut p = 0;
            for &(w, q) in &piv { if v ^ w < v { v ^= w; p ^= q; } }
            assert_eq!(v, 0); c[i] = p & !1; assert_eq!(kmul(c[i], c[i]) ^ c[i], c[i - 1]); }
        c })
}
pub fn omega(mut x: u64) -> u64 { let c = cantor(); let mut r = 0; while x != 0 { r ^= c[x.trailing_zeros() as usize]; x &= x - 1; } r }
/// moore()[j][i] = (X^i)^(2^-j)
pub fn moore() -> &'static Vec<[u64; 64]> {
    static C: OnceLock<Vec<[u64; 64]>> = OnceLock::new();
    C.get_or_init(|| { let mut m = vec![[0u64; 64]; 64];
        for i in 0..64 { let mut v = 1u64 << i; for s in 0..64 { m[(64 - s) % 64][i] = v; v = kmul(v, v); } } m })
}
/// Byte tables for the F2-linear map sending input bit i to img[i].
pub struct LinMap(pub Vec<[u64; 4]>);
impl LinMap {
    pub fn new(img: &[F]) -> Self { let mut t = vec![[0u64; 4]; img.len() / 8 * 256];
        for g in 0..img.len() / 8 { for v in 1..256usize { let p = t[g * 256 + (v & (v - 1))]; let e = img[g * 8 + v.trailing_zeros() as usize].0;
            t[g * 256 + v] = [p[0] ^ e[0], p[1] ^ e[1], p[2] ^ e[2], 0]; } }
        LinMap(t) }
    #[inline(always)] pub fn word(&self, g: usize, w: u64) -> F { unsafe {
        let p = self.0.as_ptr().add(g * 2048);
        let l = |i: usize| _mm256_loadu_si256(p.add(i * 256 + ((w >> (8 * i)) & 255) as usize) as *const __m256i);
        let a = _mm256_ternarylogic_epi64::<0x96>(l(0), l(1), l(2)); let b = _mm256_ternarylogic_epi64::<0x96>(l(3), l(4), l(5));
        let c = _mm256_ternarylogic_epi64::<0x96>(a, l(6), l(7));
        let r: [u64; 4] = std::mem::transmute(_mm256_xor_si256(b, c)); F([r[0], r[1], r[2]]) } }
}
/// Rank over F2 of a list of elements of F.
pub fn rank_f2(v: &[F]) -> usize {
    let mut piv = [[0u64; 3]; 192]; let mut r = 0;
    for e in v { let mut x = e.0;
        loop { let t = if x[2] != 0 { 191 - x[2].leading_zeros() } else if x[1] != 0 { 127 - x[1].leading_zeros() } else if x[0] != 0 { 63 - x[0].leading_zeros() } else { break } as usize;
            if piv[t] == [0; 3] { piv[t] = x; r += 1; break; } for i in 0..3 { x[i] ^= piv[t][i]; } }
        if r == 192 { break; } }
    r
}
/// In-place 64x64 bit transpose in each of 8 lanes: out[i] bit j = in[j] bit i.
#[inline]
pub unsafe fn transpose64(a: &mut [__m512i; 64]) {
    macro_rules! st { ($s:expr, $m:expr) => { let m = _mm512_set1_epi64($m as u64 as i64);
        let mut k = 0; while k < 64 { for i in k..k + $s { let (x, y) = (a[i], a[i + $s]);
            a[i] = _mm512_ternarylogic_epi64::<0xca>(m, x, _mm512_slli_epi64::<$s>(y));
            a[i + $s] = _mm512_ternarylogic_epi64::<0xca>(m, _mm512_srli_epi64::<$s>(x), y); } k += 2 * $s; } } }
    st!(32, 0x00000000ffffffffu64); st!(16, 0x0000ffff0000ffffu64); st!(8, 0x00ff00ff00ff00ffu64);
    st!(4, 0x0f0f0f0f0f0f0f0fu64); st!(2, 0x3333333333333333u64); st!(1, 0x5555555555555555u64);
}
/// Types made of integers alone.
/// # Safety
/// The all-zero bit pattern must be a value of the type.
pub unsafe trait Zeroable: Copy {}
macro_rules! zeroable { ($($t:ty)*) => { $(unsafe impl Zeroable for $t {})* } }
zeroable!(u8 u16 u32 u64 u128 usize __m128i __m256i __m512i F);
unsafe impl<T: Zeroable, const N: usize> Zeroable for [T; N] {}
/// A buffer of n zeros, taken from the allocator's zeroed pages where it has them.
pub fn zeroed<T: Zeroable>(n: usize) -> Vec<T> { let l = std::alloc::Layout::array::<T>(n).unwrap(); if l.size() == 0 { return vec![unsafe { std::mem::zeroed() }; n]; }
    unsafe { let p = std::alloc::alloc_zeroed(l); if p.is_null() { std::alloc::handle_alloc_error(l) } Vec::from_raw_parts(p as *mut T, n, n) } }
