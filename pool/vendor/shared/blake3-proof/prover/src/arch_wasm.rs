//! The x86 intrinsics that the prover uses, on WebAssembly's 128-bit vectors. Each function computes what the processor's does: the test
//! `browser/src/kernels.rs` compares results from both builds. There is no carry-less multiplication in WebAssembly, so `clmul` makes it
//! from integer products whose set bits are too far apart for carries to meet.
#![allow(non_camel_case_types, clippy::missing_safety_doc, clippy::too_many_arguments)]
use std::arch::wasm32::*;
use std::mem::transmute as t;
pub type __m128i = v128;
#[derive(Clone, Copy)] #[repr(C, align(16))] pub struct __m256i(pub [v128; 2]);
#[derive(Clone, Copy)] #[repr(C, align(16))] pub struct __m512i(pub [v128; 4]);
pub type __mmask8 = u8; pub type __mmask16 = u16;
macro_rules! f { ($(fn $n:ident $(<$($c:ident),*>)? ($($a:ident: $t:ty),*) $(-> $r:ty)? $b:block)*) => { $(#[inline(always)] pub unsafe fn $n $(<$(const $c: i32),*>)? ($($a: $t),*) $(-> $r)? $b)* } }
/// A function on 128 bits, and the same on each part of 256 and of 512 bits.
macro_rules! wide { ($($x:ident $y:ident $z:ident $(<$c:ident: $ct:ty>)? ($($a:ident),*) $b:block)*) => { $(
    #[inline(always)] pub unsafe fn $x $(<const $c: $ct>)? ($($a: v128),*) -> v128 $b
    #[inline(always)] pub unsafe fn $y $(<const $c: $ct>)? ($($a: __m256i),*) -> __m256i { __m256i([$x$(::<$c>)?($($a.0[0]),*), $x$(::<$c>)?($($a.0[1]),*)]) }
    #[inline(always)] pub unsafe fn $z $(<const $c: $ct>)? ($($a: __m512i),*) -> __m512i { __m512i([$x$(::<$c>)?($($a.0[0]),*), $x$(::<$c>)?($($a.0[1]),*), $x$(::<$c>)?($($a.0[2]),*), $x$(::<$c>)?($($a.0[3]),*)]) }
)* } }
/// The products of the 32-bit polynomials in lanes 0 and 1 of a and b.
#[inline(always)] unsafe fn mul32x2(a: v128, b: v128) -> v128 {
    // bits 4 apart: at most 8 meet in one place, so no sum reaches the next bit that is read
    let cut = |x: v128| [0, 1, 2, 3].map(|i| v128_and(x, u32x4_splat(0x1111_1111 << i))); let (x, y) = (cut(a), cut(b));
    let part = |k: usize| v128_and(v128_xor(v128_xor(u64x2_extmul_low_u32x4(x[0], y[k]), u64x2_extmul_low_u32x4(x[1], y[(k + 3) & 3])), v128_xor(u64x2_extmul_low_u32x4(x[2], y[(k + 2) & 3]), u64x2_extmul_low_u32x4(x[3], y[(k + 1) & 3]))), u64x2_splat(0x1111_1111_1111_1111 << k));
    v128_or(v128_or(part(0), part(1)), v128_or(part(2), part(3)))
}
/// The 128-bit product of the low halves of a and b.
#[inline(never)] pub unsafe fn clmul(a: v128, b: v128) -> v128 {
    let (sa, sb) = (v128_xor(a, i32x4_shuffle::<1, 0, 1, 0>(a, a)), v128_xor(b, i32x4_shuffle::<1, 0, 1, 0>(b, b)));
    let lh = mul32x2(a, b); let m = mul32x2(sa, sb); let m = v128_xor(m, v128_xor(lh, i64x2_shuffle::<1, 0>(lh, lh)));
    v128_xor(lh, i32x4_shuffle::<4, 0, 1, 4>(m, i32x4_splat(0)))
}
wide! {
    _mm_xor_si128 _mm256_xor_si256 _mm512_xor_si512(a, b) { v128_xor(a, b) }
    _mm_and_si128 _mm256_and_si256 _mm512_and_si512(a, b) { v128_and(a, b) }
    _mm_or_si128 _mm256_or_si256 _mm512_or_si512(a, b) { v128_or(a, b) }
    _mm_andnot_si128 _mm256_andnot_si256 _mm512_andnot_si512(a, b) { v128_andnot(b, a) }
    _mm_add_epi64 _mm256_add_epi64 _mm512_add_epi64(a, b) { i64x2_add(a, b) }
    _mm_sub_epi64 _mm256_sub_epi64 _mm512_sub_epi64(a, b) { i64x2_sub(a, b) }
    _mm_add_epi32 _mm256_add_epi32 _mm512_add_epi32(a, b) { i32x4_add(a, b) }
    _mm_mullo_epi32 _mm256_mullo_epi32 _mm512_mullo_epi32(a, b) { i32x4_mul(a, b) }
    _mm_mullo_epi64 _mm256_mullo_epi64 _mm512_mullo_epi64(a, b) { i64x2_mul(a, b) }
    _mm_mul_epu32 _mm256_mul_epu32 _mm512_mul_epu32(a, b) { u64x2_extmul_low_u32x4(i32x4_shuffle::<0, 2, 0, 2>(a, a), i32x4_shuffle::<0, 2, 0, 2>(b, b)) }
    _mm_unpacklo_epi64 _mm256_unpacklo_epi64 _mm512_unpacklo_epi64(a, b) { i64x2_shuffle::<0, 2>(a, b) }
    _mm_unpackhi_epi64 _mm256_unpackhi_epi64 _mm512_unpackhi_epi64(a, b) { i64x2_shuffle::<1, 3>(a, b) }
    _mm_unpacklo_epi32 _mm256_unpacklo_epi32 _mm512_unpacklo_epi32(a, b) { i32x4_shuffle::<0, 4, 1, 5>(a, b) }
    _mm_unpackhi_epi32 _mm256_unpackhi_epi32 _mm512_unpackhi_epi32(a, b) { i32x4_shuffle::<2, 6, 3, 7>(a, b) }
    _mm_slli_epi64 _mm256_slli_epi64 _mm512_slli_epi64<N: u32>(a) { i64x2_shl(a, N as u32) }
    _mm_srli_epi64 _mm256_srli_epi64 _mm512_srli_epi64<N: u32>(a) { u64x2_shr(a, N as u32) }
    _mm_rol_epi64 _mm256_rol_epi64 _mm512_rol_epi64<N: i32>(a) { if N & 63 == 0 { a } else { v128_or(i64x2_shl(a, N as u32 & 63), u64x2_shr(a, 64 - (N as u32 & 63))) } }
    _mm_ror_epi32 _mm256_ror_epi32 _mm512_ror_epi32<N: i32>(a) { match N { 16 => i8x16_shuffle::<2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13>(a, a), 8 => i8x16_shuffle::<1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12>(a, a), _ => v128_or(u32x4_shr(a, N as u32), i32x4_shl(a, 32 - N as u32)) } }
    _mm_ternarylogic_epi64 _mm256_ternarylogic_epi64 _mm512_ternarylogic_epi64<M: i32>(a, b, c) {
        match M { 0x96 => v128_xor(a, v128_xor(b, c)), 0x78 => v128_xor(a, v128_and(b, c)), 0xca => v128_bitselect(b, c, a), 0xd2 => v128_xor(a, v128_andnot(c, b)), _ => { let mut o = u64x2_splat(0); let n = |x: v128, y: bool| if y { x } else { v128_not(x) };
            let mut i = 0; while i < 8 { if M >> i & 1 == 1 { o = v128_or(o, v128_and(n(a, i & 4 != 0), v128_and(n(b, i & 2 != 0), n(c, i & 1 != 0)))); } i += 1; } o } } }
    _mm_clmulepi64_si128 _mm256_clmulepi64_epi128 _mm512_clmulepi64_epi128<M: i32>(a, b) { clmul(if M & 1 == 1 { i64x2_shuffle::<1, 1>(a, a) } else { a }, if M & 16 == 16 { i64x2_shuffle::<1, 1>(b, b) } else { b }) }
}
type W8 = [u64; 8]; type D16 = [u32; 16]; type B64 = [u8; 64];
f! {
    fn _mm_setzero_si128() -> v128 { u64x2_splat(0) }
    fn _mm_set1_epi64x(x: i64) -> v128 { i64x2_splat(x) }
    fn _mm_set_epi64x(h: i64, l: i64) -> v128 { i64x2(l, h) }
    fn _mm_cvtsi64_si128(x: i64) -> v128 { i64x2(x, 0) }
    fn _mm_cvtsi128_si64(a: v128) -> i64 { i64x2_extract_lane::<0>(a) }
    fn _mm_extract_epi64<I>(a: v128) -> i64 { if I == 0 { i64x2_extract_lane::<0>(a) } else { i64x2_extract_lane::<1>(a) } }
    fn _mm_shuffle_epi32<M>(a: v128) -> v128 { match M { 0x39 => i32x4_shuffle::<1, 2, 3, 0>(a, a), 0x4e => i32x4_shuffle::<2, 3, 0, 1>(a, a), 0x93 => i32x4_shuffle::<3, 0, 1, 2>(a, a), _ => unreachable!() } }
    fn _mm_loadu_si128(p: *const v128) -> v128 { v128_load(p) }
    fn _mm_loadl_epi64(p: *const v128) -> v128 { v128_load64_zero(p as _) }
    fn _mm_storeu_si128(p: *mut v128, a: v128) { v128_store(p, a) }
    fn _mm_storel_epi64(p: *mut v128, a: v128) { v128_store64_lane::<0>(a, p as _) }
    fn _mm_prefetch<H>(_p: *const i8) { }
    fn _mm256_loadu_si256(p: *const __m256i) -> __m256i { let p = p as *const v128; __m256i([v128_load(p), v128_load(p.add(1))]) }
    fn _mm256_storeu_si256(p: *mut __m256i, a: __m256i) { let p = p as *mut v128; v128_store(p, a.0[0]); v128_store(p.add(1), a.0[1]) }
    fn _mm256_set_m128i(hi: v128, lo: v128) -> __m256i { __m256i([lo, hi]) }
    fn _mm256_set1_epi64x(x: i64) -> __m256i { __m256i([i64x2_splat(x); 2]) }
    fn _mm256_castsi256_si128(a: __m256i) -> v128 { a.0[0] }
    fn _mm256_extracti128_si256<I>(a: __m256i) -> v128 { a.0[I as usize] }
    fn _mm512_setzero_si512() -> __m512i { __m512i([u64x2_splat(0); 4]) }
    fn _mm512_set1_epi64(x: i64) -> __m512i { __m512i([i64x2_splat(x); 4]) }
    fn _mm512_set1_epi32(x: i32) -> __m512i { __m512i([i32x4_splat(x); 4]) }
    fn _mm512_set1_epi8(x: i8) -> __m512i { __m512i([i8x16_splat(x); 4]) }
    fn _mm512_setr_epi32(a: i32, b: i32, c: i32, d: i32, e: i32, f: i32, g: i32, h: i32, i: i32, j: i32, k: i32, l: i32, m: i32, n: i32, o: i32, p: i32) -> __m512i { __m512i([i32x4(a, b, c, d), i32x4(e, f, g, h), i32x4(i, j, k, l), i32x4(m, n, o, p)]) }
    fn _mm512_setr_epi64(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> __m512i { __m512i([i64x2(a, b), i64x2(c, d), i64x2(e, f), i64x2(g, h)]) }
    fn _mm512_loadu_si512(p: *const __m512i) -> __m512i { let p = p as *const v128; __m512i([v128_load(p), v128_load(p.add(1)), v128_load(p.add(2)), v128_load(p.add(3))]) }
    fn _mm512_storeu_si512(p: *mut __m512i, a: __m512i) { let p = p as *mut v128; for i in 0..4 { v128_store(p.add(i), a.0[i]); } }
    fn _mm512_cvtsi512_si32(a: __m512i) -> i32 { i32x4_extract_lane::<0>(a.0[0]) }
    fn _mm512_castsi512_si256(a: __m512i) -> __m256i { __m256i([a.0[0], a.0[1]]) }
    fn _mm512_castsi512_si128(a: __m512i) -> v128 { a.0[0] }
    fn _mm512_extracti64x4_epi64<I>(a: __m512i) -> __m256i { __m256i([a.0[2 * I as usize], a.0[2 * I as usize + 1]]) }
    fn _mm512_broadcast_i32x4(a: v128) -> __m512i { __m512i([a; 4]) }
    fn _mm512_shuffle_i32x4<M>(a: __m512i, b: __m512i) -> __m512i { let m = M as usize; __m512i([a.0[m & 3], a.0[m >> 2 & 3], b.0[m >> 4 & 3], b.0[m >> 6 & 3]]) }
    fn _mm512_shuffle_i64x2<M>(a: __m512i, b: __m512i) -> __m512i { _mm512_shuffle_i32x4::<M>(a, b) }
    fn _mm512_alignr_epi64<N>(a: __m512i, b: __m512i) -> __m512i { let x: [u64; 16] = t([b, a]); t(std::array::from_fn::<u64, 8, _>(|i| x[i + (N as usize & 7)])) }
    fn words_of(m: u8) -> __m512i { let x = u64x2_splat(m as u64); __m512i([0u32, 2, 4, 6].map(|i| { let b = u64x2(1 << i, 2 << i); i64x2_eq(v128_and(x, b), b) })) }
    fn _mm512_mask_xor_epi64(s: __m512i, m: u8, a: __m512i, b: __m512i) -> __m512i { _mm512_ternarylogic_epi64::<0xca>(words_of(m), _mm512_xor_si512(a, b), s) }
    fn _mm512_maskz_mov_epi64(m: u8, a: __m512i) -> __m512i { _mm512_and_si512(words_of(m), a) }
    fn _mm512_maskz_loadu_epi64(m: u8, p: *const i64) -> __m512i { if m == 255 { _mm512_loadu_si512(p as _) } else { t(std::array::from_fn::<i64, 8, _>(|i| if m >> i & 1 == 1 { p.add(i).read_unaligned() } else { 0 })) } }
    fn _mm512_mask_storeu_epi64(p: *mut i64, m: u8, a: __m512i) { let a: [i64; 8] = t(a); for i in 0..8 { if m >> i & 1 == 1 { p.add(i).write_unaligned(a[i]); } } }
    fn _mm512_test_epi64_mask(a: __m512i, b: __m512i) -> u8 { let x: W8 = t(_mm512_and_si512(a, b)); (0..8).fold(0, |s, i| s | ((x[i] != 0) as u8) << i) }
    fn _mm512_testn_epi64_mask(a: __m512i, b: __m512i) -> u8 { !_mm512_test_epi64_mask(a, b) }
    fn _mm512_testn_epi32_mask(a: __m512i, b: __m512i) -> u16 { let mut o = 0; for i in 0..4 { o |= (i32x4_bitmask(i32x4_eq(v128_and(a.0[i], b.0[i]), i32x4_splat(0))) as u16) << (4 * i); } o }
    fn _mm512_cmpge_epi64_mask(a: __m512i, b: __m512i) -> u8 { let mut o = 0; for i in 0..4 { o |= i64x2_bitmask(i64x2_ge(a.0[i], b.0[i])) << (2 * i); } o }
    fn _mm512_sllv_epi64(a: __m512i, n: __m512i) -> __m512i { let (a, n): (W8, W8) = (t(a), t(n)); t(std::array::from_fn::<u64, 8, _>(|i| if n[i] > 63 { 0 } else { a[i] << n[i] })) }
    fn _mm512_srlv_epi64(a: __m512i, n: __m512i) -> __m512i { let (a, n): (W8, W8) = (t(a), t(n)); t(std::array::from_fn::<u64, 8, _>(|i| if n[i] > 63 { 0 } else { a[i] >> n[i] })) }
    fn _mm512_permutexvar_epi32(ix: __m512i, a: __m512i) -> __m512i { let (i, a): (D16, D16) = (t(ix), t(a)); t(std::array::from_fn::<u32, 16, _>(|k| a[i[k] as usize & 15])) }
    fn _mm512_permutexvar_epi64(ix: __m512i, a: __m512i) -> __m512i { let (i, a): (W8, W8) = (t(ix), t(a)); t(std::array::from_fn::<u64, 8, _>(|k| a[i[k] as usize & 7])) }
    fn _mm512_permutexvar_epi8(ix: __m512i, a: __m512i) -> __m512i { let (i, a): (B64, B64) = (t(ix), t(a)); t(std::array::from_fn::<u8, 64, _>(|k| a[i[k] as usize & 63])) }
    fn _mm512_permutex2var_epi64(a: __m512i, ix: __m512i, b: __m512i) -> __m512i { let (x, i): ([u64; 16], W8) = (t([a, b]), t(ix)); t(std::array::from_fn::<u64, 8, _>(|k| x[i[k] as usize & 15])) }
    fn _mm512_i32gather_epi32<S>(i: __m512i, p: *const i32) -> __m512i { let i: [i32; 16] = t(i); t(i.map(|i| p.byte_offset((i * S) as isize).read_unaligned())) }
    fn _mm512_i32scatter_epi32<S>(p: *mut i32, i: __m512i, a: __m512i) { let (i, a): ([i32; 16], [i32; 16]) = (t(i), t(a)); for k in 0..16 { p.byte_offset((i[k] * S) as isize).write_unaligned(a[k]); } }
    fn _mm512_i64scatter_epi64<S>(p: *mut i64, i: __m512i, a: __m512i) { let (i, a): ([i64; 8], [i64; 8]) = (t(i), t(a)); for k in 0..8 { p.byte_offset((i[k] * S as i64) as isize).write_unaligned(a[k]); } }
    fn _mm512_i64gather_epi64<S>(i: __m512i, p: *const i64) -> __m512i { let i: [i64; 8] = t(i); t(i.map(|i| p.byte_offset((i * S as i64) as isize).read_unaligned())) }
    fn _mm512_mask_i64gather_epi64<S>(s: __m512i, m: u8, i: __m512i, p: *const i64) -> __m512i { let (i, s): ([i64; 8], [i64; 8]) = (t(i), t(s)); t(std::array::from_fn::<i64, 8, _>(|k| if m >> k & 1 == 1 { p.byte_offset((i[k] * S as i64) as isize).read_unaligned() } else { s[k] })) }
    fn _mm512_i32gather_epi64<S>(i: __m256i, p: *const i64) -> __m512i { let i: [i32; 8] = t(i); t(i.map(|i| p.byte_offset((i * S) as isize).read_unaligned())) }
    fn _mm512_mask_i32gather_epi64<S>(s: __m512i, m: u8, i: __m256i, p: *const i64) -> __m512i { let (i, s): ([i32; 8], [i64; 8]) = (t(i), t(s)); t(std::array::from_fn::<i64, 8, _>(|k| if m >> k & 1 == 1 { p.byte_offset((i[k] * S) as isize).read_unaligned() } else { s[k] })) }
    fn _mm512_gf2p8affine_epi64_epi8<B>(x: __m512i, m: __m512i) -> __m512i { let (x, m): ([[u8; 8]; 8], W8) = (t(x), t(m)); t(std::array::from_fn::<[u8; 8], 8, _>(|q| x[q].map(|b| { let mut o = B as u8; for i in 0..8 { o ^= (((m[q] >> (8 * (7 - i)) & 255) as u8 & b).count_ones() as u8 & 1) << i; } o }))) }
    fn _rdseed64_step(x: &mut u64) -> i32 { let mut b = [0; 8]; if !crate::os::random(&mut b) { return 0; } *x = u64::from_le_bytes(b); 1 }
}
pub const _MM_HINT_ET0: i32 = 7; pub const _MM_HINT_T1: i32 = 2;
