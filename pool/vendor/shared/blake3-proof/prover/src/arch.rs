//! The x86 intrinsics of this crate; on AArch64, the same functions on NEON registers.
#[cfg(target_arch = "x86_64")]
pub use std::arch::x86_64::*;
#[cfg(target_arch = "wasm32")]
#[path = "arch_wasm.rs"] mod wasm;
#[cfg(target_arch = "wasm32")]
pub use wasm::*;
#[cfg(target_arch = "aarch64")]
pub use neon::*;
#[cfg(target_arch = "aarch64")]
#[allow(non_camel_case_types, clippy::missing_safety_doc)]
mod neon {
    use std::arch::aarch64::*;
    use std::mem::transmute as t;
    pub type __m128i = uint64x2_t;
    #[derive(Clone, Copy)] #[repr(C, align(32))] pub struct __m256i(pub [__m128i; 2]);
    #[derive(Clone, Copy)] #[repr(C, align(64))] pub struct __m512i(pub [__m128i; 4]);
    macro_rules! f { ($(fn $n:ident($($a:ident: $t:ty),*) $(-> $r:ty)? $b:block)*) => { $(#[inline(always)] pub unsafe fn $n($($a: $t),*) $(-> $r)? $b)* } }
    /// A function on 128 bits, and the same on each part of 256 and of 512 bits.
    macro_rules! wide { ($($x:ident $y:ident $z:ident($($a:ident),*; $($i:ident),*) $b:block)*) => { $(
        #[inline(always)] pub unsafe fn $x($($a: __m128i,)* $($i: i32),*) -> __m128i $b
        #[inline(always)] pub unsafe fn $y($($a: __m256i,)* $($i: i32),*) -> __m256i { __m256i([$x($($a.0[0],)* $($i),*), $x($($a.0[1],)* $($i),*)]) }
        #[inline(always)] pub unsafe fn $z($($a: __m512i,)* $($i: i32),*) -> __m512i { __m512i([$x($($a.0[0],)* $($i),*), $x($($a.0[1],)* $($i),*), $x($($a.0[2],)* $($i),*), $x($($a.0[3],)* $($i),*)]) }
    )* } }
    wide! {
        _mm_xor_si128 _mm256_xor_si256 _mm512_xor_si512(a, b;) { veorq_u64(a, b) }
        _mm_and_si128 _mm256_and_si256 _mm512_and_si512(a, b;) { vandq_u64(a, b) }
        _mm_add_epi64 _mm256_add_epi64 _mm512_add_epi64(a, b;) { vaddq_u64(a, b) }
        _mm_add_epi32 _mm256_add_epi32 _mm512_add_epi32(a, b;) { t(vaddq_u32(t(a), t(b))) }
        _mm_mullo_epi32 _mm256_mullo_epi32 _mm512_mullo_epi32(a, b;) { t(vmulq_u32(t(a), t(b))) }
        _mm_unpacklo_epi64 _mm256_unpacklo_epi64 _mm512_unpacklo_epi64(a, b;) { vzip1q_u64(a, b) }
        _mm_unpackhi_epi64 _mm256_unpackhi_epi64 _mm512_unpackhi_epi64(a, b;) { vzip2q_u64(a, b) }
        _mm_unpacklo_epi32 _mm256_unpacklo_epi32 _mm512_unpacklo_epi32(a, b;) { t(vzip1q_u32(t(a), t(b))) }
        _mm_unpackhi_epi32 _mm256_unpackhi_epi32 _mm512_unpackhi_epi32(a, b;) { t(vzip2q_u32(t(a), t(b))) }
        _mm_slli_epi64 _mm256_slli_epi64 _mm512_slli_epi64(a; n) { vshlq_u64(a, vdupq_n_s64(n as i64)) }
        _mm_srli_epi64 _mm256_srli_epi64 _mm512_srli_epi64(a; n) { vshlq_u64(a, vdupq_n_s64(-n as i64)) }
        _mm_ternarylogic_epi64 _mm256_ternarylogic_epi64 _mm512_ternarylogic_epi64(a, b, c; m) {
            match m { 0x96 => veorq_u64(a, veorq_u64(b, c)), 0x78 => veorq_u64(a, vandq_u64(b, c)), 0xca => vbslq_u64(a, b, c), _ => unreachable!() } }
        _mm_clmulepi64_si128 _mm256_clmulepi64_epi128 _mm512_clmulepi64_epi128(a, b; m) {
            match m { 0 => t(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b))), 0x11 => t(vmull_high_p64(t(a), t(b))),
                1 => t(vmull_high_p64(t(a), t(vdupq_laneq_u64::<0>(b)))), _ => t(vmull_high_p64(t(vdupq_laneq_u64::<0>(a)), t(b))) } }
    }
    f! {
        fn _mm_setzero_si128() -> __m128i { vdupq_n_u64(0) }
        fn _mm_set1_epi64x(x: i64) -> __m128i { vdupq_n_u64(x as u64) }
        fn _mm_cvtsi64_si128(x: i64) -> __m128i { vcombine_u64(vcreate_u64(x as u64), vcreate_u64(0)) }
        fn _mm_cvtsi128_si64(a: __m128i) -> i64 { vgetq_lane_u64::<0>(a) as i64 }
        fn _mm_loadu_si128(p: *const __m128i) -> __m128i { p.read_unaligned() }
        fn _mm_loadl_epi64(p: *const __m128i) -> __m128i { _mm_cvtsi64_si128((p as *const i64).read_unaligned()) }
        fn _mm_storeu_si128(p: *mut __m128i, a: __m128i) { p.write_unaligned(a) }
        fn _mm_storel_epi64(p: *mut __m128i, a: __m128i) { (p as *mut i64).write_unaligned(_mm_cvtsi128_si64(a)) }
        fn _mm256_loadu_si256(p: *const __m256i) -> __m256i { p.read_unaligned() }
        fn _mm256_storeu_si256(p: *mut __m256i, a: __m256i) { p.write_unaligned(a) }
        fn _mm256_set_m128i(hi: __m128i, lo: __m128i) -> __m256i { __m256i([lo, hi]) }
        fn _mm512_setzero_si512() -> __m512i { __m512i([vdupq_n_u64(0); 4]) }
        fn _mm512_set1_epi64(x: i64) -> __m512i { __m512i([vdupq_n_u64(x as u64); 4]) }
        fn _mm512_set1_epi32(x: i32) -> __m512i { __m512i([t(vdupq_n_s32(x)); 4]) }
        fn _mm512_setr_epi32(a: i32, b: i32, c: i32, d: i32, e: i32, f: i32, g: i32, h: i32, i: i32, j: i32, k: i32, l: i32, m: i32, n: i32, o: i32, p: i32) -> __m512i { t([a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]) }
        fn _mm512_loadu_si512(p: *const __m512i) -> __m512i { p.read_unaligned() }
        fn _mm512_storeu_si512(p: *mut __m512i, a: __m512i) { p.write_unaligned(a) }
        fn _mm512_cvtsi512_si32(a: __m512i) -> i32 { vgetq_lane_u64::<0>(a.0[0]) as i32 }
        fn _mm512_shuffle_i32x4(a: __m512i, b: __m512i, m: i32) -> __m512i { let m = m as usize; __m512i([a.0[m & 3], a.0[m >> 2 & 3], b.0[m >> 4 & 3], b.0[m >> 6 & 3]]) }
        fn _mm512_shuffle_i64x2(a: __m512i, b: __m512i, m: i32) -> __m512i { _mm512_shuffle_i32x4(a, b, m) }
        fn words_of(m: u8) -> __m512i { let x = vdupq_n_u64(m as u64); __m512i([0, 2, 4, 6].map(|i| vtstq_u64(x, t([1u64 << i, 2u64 << i])))) }
        fn _mm512_mask_xor_epi64(s: __m512i, m: u8, a: __m512i, b: __m512i) -> __m512i { _mm512_ternarylogic_epi64(words_of(m), _mm512_xor_si512(a, b), s, 0xca) }
        fn _mm512_maskz_loadu_epi64(m: u8, p: *const i64) -> __m512i { if m == 255 { _mm512_loadu_si512(p as _) } else { t(std::array::from_fn::<i64, 8, _>(|i| if m >> i & 1 == 1 { *p.add(i) } else { 0 })) } }
        fn _mm512_test_epi64_mask(a: __m512i, b: __m512i) -> u8 { let x: [u64; 8] = t(_mm512_and_si512(a, b)); (0..8).fold(0, |s, i| s | ((x[i] != 0) as u8) << i) }
        fn _mm512_testn_epi32_mask(a: __m512i, b: __m512i) -> u16 {
            let w = |q: usize| vbicq_u32(t([1u32, 2, 4, 8].map(|x| x << (4 * q))), vtstq_u32(t(a.0[q]), t(b.0[q])));
            vaddvq_u32(vorrq_u32(vorrq_u32(w(0), w(1)), vorrq_u32(w(2), w(3)))) as u16 }
        fn _rdseed64_step(x: &mut u64) -> i32 { let mut b = [0; 8]; std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut b).unwrap(); *x = u64::from_le_bytes(b); 1 }
    }
    #[inline(always)] pub unsafe fn _mm512_i32gather_epi64<const S: i32>(i: __m256i, p: *const i64) -> __m512i { let i: [i32; 8] = t(i); t(i.map(|i| *p.byte_offset((i * S) as isize))) }
    #[inline(always)] pub unsafe fn _mm512_mask_i32gather_epi64<const S: i32>(s: __m512i, m: u8, i: __m256i, p: *const i64) -> __m512i { let (i, s): ([i32; 8], [i64; 8]) = (t(i), t(s));
        t(std::array::from_fn::<i64, 8, _>(|k| if m >> k & 1 == 1 { *p.byte_offset((i[k] * S) as isize) } else { s[k] })) }
    #[inline(always)] pub unsafe fn _mm512_castsi512_si256(a: __m512i) -> __m256i { __m256i([a.0[0], a.0[1]]) }
    #[inline(always)] pub unsafe fn _mm256_castsi256_si128(a: __m256i) -> __m128i { a.0[0] }
    #[inline(always)] pub unsafe fn _mm512_extracti64x4_epi64<const I: usize>(a: __m512i) -> __m256i { __m256i([a.0[2 * I], a.0[2 * I + 1]]) }
    #[inline(always)] pub unsafe fn _mm256_extracti128_si256<const I: usize>(a: __m256i) -> __m128i { a.0[I] }
    #[inline(always)] pub unsafe fn _mm_extract_epi64<const I: i32>(a: __m128i) -> i64 { vgetq_lane_u64::<I>(a) as i64 }
    /// Transposes 4 by 4 lanes of 32 bits.
    #[inline(always)] pub unsafe fn transpose4([a, b, c, d]: [__m128i; 4]) -> [__m128i; 4] {
        let (p, q, r, s) = (t(vtrn1q_u32(t(a), t(b))), t(vtrn2q_u32(t(a), t(b))), t(vtrn1q_u32(t(c), t(d))), t(vtrn2q_u32(t(c), t(d))));
        [vzip1q_u64(p, r), vzip1q_u64(q, s), vzip2q_u64(p, r), vzip2q_u64(q, s)] }
    std::arch::global_asm!(include_str!("../../../neon/blake3.s"), options(raw));
    extern "C" { pub fn b3_full(o: *mut __m512i, k: *const __m512i, m: *const __m512i, t: *const __m512i, len: u32, flags: u32);
                 pub fn b3_half(o: *mut __m512i, k: *const __m512i, m: *const __m512i, t: *const __m512i, len: u32, flags: u32); }
}
