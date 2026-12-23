//! h_t(k, m): first 32 bytes of output block t of keyed BLAKE3 on a 64-byte message (one compression).
use crate::arch::*;
pub type Dg = [u64; 4];
pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
pub const GI: [[usize; 4]; 8] = [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]];
/// block length 64; flags CHUNK_START | CHUNK_END | ROOT | KEYED_HASH
pub const LF: u64 = 64 | (27 << 32);
/// Tags below 8 belong to the proof system (numbered as in ../blake3-proof; trees here run under derived keys), tags from 8 to 15 to applications.
pub const T_TR: u64 = 1; pub const T_PRG: u64 = 5; pub const T_ACC: u64 = 6; pub const T_APP: u64 = 8;
/// tweak = tag(4) | level(4) | step(10) | index(40)
pub const fn tweak(tag: u64, level: u64, step: u64, idx: u64) -> u64 { tag << 54 | level << 50 | step << 40 | idx }
/// Number of the registry, below 16. It takes the level field of the tag from which proof and fold keys derive.
pub const GEN: u64 = 0;
const fn sched() -> [[usize; 16]; 7] { let mut s = [[0; 16]; 7]; let mut i = 0; while i < 16 { s[0][i] = i; i += 1; }
    let mut r = 1; while r < 7 { let mut i = 0; while i < 16 { s[r][i] = s[r - 1][PERM[i]]; i += 1; } r += 1; } s }
pub const SCHED: [[usize; 16]; 7] = sched();

pub fn compress_ref(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg {
    let k: [u32; 8] = unsafe { std::mem::transmute(*k) }; let m: [u32; 16] = unsafe { std::mem::transmute(*m) };
    let mut v = [k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],IV[0],IV[1],IV[2],IV[3],t as u32,(t >> 32) as u32,lf as u32,(lf >> 32) as u32];
    macro_rules! g { ($r:expr, $g:expr) => { let [a, b, c, d] = GI[$g];
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * $g]]); v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]); v[b] = (v[b] ^ v[c]).rotate_right(12);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * $g + 1]]); v[d] = (v[d] ^ v[a]).rotate_right(8);
        v[c] = v[c].wrapping_add(v[d]); v[b] = (v[b] ^ v[c]).rotate_right(7); } }
    macro_rules! r { ($r:expr) => { g!($r,0); g!($r,1); g!($r,2); g!($r,3); g!($r,4); g!($r,5); g!($r,6); g!($r,7); } }
    r!(0); r!(1); r!(2); r!(3); r!(4); r!(5); r!(6);
    let o: [u32; 8] = std::array::from_fn(|i| v[i] ^ v[i + 8]);
    unsafe { std::mem::transmute(o) }
}
const fn midx() -> [[u32; 16]; 7] { let mut o = [[0; 16]; 7]; let mut r = 0; while r < 7 { let mut i = 0; while i < 16 { o[r][i] = SCHED[r][(i / 8) * 8 + 2 * (i % 4) + i / 4 % 2] as u32; i += 1; } r += 1; } o }
/// the same compression with the four G calls in one 128-bit vector
pub fn compress(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> Dg { if cfg!(target_feature = "avx512vl") { compress64(k, m, t, lf)[0] } else { compress_ref(k, m, t, lf) } }
/// the whole 64-byte output block
#[inline(always)] pub fn compress64(k: &Dg, m: &[u64; 8], t: u64, lf: u64) -> [Dg; 2] { unsafe { const MI: [[u32; 16]; 7] = midx(); let m = _mm512_loadu_si512(m.as_ptr() as *const _); let p = k.as_ptr() as *const __m128i;
    let (mut a, mut b, mut c, mut d) = (_mm_loadu_si128(p), _mm_loadu_si128(p.add(1)), _mm_loadu_si128(IV.as_ptr() as *const _), _mm_set_epi64x(lf as i64, t as i64));
    macro_rules! g { ($x:expr, $y:expr) => { a = _mm_add_epi32(_mm_add_epi32(a, $x), b); d = _mm_ror_epi32::<16>(_mm_xor_si128(d, a)); c = _mm_add_epi32(c, d); b = _mm_ror_epi32::<12>(_mm_xor_si128(b, c));
        a = _mm_add_epi32(_mm_add_epi32(a, $y), b); d = _mm_ror_epi32::<8>(_mm_xor_si128(d, a)); c = _mm_add_epi32(c, d); b = _mm_ror_epi32::<7>(_mm_xor_si128(b, c)); } }
    for r in 0..7 { let x: [__m128i; 4] = std::mem::transmute(_mm512_permutexvar_epi32(_mm512_loadu_si512(MI[r].as_ptr() as *const _), m));
        g!(x[0], x[1]); b = _mm_shuffle_epi32::<0x39>(b); c = _mm_shuffle_epi32::<0x4e>(c); d = _mm_shuffle_epi32::<0x93>(d); g!(x[2], x[3]); b = _mm_shuffle_epi32::<0x93>(b); c = _mm_shuffle_epi32::<0x4e>(c); d = _mm_shuffle_epi32::<0x39>(d); }
    std::mem::transmute([_mm_xor_si128(a, c), _mm_xor_si128(b, d), _mm_xor_si128(c, _mm_loadu_si128(p)), _mm_xor_si128(d, _mm_loadu_si128(p.add(1)))]) } }
/// Fixed message block of the PRG calls, which take the seed as key and the position as counter. Word i is IV word i mod 8, rotated left by i.
#[inline(always)] pub unsafe fn fill() -> [V; 16] { std::array::from_fn(|i| _mm512_set1_epi32(IV[i % 8].rotate_left(i as u32) as i32)) }
pub fn h(t: u64, k: &Dg, m: &[u64; 8]) -> Dg { compress(k, m, t, LF) }
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg { h(t, a, &[b[0],b[1],b[2],b[3],c[0],c[1],c[2],c[3]]) }

pub type V = __m512i;
/// 16 compressions; returns all 16 output words (the XOF block).
#[inline(always)]
pub unsafe fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V) -> [V; 16] { compress16l(k, m, tlo, thi, LF) }
#[inline(always)]
pub unsafe fn compress16l(k: &[V; 8], m: &[V; 16], tlo: V, thi: V, lf: u64) -> [V; 16] {
    let s = |x: u32| _mm512_set1_epi32(x as i32);
    let mut v = [k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],s(IV[0]),s(IV[1]),s(IV[2]),s(IV[3]),tlo,thi,s(lf as u32),s((lf >> 32) as u32)];
    macro_rules! g { ($r:expr, $g:expr) => { let [a, b, c, d] = GI[$g];
        v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], m[SCHED[$r][2 * $g]]), v[b]); v[d] = _mm512_ror_epi32::<16>(_mm512_xor_si512(v[d], v[a]));
        v[c] = _mm512_add_epi32(v[c], v[d]); v[b] = _mm512_ror_epi32::<12>(_mm512_xor_si512(v[b], v[c]));
        v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], m[SCHED[$r][2 * $g + 1]]), v[b]); v[d] = _mm512_ror_epi32::<8>(_mm512_xor_si512(v[d], v[a]));
        v[c] = _mm512_add_epi32(v[c], v[d]); v[b] = _mm512_ror_epi32::<7>(_mm512_xor_si512(v[b], v[c])); } }
    macro_rules! r { ($r:expr) => { g!($r,0); g!($r,1); g!($r,2); g!($r,3); g!($r,4); g!($r,5); g!($r,6); g!($r,7); } }
    r!(0); r!(1); r!(2); r!(3); r!(4); r!(5); r!(6);
    std::array::from_fn(|i| if i < 8 { _mm512_xor_si512(v[i], v[i + 8]) } else { _mm512_xor_si512(v[i], k[i - 8]) })
}
/// tweaks base + i for lanes i (no carry out of the low 32 bits is assumed by callers: index < 2^32)
#[inline(always)]
pub unsafe fn tw16(base: u64) -> (V, V) {
    (_mm512_add_epi32(_mm512_set1_epi32(base as u32 as i32), _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)), _mm512_set1_epi32((base >> 32) as i32))
}
#[inline(always)]
pub unsafe fn transpose16(x: &mut [V; 16]) {
    let mut a = *x;
    for i in 0..8 { let (p, q) = (x[2 * i], x[2 * i + 1]); a[2 * i] = _mm512_unpacklo_epi32(p, q); a[2 * i + 1] = _mm512_unpackhi_epi32(p, q); }
    let mut b = a;
    for i in 0..4 { let o = 4 * i; b[o] = _mm512_unpacklo_epi64(a[o], a[o + 2]); b[o + 1] = _mm512_unpackhi_epi64(a[o], a[o + 2]);
        b[o + 2] = _mm512_unpacklo_epi64(a[o + 1], a[o + 3]); b[o + 3] = _mm512_unpackhi_epi64(a[o + 1], a[o + 3]); }
    for i in 0..4 {
        let l0 = _mm512_shuffle_i32x4::<0x88>(b[i], b[4 + i]); let h0 = _mm512_shuffle_i32x4::<0xdd>(b[i], b[4 + i]);
        let l1 = _mm512_shuffle_i32x4::<0x88>(b[8 + i], b[12 + i]); let h1 = _mm512_shuffle_i32x4::<0xdd>(b[8 + i], b[12 + i]);
        x[i] = _mm512_shuffle_i32x4::<0x88>(l0, l1); x[8 + i] = _mm512_shuffle_i32x4::<0xdd>(l0, l1);
        x[4 + i] = _mm512_shuffle_i32x4::<0x88>(h0, h1); x[12 + i] = _mm512_shuffle_i32x4::<0xdd>(h0, h1); }
}
#[inline(always)]
pub unsafe fn bcast(k: &Dg) -> [V; 8] { let k: [i32; 8] = std::mem::transmute(*k); std::array::from_fn(|i| _mm512_set1_epi32(k[i])) }
/// n pseudorandom words from a seed (prover randomness).
pub fn prg(seed: &Dg, stream: u64, n: usize) -> Vec<u64> { assert!(stream < 1024 && (n as u64) < 1 << 34, "stream or length overflows its tweak field");
    let mut o = vec![0u64; (n + 127) / 128 * 128];
    unsafe { let k = bcast(seed); let z = fill();
        for (c, ch) in o.chunks_mut(128).enumerate() { let (a, b) = tw16(tweak(T_PRG, 1, stream, 16 * c as u64)); let r = compress16(&k, &z, a, b);
            for i in 0..16 { _mm512_storeu_si512(ch.as_mut_ptr().add(8 * i) as *mut _, r[i]); } } }
    o.truncate(n); o
}
/// n words from the hardware random source.
pub fn true_words(n: usize) -> Vec<u64> { (0..n).map(|_| { let mut x = 0; while unsafe { _rdseed64_step(&mut x) } == 0 {} x }).collect() }
/// Least nonce in the last message word (by the length in lf) such that the compression has g low zero bits.
pub fn grind(lf: u64, k: &Dg, m: &[u64; 8], g: u32) -> Option<u64> { grind_from(lf, k, m, g, 0) }
/// The same, counting from n0 (a multiple of 2^32).
pub fn grind_from(lf: u64, k: &Dg, m: &[u64; 8], g: u32, n0: u64) -> Option<u64> { grind_at(0, lf, (lf & 255) as usize / 8 - 1, k, m, g, n0) }
/// The same with counter t and the nonce in message word pos.
pub fn grind_at(t: u64, lf: u64, pos: usize, k: &Dg, m: &[u64; 8], g: u32, n0: u64) -> Option<u64> {
    use rayon::prelude::*;
    if g == 0 { return Some(n0); }
    let mask = ((1u64 << g) - 1) as u32 as i32; assert!(g <= 30);
    let nt = rayon::current_num_threads() as u64; let ch = 1u64 << 13;
    let cap = 1u64 << (g + 8).min(32); // fails with probability e^-256 for g <= 24, e^-16 at g = 28 (public proofs only)
    for round in 0..cap.div_ceil(ch * nt) {
        let r = (0..nt).into_par_iter().filter_map(|w| unsafe {
            let kk = bcast(k); let mm: [i32; 16] = std::mem::transmute(*m); let mut mv: [V; 16] = std::array::from_fn(|i| _mm512_set1_epi32(mm[i]));
            let s = (round * nt + w) * ch;
            for n in (s..s + ch).step_by(16) { let (a, b) = tw16(n0 + n); let p = 2 * pos; mv[p] = a; mv[p + 1] = b;
                let o = compress16l(&kk, &mv, _mm512_set1_epi32(t as i32), _mm512_set1_epi32((t >> 32) as i32), lf);
                let z = _mm512_testn_epi32_mask(o[0], _mm512_set1_epi32(mask));
                if z != 0 { return Some(n + z.trailing_zeros() as u64); } }
            None }).min();
        if let Some(n) = r { return (n < cap).then_some(n0 + n); }
    }
    None
}

/// length and flags of block i of a keyed_hash message of n words (chunk counter i / 16; ROOT only if there is one chunk)
pub const fn lfk(i: usize, n: usize) -> u64 { let last = (if n == 0 { 0 } else { n - 1 }) / 8; (if i == last { 8 * (n - 8 * last) } else { 64 }) as u64 | (16 | (i % 16 == 0) as u64 | 2 * (i == last || i % 16 == 15) as u64 | 8 * (i == last && last < 16) as u64) << 32 }
pub const CTX: &str = "pq shielded zsol proof keys";
pub fn by(w: &[u64]) -> &[u8] { unsafe { std::slice::from_raw_parts(w.as_ptr() as *const u8, 8 * w.len()) } }
/// keyed_hash by the blake3 crate
pub fn kh(k: &Dg, w: &[u64]) -> Dg { unsafe { std::mem::transmute(*blake3::keyed_hash(&std::mem::transmute(*k), by(w)).as_bytes()) } }
pub fn plain(w: &[u64]) -> Dg { unsafe { std::mem::transmute(*blake3::hash(by(w)).as_bytes()) } }
pub fn ctxkey() -> Dg { ctx_of(CTX) }
/// Context of the fold keys under Kdf::Words.
pub const CTX_FOLD: &str = "pq shielded zsol fold keys";
/// the context key of derive_key, for a context of at most 64 bytes
pub fn ctx_of(s: &str) -> Dg { let mut m = [0u8; 64]; m[..s.len()].copy_from_slice(s.as_bytes()); unsafe { compress(&std::mem::transmute(IV), &std::mem::transmute(m), 0, s.len() as u64 | 43 << 32) } }
pub const LFD: u64 = 8 | 75 << 32;
/// (tree key, transcript key) = 64 bytes of derive_key(CTX, tag word), by the blake3 crate
pub fn keys(tag: u64) -> [Dg; 2] { let mut o = [0u8; 64]; blake3::Hasher::new_derive_key(CTX).update(&tag.to_le_bytes()).finalize_xof().fill(&mut o); unsafe { std::mem::transmute(o) } }
pub fn khb(k: &Dg, b: &[u8]) -> Dg { unsafe { std::mem::transmute(*blake3::keyed_hash(&std::mem::transmute(*k), b).as_bytes()) } }
/// class constants, xored into a derived key: trees 0 leaf, i node at height i, 31 root; transcripts the step number
pub fn cls(i: usize) -> &'static Dg { static T: std::sync::OnceLock<Vec<Dg>> = std::sync::OnceLock::new(); &T.get_or_init(|| (0..1024u64).map(|i| unsafe { std::mem::transmute(blake3::derive_key("pq shielded zsol proof class", &i.to_le_bytes())) }).collect())[i] }
pub fn kx(k: &Dg, i: usize) -> Dg { let c = cls(i); std::array::from_fn(|j| k[j] ^ c[j]) }
/// Digest of a region's text.
pub fn region_digest(v: &[u64]) -> Dg { plain(v) }
