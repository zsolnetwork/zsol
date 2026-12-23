// Body of the Gaussian sets (included; the module gives ID, L, ETA, BK, BU, BV, TEXT, C1, C2, tk). Branch-free in source.
use crate::{slot::*, hash::*, code::{decode, encode}}; use base::*; use std::{array::from_fn as ff, sync::OnceLock};
const N: usize = 256; const K: usize = 3; pub const Q: i32 = 65537; const H: i32 = 32768; const J: usize = 11; const _: () = assert!(BU <= 15 && BK <= 14 && ETA <= 4 && L <= 8);
pub const EK: usize = 32 * BK * L; pub const LU: usize = 32 * BU * K; pub const LC: usize = LU + 32 * BV; pub const LS: usize = 4 * K * N + 384; pub const LX: usize = 2 * L * (K + 1) * N; pub const LE: usize = 4 * L * N + 384 + EK; pub const LG: usize = 64 * ETA * (L + K + 1) + LC; type R = [i32; N];
pub const TAGS: [&str; 7] = ["S", "X", "E", "Gc", "Hb", "M", "T"];
pub fn custom(t: usize, id: &[u8]) -> Vec<u8> { [format!("pq shielded zsol/K/{}/", TAGS[t]).as_bytes(), id].concat() }
pub struct Cs { pub tab: [u8; 32], id: [u8; 32], pre: [[u64; 25]; 7], w: [[[i32; 128]; 8]; 2], p: [R; 2], pub t: [R; K + 1] }
pub fn pw(mut b: i64, mut e: usize) -> i64 { let mut r = 1; while e > 0 { if e & 1 == 1 { r = r * b % Q as i64 } b = b * b % Q as i64; e >>= 1 } r }
pub fn cs() -> &'static Cs { static C: OnceLock<Cs> = OnceLock::new(); C.get_or_init(|| { let tb: Vec<u8> = C1.iter().flat_map(|x| x.to_le_bytes()).chain(C2.iter().flatten().flat_map(|x| x.to_le_bytes())).collect(); let tab = by(&hh("dk.tab", &[&tb])); let id = by(&hh("dk.id", &[&[ID], &tab, TEXT.as_bytes()]));
    let pre: [[u64; 25]; 7] = ff(|t| { let c = custom(t, &id); let n = 8 * c.len(); let mut s = [0; 25]; for (i, w) in words(&[&[1, 136, 1, 0, 2, (n >> 8) as u8, n as u8][..], &c].concat()).iter().enumerate() { s[i] = *w } tiny_keccak::keccakf(&mut s); s });
    let mut b = vec![0; 16384]; sponge(pre[6], 136, 4, &[], &mut b); let mut z = b.chunks(4).filter_map(|c| keep(i32::from_le_bytes(c.try_into().unwrap()))); let t = ff(|_| ff(|_| z.next().unwrap()));
    let (ps, ce) = (pw(3, 128), |x: i64| red(x as i32)); let e = |s: usize, i: usize| 2 * (i >> s << s);
    Cs { tab, id, pre, t, w: [ff(|s| ff(|i| ce(pw(ps, e(s, i))))), ff(|s| ff(|i| ce(pw(ps, 512 - e(s, i)))))], p: [ff(|i| ce(pw(ps, i))), ff(|i| ce(pw(ps, 512 - i) * pw(256, 65535) % Q as i64))] } }) }
/// the filter of T
fn keep(w: i32) -> Option<i32> { Some(w & 131071).filter(|x| *x < Q) }
pub fn one(t: usize, x: &[&[u8]], o: &mut [u8]) { sponge(cs().pre[t], 136, 4, x, o) }
#[cfg(not(target_feature = "avx2"))] pub fn four(t: usize, x: &[&[u8]], o: &mut [u8]) { let n = o.len() / 4; for (i, c) in o.chunks_mut(n).enumerate() { let i = [i as u8]; let mut a: [&[u8]; 6] = [&i; 6]; a[1..=x.len()].copy_from_slice(x); one(t, &a[..=x.len()], c) } }
#[cfg(target_feature = "avx2")] pub fn four(t: usize, x: &[&[u8]], o: &mut [u8]) { let mut b = [0u8; 272]; let mut p = 1; for y in x { b[p..p + y.len()].copy_from_slice(y); p += y.len() } b[p] = 4; let m = p / 136 + 1; b[136 * m - 1] |= 128;
    let mut s = cs().pre[t].map(|w| [w; 4]); for l in 0..4 { s[0][l] ^= l as u64 } let n = o.len() / 4; assert!(n % 8 == 0);
    for j in 0..m { if j > 0 { kec4(&mut s) } for i in 0..17 { let w = u64::from_le_bytes(b[136 * j + 8 * i..][..8].try_into().unwrap()); s[i] = s[i].map(|y| y ^ w) } }
    let mut p = 0; while p < n { kec4(&mut s); let e = 136.min(n - p); for l in 0..4 { for (i, c) in o[l * n + p..][..e].chunks_exact_mut(8).enumerate() { c.copy_from_slice(&s[i][l].to_le_bytes()) } } p += 136 } }
#[cfg(target_feature = "avx2")] fn kec4(s: &mut [[u64; 4]; 25]) { use std::arch::x86_64::{__m256i, _mm256_andnot_si256 as n, _mm256_or_si256, _mm256_set1_epi64x, _mm256_slli_epi64, _mm256_srli_epi64, _mm256_xor_si256 as x}; tick(4, 0);
    const RC: [u64; 24] = [1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008];
    macro_rules! r { ($v:expr, $k:literal) => {{ let v = $v; _mm256_or_si256(_mm256_slli_epi64::<$k>(v), _mm256_srli_epi64::<{ 64 - $k }>(v)) }} }
    unsafe { let mut a: [__m256i; 25] = std::mem::transmute(*s); for c in RC {
        let c0 = x(x(x(a[0], a[5]), x(a[10], a[15])), a[20]); let c1 = x(x(x(a[1], a[6]), x(a[11], a[16])), a[21]); let c2 = x(x(x(a[2], a[7]), x(a[12], a[17])), a[22]); let c3 = x(x(x(a[3], a[8]), x(a[13], a[18])), a[23]); let c4 = x(x(x(a[4], a[9]), x(a[14], a[19])), a[24]); let d0 = x(c4, r!(c1, 1)); let d1 = x(c0, r!(c2, 1)); let d2 = x(c1, r!(c3, 1)); let d3 = x(c2, r!(c4, 1)); let d4 = x(c3, r!(c0, 1));
        let b0 = x(a[0], d0); let b10 = r!(x(a[1], d1), 1); let b20 = r!(x(a[2], d2), 62); let b5 = r!(x(a[3], d3), 28); let b15 = r!(x(a[4], d4), 27); let b16 = r!(x(a[5], d0), 36); let b1 = r!(x(a[6], d1), 44); let b11 = r!(x(a[7], d2), 6); let b21 = r!(x(a[8], d3), 55); let b6 = r!(x(a[9], d4), 20); let b7 = r!(x(a[10], d0), 3); let b17 = r!(x(a[11], d1), 10); let b2 = r!(x(a[12], d2), 43); let b12 = r!(x(a[13], d3), 25); let b22 = r!(x(a[14], d4), 39); let b23 = r!(x(a[15], d0), 41); let b8 = r!(x(a[16], d1), 45); let b18 = r!(x(a[17], d2), 15); let b3 = r!(x(a[18], d3), 21); let b13 = r!(x(a[19], d4), 8); let b14 = r!(x(a[20], d0), 18); let b24 = r!(x(a[21], d1), 2); let b9 = r!(x(a[22], d2), 61); let b19 = r!(x(a[23], d3), 56); let b4 = r!(x(a[24], d4), 14);
        a[0] = x(b0, n(b1, b2)); a[1] = x(b1, n(b2, b3)); a[2] = x(b2, n(b3, b4)); a[3] = x(b3, n(b4, b0)); a[4] = x(b4, n(b0, b1)); a[5] = x(b5, n(b6, b7)); a[6] = x(b6, n(b7, b8)); a[7] = x(b7, n(b8, b9)); a[8] = x(b8, n(b9, b5)); a[9] = x(b9, n(b5, b6)); a[10] = x(b10, n(b11, b12)); a[11] = x(b11, n(b12, b13)); a[12] = x(b12, n(b13, b14)); a[13] = x(b13, n(b14, b10)); a[14] = x(b14, n(b10, b11)); a[15] = x(b15, n(b16, b17)); a[16] = x(b16, n(b17, b18)); a[17] = x(b17, n(b18, b19)); a[18] = x(b18, n(b19, b15)); a[19] = x(b19, n(b15, b16)); a[20] = x(b20, n(b21, b22)); a[21] = x(b21, n(b22, b23)); a[22] = x(b22, n(b23, b24)); a[23] = x(b23, n(b24, b20)); a[24] = x(b24, n(b20, b21));
        a[0] = x(a[0], _mm256_set1_epi64x(c as i64)) } *s = std::mem::transmute(a) } }
#[inline(always)] fn red(x: i32) -> i32 { x as i16 as i32 - ((x + H) >> 16) } #[inline(always)] fn fr(x: i32) -> i32 { let x = red(x); x + (x >> 31 & Q) }
#[inline(always)] fn st(y: &mut R, x: &R, w: &[i32; 128]) { for i in 0..128 { y[2 * i] = red(x[i] + x[i + 128]); y[2 * i + 1] = red(red(x[i] - x[i + 128]) * w[i]) } }
#[inline(always)] fn is(x: &mut R, y: &R, w: &[i32; 128]) { for i in 0..128 { let t = red(y[2 * i + 1] * w[i]); x[i] = red(y[2 * i] + t); x[i + 128] = red(y[2 * i] - t) } }
pub fn ntt(a: &mut R) { tk(1, 0); let (c, mut t) = (cs(), [0; N]); for i in 0..N { a[i] = red(red(a[i]) * c.p[0][i]) } for s in [0, 2, 4, 6] { st(&mut t, a, &c.w[0][s]); st(a, &t, &c.w[0][s + 1]) } for x in a { *x = red(*x) } }
pub fn inv(a: &mut R) { tk(1, 0); let (c, mut t) = (cs(), [0; N]); for i in 0..N { a[i] = red(a[i]) } for s in [7, 5, 3, 1] { is(&mut t, a, &c.w[1][s]); is(a, &t, &c.w[1][s - 1]) } for i in 0..N { a[i] = red(a[i] * c.p[1][i]) } }
#[inline(always)] fn mac(o: &mut R, a: &R, b: &R) { tick(0, 1); for i in 0..N { o[i] += red(a[i] * b[i]) } }
#[inline(always)] pub fn rd(b: usize, y: i32, j: i32, t: i32) -> i32 { let x = ((y as u32) << b) + (j + t) as u32; let h = (x >> 16) as i32; (h + (((x & 65535) as i32 - h) >> 31)) & ((1 << b) - 1) }
#[inline(always)] pub fn lf(b: usize, y: i32, t: i32) -> i32 { (Q * y - t + H) >> b }
fn unp<const B: usize>(b: &[u8]) -> R { let mut t = [0u8; 496]; t[..32 * B].copy_from_slice(&b[..32 * B]); let mut a = [0; N]; for g in 0..32 { let c: &[u8; 20] = t[g * B..][..20].try_into().unwrap(); for j in 0..8 { let p = j * B >> 3; a[8 * g + j] = (u32::from_le_bytes([c[p], c[p + 1], c[p + 2], c[p + 3]]) >> (j * B & 7)) as i32 & ((1 << B) - 1) } } a }
fn pk<const B: usize>(o: &mut [u8], a: &R) { for (c, o) in a.chunks_exact(8).zip(o.chunks_exact_mut(B)) { o.copy_from_slice(&(0..8).fold(0u128, |w, j| w | (c[j] as u128) << (j * B)).to_le_bytes()[..B]) } }
fn w16(b: &[u8]) -> R { let b: &[u8; 512] = b[..512].try_into().unwrap(); let mut a = [0; N]; for i in 0..N { a[i] = u16::from_le_bytes([b[2 * i], b[2 * i + 1]]) as i32 } a }
pub fn chi<const M: usize>(b: &[u8]) -> [R; M] { tk(0, (M * N) as u64); const N1: i32 = C1.len() as i32; let y: [[i64; 12]; 3] = ff(|l| ff(|i| (u64::from_le_bytes(b[4 * M * N + 128 * l + 8 * i..][..8].try_into().unwrap()) >> 1) as i64)); let mut f = [C2.len() as i64; 12];
    for c in &C2 { for i in 0..12 { f[i] += (y[0][i] - c[0] + ((y[1][i] - c[1] + ((y[2][i] - c[2]) >> 63)) >> 63)) >> 63 } } // borrow chain: -1 iff y < c
    let (mut o, mut n) = ([[0; N]; M], 0); for (e, x) in o.as_flattened_mut().chunks_exact_mut(32).zip(b.chunks_exact(128)) { let x: [u32; 32] = ff(|i| u32::from_le_bytes(x[4 * i..][..4].try_into().unwrap())); let z = x.map(|w| (w >> 1) as i32); let mut c = [N1; 32];
        for t in C1 { for i in 0..32 { c[i] -= (t > z[i]) as i32 } } let mut p = [0; 32]; for i in 0..32 { let s = (N1 - 1 - c[i]) >> 31; n -= s; p[i] = n & s }
        for j in 0..J { let d = f[j] as i32 - N1; for i in 0..32 { c[i] += d & ((p[i] ^ (j as i32 + 1)) - 1) >> 31 } } for i in 0..32 { let s = -(x[i] as i32 & 1); e[i] = (c[i] ^ s) - s } } o }
pub struct Sk { sd: [u8; 32], s: [R; K] } type X = [u8; LX];
fn xp(d: &D, sg: &Dg) -> X { let mut o = [0; LX]; four(1, &[d, opt("dk.x.sg", &by(sg))], &mut o); o }
fn ent(x: &X, i: usize, j: usize) -> R { let mut a = w16(&x[512 * (K * i + j)..]); for y in &mut a { *y = red(*y + 1) } a } fn dth(x: &X, i: usize) -> R { w16(&x[512 * (K * L + i)..]) }
fn addr(k: &Sk, x: &X, d: &D, sg: &Dg) -> [u8; EK] { let mut w = [0; LE]; four(2, &[&k.sd, opt("dk.e.d", d), opt("dk.e.sg", &by(sg))], &mut w); let (e, mut o) = (chi::<L>(&w), [0; EK]);
    for i in 0..L { let mut y = [0; N]; for j in 0..K { mac(&mut y, &ent(x, i, j), &k.s[j]) } inv(&mut y); let (jk, t) = (unp::<BK>(&w[LE - EK + 32 * BK * i..]), dth(x, i)); for p in 0..N { y[p] = rd(BK, fr(y[p] + e[i][p]), jk[p], t[p]) } pk::<BK>(&mut o[32 * BK * i..], &y) } o }
#[inline(always)] fn binomial(g: &[u8]) -> R { let mut a = unp::<{ 2 * ETA }>(g); for z in &mut a { let y = *z - (*z >> 1 & 85); let y = (y & 51) + (y >> 2 & 51); *z = (y & 15) + (y >> 4) - ETA as i32 } a }
fn core(x: &X, d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> [u8; LC] { assert_eq!(ek.len(), EK); let (mut hb, mut g, t) = ([0; 32], [0; LG], &cs().t); one(4, &[ek], &mut hb); four(3, &[mu, opt("dk.g.ad", &by(ad)), d, opt("dk.g.sg", &by(sg)), opt("dk.g.hb", &hb)], &mut g);
    let cbd = |i: usize| binomial(&g[64 * ETA * i..]); let (mut y, mut o, j) = ([[0; N]; K + 1], [0; LC], &g[LG - LC..]);
    for i in 0..L { let (mut r, mut b, tk) = (cbd(i), unp::<BK>(&ek[32 * BK * i..]), dth(x, i)); for p in 0..N { b[p] = lf(BK, b[p], tk[p]) } ntt(&mut r); ntt(&mut b); for c in 0..K { mac(&mut y[c], &r, &ent(x, i, c)) } mac(&mut y[K], &r, &b) }
    for c in 0..K { let (y, e, ju) = (&mut y[c], cbd(L + c), unp::<BU>(&j[32 * BU * c..])); inv(y); for p in 0..N { y[p] = rd(BU, fr(y[p] + e[p]), ju[p], t[c][p]) } pk::<BU>(&mut o[32 * BU * c..], y) }
    let (y, e, jv, w) = (&mut y[K], cbd(L + K), unp::<BV>(&j[LU..]), encode(mu)); inv(y); for p in 0..N { y[p] = rd(BV, fr(y[p] + e[p]), jv[p], t[K][p]) ^ (w[p] as i32) << (BV - 1) } pk::<BV>(&mut o[LU..], y); o }
fn canon(mu: &Mu) -> bool { (mu[30] >> 7 | mu[31] == 0) | !on("dk.mu") }
pub struct Gauss;
impl Gauss { pub fn phase(k: &Sk, c: &[u8]) -> R { let (mut y, t) = ([0; N], &cs().t); for j in 0..K { let mut u = unp::<BU>(&c[32 * BU * j..]); for p in 0..N { u[p] = lf(BU, u[p], t[j][p]) } ntt(&mut u); mac(&mut y, &u, &k.s[j]) } inv(&mut y);
        let v = unp::<BV>(&c[LU..]); for p in 0..N { let z = fr(lf(BV, v[p], t[K][p]) - y[p]); y[p] = z - (Q & (H - z) >> 31) } y }
    /// s in the clear (tests)
    pub fn secret(k: &Sk) -> [R; K] { k.s.map(|mut a| { inv(&mut a); a.map(red) }) }
    /// lifted b less As, centred (tests)
    pub fn noise(k: &Sk, d: &D, sg: &Dg) -> Vec<i32> { let x = xp(d, sg); let b = addr(k, &x, d, sg); (0..L).flat_map(|i| { let mut y = [0; N]; for j in 0..K { mac(&mut y, &ent(&x, i, j), &k.s[j]) } inv(&mut y); let (b, t) = (unp::<BK>(&b[32 * BK * i..]), dth(&x, i)); ff::<i32, N, _>(|p| red(red(lf(BK, b[p], t[p]) - y[p]))) }).collect() } }
impl Dk for Gauss { const ID: u8 = ID; const EK: usize = EK; const CT: usize = LC + 16; type Sk = Sk;
    fn hid() -> &'static [u8] { &cs().id }
    fn key(sd: &Dg) -> Sk { ready(); let (sd, mut w) = (by(sd), [0; LS]); four(0, &[&sd], &mut w); let mut s = chi::<K>(&w); for a in &mut s { ntt(a) } Sk { sd, s } }
    fn fill(coins: &Dg) -> Vec<u8> { ready(); let mut c = vec![0; Self::CT]; fo(coins, "fill.bytes", &[], &mut c); c }
    fn addr(k: &Sk, d: &D, sg: &Dg) -> Vec<u8> { ready(); addr(k, &xp(d, sg), d, sg).into() }
    fn canon(mu: &Mu) -> bool { canon(mu) }
    fn seed(mut x: Mu) -> Mu { x[30] &= 127; x[31] = 0; x }
    fn core(d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> Vec<u8> { ready(); core(&xp(d, sg), d, sg, ek, mu, ad).into() }
    /// empty = refused
    fn enc(d: &D, sg: &Dg, ek: &[u8], mu: &Mu, ad: &Dg) -> Vec<u8> { ready(); if !canon(mu) { return vec![] } [&core(&xp(d, sg), d, sg, ek, mu, ad)[..], &xor::<16>(d, &Self::mask(mu, ad))].concat() }
    fn lab(mu: &Mu, c: &[u8], ad: &Dg) -> D { assert!(canon(mu)); xor(&c[LC..], &Self::mask(mu, ad)) }
    fn raw(k: &Sk, c: &[u8], _: &Dg) -> Mu { decode(&Gauss::phase(k, c).map(|z| Q - 4 * z.abs())) }
    fn mask(mu: &Mu, ad: &Dg) -> D { let mut o = [0; 16]; one(5, &[mu, opt("dk.m.ad", &by(ad))], &mut o); o }
    /// one bit; (d, mu) are zeroed by mask on reject
    fn dec(k: &Sk, sg: &dyn Fn(&D) -> Dg, c: &[u8], ad: &Dg) -> (bool, D, Mu) { let (ok, d, mu) = Gauss::inner(k, sg, c, ad); let m = std::hint::black_box(((ok | !on("dk.zero")) as u8).wrapping_neg()); (ok, d.map(|x| x & m), mu.map(|x| x & m)) } }
impl Gauss { /// Dec with its inner values (vectors and tests only)
    pub fn inner(k: &Sk, sg: &dyn Fn(&D) -> Dg, c: &[u8], ad: &Dg) -> (bool, D, Mu) { assert_eq!(c.len(), Self::CT); let mu = Self::raw(k, c, ad); let d = Self::lab(&mu, c, ad); let s = sg(&d); let x = xp(&d, &s);
        let ok = eq(&core(&x, &d, &s, &addr(k, &x, &d, &s), &mu, ad), &c[..LC]); (ok | !on("dk.reenc"), d, mu) } }
mod check { use super::*; include!("self_test.rs"); } pub use check::{self_test, slow_tests}; use check::ready;
