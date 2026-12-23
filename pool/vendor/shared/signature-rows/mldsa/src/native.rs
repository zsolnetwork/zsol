//! Plain FIPS 204 pieces for key export, witnesses and tests. Not constant time.
pub const Q: i64 = 8380417; pub const G: i64 = (Q - 1) / 32; pub const G1: i64 = 1 << 19; pub type P = Vec<i64>;
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Set { pub k: usize, pub l: usize, pub tau: usize, pub eta: i64, pub om: usize, pub ct: usize }
pub const S65: Set = Set { k: 6, l: 5, tau: 49, eta: 4, om: 55, ct: 48 }; pub const S87: Set = Set { k: 8, l: 7, tau: 60, eta: 2, om: 75, ct: 64 };
impl Set { pub fn zmax(&self) -> i64 { G1 - self.tau as i64 * self.eta - 1 } pub fn siglen(&self) -> usize { self.ct + 640 * self.l + self.om + self.k } }
pub fn rc(r: usize) -> u64 { let mut s = 1u32; for _ in 0..7 * r { s = s << 1 ^ (s >> 7) * 0x171; } (0..7).fold(0, |o, j| { let b = s as u64 & 1; s = s << 1 ^ (s >> 7) * 0x171; o | b << ((1 << j) - 1) }) }
pub const RHO: [u8; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
pub fn pi(i: usize) -> usize { i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5) }
fn f1600(a: &mut [u64; 25]) { static R: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new(); for r in R.get_or_init(|| (0..24).map(rc).collect()) { let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]); let mut b = [0; 25];
    for i in 0..25 { b[pi(i)] = (a[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(RHO[i] as u32); } for i in 0..25 { a[i] = b[i] ^ !b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]; } a[0] ^= r; } }
pub fn shake(rate: usize, m: &[u8], n: usize) -> Vec<u8> { let mut m = m.to_vec(); m.push(31); m.resize(m.len().div_ceil(rate) * rate, 0); *m.last_mut().unwrap() |= 128; let mut a = [0; 25];
    for b in m.chunks(rate) { for (i, w) in b.chunks(8).enumerate() { a[i] ^= u64::from_le_bytes(w.try_into().unwrap()); } f1600(&mut a); }
    let mut o = vec![]; loop { o.extend(a[..rate / 8].iter().flat_map(|x| x.to_le_bytes())); if o.len() >= n { o.truncate(n); return o; } f1600(&mut a); } }
pub fn h(m: &[u8], n: usize) -> Vec<u8> { shake(136, m, n) }
pub fn pw(mut b: i64, mut e: usize) -> i64 { let mut r = 1; while e > 0 { if e & 1 == 1 { r = r * b % Q; } b = b * b % Q; e >>= 1; } r }
fn zeta() -> &'static P { static Z: std::sync::OnceLock<P> = std::sync::OnceLock::new(); Z.get_or_init(|| (0..256).map(|i| pw(1753, (i as u8).reverse_bits() as usize)).collect()) }
pub fn ntt(x: &P) -> P { let (mut w, mut m, mut n): (P, _, _) = (x.iter().map(|v| v.rem_euclid(Q)).collect(), 0, 128); while n > 0 { for s in (0..256).step_by(2 * n) { m += 1; for j in s..s + n { let t = zeta()[m] * w[j + n] % Q; w[j + n] = (w[j] + Q - t) % Q; w[j] = (w[j] + t) % Q; } } n /= 2; } w }
pub fn intt(x: &P) -> P { let (mut w, mut m, mut n) = (x.clone(), 256, 1); while n < 256 { for s in (0..256).step_by(2 * n) { m -= 1; for j in s..s + n { let (t, u) = (w[j], w[j + n]); w[j] = (t + u) % Q; w[j + n] = (u + Q - t) * zeta()[m] % Q; } } n *= 2; } w.iter().map(|v| v * 8347681 % Q).collect() }
pub fn expand_a(s: &Set, rho: &[u8]) -> Vec<Vec<P>> { (0..s.k).map(|i| (0..s.l).map(|j| shake(168, &[rho, &[j as u8, i as u8]].concat(), 1008).chunks(3).map(|b| b[0] as i64 | (b[1] as i64) << 8 | (b[2] as i64 & 127) << 16).filter(|v| *v < Q).take(256).collect()).collect()).collect() }
pub fn pack(x: &[i64], n: usize) -> Vec<u8> { let mut o = vec![0; x.len() * n / 8]; for i in 0..x.len() * n { o[i / 8] |= ((x[i / n] >> (i % n) & 1) as u8) << (i % 8); } o }
pub fn unpack(b: &[u8], n: usize) -> P { (0..b.len() * 8 / n).map(|i| (0..n).fold(0, |s, j| s | (b[(i * n + j) / 8] as i64 >> ((i * n + j) % 8) & 1) << j)).collect() }
pub fn mat(a: &[Vec<P>], z: &[P]) -> Vec<P> { a.iter().map(|r| (0..256).map(|j| r.iter().zip(z).map(|(x, y)| x[j] * y[j] % Q).sum::<i64>() % Q).collect()).collect() }
/// KeyGen_internal; with rho given, only the line that sets rho differs. Returns (pk, expanded sk).
pub fn keygen(s: &Set, xi: &[u8; 32], rho: Option<&[u8; 32]>) -> (Vec<u8>, Vec<u8>) { let e = h(&[&xi[..], &[s.k as u8, s.l as u8]].concat(), 128); let rho = rho.map_or(&e[..32], |r| &r[..]);
    let sv: Vec<P> = (0..s.l + s.k).map(|r| h(&[&e[32..96], &[r as u8, 0]].concat(), 544).iter().flat_map(|b| [*b as i64 & 15, *b as i64 >> 4]).filter(|b| *b < if s.eta == 2 { 15 } else { 9 }).map(|b| if s.eta == 2 { 2 - b % 5 } else { 4 - b }).take(256).collect()).collect();
    let t: P = mat(&expand_a(s, rho), &sv[..s.l].iter().map(ntt).collect::<Vec<_>>()).iter().zip(&sv[s.l..]).flat_map(|(u, e)| intt(u).iter().zip(e).map(|(a, b)| (a + b).rem_euclid(Q)).collect::<P>()).collect();
    let t1: P = t.iter().map(|v| (v + 4095) >> 13).collect(); let pk = [rho, &pack(&t1, 10)].concat();
    let sk = [rho, &e[96..], &h(&pk, 64), &pack(&sv.concat().iter().map(|v| s.eta - v).collect::<P>(), if s.eta == 2 { 3 } else { 4 }), &pack(&t.iter().zip(&t1).map(|(a, b)| 4096 - (a - (b << 13))).collect::<P>(), 13)].concat(); (pk, sk) }
/// SampleInBall on a finite stream
pub fn ball(tau: usize, b: &[u8]) -> Option<(P, u128)> { let (mut c, mut p, mut acc) = (vec![0; 256], 8, !0u128); for i in 256 - tau..256 { while *b.get(p)? as usize > i { if p < 136 { acc ^= 1 << (p - 8); } p += 1; } let j = b[p] as usize; p += 1; c[i] = c[j]; let t = i + tau - 256; c[j] = 1 - 2 * (b[t / 8] as i64 >> (t % 8) & 1); } Some((c, acc)) }
pub fn use_hint(h: bool, r: i64) -> i64 { let mut r0 = r % (2 * G); if r0 > G { r0 -= 2 * G; } let (r1, r0) = if r - r0 == Q - 1 { (0, r0 - 1) } else { ((r - r0) / (2 * G), r0) }; if !h { r1 } else if r0 > 0 { (r1 + 1) % 16 } else { (r1 + 15) % 16 } }
/// the representative of -16 r in [-q, q) that is centred iff the hint is 0; its low four bits are UseHint(h, r)
pub fn vrep(h: bool, r: i64) -> i64 { let v = (-16 * r + Q / 2).rem_euclid(Q) - Q / 2; if !h { v } else if v >= 0 { v - Q } else { v + Q } }
#[derive(Clone)] pub struct Sg { pub ct: Vec<u8>, pub z: Vec<P>, pub h: Vec<Vec<bool>> }
pub fn sig_decode(s: &Set, b: &[u8]) -> Option<Sg> { if b.len() != s.siglen() { return None; } let y = &b[s.ct + 640 * s.l..]; let (mut h, mut x) = (vec![vec![false; 256]; s.k], 0);
    for i in 0..s.k { let e = y[s.om + i] as usize; if e < x || e > s.om { return None; } for j in x..e { if j > x && y[j - 1] >= y[j] { return None; } h[i][y[j] as usize] = true; } x = e; } if y[x..s.om].iter().any(|v| *v > 0) { return None; }
    Some(Sg { ct: b[..s.ct].to_vec(), z: b[s.ct..s.ct + 640 * s.l].chunks(640).map(|c| unpack(c, 20).iter().map(|v| G1 - v).collect()).collect(), h }) }
pub fn sig_encode(s: &Set, g: &Sg) -> Option<Vec<u8>> { let (mut y, mut x) = (vec![0; s.om + s.k], 0); for i in 0..s.k { for j in 0..256 { if g.h[i][j] { if x == s.om { return None; } y[x] = j as u8; x += 1; } } y[s.om + i] = x as u8; }
    if g.z.concat().iter().any(|v| *v <= -G1 || *v > G1) { return None; } Some([&g.ct[..], &pack(&g.z.concat().iter().map(|v| G1 - v).collect::<P>(), 20), &y].concat()) }
/// NTT-domain rows [A | -2^13 t1] and tr
#[derive(Clone)] pub struct Key { pub a: Vec<Vec<P>>, pub tr: Vec<u8> }
pub fn key(s: &Set, pk: &[u8]) -> Key { let mut a = expand_a(s, &pk[..32]); for (r, t) in a.iter_mut().zip(pk[32..].chunks(320)) { r.push(ntt(&unpack(t, 10).iter().map(|v| -(v << 13)).collect())); } Key { a, tr: h(pk, 64) } }
pub fn wapprox(k: &Key, z: &[P], c: &P) -> Vec<P> { mat(&k.a, &z.iter().chain([c]).map(ntt).collect::<Vec<_>>()).iter().map(intt).collect() }
pub fn mu(tr: &[u8], ctx: &[u8], m: &[u8]) -> Vec<u8> { h(&[tr, &[0, ctx.len() as u8], ctx, m].concat(), 64) }
