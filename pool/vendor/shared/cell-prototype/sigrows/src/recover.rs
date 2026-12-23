//! Reads the opened columns of a signature from public data, and solves for the key when two signatures share their masks.
use super::*;
const G: [(usize, usize, u32); 7] = [(6, 4, 5), (7, 4, 5), (1, 4, 7), (7, 4, 5), (6, 2, 4), (4, 4, 5), (1, 4, 5)];
/// (words, grinding) of the 34 messages
pub(crate) fn msgs(t: usize) -> Vec<(usize, u32)> { let mut v = vec![(7 * (t + 19), 10)]; for (n, w, g) in G { v.extend(vec![(w, g); n]); } v.push((2 * (t + 27), if t == 23 { 12 } else { 8 })); v }
pub(crate) fn dk(t: usize, kind: u64, n: u64) -> [u8; 32] { blake3::derive_key(&format!("pq shielded zsolap.{t}.{kind}.{n}"), b"") }
pub(crate) fn xb(k: &[u8; 32], w: &[u64], t: u64) -> Dg { let mut x = blake3::Hasher::new_keyed(k).update(&bytes(w)).finalize_xof(); x.set_position(64 * t); let mut o = [0; 32]; x.fill(&mut o); words(&o).try_into().unwrap() }
/// the transcript from public data, by the reference crate with literal keys: (index, rows 0-15) per query
pub(crate) fn open(t: usize, ak: &Dg, m: &Dg, p: &[u64]) -> Vec<(usize, Vec<u64>)> { if KEYED { return open_keyed(t, ak, m, p); } let (mut s, mut n, mut i) = (vec![], 0, 32 * t);
    let mut ab = |s: &mut Vec<u64>, mut w: &[u64], z: u64| { while !w.is_empty() { let (a, b) = w.split_at(w.len().min(128 - s.len())); w = b; *s = xb(&dk(t, 2, n), &[&s[..], a].concat(), if w.is_empty() { z } else { 0 }).to_vec(); n += 1; } n };
    let cap = (3..5).fold(p[..i].to_vec(), |v, l| v.chunks(8).flat_map(|c| xb(&dk(t, 1, l), c, 0)).collect()); let (mut k, mut gl) = (ab(&mut s, &[&cap[..], ak, m].concat(), 0), 0);
    for (w, g) in msgs(t) { assert!((w - 1) % 124 >= 1, "the last step holds two words"); k = ab(&mut s, &p[i..i + w], p[i + w]); i += w + 1; assert_eq!(s[3] & ((1 << g) - 1), 0); gl = g; } let q = xb(&dk(t, 3, k - 1), &s, 0); assert_eq!(p.len(), i + 28 * t);
    let b = |n: usize| ([s[3], s[2], q[3]][n / 64] >> (n % 64) & 1) as usize; (0..t).map(|j| ((0..6).fold(64 * j, |a, l| a | b(gl as usize + 6 * j + l) << l), p[i + 28 * j..][..16].to_vec())).collect() }
fn open_keyed(t: usize, ak: &Dg, m: &Dg, p: &[u64]) -> Vec<(usize, Vec<u64>)> { SET.set(t as u64 - 23); let (mut s, mut n, mut i, mut gl) = (Z, 0, 32 * t, 0); let k = |s: &Dg| -> [u8; 32] { bytes(s).try_into().unwrap() };
    let mut ab = |s: &mut Dg, w: &[u64]| { for c in w.chunks(8) { *s = xb(&k(s), &blk(c), tweak(1, 0, 0, n)); n += 1; } n };
    let gr: Vec<Dg> = p[..i].chunks(4).map(|x| x.try_into().unwrap()).collect(); ab(&mut s, &caps(&gr).concat()); let mut last = ab(&mut s, &[*ak, *m].concat());
    for (w, g) in msgs(t) { last = ab(&mut s, &p[i..=i + w]); i += w + 1; assert_eq!(s[3] & ((1 << g) - 1), 0); gl = g as usize; } let q = xb(&k(&s), &[PADD, PADD].concat(), tweak(1, 0, 1, last - 1)); assert_eq!(p.len(), i + 32 * t);
    (0..t).map(|j| (qpos(&s, &q, j, gl), p[i + 32 * j..][..16].to_vec())).collect() }
pub(crate) fn basis(mut x: u64) -> Vec<u64> { let mut v = vec![1u64]; for i in 0..6 { for k in 0..1 << i { v.push(kmul(v[k], x)); } x = kmul(x, x) ^ x; } v }
/// t + 19 points of one codeword give the key
pub(crate) fn key(t: usize, mut pt: Vec<(u64, Vec<u64>)>) -> Option<Dg> { let kp = t + 19; pt.sort(); pt.dedup_by_key(|x| x.0); if pt.len() < kp { return None; } let mut m: Vec<Vec<u64>> = pt[..kp].iter().map(|(x, r)| [&basis(*x)[..kp], &r[..]].concat()).collect();
    for c in 0..kp { let p = (c..kp).find(|&r| m[r][c] != 0).expect("MDS"); m.swap(c, p); let iv = kinv(m[c][c]); for w in &mut m[c] { *w = kmul(*w, iv); } let q = m[c].clone(); for r in 0..kp { if r != c { let g = m[r][c]; for j in 0..q.len() { m[r][j] ^= kmul(g, q[j]); } } } }
    let tr = |mut a: u64| { let mut s = 0; for _ in 0..64 { s ^= a; a = kmul(a, a); } s as u32 }; let x = |i: usize, w: usize| (0..32).fold(0u32, |s, l| { let j = 32 * w + l; s | tr(kmul(bk(0, i), m[t + 1 + j / 16][kp + j % 16])) << l }); let mut k = [0u32; 8];
    for g in 0..4 { let p = pos(0, g); k[p[0]] = x(g, 0) ^ x(g, 2).rotate_left(8); k[p[1]] = x(g, 3); } Some(std::array::from_fn(|i| k[2 * i] as u64 | (k[2 * i + 1] as u64) << 32)) }
pub(crate) fn pts(o: Vec<(usize, Vec<u64>)>) -> Vec<(u64, Vec<u64>)> { o.into_iter().map(|(i, r)| (omega(i as u64), r)).collect() }
/// The key, if the signatures (message, signature) open t + 19 points of one codeword.
pub fn key_from(t: usize, ak: &Dg, s: &[(Dg, Vec<u64>)]) -> Option<Dg> { key(t, s.iter().flat_map(|(m, p)| pts(open(t, ak, m, p))).collect()).filter(|k| akey(k) == *ak) }
