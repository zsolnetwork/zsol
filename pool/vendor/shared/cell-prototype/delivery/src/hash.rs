//! Native hashes: cSHAKE256 with one customization string per (family, tag), under a fixed prefix. Fields have fixed widths per tag; only the last may vary.
use base::*; use std::{cell::{Cell, RefCell}, collections::HashMap};
pub const NET: u8 = 1;
thread_local!(static KF: Cell<u64> = const { Cell::new(0) }; static MUL: Cell<u64> = const { Cell::new(0) }; static PRE: RefCell<HashMap<(u8, &'static str), [u64; 25]>> = RefCell::new(HashMap::new()));
/// (Keccak-f calls with the tag block precomputed, ring products, BLAKE compressions with the expander's SHAKE256 calls) spent by f
pub fn ops<T>(f: impl FnOnce() -> T) -> (T, [u64; 3]) { let (a, b) = (KF.get(), MUL.get()); let (r, n) = count(f); (r, [KF.get() - a, MUL.get() - b, n]) }
pub fn tick(k: usize, m: u64) { KF.set(KF.get() + k as u64); MUL.set(MUL.get() + m) }
/// Sponge from state s; counts its permutations exactly.
pub fn sponge(mut s: [u64; 25], rate: usize, dom: u8, x: &[&[u8]], o: &mut [u8]) { let (mut b, mut p, mut n) = ([0u8; 168], 0, 0); let mut eat = |s: &mut [u64; 25], b: &[u8; 168]| { for i in 0..rate / 8 { s[i] ^= u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()) } tiny_keccak::keccakf(s); n += 1 };
    for mut y in x.iter().copied() { while !y.is_empty() { let t = y.len().min(rate - p); b[p..p + t].copy_from_slice(&y[..t]); p += t; y = &y[t..]; if p == rate { eat(&mut s, &b); p = 0 } } }
    b[p..].fill(0); b[p] = dom; b[rate - 1] |= 128; for c in o.chunks_mut(rate) { eat(&mut s, &b); for i in 0..rate / 8 { b[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes()) } c.copy_from_slice(&b[..c.len()]); b = [0; 168] } tick(n, 0) }
fn xof(fam: u8, tag: &'static str, x: &[&[u8]], o: &mut [u8]) { sponge(pre(fam, tag), 136, 4, x, o) }
pub fn pre(fam: u8, tag: &'static str) -> [u64; 25] { PRE.with_borrow_mut(|m| *m.entry((fam, tag)).or_insert_with(|| { let c = format!("pq shielded zsol/{}/{tag}", fam as char); assert!(c.len() < 32); let mut s = [0; 25];
        for (i, w) in words(&[&[1, 136, 1, 0, 1, 8 * c.len() as u8][..], c.as_bytes()].concat()).iter().enumerate() { s[i] = *w } tiny_keccak::keccakf(&mut s); s })) }
#[test] fn cshake() { use tiny_keccak::Hasher; for n in [0, 1, 135, 136, 137, 300] { let x = vec![7; n]; let (mut a, mut b) = ([0; 300], [0; 300]); xof(b'G', "t", &[&x], &mut a);
    let mut h = tiny_keccak::CShake::v256(b"", b"pq shielded zsol/G/t"); h.update(&x); h.finalize(&mut b); assert_eq!(a, b) } }
pub fn by(d: &Dg) -> [u8; 32] { let mut o = [0; 32]; for i in 0..4 { o[8 * i..8 * i + 8].copy_from_slice(&d[i].to_le_bytes()) } o }
pub fn dg(b: &[u8]) -> Dg { std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())) }
pub fn fo(k: &Dg, tag: &'static str, x: &[&[u8]], o: &mut [u8]) { let k = by(k); let mut a: [&[u8]; 8] = [&[]; 8]; a[0] = &k; a[1..=x.len()].copy_from_slice(x); xof(b'F', tag, &a, o) }
pub fn fa<const L: usize>(k: &Dg, tag: &'static str, x: &[&[u8]]) -> [u8; L] { let mut o = [0; L]; fo(k, tag, x, &mut o); o }
pub fn f(k: &Dg, tag: &'static str, x: &[&[u8]]) -> Dg { dg(&fa::<32>(k, tag, x)) }
pub fn ga<const L: usize>(tag: &'static str, x: &[&[u8]]) -> [u8; L] { let mut o = [0; L]; xof(b'G', tag, x, &mut o); o }
pub fn g(tag: &'static str, x: &[&[u8]]) -> Dg { dg(&ga::<32>(tag, x)) }
pub fn hh(tag: &'static str, x: &[&[u8]]) -> Dg { let mut o = [0; 32]; xof(b'H', tag, x, &mut o); dg(&o) }
pub fn xor<const L: usize>(a: &[u8], b: &[u8]) -> [u8; L] { std::array::from_fn(|i| a[i] ^ b[i]) }
pub fn eq(a: &[u8], b: &[u8]) -> bool { a.len() == b.len() && a.iter().zip(b).fold(0, |t, (x, y)| t | x ^ y) == 0 }
/// A hash input that mutation tests can delete.
pub fn opt<'a>(name: &'static str, x: &'a [u8]) -> &'a [u8] { if on(name) { x } else { &[] } }
