//! Values and facts, computed outside the circuit.
use crate::*; use prover::field::kmul; use std::sync::OnceLock;

/// KH_g on whole words.
pub fn kh(g: &'static str, w: &[&[u64]]) -> Dg { base::keyed(&base::kdom(g), &w.concat()) }
/// H2: cSHAKE256, customized by the tag and the network.
pub fn h2(tag: &str, x: &[u8], n: usize) -> Vec<u64> { words(&step::cshake(&format!("pq shielded zsol H2 {tag}"), x, 8 * n)) }
pub fn h2d(tag: &str, x: &[&[u64]]) -> Dg { h2(tag, &bytes(&x.concat()), 4).try_into().unwrap() }
/// n words of XOF_key(w, j) from word offset o.
pub fn xof(key: &Dg, w: &[u64], j: u8, o: usize, n: usize) -> Vec<u64> { let mut b = vec![0; 8 * n];
    let mut r = blake3::Hasher::new_keyed(bytes(key)[..].try_into().unwrap()).update(&bytes(w)).update(&[j]).finalize_xof(); r.set_position(8 * o as u64); r.fill(&mut b); words(&b) }
pub type Mask = [u64; 12];
/// The 15 words of the Hankel matrix Tm.
pub fn alpha() -> &'static [u64] { static A: OnceLock<Vec<u64>> = OnceLock::new(); A.get_or_init(|| h2("Tm", b"", 15)) }
pub fn masked(m: &Dg, s: &[u64]) -> Dg { let a = alpha(); std::array::from_fn(|q| (0..12).fold(m[q], |x, i| x ^ kmul(a[q + i], s[i]))) }
pub fn com(g: &'static str, m: &Dg, s: &[u64]) -> Dg { kh(g, &[&masked(m, s), s]) }
/// Ex: a 32-byte key and a 96-byte mask.
pub fn ex(kind: &str, x: &Dg) -> (Dg, Mask) { let w = h2(&format!("Ex {kind} standard 96"), &bytes(x), 16); (w[..4].try_into().unwrap(), w[4..].try_into().unwrap()) }
pub fn xor(a: &Dg, b: &Dg) -> Dg { std::array::from_fn(|i| a[i] ^ b[i]) }
/// Order of digests as 256-bit numbers, word 0 least.
pub fn less(a: &Dg, b: &Dg) -> bool { a.iter().rev().lt(b.iter().rev()) }

// accounts
pub const PN: [&str; 4] = ["pn0", "pn1", "pn2", "pn3"];
pub const ALG_AP: u64 = 1; pub const ALG_ML_F: u64 = 2; pub const ALG_ML_S: u64 = 3;
pub fn member_leaf(kd: &Dg, uw: &Dg) -> Dg { kh("pl", &[kd, uw]) }
pub fn filler_leaf(x: &Dg) -> Dg { kh("pl", &[x]) }
/// The levels of the key tree, leaves first; level i + 1 is hashed under pn_i.
pub fn key_tree(leaves: &[Dg; 16]) -> Vec<Vec<Dg>> { let mut t = vec![leaves.to_vec()]; for k in PN { let u = t.last().unwrap().chunks(2).map(|p| kh(k, &[&p[0], &p[1]])).collect(); t.push(u); } t }
pub fn ak(alg: u64, t: u64, kr: &Dg) -> Dg { kh("pol", &[&[alg, t], kr]) }
pub fn ow(nk: &(Dg, Mask), ak: &Dg) -> Dg { com("ow", &kh("ow", &[&nk.0, ak]), &nk.1) }
pub fn pk(ow: &Dg, bl: &(Dg, Mask)) -> Dg { com("pk", &kh("pk", &[ow, &bl.0]), &bl.1) }

// tachygrams and descriptors, all under the key cm
pub const OUTPUT: u64 = 0; pub const CHANGE: u64 = 1; pub const MINT: u64 = 2;
pub fn cm(kind: u64, v: u64, psi: &Dg, rcm: &Dg, pk: &Dg, s: &[u64]) -> Dg { com("cm", &kh("cm", &[&[kind, v], psi, rcm, pk]), s) }
pub fn pad(au: &Dg, rnd: &[u64; 3], s: &[u64]) -> Dg { com("cm", &kh("cm", &[au, rnd, &[2]]), s) }
pub fn lambda(cm: &Dg, e0: u64) -> Dg { kh("cm", &[cm, &[e0, 0, 0, 1]]) }
/// The nullifier key, from the expanded nk, rcm and bl.
pub fn nf_key(lambda: &Dg, nk: &Dg, rcm: &Dg, bl: &Dg) -> Dg { let p = |k, j| -> Dg { xof(k, lambda, j, 0, 4).try_into().unwrap() }; xor(&xor(&p(nk, 0), &p(rcm, 1)), &p(bl, 2)) }
pub fn nf(lambda: &Dg, k: &Dg, j: u64) -> Dg { com("cm", lambda, &xof(k, &[j / 2], 3, 12 * (j % 2) as usize, 12)) }
pub const SPEND: u64 = 1; pub const OUT: u64 = 2; pub const FEE: u64 = 3;
pub fn descriptor_inner(y: u64, v: u64, au: &Dg, id: &Dg) -> Dg { kh("cm", &[&[y, v], au, id]) }
pub fn descriptor(y: u64, v: u64, au: &Dg, id: &Dg, s: &[u64]) -> Dg { com("cm", &descriptor_inner(y, v, au, id), s) }
pub fn spend_id(lambda: &Dg, dl: u64, theta0: &[u64; 3]) -> Dg { kh("id", &[lambda, &[dl], theta0]) }
pub fn fo(rcm: &Dg, pk: &Dg, kf: &Dg, cap: u64, dl: u64) -> Dg { kh("fo", &[rcm, pk, kf, &[cap, dl]]) }
/// The change commitment, of value w - fee.
pub fn change(w: u64, fee: u64, x: u64, a_f: &Dg, rcm: &Dg, pk: &Dg, kf: &Dg) -> Dg { cm(CHANGE, w.wrapping_sub(fee), a_f, rcm, pk, &xof(kf, &[&a_f[..], &[fee, x]].concat(), 4, 0, 12)) }

// what is signed
pub fn list_step(d: &Dg, cell: &[Dg]) -> Dg { kh("D", &[d, &cell.concat()]) }
pub fn list_digest(l: &[Dg]) -> Dg { l.chunks(4).fold(Z, |d, c| list_step(&d, c)) }
/// The mask of a set of positions among c cells: position 4j + i at bit 4(c - 1 - j) + i.
pub fn mask(c: usize, positions: impl IntoIterator<Item = usize>) -> Dg { let mut m = Z; for p in positions { let b = 4 * (c - 1 - p / 4) + p % 4; m[b / 64] |= 1 << (b % 64); } m }
pub fn msg(m: &Dg, mask: &Dg, com: &Dg, flo: u64) -> Dg { kh("msg", &[m, mask, com, &[flo]]) }
pub fn shared(m: &Dg, com: &Dg, flo: u64) -> Dg { kh("sc", &[m, com, &[flo]]) }

// facts, all under the key st
pub fn sn(l: &Dg, r: &Dg) -> Dg { kh("st", &[l, r]) }
pub fn at(t: &Dg, anc: &Dg) -> Dg { kh("st", &[&[1], t, anc]) }
pub fn fact_d(x: u64, a: &Dg, tg0: &Dg, tg1: &Dg) -> Dg { kh("st", &[&[2 + (x << 8)], a, tg0, tg1]) }
pub fn fact_f(x: u64, fee: u64, a_f: &Dg, cm_f: &Dg) -> Dg { kh("st", &[&[3 + (x << 8), fee], a_f, cm_f]) }
pub fn fact_b(n1: u64, vbal: u64, m: &Dg, d: &Dg) -> Dg { kh("st", &[&[4 + (n1 << 8), vbal], m, d]) }
pub fn fact_note(e0: u64, te: u64, lambda: &Dg, k: &Dg, t: &Dg) -> Dg { kh("st", &[&[5 + (e0 << 8) + (te << 32)], lambda, k, t]) }
pub fn fact_ns(a: u64, te: u64, lambda: &Dg, k: &Dg, t0: &Dg, t: &Dg) -> Dg { kh("st", &[&[6 + (a << 8) + (te << 32)], lambda, k, &kh("tt", &[t0, t])]) }
pub fn fact_sig(alg: u64, kd: &Dg, msg: &Dg) -> Dg { kh("st", &[&[7 + (alg << 8)], kd, msg]) }
pub fn fact_ok(need: u64, last: u64, msg: &Dg, ak: &[Dg; 4]) -> Dg { kh("st", &[&[8 + (need << 8) + (last << 16)], msg, &ak.concat()]) }
pub fn fact_walk(pos: u64, cnt: u64, val: u64, d: &Dg, cov: &Dg, ak: &[Dg; 4]) -> Dg { kh("st", &[&[9 + (pos << 8) + (cnt << 16), val], d, cov, &ak.concat()]) }
pub fn fact_part(n1: u64, cnt: u64, p: u64, z: u64, cov: &Dg, m: &Dg, d: &Dg, row: &Dg) -> Dg { kh("st", &[&[10 + (n1 << 8) + (cnt << 16) + (p << 24), z], cov, m, d, row]) }
pub fn quad(f: &[Dg]) -> Dg { sn(&sn(&f[0], &f[1]), &sn(&f[2], &f[3])) }
/// The version digest of the facts of all positions (f last) and b.
pub fn version_digest(facts: &[Dg], b: &Dg) -> Dg { sn(&facts.chunks(4).fold(Z, |p, q| sn(&p, &quad(q))), b) }
/// The left-packed tree of rule K1, in which an unpaired value moves up a level.
pub fn packed(v: &[Dg]) -> Dg { let mut v = v.to_vec(); while v.len() > 1 { v = v.chunks(2).map(|p| if p.len() == 2 { sn(&p[0], &p[1]) } else { p[0] }).collect(); } v[0] }

/// The fields of an anchor (rule K5): t = (T_{k-1}, T_{k-2}), r = (r_{k-1}, r_k, r_{k+1}), rest = B2(height, Pool).
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Anchor { pub k: u64, pub t: [Dg; 2], pub r: [Dg; 3], pub w: Dg, pub rest: Dg }
impl Anchor { pub fn words(&self) -> Vec<u64> { [&[self.k][..], &self.t.concat(), &self.r.concat(), &self.w, &self.rest].concat() }
    pub fn digest(&self) -> Dg { kh("ep", &[&self.words()]) } }
pub fn chain_step(t: &Dg, s: &Dg) -> Dg { kh("ec", &[t, s]) }
pub fn gap_leaf(lo: &Dg, hi: &Dg) -> Dg { kh("gl", &[lo, hi]) }

/// A path of constant depth, bottom first: (the node is a right child, sibling).
pub type Path = Vec<(bool, Dg)>;
pub fn climb(g: &'static str, x: &Dg, p: &Path) -> Dg { p.iter().fold(*x, |x, (r, s)| if *r { kh(g, &[s, &x]) } else { kh(g, &[&x, s]) }) }
