//! Hash domains, counted native hashing, named (deletable) checks and small gadgets.
#![allow(unexpected_cfgs)]
pub use prover::hash::Dg;
use prover::circuit::*;
use std::cell::{Cell, RefCell};
pub const Z: Dg = [0; 4];
/// The hash mode: standard, or keyed-data when built with `--cfg keyed`.
pub const KEYED: bool = cfg!(keyed);
/// Tweak of demonstration circuits and tolls, outside the design's families: tag | domain (10 bits) | index (44 bits).
pub const fn app(dom: u64, idx: u64) -> u64 { (if KEYED { 14 } else { 11 }) << 54 | dom << 44 | idx }
pub const D_E: u64 = 1; pub const D_STMT: u64 = 2; pub const D_STAMP: u64 = 3;
/// Family 3, the ledger's trees: subtag (4 bits) | zero (42) | level (8). Subtag 0 is the note tree, 6 a trie's leaf, 8 to 10 its parts and 11 their top.
pub const fn tree_tweak(sub: u64, level: u64) -> u64 { assert!(sub < 16 && level < 256); 3 << 54 | sub << 50 | level }
/// Family 4, call i of a chain of n calls: domain (4 bits) | zero (33) | last (1) | i (16).
pub const fn chain_tweak(dom: u64, i: usize, n: usize) -> u64 { assert!(dom < 16 && i < 1 << 16); 4 << 54 | dom << 50 | ((i + 1 == n) as u64) << 16 | i as u64 }
pub const C_STMT: u64 = 1; pub const C_AGG: u64 = 2; pub const C_U: u64 = 3; pub const C_KD: u64 = 4;
thread_local!(static N: Cell<u64> = const { Cell::new(0) }; static OFF: RefCell<Vec<String>> = const { RefCell::new(vec![]) }; static SEEN: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) }; static BAD: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) });
pub fn count<T>(f: impl FnOnce() -> T) -> (T, u64) { let a = N.get(); let r = f(); (r, N.get() - a) }
/// One compression of up to 12 words (4 key, 8 message), zero padded.
pub fn hw(t: u64, w: &[u64]) -> Dg { assert!(w.len() <= 12); N.set(N.get() + 1); let g = |i: usize| *w.get(i).unwrap_or(&0); prover::hash::h(t, &std::array::from_fn(g), &std::array::from_fn(|i| g(4 + i))) }
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg { N.set(N.get() + 1); prover::hash::h3(t, a, b, c) }
pub fn words(b: &[u8]) -> Vec<u64> { b.chunks(8).map(|c| { let mut x = [0; 8]; x[..c.len()].copy_from_slice(c); u64::from_le_bytes(x) }).collect() }
pub fn bytes(w: &[u64]) -> Vec<u8> { w.iter().flat_map(|x| x.to_le_bytes()).collect() }
/// False in builds with the feature strict, which can delete no check and replace no witness word.
pub const HOOKS: bool = !cfg!(feature = "strict");
/// Mutation testing: run f with the named checks deleted on this thread.
pub fn without<T>(names: &[&str], f: impl FnOnce() -> T) -> T { assert!(HOOKS || names.is_empty(), "test hooks are off");
    struct Back(Vec<String>); impl Drop for Back { fn drop(&mut self) { OFF.set(std::mem::take(&mut self.0)) } } // also when f panics
    let _old = Back(OFF.replace(names.iter().map(|s| s.to_string()).collect())); f() }
pub fn on(name: &'static str) -> bool { SEEN.with_borrow_mut(|s| if !s.contains(&name) { s.push(name) }); OFF.with_borrow(|o| !o.iter().any(|x| x == name)) }
/// Is the named check deleted on this thread?
pub fn deleted(name: &str) -> bool { OFF.with_borrow(|o| o.iter().any(|x| x == name)) }
/// Some check is deleted on this thread.
pub fn any_off() -> bool { OFF.with_borrow(|o| !o.is_empty()) }
pub fn seen() -> Vec<&'static str> { SEEN.with_borrow(|s| s.clone()) }
/// Names of the checks that failed since the last call (exact in native mode).
pub fn failed() -> Vec<&'static str> { BAD.take() }
/// Native named check: true if it holds or is deleted.
pub fn need(name: &'static str, ok: bool) -> bool { let r = ok || !on(name); on(name); if !r { BAD.with_borrow_mut(|b| if b.len() < 256 { b.push(name) }); } r }
/// Named group of circuit constraints.
pub fn chk(c: &mut Cx, name: &'static str, f: impl FnOnce(&mut Cx)) { if on(name) { let was = c.ok; c.ok = true; f(c); if !c.ok { BAD.with_borrow_mut(|b| b.push(name)); } c.ok &= was; } }
pub fn bit(c: &mut Cx, name: &'static str, v: u64) -> Kv { let b = c.word(v); chk(c, name, |c| c.enforce(b.f(), b.f(), b.f())); b }
pub fn not(c: &Cx, b: &Kv) -> Kv { b.xor(&c.ck(1)) }
fn pk3(w: &[Kv]) -> Fv { let mut v = w.to_vec(); v.resize(3, Kv::default()); Fv::pack(&v) }
/// g * (x - y) = 0 word by word
pub fn eq_if(c: &mut Cx, g: &Kv, x: &[Kv], y: &[Kv]) { let d: Vec<Kv> = x.iter().zip(y).map(|(a, b)| a.xor(b)).collect(); for ch in d.chunks(3) { c.enforce(g.f(), &pk3(ch), &Fv::default()); } }
/// if b { y } else { x }
pub fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> { let mut o = vec![];
    for (x, y) in x.chunks(3).zip(y.chunks(3)) { let d: Vec<Kv> = x.iter().zip(y).map(|(p, q)| p.xor(q)).collect(); let m: Vec<Kv> = d.iter().map(|e| c.word(prover::field::kmul(b.v(), e.v()))).collect();
        c.enforce(b.f(), &pk3(&d), &pk3(&m)); o.extend(m.iter().zip(x).map(|(p, q)| p.xor(q))); } o }
pub fn seld(c: &mut Cx, b: &Kv, x: &Dv, y: &Dv) -> Dv { let v = sel(c, b, x, y); std::array::from_fn(|i| v[i].clone()) }
pub fn and(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).2 }
pub fn andc(c: &mut Cx, x: &Kv, m: u64) -> Kv { let m = c.ck(m); and(c, x, &m) }
/// bit [x <= y], one word
pub fn leq(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let l = c.less(&[y.clone()], &[x.clone()]); not(c, &l) }
pub fn val(d: &Dv) -> Dg { std::array::from_fn(|i| d[i].v()) }
/// A path: (position, sibling) per level, bottom first.
#[cfg(not(keyed))] pub type Path = Vec<(u8, Dg)>;
/// Binary node = keyed_hash(K_nt, left || right).
pub fn node(a: &Dg, b: &Dg) -> Dg { keyed(&kdom("nt"), &[*a, *b].concat()) }
#[cfg(not(keyed))] pub fn climb(mut x: Dg, p: &Path) -> Dg { for (i, s) in p { x = if *i == 1 { node(s, &x) } else { node(&x, s) }; } x }
#[cfg(not(keyed))] pub fn climb_in(c: &mut Cx, x: &Dv, p: &Path, depth: usize) -> Dv { if let Some(h) = other_hash() { return (h.climb_in)(c, x, p, depth); } let (mut x, k, lf) = (x.clone(), c.cd(&kdom("nt")), c.ck(prover::hash::LF));
    for l in 0..depth { let (i, s) = p.get(l).cloned().unwrap_or((0, Z)); let b = bit(c, "path.bit", if i == 2 { prover::field::kinv(5) } else { (i == 1) as u64 }); // i = 2, attack hook: a non-bit selector that selects no child; the left child is the hint path.left
        let m = match i { 2 => [hint("path.left", &Z).try_into().unwrap(), s], 1 => [s, val(&x)], _ => [val(&x), s] }; let e = c.ck(12).xor(&b.scale(60));
        x = c.compress(&Kv::default(), &lf, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { In::New(m[j / 4 - 1][j % 4]) }), Some((&x, e))).1; } x }
/// Children of a node in the note tree; NOWHERE is the position that selects no child (attack hook).
pub const ARITY: usize = 2 + KEYED as usize; pub const NOWHERE: u8 = ARITY as u8;
/// the node at height l + 1
pub fn parent(l: usize, ch: &[Dg]) -> Dg { if KEYED { h3(tree_tweak(0, l as u64 + 1), &ch[0], &ch[1], &ch[2]) } else { node(&ch[0], &ch[1]) } }
#[cfg(not(keyed))] pub fn step(i: usize, ch: &[Dg]) -> (u8, Dg) { (i as u8, ch[1 - i]) }
#[cfg(keyed)] pub fn step(i: usize, ch: &[Dg]) -> (u8, [Dg; 2]) { (i as u8, [ch[(i == 0) as usize], ch[2 - (i == 2) as usize]]) }
#[cfg(keyed)] pub type Path = Vec<(u8, [Dg; 2])>;
#[cfg(keyed)] fn place(i: u8, x: Dg, s: &[Dg; 2]) -> [Dg; 3] { match i { 1 => [s[0], x, s[1]], 2 => [s[0], s[1], x], _ => [x, s[0], s[1]] } }
#[cfg(keyed)] pub fn climb(mut x: Dg, p: &Path) -> Dg { for (l, (i, s)) in p.iter().enumerate() { x = parent(l, &place(*i, x, s)); } x }
/// The selector is 3 + 15 e1 + 51 e2. If both bits are set, all three children equal the running value, which is a path too.
#[cfg(keyed)] pub fn climb_in(c: &mut Cx, x: &Dv, p: &Path, depth: usize) -> Dv { let (mut x, lf) = (x.clone(), c.ck(prover::hash::LF));
    for l in 0..depth { let (i, s) = p.get(l).cloned().unwrap_or_default(); let (e1, e2) = (bit(c, "path.bit", if i == NOWHERE { prover::field::kinv(5) } else { (i == 1) as u64 }), bit(c, "path.bit", (i == 2) as u64));
        let m = place(i, if i == NOWHERE { hint("path.left", &Z).try_into().unwrap() } else { val(&x) }, &s); let (t, e) = (c.ck(tree_tweak(0, l as u64 + 1)), c.ck(3).xor(&e1.scale(15)).xor(&e2.scale(51)));
        x = c.compress(&t, &lf, &std::array::from_fn(|j| In::New(m[j / 4][j % 4])), Some((&x, e))).1; } x }
thread_local!(static HINT: RefCell<Vec<(&'static str, Vec<u64>)>> = const { RefCell::new(vec![]) });
/// Attack hook: replace witness words that the circuit code would derive itself.
pub fn set_hints(h: Vec<(&'static str, Vec<u64>)>) { assert!(HOOKS, "test hooks are off"); HINT.set(h); }
pub fn hint(name: &str, v: &[u64]) -> Vec<u64> { HINT.with_borrow(|h| h.iter().find(|x| x.0 == name).map_or_else(|| v.to_vec(), |x| x.1.clone())) }
/// Cx::bits with named checks n = [bit, sum]; the digits can be hinted under the second name.
pub fn bits(c: &mut Cx, n: [&'static str; 2], w: &Kv, lo: u32, hi: u32) -> Vec<Kv> { let v = hint(n[1], &(lo..hi).map(|i| w.v() >> i & 1).collect::<Vec<_>>()); let mut s = Kv::default();
    let b: Vec<Kv> = (lo..hi).map(|i| { let b = bit(c, n[0], v[(i - lo) as usize]); s = s.xor(&b.scale(1 << i)); b }).collect(); chk(c, n[1], |c| c.eqk(&s, w)); b }
/// Deterministic test randomness.
pub struct Rng(pub Dg, pub u64);
impl Rng { pub fn new(s: u64) -> Rng { Rng([s, 1, 2, 3], 0) } pub fn dg(&mut self) -> Dg { self.1 += 1; prover::hash::h(0, &self.0, &[self.1, 0, 0, 0, 0, 0, 0, 0]) } pub fn below(&mut self, n: u64) -> u64 { self.dg()[0] % n } }
/// H_dom: standard keyed BLAKE3 on whole words, key derived from the domain name.
pub fn kdom(dom: &'static str) -> Dg { let dom = match dom { d if KEYED => d, "stmt" | "sn" | "cl" | "U" => "st", "plf" => "pl", "empty" => "leaf", d => d }; // one key, told apart by length
    thread_local!(static M: RefCell<std::collections::HashMap<&'static str, Dg>> = RefCell::new(Default::default()));
    M.with_borrow_mut(|m| *m.entry(dom).or_insert_with(|| words(&blake3::derive_key(&format!("pq shielded zsol{dom}"), b"")).try_into().unwrap())) }
fn lf(i: usize, n: usize) -> u64 { let last = (n.max(1) - 1) / 8; (if i == last { 8 * (n - 8 * last) } else { 64 }) as u64 | (16 | (i == 0) as u64 | 10 * (i == last) as u64) << 32 }
pub fn keyed(k: &Dg, w: &[u64]) -> Dg { if w.len() > 128 { N.set(N.get() + (w.len().div_ceil(8) + w.len().div_ceil(128) - 1) as u64); return words(blake3::keyed_hash(bytes(k)[..].try_into().unwrap(), &bytes(w)).as_bytes()).try_into().unwrap(); } let mut s = *k; for i in 0..(w.len().max(1) + 7) / 8 { N.set(N.get() + 1); s = prover::hash::compress(&s, &std::array::from_fn(|j| *w.get(8 * i + j).unwrap_or(&0)), 0, lf(i, w.len())); } s }
/// Keyed-data mode: statements are chains from the domain's key, each call tweaked by kind, index and a flag for the last.
fn link(dom: &str, i: usize, n: usize) -> Option<u64> { let d = match dom { "stmt" => C_STMT, "agg" => C_AGG, _ => 0 }; (KEYED && d > 0).then(|| chain_tweak(d, i, n.div_ceil(8))) }
/// In the standard mode ow, pk, cm, lk, nf are coset commitments.
pub fn hk(dom: &'static str, w: &[u64]) -> Dg { match (dom, w.len()) { _ if link(dom, 0, 0).is_some() => w.chunks(8).enumerate().fold(kdom(dom), |s, (i, b)| hw(link(dom, i, w.len()).unwrap(), &[&s[..], b].concat())), _ if KEYED => keyed(&kdom(dom), w),
    ("ow", 8) | ("pk", 8) | ("cm", 14) | ("lk", 12) => { let (m, s) = inner(dom, w); com(dom, &m, &s) }
    ("nf", 16) => { let mut k = Z; for (i, (t, o)) in [("ow", 0), ("cm", 4), ("pk", 12)].iter().enumerate() { let p = prf33(&expand(t, &w[*o..o + 4]).0, &w[8..12], i as u8, 4); for j in 0..4 { k[j] ^= p[j]; } }
        com(dom, w[8..12].try_into().unwrap(), &prf33(&k, &w[8..12], 3, 12)) }
    _ => keyed(&kdom(dom), w) } }
/// The only calls under witnessed keys: keyed XOF of 33 bytes (proof, fold and signature inputs are whole words). n = 4 or 12 words.
pub const LF33: u64 = 33 | 27 << 32;
pub fn prf33(k: &Dg, x: &[u64], j: u8, n: usize) -> Vec<u64> { N.set(N.get() + n.div_ceil(8) as u64); let mut o = vec![0; 8 * n]; blake3::Hasher::new_keyed(bytes(k)[..].try_into().unwrap()).update(&bytes(x)).update(&[j]).finalize_xof().fill(&mut o); words(&o) }
pub fn prf33_in(c: &mut Cx, k: &[Kv], x: &[Kv], j: u8, n: usize) -> Vec<Kv> { let z = Kv::default(); let w = [k, x, &[c.ck(j as u64), z.clone(), z.clone(), z.clone()]].concat(); let mut o = if n == 12 { c.xofl(&z, LF33, &w) } else { vec![] };
    let (t, l) = (c.ck((n == 12) as u64), c.ck(LF33)); o.extend(c.compress(&t, &l, &std::array::from_fn(|i| In::Wire(&w[i])), None).1); o }
/// (PRF key, mask) of a 32-byte secret, native
pub fn expand(dom: &str, x: &[u64]) -> (Dg, Vec<u64>) { if KEYED { return (x.try_into().unwrap(), vec![]); } let w = words(&shake(&format!("pq shielded zsol std X 96 {dom}"), &bytes(x), 128)); (w[..4].try_into().unwrap(), w[4..].to_vec()) }
pub fn inner(dom: &'static str, w: &[u64]) -> (Dg, Vec<u64>) { let o = match dom { "pk" => 4, "cm" => 6, _ => 0 }; let (k, s) = expand(dom, &w[o..o + 4]); (keyed(&kdom(dom), &[&w[..o], if dom == "lk" { &[][..] } else { &k[..] }, &w[o + 4..]].concat()), s) }
pub fn tmat() -> &'static [u64] { static T: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new(); T.get_or_init(|| { let n = N.get(); let w = words(&shake("pq shielded zsol std T", b"", 120)); N.set(n); w }) }
fn masked(m: &[u64], s: &[u64]) -> Dg { std::array::from_fn(|q| (0..12).fold(m[q], |a, k| a ^ prover::field::kmul(tmat()[q + k], s[k]))) }
pub fn com(dom: &'static str, m: &Dg, s: &[u64]) -> Dg { keyed(&kdom(dom), &[&masked(m, s)[..], s].concat()) }
/// h names a hint for m (attacks)
pub fn com_in(c: &mut Cx, dom: &'static str, h: &str, m: &[Kv], s: A) -> Dv { if KEYED { return std::array::from_fn(|i| m[i].clone()); } let sv: Vec<u64> = match &s { A::N(w) => w.to_vec(), A::W(w) => w.iter().map(|x| x.v()).collect(), _ => unreachable!() };
    let y = masked(&hint(h, &m.iter().map(|x| x.v()).collect::<Vec<_>>()), &sv); let (w, o) = hk_in(c, dom, &[A::N(&y), s]);
    chk(c, "com.tie", |c| for q in 0..4 { let mut a = m[q].clone(); for k in 0..12 { a.acc(&w[4 + k].scale(tmat()[q + k])); } c.eqk(&a, &w[q]); }); o }
/// fresh, wired or zero message words
pub enum A<'a> { N(&'a [u64]), W(&'a [Kv]), Z(usize) }
pub fn ins<'a>(a: &[A<'a>]) -> Vec<In<'a>> { let mut v = vec![]; for x in a { match x { A::N(w) => v.extend(w.iter().map(|y| In::New(*y))), A::W(w) => v.extend(w.iter().map(In::Wire)), A::Z(n) => v.extend((0..*n).map(|_| In::Zero)) } } v }
/// keyed hash in circuit; returns the message wires and the digest
pub fn keyed_in(c: &mut Cx, k: &Dv, a: &[A]) -> (Vec<Kv>, Dv) { let v = ins(a); let n = v.len(); let mut it = v.into_iter(); let (mut o, mut cv, nc) = (vec![], vec![], n.max(1).div_ceil(128));
    for q in 0..nc { let (m, mut s, t) = ((n - 128 * q).min(128), k.clone(), c.ck(q as u64));
        for i in 0..(m.max(1) + 7) / 8 { let l = c.ck(lf(i, m) & !(((nc > 1) as u64) << 35)); let k = s.clone(); let r = c.compress(&t, &l, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } }), None); o.extend_from_slice(&r.0[4..]); s = r.1; } cv.push(s); }
    o.truncate(n); (o, parents_in(c, k, &cv, true)) }
/// BLAKE3's tree over chunk values
pub fn parents_in(c: &mut Cx, k: &Dv, cv: &[Dv], root: bool) -> Dv { if cv.len() == 1 { return cv[0].clone(); } let h = cv.len().next_power_of_two() / 2; let (l, r) = (parents_in(c, k, &cv[..h], false), parents_in(c, k, &cv[h..], false));
    let f = c.ck(64 | (20 | 8 * root as u64) << 32); c.compress(&Kv::default(), &f, &std::array::from_fn(|j| In::Wire(&[k, &l, &r][j / 4][j % 4])), None).1 }
/// Another hash for the relations: the named calls, the mask of a nullifier from three keys and the leaf, and the path in the note tree.
pub struct Named { pub hash: fn(&'static str, &[u64]) -> Dg, pub hash_in: fn(&mut Cx, &'static str, Vec<In>) -> (Vec<Kv>, Dv),
    pub mask: fn([&Dg; 3], &Dg) -> Vec<u64>, pub mask_in: fn(&mut Cx, &[Dv], &Dv) -> Vec<Kv>, pub climb_in: fn(&mut Cx, &Dv, &Path, usize) -> Dv }
thread_local!(static OTHER: Cell<Option<&'static Named>> = const { Cell::new(None) });
/// Run f with h in place of keyed BLAKE3 on this thread.
pub fn with_hash<T>(h: &'static Named, f: impl FnOnce() -> T) -> T { let old = OTHER.replace(Some(h)); let r = f(); OTHER.set(old); r }
pub fn other_hash() -> Option<&'static Named> { OTHER.get() }
pub fn hk_in(c: &mut Cx, dom: &'static str, a: &[A]) -> (Vec<Kv>, Dv) { if let Some(h) = other_hash() { return (h.hash_in)(c, dom, ins(a)); } let k = c.cd(&kdom(dom)); if link(dom, 0, 0).is_none() { return keyed_in(c, &k, a); }
    let v = ins(a); let n = v.len(); let (mut it, mut s, mut o) = (v.into_iter(), k, vec![]);
    for i in 0..n.div_ceil(8) { let (t, q) = (c.ck(link(dom, i, n).unwrap()), s.clone()); let r = c.h(&t, &std::array::from_fn(|j| if j < 4 { In::Wire(&q[j]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } })); o.extend_from_slice(&r.0[4..]); s = r.1; }
    o.truncate(n); (o, s) }
/// SHAKE256, native only
pub fn shake(tag: &str, x: &[u8], n: usize) -> Vec<u8> { use tiny_keccak::Hasher; let mut h = tiny_keccak::Shake::v256(); h.update(&[tag.len() as u8]); h.update(tag.as_bytes()); h.update(x); let mut o = vec![0; n]; h.finalize(&mut o); N.set(N.get() + 1 + (x.len() + tag.len() + 1) as u64 / 136); o }
pub fn h2(tag: &str, x: &[u8]) -> Dg { words(&shake(tag, x, 32)).try_into().unwrap() }
/// personalised BLAKE2b-256, native only
pub fn b2(pers: &str, x: &[u8]) -> Dg { N.set(N.get() + (x.len().max(1) as u64 + 127) / 128); words(blake2b_simd::Params::new().hash_length(32).personal(pers.as_bytes()).hash(x).as_bytes()).try_into().unwrap() }
#[test] fn standard() { for n in [0usize, 2, 4, 5, 6, 8, 9, 13, 14, 16, 17, 20, 40, 128, 129, 172, 256, 257, 385, 700, 1024] { let w: Vec<u64> = (0..n as u64).collect(); let k = kdom("x"); assert_eq!(bytes(&keyed(&k, &w)), blake3::keyed_hash(bytes(&k)[..].try_into().unwrap(), &bytes(&w)).as_bytes());
    let mut c = Cx::native(); assert_eq!(val(&hk_in(&mut c, "x", &[A::N(&w)]).1), keyed(&k, &w)); } }
#[test] fn witnessed() { assert!(LF33 & 7 != 0); let mut c = Cx::native(); let (k, x) = (c.cd(&[1, 2, 3, 4]), c.cd(&[5, 6, 7, !0])); for (j, n) in [(0, 4), (1, 4), (2, 4), (3, 12)] { assert_eq!(prf33_in(&mut c, &k, &x, j, n).iter().map(|x| x.v()).collect::<Vec<_>>(), prf33(&val(&k), &val(&x), j, n)); }
    let r = include_str!("../../cell/src/relation.rs"); assert!(["keyed_in", ".xof", "c.h(", "c.hw(", ".node"].iter().all(|p| !r.contains(p)) && r.matches("c.compress(").count() == 1, "the relation hashes only through constant keys (hk_in, com_in, climb_in, pn) and prf33_in"); }
