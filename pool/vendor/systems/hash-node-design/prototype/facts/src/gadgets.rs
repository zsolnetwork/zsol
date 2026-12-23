//! The same values inside a circuit. Every check has a name, so that a test can delete it, and base::hint lets a test replace a derived word.
use crate::values::{self, Anchor, Path}; use crate::*;
pub use base::{bit, chk, eq_if, ins, not, sel, seld, val, A::{self, N, W}};
use prover::{circuit::*, hash::LF};

pub fn zero() -> Dv { Dv::default() }
pub fn dv(v: &[Kv]) -> Dv { std::array::from_fn(|i| v[i].clone()) }
/// KH_g; returns the message wires and the digest.
pub fn kh(c: &mut Cx, g: &'static str, a: &[A]) -> (Vec<Kv>, Dv) { let k = c.cd(&base::kdom(g)); c.kh(&k, ins(a)) }
/// Com_g(m; s); returns the mask wires and the commitment.
pub fn com(c: &mut Cx, g: &'static str, m: &Dv, s: A) -> (Vec<Kv>, Dv) {
    let sv: Vec<u64> = match &s { N(w) => w.to_vec(), W(w) => w.iter().map(|x| x.v()).collect(), _ => vec![0; 12] };
    let y = values::masked(&base::hint("com.message", &val(m))[..].try_into().unwrap(), &sv); let (w, o) = kh(c, g, &[N(&y), s]);
    chk(c, "com.tie", |c| for q in 0..4 { let mut a = m[q].clone(); for i in 0..12 { a.acc(&w[4 + i].scale(values::alpha()[q + i])); } c.eqk(&a, &w[q]); });
    (w[4..].to_vec(), o)
}
fn xof_input(c: &Cx, key: &[Kv], w: &[Kv], j: u8) -> (Vec<Kv>, u64) { assert!(w.len() < 8); let mut v = [key, w, &[c.ck(j as u64)]].concat(); v.resize(12, Kv::default()); (v, 8 * w.len() as u64 + 1 | 27 << 32) }
/// Output block number t of XOF_key(w, j), 8 words.
pub fn xof_block(c: &mut Cx, key: &[Kv], w: &[Kv], j: u8, t: &Kv) -> Vec<Kv> { let (v, lf) = xof_input(c, key, w, j); c.xofl(t, lf, &v) }
/// The first half of output block number t.
pub fn xof_half(c: &mut Cx, key: &[Kv], w: &[Kv], j: u8, t: u64) -> Dv { let (v, lf) = xof_input(c, key, w, j); let (t, lf) = (c.ck(t), c.ck(lf)); c.compress(&t, &lf, &std::array::from_fn(|i| In::Wire(&v[i])), None).1 }
pub fn sn(c: &mut Cx, l: &Dv, r: &Dv) -> Dv { kh(c, "st", &[W(l), W(r)]).1 }
pub fn at(c: &mut Cx, t: &Dv, anc: &Dv) -> Dv { let one = c.ck(1); kh(c, "st", &[W(&[one]), W(t), W(anc)]).1 }
/// One step up under the key k; returns the side bit and the node.
pub fn up(c: &mut Cx, k: &Dv, x: &Dv, step: Option<&(bool, Dg)>) -> (Kv, Dv) { let (r, s) = step.copied().unwrap_or((false, Z)); let b = bit(c, "path.bit", base::hint("path.bit", &[r as u64])[0]);
    let (m, e, lf) = (match b.v() { 0 => [val(x), s], 1 => [s, val(x)], _ => [s, s] }, c.ck(12).xor(&b.scale(60)), c.ck(LF));
    let n = c.compress(&Kv::default(), &lf, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { In::New(m[j / 4 - 1][j % 4]) }), Some((x, e))).1; (b, n) }
/// Climb a path of constant depth; returns the side bits and the top.
pub fn climb(c: &mut Cx, g: &'static str, x: &Dv, p: &Path, depth: usize) -> (Vec<Kv>, Dv) { let k = c.cd(&base::kdom(g)); let (mut x, mut b) = (x.clone(), vec![]);
    for l in 0..depth { let (s, n) = up(c, &k, &x, p.get(l)); b.push(s); x = n; } (b, x) }
/// n words of which at most one is nonzero, with sum on; so they are bits if on is a bit.
fn one_hot(c: &mut Cx, [one, name]: [&'static str; 2], n: usize, at: usize, on: &Kv) -> Vec<Kv> { let mut run = Kv::default();
    let h = base::hint(name, &(0..n).map(|i| if i == at { on.v() } else { 0 }).collect::<Vec<_>>());
    let v = (0..n).map(|i| { let b = c.word(h[i]); if i > 0 { chk(c, one, |c| c.enforce(run.f(), b.f(), &Fv::default())); } run = run.xor(&b); b }).collect();
    chk(c, name, |c| c.eqk(&run, on)); v }
/// If on, one of the values equals root; stop names it.
pub fn reaches(c: &mut Cx, vals: &[Dv], stop: usize, on: &Kv, root: &Dv) { let s = one_hot(c, ["import.one", "import.stop"], vals.len(), stop, on);
    // at most one selector is nonzero, so each group of eight products vanishes
    chk(c, "import.root", |c| for (b, x) in s.chunks(8).zip(vals.chunks(8)) { let d: Vec<[Fv; 2]> = x.iter().map(|x| { let d: Vec<Kv> = (0..4).map(|i| x[i].xor(&root[i])).collect(); [Fv::pack(&d), d[3].f().clone()] }).collect();
        for h in 0..2 { c.dot_is(&b.iter().zip(&d).map(|(b, d)| (b.f(), &d[h])).collect::<Vec<_>>(), &Fv::default()); } }); }
/// Import x at the given depth by sn steps (Section A.5.1).
pub fn import(c: &mut Cx, x: &Dv, p: &Path, depth: usize, on: &Kv, root: &Dv) { let k = c.cd(&base::kdom("st")); let mut v = vec![x.clone()];
    for l in 0..depth { let n = up(c, &k, &v[l], p.get(l)).1; v.push(n); } reaches(c, &v, p.len().min(depth), on, root) }
/// An opened anchor.
#[derive(Clone)] pub struct Anc { pub d: Dv, pub k: Kv, pub t: [Dv; 2], pub r: [Dv; 3], pub w: Dv }
pub fn anchor(c: &mut Cx, a: &Anchor) -> Anc { let (w, d) = kh(c, "ep", &[N(&a.words())]); let f = |i: usize| dv(&w[1 + 4 * i..]); Anc { d, k: w[0].clone(), t: [f(0), f(1)], r: [f(2), f(3), f(4)], w: f(5) } }
/// The lift test of Section BA.1, if on: old is the anchor or a leaf of its ring.
pub fn lift(c: &mut Cx, old: &Dv, p: &Path, anc: &Anc, on: Option<&Kv>) { let top = climb(c, "wn", old, p, 8).1;
    let on = on.cloned().unwrap_or(c.ck(1)); let l = c.word(base::hint("lift.word", &[(on.v() == 1 && val(old) != val(&anc.d)) as u64])[0]);
    chk(c, "lift.ring", |c| eq_if(c, &l, &top, &anc.w)); chk(c, "lift.same", |c| eq_if(c, &l.xor(&on), old, &anc.d)); }
/// x < 2^n, by one AND (narrow shapes only)
pub fn below(c: &mut Cx, name: &'static str, x: &Kv, n: u32) { chk(c, name, |c| { let h = base::andc(c, x, !0 << n); c.eqk(&h, &Kv::default()) }); }
pub fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).0 }
pub fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let (f, one) = (c.ck(!0), c.ck(1)); c.alu(x, &y.xor(&f), &one).0 }
/// If on, the digest is not Z: the prover gives an inverse of one of its words.
pub fn nonzero_if(c: &mut Cx, name: &'static str, on: &Kv, d: &Dv) { let i = (0..4).find(|i| d[*i].v() != 0);
    let inv: Vec<Kv> = (0..4).map(|j| c.word(if Some(j) == i && on.v() != 0 { prover::field::kmul(on.v(), prover::field::kinv(d[j].v())) } else { 0 })).collect();
    chk(c, name, |c| c.dot_is(&(0..4).map(|j| (inv[j].f(), d[j].f())).collect::<Vec<_>>(), on.f())); }

#[test] fn gadgets_agree_with_values() { let mut c = Cx::native(); let (k, x) = ([1, 2, 3, 4], [5, 6, 7, 8]); let (kv, xv, s) = (c.cd(&k), c.cd(&x), [9u64; 12]);
    assert_eq!(val(&com(&mut c, "cm", &xv, N(&s)).1), values::com("cm", &x, &s)); assert_eq!(val(&at(&mut c, &kv, &xv)), values::at(&k, &x));
    for t in 0..3 { let tv = c.ck(t); assert_eq!(xof_block(&mut c, &kv, &xv[..1], 3, &tv).iter().map(|v| v.v()).collect::<Vec<_>>(), values::xof(&k, &x[..1], 3, 8 * t as usize, 8)); }
    assert_eq!(val(&xof_half(&mut c, &kv, &xv, 1, 0)).to_vec(), values::xof(&k, &x, 1, 0, 4));
    let p = vec![(true, k), (false, x)]; assert_eq!(val(&climb(&mut c, "nt", &xv, &p, 2).1), values::climb("nt", &x, &p));
    let (r, one) = (c.cd(&values::climb("st", &x, &p)), c.ck(1)); import(&mut c, &xv, &p, 5, &one, &r); assert!(c.ok); import(&mut c, &kv, &p, 5, &one, &r); assert!(!c.ok); }
