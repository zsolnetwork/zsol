//! Aggregation (Sections A.5.5 and BA.1): one application merges, lifts and sorts, with no adder and no challenge.
use facts::{gadgets::*, values::{Anchor, Path}, *}; use prover::circuit::*;

#[derive(Clone, Default)]
pub struct AggWit { pub anc: Anchor, /** for each child: its tree, its anchor, and the anchor's path in the ring */ pub kids: Vec<(Dg, Dg, Path)>,
    /** the number of children in use; they come first */ pub used: usize,
    /** the values in the slots, with their paths to the merged tree */ pub slots: Vec<(Dg, Path)>,
    /** replaces the bits of the two trees, bottom level first (tests) */ pub bits: Option<[Vec<u64>; 2]> }

/// Join values first..first + n of a row in which the first `used` are in use. A node is sn(l, r) or, by a hidden bit, l.
fn join(c: &mut Cx, mut v: Vec<Dv>, first: usize, mut span: usize, used: usize, bits: &mut dyn FnMut(bool) -> u64) -> Dv {
    while v.len() > 1 { v = v.chunks(2).enumerate().map(|(i, p)| { let b = bit(c, "agg.join.bit", bits(first + (2 * i + 1) * span < used)); let n = sn(c, &p[0], &p[1]); seld(c, &b, &p[0], &n) }).collect(); span *= 2; }
    v.pop().unwrap()
}

/// One child in each copy of the circuit; with slots > 0 this is Canon, and the slots are shared out among the copies.
pub fn agg(c: &mut Cx, roots: &[Dv], slots: usize, depth: usize, w: &AggWit) -> Dv {
    let (k, anc) = (roots.len(), anchor(c, &w.anc));
    let t: Vec<Dv> = roots.iter().enumerate().map(|(i, r)| c.copy(i, |c| { let (t, old, p) = w.kids.get(i).cloned().unwrap_or_default(); let one = c.ck(1);
        let (m, d) = kh(c, "st", &[W(&[one]), N(&t), N(&old)]); chk(c, "agg.open", |c| c.eqd(&d, r)); lift(c, &dv(&m[5..]), &p, &anc, None); dv(&m[1..]) })).collect();
    let source = |tree: usize| { let mut n = 0; move |b: bool| { n += 1; w.bits.as_ref().map_or(b as u64, |x| x[tree][n - 1]) } };
    let mut out = join(c, t, 0, 1, w.used, &mut source(0));
    if slots > 0 { let (per, mut bits, n) = (slots / k, source(1), w.slots.len());
        // the copies read the merged tree from shared words
        let u = c.digest(&base::hint("agg.tree", &val(&out)).try_into().unwrap()); chk(c, "agg.tree", |c| c.eqd(&u, &out));
        let parts = (0..k).map(|i| c.copy(i, |c| { let one = c.ck(1);
            let v = (i * per..(i + 1) * per).map(|j| { let (v, p) = w.slots.get(j).or(w.slots.last()).cloned().unwrap_or_default(); let v = c.digest(&v); import(c, &v, &p, depth, &one, &u); v }).collect();
            join(c, v, i * per, 1, n, &mut bits) })).collect();
        out = join(c, parts, 0, per, n, &mut bits); }
    at(c, &out, &anc.d)
}
