//! The fold: a batched sumcheck that takes claims about the matrix table Mx to one evaluation, the accumulator.
//! Mx is indexed by (row, block, word, selector), where the selector names a circuit id and one of its matrices.
//! Id 0 holds the matrices of one hash call, which all circuits share.
//! A registry with a region has a second table M2. It shares the challenges, and the accumulator has a second value (Lemma 2V of the hash-node design).
use prover::{block::lagrange, circuit::*, fast::Pv, field::*, prove::*, region::Region, second, verify::*};
use rayon::prelude::*;

pub type Table = [Option<Circuit>];

/// An accumulator format: the numbers of row, id and block variables.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Format { pub ng: usize, pub ib: usize, pub nb: usize, /** variables of M2, or 0 */ pub n2: usize }
impl Format {
    /// Variables of Mx: rows, blocks, words, selector.
    pub fn n1(&self) -> usize { self.ng + self.nb + 8 + 5 + self.ib }
    /// Number of fold rounds, the coordinates of the point.
    pub fn rounds(&self) -> usize { self.n1().max(self.n2) }
    /// Field elements of an accumulator: the point and one value for each table.
    pub fn len(&self) -> usize { self.rounds() + 1 + (self.n2 > 0) as usize }
}
/// The region of the table's circuits.
pub fn region(t: &Table) -> Option<&Region> { t.iter().flatten().find_map(|c| c.reg.as_deref()) }

pub enum Row { Eq(Vec<Fv>), Skip(Vec<Fv>, Fv, Fv) }
pub enum Sel { Eq(Vec<Fv>), Tab(Vec<Fv>, Vec<Fv>) }
/// A claim that a product of weights has inner product v with Mx. blk is a point, or with 64 entries the table itself.
/// tables holds the prover's partial sums and the id of the circuit that they were computed on.
pub struct Claim { pub row: Row, pub sel: Sel, pub blk: Vec<Fv>, pub word: Vec<Fv>, pub v: Fv, pub tables: Option<(usize, Pv)>, pub copy: usize }
/// Claims on M2: a child's second value at its point, or the two that the verifier of a proof with a region leaves.
/// skip is the index of that proof's claim with a Skip row, whose Lagrange coefficients the bit rows share.
pub enum Second { Value { point: Vec<Fv>, v: Fv, copy: usize }, Region { k: RegionClaims, alpha: [Fv; 2], z: Fv, s: Vec<Fv>, skip: usize } }
impl Second {
    fn values(&self) -> Vec<Fv> { match self { Second::Value { v, .. } => vec![v.clone()], Second::Region { k, .. } => [&k.v3].into_iter().chain(k.product.as_ref().map(|p| &p.v4)).map(|v| Fv::pack(v)).collect() } }
    fn weights(&mut self, q: &Region) -> Vec<second::Weight> { match self { Second::Value { point, .. } => vec![second::Weight::at(q, &vals(point))],
        Second::Region { k, alpha, z, s, .. } => { let (lc, word, blk) = (vals(s), vals(&k.y[..8]), vals(&k.y[8..]));
            let kept = Some((std::mem::take(&mut k.a), std::mem::take(&mut k.g)));
            let bits = second::Weight { lr: lagrange(z.v), lc, row: vals(&k.x), blk, word, sel: [alpha[0].v, alpha[1].v, F::ONE, F::ZERO], kept: None, product: None };
            let product = k.product.as_mut().map(|p| second::Weight { product: p.g.take(), lr: eq_table(&vals(&p.lane), F::ONE), row: vals(&p.row), sel: [F::ZERO, F::ZERO, F::ZERO, F::ONE], ..bits.clone() });
            [second::Weight { kept, ..bits }].into_iter().chain(product).collect() } } }
}

impl Claim {
    /// the values that fix the weights
    fn point(&self) -> Vec<Vec<[u64; 3]>> {
        let w = |v: &[Fv]| v.iter().map(|x| x.v.0).collect();
        let [a, b] = match &self.row { Row::Eq(p) => [w(p), vec![]], Row::Skip(p, z, _) => [w(p), vec![z.v.0]] };
        let [c, d] = match &self.sel { Sel::Eq(p) => [vec![], w(p)], Sel::Tab(s, id) => [w(s), w(id)] };
        vec![a, b, c, d, w(&self.blk), w(&self.word)]
    }
}
pub fn elems(w: &[u64]) -> Vec<F> { w.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }

/// The partial sums of an accumulator's claim; their value is Mx at its point.
pub fn tables(t: &Table, d: Format, acc: &[u64]) -> Pv {
    let (a, o) = (elems(acc), d.ng + d.nb);
    Pv::at(&a[..d.ng], &a[o..o + 8], &a[d.ng..o]).all(t, &a[o + 8..d.n1()])
}
/// Evaluate M2 at the point and compare.
pub fn decide_second(t: &Table, d: Format, acc: &[u64]) -> bool { let a = elems(acc); d.n2 == 0 || second::value(region(t).unwrap(), &a[..d.n2]) == a[d.rounds() + 1] }
/// Evaluate Mx at the point and compare.
pub fn decide_first(t: &Table, d: Format, acc: &[u64]) -> bool { let (a, o) = (elems(acc), d.ng + d.nb);
    Pv::at(&a[..d.ng], &a[o..o + 8], &a[d.ng..o]).value(&a[..d.ng], t, &a[o + 8..d.n1()]) == a[d.rounds()] }
/// Evaluate the tables at the point and compare.
pub fn decide(t: &Table, d: Format, acc: &[u64]) -> bool { decide_first(t, d, acc) && decide_second(t, d, acc) }

fn rights(t: &Table, ib: usize, ej: &[F], eb: &[F]) -> Vec<(usize, Mv)> {
    (0..1usize << ib).into_par_iter().filter_map(|id| Some((id, if id == 0 { Mv::blocks(ej, eb, 3) } else { Mv::glue(t[id].as_ref()?, ej, eb) }))).collect()
}
/// Mx at a point, from the matrices entry by entry.
pub fn evaluate(t: &Table, d: Format, point: &[F]) -> F {
    let e = |s: usize, n: usize| eq_table(&point[s..s + n], F::ONE);
    let (er, es) = (e(0, d.ng), e(d.ng + d.nb + 8, 5 + d.ib));
    rights(t, d.ib, &e(d.ng + d.nb, 8), &e(d.ng, d.nb)).iter().fold(F::ZERO, |s, (i, v)| s + v.dot(&es[NS * i..], &er))
}

/// Rounds of the sumcheck. The challenge of round i is the transcript's value plus pad i.
/// The prover for M2 adds its messages to those for Mx, whose share of the claim is first.
struct Rounds<'a> { tr: &'a mut Tr, t: Fv, pads: &'a [Kv], out: Vec<Kv>, second: Option<second::Prover<'a>>, first: F }
impl Rounds<'_> {
    fn round(&mut self, c: &mut Cx, own: [F; 2]) -> Fv {
        let m = self.second.as_ref().map_or(own, |p| { let x = p.msg(); [own[0] + x[0], own[1] + x[1]] });
        let m = self.tr.elems(c, &mut Rd { p: &[m[0].0, m[1].0].concat(), i: 0 }, 2);
        let i = self.out.len();
        let w: Vec<Kv> = (0..3).map(|j| self.pads.get(i + j).map_or(self.tr.st[j].clone(), |p| p.xor(&self.tr.st[j]))).collect();
        let r = Fv::pack(&w);
        let u = c.mul_add(&r, &m[1], &self.t.add(&m[1]));
        self.t = c.mul_add(&r, &u, &m[0]);
        self.out.extend(w);
        if let Some(p) = &mut self.second { p.bind(r.v); self.first = own[0] + r.v * (self.first + own[1] + r.v * own[1]); }
        r
    }
    fn run(&mut self, c: &mut Cx, ps: &mut Vec<(Vec<F>, Vec<F>)>, n: usize) -> Vec<Fv> {
        (0..n).map(|_| {
            let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
            let r = self.round(c, m);
            ps.par_iter_mut().for_each(|p| { p.0 = fold1(&p.0, r.v); p.1 = fold1(&p.1, r.v); });
            r
        }).collect()
    }
}
fn eq_pad(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> { assert!(a.len() <= r.len());
    r.iter().enumerate().map(|(i, x)| c.not(&if i < a.len() { x.add(&a[i]) } else { x.clone() })).collect()
}
fn pad(mut v: Vec<F>, n: usize) -> Vec<F> { v.resize(1 << n, F::ZERO); v }

/// The prover's messages from full tables; without a table (setup) all messages are zero.
fn reference(c: &mut Cx, t: Option<&Table>, dm: Format, rd: &mut Rounds, cl: &[Claim], mu: &[Fv]) -> (Vec<Fv>, F) {
    let Format { ng, ib, nb, .. } = dm; let one = F::ONE;
    let Some(t) = t else { return (rd.run(c, &mut vec![], dm.n1()), F::ZERO) };
    let tab = |r: &[Fv]| eq_table(&vals(r), one);
    let tb: Vec<_> = cl.par_iter().map(|x| (
        match &x.sel { Sel::Eq(p) => tab(p), Sel::Tab(s, id) => tab(id).iter().flat_map(|i| pad(vals(s), 5).into_iter().map(move |y| y * *i)).collect() },
        if x.blk.len() == 64 { vals(&x.blk) } else { tab(&x.blk) }, tab(&x.word))).collect();
    let mut ps: Vec<_> = (0..cl.len()).into_par_iter().map(|i| { let x = &tb[i];
        let r = match (&cl[i].sel, &cl[i].tables) { (Sel::Eq(p), _) => rights(t, p.len() - 5, &x.2, &x.1),
            (_, Some((id, _))) if *id > 0 => vec![(*id, Mv::glue(t[*id].as_ref().unwrap(), &x.2, &x.1))], _ => vec![(0, Mv::blocks(&x.2, &x.1, 3))] };
        let mut er = match &cl[i].row { Row::Eq(p) => eq_table(&vals(p), mu[i].v), Row::Skip(p, z, _) => skip_rows(z.v, &vals(p)).iter().map(|e| *e * mu[i].v).collect() };
        er.resize(er.len().max(1 << 14), F::ZERO); let mut n = vec![F::ZERO; er.len()]; for (id, v) in &r { v.expand(&x.0[NS * id..], &mut n); } (er, n) }).collect();
    let pr = rd.run(c, &mut ps, ng);
    // Mx at the row point, as lists of entries (outside the copies, inside a copy), and the low row factors of each circuit
    let er = tab(&pr); let hi = pr[14..].iter().fold(one, |s, x| s * (one + x.v));
    let mg: Vec<_> = (0..1 << ib).map(|id| marg(&er, t[id].as_ref().map_or(ng, |c| c.kb))).collect();
    let lm: Vec<[Vec<(u32, F)>; 2]> = (0..NS << ib).into_par_iter().map(|s| { let mut o = [vec![], vec![]];
        if s < 6 { let mut cf = [F::ZERO; 3]; cf[s % 3] = one;
            o[0] = prover::fast::KINDS[s / 3].1(cf, &eq_table(&vals(&pr[8..14]), hi), &tab(&pr[..8])).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect(); }
        else if let Some(ci) = &t[s / NS] { left(ci, s % NS, one, &er, &mg[s / NS].0, |v, loc, u| o[loc as usize].push((v, u))); } o }).collect();
    let rl: Vec<Vec<F>> = mg.into_iter().map(|m| m.1).collect();
    ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![Wide::zero(); x.1.len()];
        for (id, es) in x.0.chunks(NS).enumerate() { let mut nl = vec![];
            for (s, e) in es.iter().enumerate() { let o = &lm[id * NS + s]; if e.is_zero() || o[0].len() + o[1].len() == 0 { continue; }
                let ej: Vec<F> = x.2.iter().map(|y| *y * *e).collect();
                for y in &o[0] { n[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])); }
                if !o[1].is_empty() { let kb = rl[id].len().trailing_zeros(); nl.resize(n.len() >> kb, Wide::zero()); for y in &o[1] { nl[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255])); } } }
            for (o, u) in n.chunks_mut(rl[id].len()).zip(&nl) { let u = u.red(); for (a, e) in o.iter_mut().zip(&rl[id]) { a.acc(u.wide(e)); } } }
        (x.1.iter().map(|y| *y * p.0[0]).collect(), n.iter().map(|w| w.red()).collect()) }).collect();
    let br = rd.run(c, &mut ps, nb); let eb = tab(&br);
    let pm: Vec<Vec<F>> = lm.par_iter().enumerate().map(|(s, o)| { let mut w = vec![Wide::zero(); 256];
        for y in &o[0] { w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])); }
        if !o[1].is_empty() { let kb = rl[s / NS].len().trailing_zeros() as usize; let eh = eq_table(&vals(&br[kb..]), dot(&tab(&br[..kb]), &rl[s / NS]));
            for y in &o[1] { w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb])); } }
        w.iter().map(|x| x.red()).collect() }).collect();
    ps = tb.par_iter().zip(&ps).map(|(x, p)| { let mut n = vec![F::ZERO; 256];
        for (e, m) in x.0.iter().zip(&pm) { if !e.is_zero() { for j in 0..256 { n[j] += *e * m[j]; } } } (x.2.iter().map(|y| *y * p.0[0]).collect(), n) }).collect();
    let wr = rd.run(c, &mut ps, 8);
    let mut v = vec![F::ZERO; NS << ib]; for (x, p) in tb.iter().zip(&ps) { for (a, e) in v.iter_mut().zip(&x.0) { *a += *e * p.0[0]; } }
    let ew = tab(&wr); ps = vec![(v, pm.iter().map(|m| dot(m, &ew)).collect())];
    let sr = rd.run(c, &mut ps, 5 + ib);
    ([pr, br, wr, sr].concat(), ps[0].1[0])
}

/// Fold the claims into an accumulator of format dm. The transcript has absorbed words that fix every claim and the pads.
/// pads is empty or holds three words a round. t is None in setup. For tests, lie shifts the first value,
/// and solve takes as second value whatever meets the last equation.
pub fn fold(c: &mut Cx, t: Option<&Table>, dm: Format, tr: &mut Tr, cl: &mut [Claim], sec: &mut [Second], pads: &[Kv], lie: F, solve: bool) -> Vec<Kv> {
    let Format { ng, ib, nb, n2 } = dm; assert!(n2 > 0 || sec.is_empty());
    let v2: Vec<Fv> = sec.iter().flat_map(Second::values).collect();
    let mut mu = powers(c, &tr.chal(), cl.len() + v2.len() - 1); mu.truncate(cl.len() + v2.len());
    let start = c.dot(cl.iter().map(|x| &x.v).chain(&v2).zip(&mu), &Fv::default());
    let (mu2, shared) = (mu.split_off(cl.len()), second::Shared::default());
    let second = t.and_then(region).filter(|_| n2 > 0).map(|q| second::Prover::new(q, &shared, sec.iter_mut().flat_map(|x| x.weights(q)).collect(), &vals(&mu2)));
    let first = start.v + second.as_ref().map_or(F::ZERO, |p| p.sum());
    let mut rd = Rounds { tr, t: start, pads, out: vec![], second, first };
    // the fast prover needs each claim's selector to name the circuit that its tables were computed on
    let fast = cl.iter().all(|x| match (&x.sel, &x.tables) { (Sel::Tab(_, id), Some((n, _))) => id.iter().enumerate().all(|(b, e)| e.v == F::k((n >> b & 1) as u64)) && n >> id.len() == 0 && (*n > 0 || id.is_empty()), _ => true });
    let (mut p, v) = match t {
        Some(t) if fast => {
            // a repeated child repeats its claims: the prover serves each once, under the sum of the weights
            let mut seen = std::collections::HashMap::new(); let first: Vec<usize> = cl.iter().enumerate().map(|(i, x)| *seen.entry(x.point()).or_insert(i)).collect();
            let mut w = vec![F::ZERO; cl.len()]; for (i, m) in first.iter().zip(&mu) { w[*i] += m.v; } let once: Vec<usize> = (0..cl.len()).filter(|i| first[*i] == *i).collect();
            cl.par_iter_mut().enumerate().filter(|x| first[x.0] == x.0).for_each(|(_, x)| if let (Row::Eq(p), Sel::Eq(s), None) = (&x.row, &x.sel, &x.tables) { x.tables = Some((0, Pv::at(&vals(p), &vals(&x.word), &vals(&x.blk)).all(t, &vals(s)))); });
            let mut p = vec![];
            let v = prover::fast::accumulate(t, (ng, ib, nb), &once.iter().map(|i| &cl[*i].tables.as_ref().unwrap().1).collect::<Vec<_>>(), &once.iter().map(|i| w[*i]).collect::<Vec<_>>(), |m| { p.push(rd.round(c, m)); p[p.len() - 1].v });
            (p, v) }
        _ => reference(c, t, dm, &mut rd, cl, &mu) };
    for _ in dm.n1()..n2 { let m = [rd.first, F::ZERO]; p.push(rd.round(c, m)); }
    let (pr, br, wr, sr) = (&p[..ng], &p[ng..ng + nb], &p[ng + nb..ng + nb + 8], &p[ng + nb + 8..dm.n1()]);
    let mut lag: Vec<Vec<Fv>> = vec![];
    let (e64, e32, b64, z) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS), eq_tab(c, &br[..6], 64), Fv::default());
    let us: Vec<Fv> = cl.iter().map(|x| c.copy(x.copy, |c| { lag.push(vec![]);
        let mut f = match &x.row { Row::Eq(p) => eq_pad(c, p, pr),
            Row::Skip(p, y, s6) => { let uh = &x.tables.as_ref().unwrap().1.uh;
                let l: Vec<Fv> = (0..64).map(|i| { let d = y.add(&c.cf(F::k(omega(i)))); c.div_by(s6, &d, if s6.v.is_zero() { F::ZERO } else { uh[i as usize] }) }).collect();
                let mut f = eq_pad(c, p, &pr[..8]); f.push(c.dot(l.iter().zip(&e64), &z)); f.extend(eq_pad(c, &[], &pr[14..])); *lag.last_mut().unwrap() = l; f } };
        match &x.sel { Sel::Eq(p) => f.extend(eq_pad(c, p, sr)), Sel::Tab(t, id) => { f.push(c.dot(t.iter().zip(&e32), &z)); f.extend(eq_pad(c, id, &sr[5..])); } }
        if x.blk.len() == 64 { f.push(c.dot(x.blk.iter().zip(&b64), &z)); f.extend(eq_pad(c, &[], &br[6..])); } else { f.extend(eq_pad(c, &x.blk, br)); }
        f.extend(eq_pad(c, &x.word, wr)); prod(c, &f) })).collect();
    let s = c.dot(us.iter().zip(&mu), &z);
    let v = v + lie; let vw: Vec<Kv> = (0..3).map(|i| c.word(v.0[i])).collect();
    let Rounds { t, mut out, second, .. } = rd;
    if n2 == 0 { base::chk(c, "step.fold.value", |c| c.enforce(&s, &Fv::pack(&vw), &t)); out.extend(vw); return out; }
    let tail = |c: &mut Cx, u: Fv, n: usize| { let mut f = eq_pad(c, &[], &p[n..]); f.push(u); prod(c, &f) };
    let u2 = second_weight(c, &p[..n2], cl, &lag, sec, &mu2); let (s, u2) = (tail(c, s, dm.n1()), tail(c, u2, n2));
    let y = if solve { (t.v + s.v * v) * u2.v.inv() } else { second.map_or(F::ZERO, |p| p.value()) }; let yw: Vec<Kv> = (0..3).map(|i| c.word(y.0[i])).collect();
    base::chk(c, "step.fold.value", |c| c.dot_is(&[(&s, &Fv::pack(&vw)), (&u2, &Fv::pack(&yw))], &t));
    out.extend(vw); out.extend(yw); out
}
/// The batched weight of the claims on M2 at the point p.
fn second_weight(c: &mut Cx, p: &[Fv], cl: &[Claim], lag: &[Vec<Fv>], sec: &[Second], mu: &[Fv]) -> Fv {
    let (n, z) = (p.len(), Fv::default());
    let tabs = sec.iter().any(|x| matches!(x, Second::Region { .. })).then(|| (eq_tab(c, &p[..6], 64), eq_tab(c, &p[6..12], 64), eq_tab(c, &p[n - 2..], 4)));
    let us: Vec<Fv> = sec.iter().flat_map(|x| match x {
        Second::Value { point, copy, .. } => c.copy(*copy, |c| { let f = eq_pad(c, point, p); vec![prod(c, &f)] }),
        Second::Region { k, alpha, s, skip, .. } => c.copy(cl[*skip].copy, |c| { let (er, ec, em) = tabs.as_ref().unwrap(); let b = n - 2 - k.y.len(); let rows = &p[12..b];
            let mut f = eq_pad(c, &k.y[8..], &p[b..n - 10]); f.extend(eq_pad(c, &k.y[..8], &p[n - 10..n - 2])); f.push(c.dot(s.iter().zip(ec), &z)); let column = prod(c, &f);
            let mut f = eq_pad(c, &k.x, rows); f.extend([c.dot(lag[*skip].iter().zip(er), &z), c.dot(alpha.iter().zip(em), &em[2]), column.clone()]); let mut u = vec![prod(c, &f)];
            if let Some(q) = &k.product { let mut f = eq_pad(c, &q.row, rows); f.extend(eq_pad(c, &q.lane, &p[..6])); f.extend([em[3].clone(), column]); u.push(prod(c, &f)); } u }) }).collect();
    c.dot(us.iter().zip(mu), &z)
}
