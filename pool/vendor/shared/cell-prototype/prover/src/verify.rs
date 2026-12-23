//! The verifier, written once over Cx: native check, or circuit for recursion.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::pcs::*; use crate::fast::*; use crate::product::{dummy, wpad, NPAD};
pub struct Rd<'a> { pub p: &'a [u64], pub i: usize }
impl<'a> Rd<'a> { pub fn w(&mut self) -> u64 { self.i += 1; *self.p.get(self.i - 1).unwrap_or(&0) } pub fn d(&mut self) -> Dg { std::array::from_fn(|_| self.w()) }
    pub fn n(&mut self, n: usize) -> Vec<u64> { (0..n).map(|_| self.w()).collect() } }
/// Transcript: st := keyed_hash(key, st || message), at most one chunk a step; further words are output blocks of the last step.
#[derive(Clone)] pub struct Tr { pub st: Dv, last: [Kv; 12], lf: u64, x: u64, n: usize, key: Dv, pub mk: Dv, /** keyed-data mode: key[0] is the base tweak and key[1] that of the last call */ keyed: bool, /** the key that seals hiding leaves */ pub seal: Vec<Kv>, half: bool, sponge: Option<Box<crate::sponge::Sponge>> }
impl Tr {
    /// Oracle of recursion level lv (< 16, checked by the caller).
    pub fn new(c: &mut Cx, st: Dv, tag: u64, sid: u64, lv: &Kv) -> Tr { let mut w = c.cd(&ctxkey()).to_vec(); w.push(c.ck(tweak(tag, GEN, 0, sid)).xor(&lv.scale(1 << 28))); w.resize(12, Kv::default()); let k = c.xofl(&Kv::default(), LFD, &w);
        Tr { st, last: Default::default(), lf: 0, x: 0, n: 0, key: std::array::from_fn(|i| k[4 + i].clone()), mk: std::array::from_fn(|i| k[i].clone()), keyed: false, seal: vec![], half: false, sponge: None } }
    /// Oracle of a proof (tag T_TR, name = shape) or of a fold (tag T_ACC, name = circuit id) at the given level or rank, whose range the caller checks.
    pub fn derive(c: &mut Cx, kdf: Kdf, st: Dv, tag: u64, name: u64, rank: &Kv) -> Tr { let (ctx, m) = match kdf { Kdf::Level => return Tr::new(c, st, tag, name << 32, rank),
            Kdf::Words(g) => (if tag == T_TR { CTX } else { CTX_FOLD }, vec![c.ck(g), c.ck(name), rank.clone()]),
            Kdf::Tagged(g) => { assert!(g < 1 << 14 && name < 256); (CTX, [&[c.ck(tag << 54 | (if tag == T_TR { g } else { 0 }) << 40 | name << 32).xor(&rank.scale(1 << 12))][..], &st].concat()) } };
        let mut w = c.cd(&ctx_of(ctx)).to_vec(); let lf = 8 * m.len() as u64 | 75 << 32; w.extend(m); w.resize(12, Kv::default()); let k = c.xofl(&Kv::default(), lf, &w);
        Tr { st, last: Default::default(), lf: 0, x: 0, n: 0, key: std::array::from_fn(|i| k[4 + i].clone()), mk: std::array::from_fn(|i| k[i].clone()), keyed: false, seal: vec![], half: false, sponge: None } }
    /// The keyed-data mode: st := h_t(st; 8 words), in family 5 for a proof (name = geometry, level < 16) or 6 for a fold (name = circuit id, level 0); the index numbers the calls from 0.
    pub fn keyed(c: &Cx, st: Dv, tag: u64, name: u64, lv: &Kv) -> Tr { use crate::keyed::*; assert!(name < if tag == PROOFS { 16 } else { 256 } && [PROOFS, FOLDS].contains(&tag)); let (z, b) = (Kv::default(), c.ck(base(name)).xor(&lv.scale(1 << LEVEL)));
        Tr { st, last: Default::default(), lf: LF, x: 0, n: 0, key: [b.xor(&c.ck(tweak(tag, 0, 0, 0))), z.clone(), z.clone(), z.clone()], mk: [b, z.clone(), z.clone(), z], keyed: true, seal: vec![], half: false, sponge: None } }
    /// The oracle of a proof for circuit ci.
    pub fn of(c: &mut Cx, ci: &Circuit, st: Dv, rank: &Kv) -> Tr { if ci.sh.sponge() { return Tr { st, last: Default::default(), lf: 0, x: 0, n: 0, key: Default::default(), mk: Default::default(), keyed: false, seal: vec![], half: false, sponge: Some(Box::new(crate::sponge::Sponge::new(c, ci.sh.sid() >> 32))) }; }
        if ci.sh.half { return Tr::halves(c, ci, st, rank); } if ci.sh.keyed() { assert!(ci.kdf == Kdf::Level); Tr::keyed(c, st, crate::keyed::PROOFS, ci.sh.sid() >> 32, rank) } else { Tr::derive(c, ci.kdf, st, T_TR, ci.sh.sid() >> 32, rank) } }
    /// Keys from a tag word and the circuit digest, as under Kdf::Tagged, but each value is cut from the first 32 bytes of a call.
    fn halves(c: &mut Cx, ci: &Circuit, st: Dv, rank: &Kv) -> Tr { let Kdf::Tagged(g) = ci.kdf else { panic!("keys from the circuit digest") }; assert!(g < 1 << 14 && !ci.sh.keyed());
        let mut w = c.cd(&ctx_of(CTX)).to_vec(); w.push(c.ck(T_TR << 54 | g << 40 | ci.sh.sid()).xor(&rank.scale(1 << 12))); w.extend_from_slice(&st); w.resize(12, Kv::default());
        let lf = c.ck(40 | 75 << 32); let [mk, key] = [0, 1].map(|t| { let t = c.ck(t); c.compress(&t, &lf, &std::array::from_fn(|i| In::Wire(&w[i])), None).1 });
        Tr { st, last: Default::default(), lf: 0, x: 0, n: 0, key, mk, keyed: false, seal: vec![], half: true, sponge: None } }
    fn chain<'a>(&mut self, c: &mut Cx, n: usize, mut it: impl Iterator<Item = In<'a>>, o: &mut Vec<Kv>) { self.x = 0;
        for b in 0..n.div_ceil(8) { assert!(self.n < 1 << 12); self.key[1] = self.key[0].xor(&c.ck(self.n as u64)); self.n += 1;
            let (iv, r) = c.h(&self.key[1], &std::array::from_fn(|i| if i < 4 { In::Wire(&self.st[i]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } }));
            o.extend_from_slice(&iv[4..4 + (n - 8 * b).min(8)]); self.st = r; self.last = iv; } }
    /// words in one step
    fn most(&self) -> usize { if self.keyed || self.sponge.is_some() { 1 << 30 } else { 124 } }
    /// counter of output block x of the last call
    fn block(&self, c: &Cx) -> Kv { if self.keyed { assert!(self.x < 128 && self.n > 0); self.key[1].xor(&c.ck(self.x << crate::keyed::STEP)) } else { c.ck(self.x) } }
    /// (tree key, transcript key)
    pub fn keys(&self) -> [Dg; 2] { [&self.mk, &self.key].map(|k| std::array::from_fn(|i| k[i].v())) }
    /// least nonce for the message w || nonce
    pub fn grind(&self, w: &[u64], g: u32) -> Option<u64> { self.grind_from(w, g, 0) }
    pub fn grind_from(&self, w: &[u64], g: u32, n0: u64) -> Option<u64> { if let Some(s) = &self.sponge { return s.grind(&self.st.iter().map(Kv::v).chain(w.iter().copied()).collect::<Vec<_>>(), g, n0); } let mut t = self.clone(); t.fresh(&mut Cx::native(), &[w, &[0]].concat()); if t.keyed { return grind_at(t.key[1].v(), LF, w.len() % 8, &std::array::from_fn(|i| t.last[i].v()), &std::array::from_fn(|i| t.last[4 + i].v()), g, n0); } grind_from(t.lf, &std::array::from_fn(|i| t.last[i].v()), &std::array::from_fn(|i| t.last[4 + i].v()), g, n0) }
    pub fn step(&mut self, c: &mut Cx, m: Vec<In>) -> Vec<Kv> { let (n, mut o) = (m.len(), vec![]); self.go(c, n, m.into_iter(), &mut o); o }
    fn go<'a>(&mut self, c: &mut Cx, n: usize, mut it: impl Iterator<Item = In<'a>>, o: &mut Vec<Kv>) { if self.keyed { return self.chain(c, n, it, o); }
        if let Some(s) = &mut self.sponge { let m: Vec<u64> = self.st.iter().map(Kv::v).chain(it.map(|x| match x { In::New(v) => v, In::Wire(k) => k.v(), In::Zero => 0 })).collect(); o.extend(m[4..].iter().map(|v| c.ck(*v))); self.st = s.step(c, &m); return; }
        self.x = 0; self.n += 1; let key = c.kx(&self.key, self.n); let n = n + 4; assert!(n <= 128); let z = Kv::default();
        for b in 0..n.div_ceil(8) { self.lf = lfk(b, n); let lf = c.ck(self.lf);
            let (iv, r) = c.compress(&z, &lf, &std::array::from_fn(|i| if b == 0 && i < 8 { In::Wire(if i < 4 { &key[i] } else { &self.st[i - 4] }) } else if i < 4 { In::Wire(&self.st[i]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } }), None);
            o.extend_from_slice(&iv[if b == 0 { 8 } else { 4 }..4 + (n - 8 * b).min(8)]); self.st = r; self.last = iv; } }
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> { let mut o = Vec::with_capacity(w.len()); for ch in w.chunks(self.most()) { self.go(c, ch.len(), ch.iter().map(|&v| In::New(v)), &mut o); } o }
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) { let mut o = vec![]; for ch in w.chunks(self.most()) { self.go(c, ch.len(), ch.iter().map(In::Wire), &mut o); } }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Fv> { self.fresh(c, &r.n(3 * n)).chunks(3).map(Fv::pack).collect() }
    pub fn chal(&self) -> Fv { Fv::pack(&self.st) }
    /// at least n challenge words: the state, then whole output blocks of the last call
    pub fn squeeze(&mut self, c: &mut Cx, n: usize) -> Vec<Kv> { let mut w = self.st.to_vec(); while w.len() < n { if let Some(s) = &mut self.sponge { w.push(s.word(c)); continue; } if self.half { w.extend(self.more(c)); continue; } self.x += 1; assert!(self.x < 1024); let t = self.block(c); w.extend(c.xofl(&t, self.lf, &self.last)); } w }
    /// another output block of the last call
    pub fn more(&mut self, c: &mut Cx) -> Dv { if let Some(s) = &mut self.sponge { return std::array::from_fn(|_| s.word(c)); } self.x += 1; let (t, lf) = (self.block(c), c.ck(self.lf)); c.compress(&t, &lf, &std::array::from_fn(|i| In::Wire(&self.last[i])), None).1 }
}
pub const P_STAR: usize = 96; pub const P_SKIP: usize = 128;
pub struct PadPos(pub usize);
impl PadPos { pub fn next(&mut self) -> usize { self.0 = match self.0 { 127 => P_SKIP + 63, 255 => 63, p if p < 64 => p - 1, p => p + 1 }; self.0 } }
enum Op { Scale(Fv), Add(usize, Fv) }
pub fn star_row(sh: &Shape) -> usize { (sh.io() >> sh.lo()) + 1 }
pub fn fixed_r(b: usize) -> u64 { static C: std::sync::OnceLock<[u64; 6]> = std::sync::OnceLock::new(); C.get_or_init(|| std::array::from_fn(|b| { let x = 1u64 << (1 << b); kmul(x, kinv(1 ^ x)) }))[b] }
pub fn fmt(sh: &Shape, l: usize) -> Fmt { if l == 0 { Fmt { level: 0, w: sh.rows + 3 * sh.zk as usize, ns: sh.ns, sid: sh.sid() | sh.flags(), mk: None } } else { Fmt { level: l as u64, w: 3 << sh.lv[l].k, ns: 0, sid: sh.sid() | sh.flags(), mk: None } } }
/// The two public matrix claims left by a verification.
pub struct Claims { pub alpha: [Fv; 2], pub z: Fv, pub s6: Fv, pub xw: Vec<Fv>, pub rl: Vec<Fv>, pub s: Vec<Fv>, pub v1: [Kv; 3], pub coef: Vec<Fv>, pub xg: Vec<Fv>, pub rw: Vec<Fv>, pub v2: [Kv; 3], pub st: Dv, pub mv: [Pv; 2], pub reg: Option<RegionClaims>, /** steps of the transcript */ pub steps: usize }
/// The two claims on the region's table. Both read the columns at y = (rl, rs[..s]), with the lanes weighted by s.
/// v3: rows at x = xz[..8 + s], lanes by the Lagrange basis at z, matrices by (alpha, alpha^2, 1). a holds the region's node weights at x.
/// v4, with the product lane: row lanes at lane = xq[4..10], rows at row = (p, xq[..4], xq[10..]).
pub struct RegionClaims { pub x: Vec<Fv>, pub y: Vec<Fv>, pub v3: [Kv; 3], pub a: Vec<F>, /** the bit rows' table over the lanes */ pub g: Vec<F>, pub product: Option<ProductClaim> }
pub struct ProductClaim { pub lane: Vec<Fv>, pub row: Vec<Fv>, pub v4: [Kv; 3], /** the table over the lanes, if the caller will fold the claim (Cx::folding) */ pub g: Option<Vec<F>> }
/// sum of g[i + len(a) j] a[i] b[j]
pub fn bil(g: &[F], a: &[F], b: &[F]) -> F { let a8 = F8::pack(a); dot(&F8::pack(g).chunks(a8.len()).map(|r| dot8(r, &a8)).collect::<Vec<_>>(), b) }
pub fn vals(v: &[Fv]) -> Vec<F> { v.iter().map(|x| x.v).collect() }
pub fn dot(a: &[F], b: &[F]) -> F { if a.len() >= 32 && crate::tuned::lanes() { return crate::tuned::vector::dot(a, b); } let mut s = Wide::zero(); for (x, y) in a.iter().zip(b) { s.acc(x.wide(y)); } s.red() }
/// Marginals (high, low kb bits) of an eq table.
pub fn marg(t: &[F], kb: usize) -> (Vec<F>, Vec<F>) { let mut lo = vec![F::ZERO; 1 << kb]; (t.chunks(1 << kb).map(|c| { let mut s = F::ZERO; for (a, b) in lo.iter_mut().zip(c) { *a += *b; s += *b; } s }).collect(), lo) }
/// product with a matrix coefficient (mostly 1, y, y^2)
#[inline(always)] pub fn cmul(c: &F, a: &F) -> F { let [x, y, z] = a.0; match c.0 { [1, 0, 0] => *a, [0, 1, 0] => F([z, x ^ z, y]), [0, 0, 1] => F([y, y ^ z, x ^ z]), _ => *c * *a } }
#[inline(always)] pub fn cix(cw: usize, v: u32) -> usize { (v as usize >> 8) * cw + (v as usize & 255) - J_IO }
/// M v per slot: row r*2^kb + c of the repeated part is rep[r].0 * el[c] + rep[r].1
#[derive(Default)] pub struct Mv { el: Vec<F>, rep: Vec<Vec<(F, F)>>, top: Vec<Vec<F>> }
impl Mv {
    pub fn block(ej: &[F], eb: &[F]) -> Mv { Mv { el: vec![F::ONE], rep: vec![vec![]; 3], top: apply(|y| ej[y & 255] * eb[y >> 8], |a, b| *a + *b).into() } }
    /// slots 0..3 (bit 0 of which): the sum block; slots 3..6 (bit 1): the carry block of wide shapes
    pub fn blocks(ej: &[F], eb: &[F], which: usize) -> Mv { let mut m = if which & 1 == 1 { Mv::block(ej, eb) } else { Mv { el: vec![F::ONE], rep: vec![vec![]; 3], top: vec![vec![]; 3] } };
        if which & 2 == 2 { m.rep.resize(6, vec![]); m.top.extend(crate::wide::apply2(|y| ej[y & 255] * eb[y >> 8], |a, b| a + b).map(|v| (0..1 << 14).map(|r| v[(r & 255) << 6 | r >> 8]).collect())); } m }
    pub fn glue(c: &Circuit, ej: &[F], eb: &[F]) -> Mv { let cw = c.sh.words() - J_IO; let (eh, el) = marg(eb, c.kb); let tab = |e: &[F]| -> Vec<F> { e.iter().flat_map(|b| ej[J_IO..J_IO + cw].iter().map(move |j| *j * *b)).collect() };
        let (ct, cg) = (tab(&eh[..c.sh.cap() >> c.kb]), tab(&eb[..c.tb])); let loc = |v: u32| &ct[cix(cw, v >> 8 >> c.kb << 8 | v & 255)];
        let rep = c.rep.iter().map(|m| (0..m.ptr.len()).map(|n| { let mut s = (F::ZERO, F::ZERO); for e in m.row(n) { if e.0 as usize >> 8 < c.tb { s.1 += cmul(&e.1, &cg[cix(cw, e.0)]); } else { s.0 += cmul(&e.1, loc(e.0)); } } s }).collect()).collect();
        let top = c.top.iter().map(|m| (0..m.ptr.len()).map(|n| { let mut s = F::ZERO; for e in m.row(n) { s += if c.kb == 0 { cmul(&e.1, loc(e.0)) } else { cmul(&e.1, loc(e.0)) * el[e.0 as usize >> 8 & (el.len() - 1)] }; } s }).collect()).collect();
        Mv { el, rep, top } }
    pub fn dot(&self, coef: &[F], er: &[F]) -> F { let k = self.el.len(); let (rh, rl) = marg(er, k.trailing_zeros() as usize); let u = dot(&rl, &self.el);
        (0..self.top.len()).fold(F::ZERO, |s, i| { let (mut a, mut b) = (Wide::zero(), Wide::zero()); for (x, e) in self.rep[i].iter().zip(&rh) { a.acc(x.0.wide(e)); if !x.1.is_zero() { b.acc(x.1.wide(e)); } }
            s + coef[i] * (a.red() * u + b.red() + dot(&self.top[i], &er[self.rep[i].len() * k..])) }) }
    /// n += sum_slot coef * (M v)
    pub fn expand(&self, coef: &[F], n: &mut [F]) { let k = self.el.len(); let mut t = vec![(F::ZERO, F::ZERO); self.rep.iter().map(|r| r.len()).max().unwrap()];
        for i in 0..self.top.len() { for (a, x) in t.iter_mut().zip(&self.rep[i]) { a.0 += coef[i] * x.0; a.1 += coef[i] * x.1; } for (a, x) in n[self.rep[i].len() * k..].iter_mut().zip(&self.top[i]) { *a += coef[i] * *x; } }
        for (c, x) in n.chunks_mut(k).zip(&t) { for (a, e) in c.iter_mut().zip(&self.el) { *a += x.0 * *e + x.1; } } } }
/// Visit u^T M of slot s entry by entry: f(column, local, value); a local entry stands for columns shifted by c with factor rl[c].
pub fn left(c: &Circuit, s: usize, coef: F, er: &[F], rh: &[F], mut f: impl FnMut(u32, bool, F)) {
    for n in 0..c.rep[s].ptr.len() { let u = coef * rh[n]; for e in c.rep[s].row(n) { f(e.0, e.0 as usize >> 8 >= c.tb, cmul(&e.1, &u)); } }
    for n in 0..c.top[s].ptr.len() { let u = coef * er[c.base(s) + n]; for e in c.top[s].row(n) { f(e.0, false, cmul(&e.1, &u)); } } }
pub fn skip_rows(z: F, xw: &[F]) -> Vec<F> { let e = eq_table(xw, F::ONE); lagrange(z).iter().flat_map(|l| e.iter().map(|y| *y * *l).collect::<Vec<_>>()).collect() }
/// 1 / eq(fixed r_3..r_5, i): the dot lane's a and c columns are pre-divided by the zerocheck weight
pub fn dot_w(i: usize) -> u64 { static C: std::sync::OnceLock<[u64; 8]> = std::sync::OnceLock::new(); C.get_or_init(|| std::array::from_fn(dot_w0))[i] }
fn dot_w0(i: usize) -> u64 { kinv((0..3).fold(1, |s, b| kmul(s, fixed_r(3 + b) ^ (!i >> b & 1) as u64))) }
/// Slot coefficients from the powers of alpha and mu and the challenges x_3..x_5.
pub fn slot_coef(c: &mut Cx, ln: usize, ap: &[Fv], mu: &[Fv], x: &[Fv]) -> Vec<Fv> { let mut o = vec![Fv::default(); NS]; let e = eq_tab(c, x, 8); let q = ln + 1;
    for l in 0..ln { o[4 * l..4 * l + 4].clone_from_slice(&[ap[3 * l + 3].clone(), ap[3 * l + 4].clone(), mu[l + 1].clone(), ap[3 * l + 5].clone()]); }
    o[S_DC] = c.mul(&mu[q], &e[0]).scalek(dot_w(0)); for i in 0..8 { o[S_DA + i] = c.mul(&ap[3 * q], &e[i]).scalek(dot_w(i)); o[S_DB + i] = c.mul(&ap[3 * q + 1], &e[i]); } o }
pub fn powers(c: &mut Cx, g: &Fv, n: usize) -> Vec<Fv> { let mut p = vec![c.cf(F::ONE), g.clone()]; for i in 1..n { let t = c.mul(&p[i], g); p.push(t); } p }
/// Multilinear evaluation with dot gates, three variables at a time.
pub fn mle(c: &mut Cx, v: &[Fv], r: &[Fv]) -> Fv { let mut v = v.to_vec(); for x in r.chunks(3) { if v.len() <= 8 { v = vec![fold(c, &v, x)]; continue; }
    let e = eq_tab(c, x, 1 << x.len()); v = v.chunks(e.len()).map(|g| c.dot(g.iter().zip(&e), &Fv::default())).collect(); } v.pop().unwrap() }
pub fn fold(c: &mut Cx, v: &[Fv], r: &[Fv]) -> Fv { let mut v = v.to_vec();
    for x in r { v = v.chunks(2).map(|p| if p.len() == 2 { c.mul_add(x, &p[0].add(&p[1]), &p[0]) } else { c.mul_add(x, &p[0], &p[0]) }).collect(); } v.pop().unwrap() }
pub fn prod(c: &mut Cx, v: &[Fv]) -> Fv { if v.is_empty() { return c.cf(F::ONE); } let mut a = v[0].clone(); for x in &v[1..] { a = c.mul(&a, x); } a }
pub fn eq_at(c: &mut Cx, r: &[Fv], i: usize) -> Fv { let v: Vec<Fv> = r.iter().enumerate().map(|(b, x)| if i >> b & 1 == 1 { x.clone() } else { c.not(x) }).collect(); prod(c, &v) }
pub fn eq_pt(c: &mut Cx, a: &[Fv], b: &[Fv]) -> Fv { let v: Vec<Fv> = a.iter().zip(b).map(|(x, y)| c.not(&x.add(y))).collect(); prod(c, &v) }
pub fn eq_tab(c: &mut Cx, r: &[Fv], n: usize) -> Vec<Fv> { let mut t = vec![c.cf(F::ONE)];
    for (b, x) in r.iter().enumerate().rev() { let need = (n + (1 << b) - 1) >> b; let mut u = Vec::with_capacity(2 * t.len());
        for e in &t { let p = if b + 1 == r.len() { x.clone() } else { c.mul(e, x) }; u.push(e.add(&p)); u.push(p); } u.truncate(need); t = u; } t }
/// one plain sumcheck round: message (h0, h2)
pub fn round(c: &mut Cx, tr: &mut Tr, rd: &mut Rd, t: &mut Fv) -> Fv { let m = tr.elems(c, rd, 2); let r = tr.chal();
    let u = c.mul_add(&r, &m[1], &t.add(&m[1])); *t = c.mul_add(&r, &u, &m[0]); r }
fn horner(c: &mut Cx, v: &[Fv], g: &Fv) -> Fv { let mut a = v.last().unwrap().clone(); for x in v[..v.len() - 1].iter().rev() { a = c.mul_add(&a, g, x); } a }

/// The hash calls of t openings, 16 at a time.
fn ahead(c: &mut Cx, rd: &Rd, f: Fmt, d: usize, t: usize, b: &[Kv], key: Dg) { use crate::arch::*; let nb = f.blocks(); let n = nb + d - 1; let mut o = rd.i; let key: Vec<Dg> = (0..d).map(|i| kx(&key, i)).collect();
    let mut pre = std::mem::take(&mut c.pre); pre.clear(); pre.resize((t + 15) / 16 * 16 * n, Pre::default()); let mut pos = vec![0u8; pre.len()]; c.pi = 0;
    for j in 0..t { let mut rd = Rd { p: rd.p, i: o }; let (p, q) = (&mut pre[j * n..], &mut pos[j * n..]); p[0].x[..4].copy_from_slice(&key[0]); p[nb - 1].x[4 + f.total() % 8] = (0..d).fold(f.level << 40 | (j as u64) << d, |s, i| s | (b[j * d + i].v() & 1) << i);
        for s in 0..nb { p[s].lf = lfk(s, f.total() + 1); for i in 0..8.min(f.total() - 8 * s) { p[s].x[4 + i] = rd.w(); } }
        for u in 0..d - 1 { let (k, e) = (nb + u, (b[j * d + u].v() & 1) as usize); p[k].lf = LF; q[k] = 1 + e as u8; p[k].x[..4].copy_from_slice(&key[u + 1]); p[k].x[8 - 4 * e..][..4].copy_from_slice(&rd.d()); } o = rd.i + 4; }
    for g in (0..t).step_by(16) { for s in 0..n { unsafe { let p = pre.as_mut_ptr().add(g * n + s); let z = _mm512_setzero_si512();
        let mut k: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512((*p.add(l * n)).x.as_ptr() as *const _)); let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512((*p.add(l * n)).x.as_ptr().add(4) as *const _)); transpose16(&mut k); transpose16(&mut m);
        let mut r = compress16l(&std::array::from_fn(|i| k[i]), &m, z, z, (*p).lf); transpose16(&mut r);
        for l in 0..16 { let o: Dg = std::mem::transmute(_mm512_castsi512_si256(r[l])); (*p.add(l * n)).o = o; if s + 1 < n { for i in 0..4 { (*p.add(l * n + 1)).x[4 * pos[(g + l) * n + s + 1] as usize + i] ^= o[i]; } } } } } }
    pre.truncate(t * n); c.pre = pre; }
/// leaf, d - 1 nodes, then block j of the root hash over the t top pairs
fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, t: usize, b: &[Kv], key: &[Dv], chain: &Dv) -> (Vec<Kv>, Dv) { let z = Kv::default(); let mut ix = c.ck(f.level << 40 | (j as u64) << d); for i in 0..d { ix.acc_bit(&b[i], 1 << i); }
    let mut data = Vec::with_capacity(8 * f.blocks()); let mut cur = key[0].clone();
    for s in 0..f.blocks() { let inp = std::array::from_fn(|i| if i < 4 { In::Wire(&cur[i]) } else if 8 * s + i < f.total() + 4 { In::New(rd.w()) } else if 8 * s + i == f.total() + 4 { In::Wire(&ix) } else { In::Zero });
        let lf = c.ck(lfk(s, f.total() + 1)); let (iv, o) = c.compress(&z, &lf, &inp, None); data.extend_from_slice(&iv[4..]); cur = o; }
    data.truncate(f.w + f.ns);
    for o in 0..d { let s0 = rd.d(); cur = if o + 1 < d { c.node2k(&z, &key[o + 1], &cur, &b[o], &s0) } else { let n = c.ck(j as u64 / 16); c.node2l(&n, lfk(j, 8 * t), chain, &cur, &b[o], &s0) }; }
    (data, cur)
}
/// Query bits and the batching challenge after a nonce was absorbed.
pub fn query_bits(c: &mut Cx, tr: &mut Tr, l: &Level) -> (Vec<Kv>, Fv) { let n = (l.g as usize + l.t * l.d + 63) / 64; let w = tr.squeeze(c, n + 3);
    let mut b = Vec::with_capacity(64 * n); for i in 0..n { b.extend(c.bits(&w[i], if i == 0 { l.g } else { 0 }, 64)); } (b, Fv::pack(&w[n..n + 3])) }

/// Coordinates of v in the basis 1, z, z^2 over K (zeros if z is in K): rows of the inverse matrix.
pub fn coords(z: F) -> [[u64; 3]; 3] { let (a, b) = (z.0, (z * z).0); let d = kinv(kmul(a[1], b[2]) ^ kmul(a[2], b[1])); let (r1, r2) = ([0, kmul(b[2], d), kmul(b[1], d)], [0, kmul(a[2], d), kmul(a[1], d)]);
    [[1, kmul(a[0], r1[1]) ^ kmul(b[0], r2[1]), kmul(a[0], r1[2]) ^ kmul(b[0], r2[2])], r1, r2] }
pub fn coord(m: &[[u64; 3]; 3], v: F) -> [u64; 3] { m.map(|r| kmul(r[0], v.0[0]) ^ kmul(r[1], v.0[1]) ^ kmul(r[2], v.0[2])) }
/// tables of prod s_b^(p_b), three variables each
fn tens<T: Clone>(c: &mut Cx, s: &[T], one: T, mul: fn(&mut Cx, &T, &T) -> T) -> Vec<Vec<T>> { s.chunks(3).map(|g| { let mut t = vec![one.clone()]; for x in g { for i in 0..t.len() { let p = if i == 0 { x.clone() } else { mul(c, &t[i], x) }; t.push(p); } } t }).collect() }
fn tfold(c: &mut Cx, v: &[Fv], tb: &[Vec<Fv>]) -> Fv { let mut v = v.to_vec(); for t in tb { v = v.chunks(t.len()).map(|g| c.dot(g[1..].iter().zip(&t[1..]), &g[0])).collect(); } assert!(v.len() == 1); v.pop().unwrap() }
fn fs(v: &[Kv]) -> Vec<Fv> { v.iter().map(|k| k.f().clone()).collect() }
/// What the opening phase leaves for the final check. pin = (seeds, g).
#[derive(Default)] pub struct Opened { pub rp: Vec<Fv>, fin: Vec<Fv>, qs: Vec<(Vec<Vec<Fv>>, Vec<Fv>, usize)>, pin: (Vec<Kv>, Vec<Kv>), g2: Vec<Kv>, ri: Vec<Fv>, ra: Vec<Fv>, col: Vec<(Vec<Kv>, Vec<Kv>)>, gam: Vec<Fv> }
pub fn opening(c: &mut Cx, sh: &Shape, tr: &mut Tr, rd: &mut Rd, t: &mut Fv, mut root: Vec<Kv>, mut comb: Vec<Fv>, pin: (Vec<Kv>, Vec<Kv>)) -> Opened {
    let nl = sh.lv.len(); let (mk0, ks, mk) = (tr.mk.clone(), (0..24).map(|i| c.kx(&tr.mk, i)).collect::<Vec<_>>(), c.kx(&tr.mk, 31)); let mut o = Opened { pin, ..Default::default() }; let (one, zero) = (c.cf(F::ONE), Fv::default());
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let mut vs = vec![]; let mut pts: Vec<Vec<Fv>> = vec![]; let mut nroot = vec![]; let (mut ze, mut io, pn) = (vec![], vec![], sh.pinned(l));
        let nw = if l + 1 < nl { nroot = tr.fresh(c, &rd.n(4)); if let Some(p) = sh.pinned(l + 1) { o.pin.0 = tr.squeeze(c, 2 * p.rho); sh.k1() } else { let mut s = vec![tr.chal()]; for b in 1..m { let u = c.mul_add(&s[b - 1], &s[b - 1], &s[b - 1]); s.push(u); } pts.push(s); 3 } }
            else if let Some(p) = pn { for _ in 0..p.mm { let r = round(c, tr, rd, t); io.push(c.not(&r)); o.rp.push(r); } c.mark = t.v; o.fin = tr.elems(c, rd, sh.nfin >> p.mm);
                let (z, u) = (tr.st.clone(), c.word(kinv(tr.st[2].v()))); c.enforce(z[2].f(), u.f(), &one); ze.push(Fv::pack(&z)); for b in 1..2.max(sh.mp() - p.mm) { let u = c.mul_add(&ze[b - 1], &ze[b - 1], &ze[b - 1]); ze.push(u); } sh.k2() }
            else { 3 * sh.nfin };
        let mut wv = tr.fresh(c, &rd.n(nw + 1)); wv.truncate(nw);
        if let Some(p) = pn { let tb = tens(c, &ze, one.clone(), Cx::mul); let top: Vec<Fv> = wv.iter().skip((1 << p.mm) - 1).step_by(1 << p.mm).map(|k| k.f().clone()).collect();
            let (a, b, u) = (tfold(c, &top, &tb), tfold(c, &o.fin, &tb), prod(c, &io)); c.enforce(&a, &u, &b); for x in io.iter_mut() { *x = c.div(&one, x); } o.g2 = wv; ze[1] = ze[1].add(&ze[0]); }
        else if sh.pinned(l + 1).is_some() { o.pin.1 = wv; } else { let fv: Vec<Fv> = wv.chunks(3).map(Fv::pack).collect(); if l + 1 < nl { vs = fv; } else { o.fin = fv; } }
        let (bits, g) = query_bits(c, tr, &lv); let f = fmt(sh, l); let mut tops = vec![]; let (mut roots, mut chain) = (vec![], if f.keyed() { Dv::default() } else { mk.clone() }); let cz = ze.first().map_or([[0; 3]; 3], |z| coords(z.v)); if c.mode != Mode::Setup && f.keyed() { crate::keyed::ahead(c, rd, f, lv.d, lv.t, &bits, mk0[0].v(), &tr.seal.iter().map(|k| k.v()).collect::<Vec<_>>()); } else if c.mode != Mode::Setup && !f.sponge() { ahead(c, rd, f, lv.d, lv.t, &bits, std::array::from_fn(|i| mk0[i].v())); }
        for j in 0..lv.t { let b = &bits[j * lv.d..(j + 1) * lv.d]; let (mut data, rt) = if f.sponge() { (crate::sponge::open(c, rd, f, lv.d, j, b, &mut tops), Dv::default()) } else if f.keyed() { crate::keyed::open(c, rd, f, lv.d, j, b, &mk0[0], &tr.seal, &chain) } else { open(c, rd, f, lv.d, j, lv.t, b, &ks, &chain) };
            if f.keyed() { roots.push(rt.clone()); chain = rt; } else if j % 16 == 15 || j + 1 == lv.t { roots.push(rt); chain = mk.clone(); } else { chain = rt; }
            let u0 = if pn.is_some() && f.w > sh.pw() { data.pop().unwrap() } else { Kv::default() };
            let nk = if l == 0 { data.len() - 3 * sh.zk as usize } else { 0 }; let dv: Vec<Fv> = data[..nk].iter().map(|k| k.f().clone()).chain(data[nk..].chunks(3).map(Fv::pack)).collect(); assert!(dv.len() == comb.len());
            let v = c.dot(comb.iter().zip(&dv), &zero);
            let xv = b.iter().enumerate().fold((j as u64) << lv.d, |s, (i, e)| s | (e.v() & 1) << i);
            let s: Vec<Kv> = (0..if pn.is_some() { sh.mp() } else { m }).map(|s| { if c.mode != Mode::Setup { return c.ck(omega_fast(xv >> s)); } let mut k = c.ck(omega((j as u64) << lv.d >> s)); for i in s..lv.d { k.acc_bit(&b[i], cantor()[i - s]); } k }).collect();
            if let Some(p) = pn { let u: Vec<Fv> = io.iter().zip(&s).map(|(a, b)| a.add(b.f())).collect(); let u = prod(c, &u); let e = coord(&cz, u.v * v.v).map(|x| c.word(x));
                c.dot_is(&[(&u, &v), (e[1].f(), &ze[0]), (e[2].f(), &ze[1])], e[0].f()); let y = c.mulk(&s[p.mm], &e[2]).xor(&e[1]); let y = c.mulk(&s[p.mm], &y).xor(&e[0]);
                vs.push(Fv::pack(&[u0, y, Kv::default()])); o.col.push((data, s)); } else { vs.push(v); pts.push(fs(&s)); } }
        let cur = if f.sponge() { crate::sponge::close(c, f, &tops) } else if f.keyed() { crate::keyed::close(c, f, lv.d, &mk0[0], &roots) } else { c.parents(&mk, &roots, true) };
        for i in 0..4 { c.eqk(&cur[i], &root[i]); } root = nroot;
        let g = powers(c, &g, vs.len()); *t = c.dot(vs.iter().zip(&g[1..]), t);
        if let Some(p) = pn { o.gam = g; for _ in 0..lg(sh.pw()) { o.ri.push(round(c, tr, rd, t)); } for _ in p.mm..sh.mp() { o.ra.push(round(c, tr, rd, t)); } o.rp.extend_from_slice(&o.ra[..m - p.mm]); break; }
        o.qs.push((pts, g, o.rp.len()));
        for _ in 0..if l + 1 < nl { sh.lv[l + 1].k } else { m } { o.rp.push(round(c, tr, rd, t)); }
        if l + 1 < nl { let k = sh.lv[l + 1].k; comb = eq_tab(c, &o.rp[o.rp.len() - k..], 1 << k); } else { o.ra = o.rp[o.rp.len() - m..].to_vec(); } } o }
/// wt: the front end's weight at the opening point.
pub fn closing(c: &mut Cx, sh: &Shape, o: &Opened, mut wt: Fv, t: &Fv) { let (rp, qs, zero) = (&o.rp, &o.qs, Fv::default());
    let kapf = |c: &mut Cx, r: &[Fv]| -> Vec<Fv> { r.iter().zip(batch_inv(&vals(r))).map(|(x, i)| { let n = c.not(x); c.div_by(&n, x, n.v * i) }).collect() }; let kap = if qs.is_empty() { vec![] } else { kapf(c, rp) };
    let mut acc = Fv::default(); // sum over levels of (prod of r from the level's offset) * gamma * horner
    for (l, (pts, g, off)) in qs.iter().enumerate() { let e: Vec<Fv> = pts.iter().map(|s| { let f: Vec<Fv> = s.iter().zip(&kap[*off..]).map(|(a, b)| a.add(b)).collect(); prod(c, &f) }).collect();
        acc = c.dot(e.iter().zip(&g[1..]), &acc);
        for b in *off..qs.get(l + 1).map_or(rp.len(), |q| q.2) { acc = c.mul(&acc, &rp[b]); } }
    wt.acc(&acc); let fe = mle(c, &o.fin, &o.ra); let Some(p) = sh.pin else { return c.enforce(&fe, &wt, t) };
    if sh.mp() > sh.m(sh.lv.len() - 1) { wt = c.mul_add(&wt, o.ra.last().unwrap(), &wt); }
    let (ki, ka, mu) = (kapf(c, &o.ri), kapf(c, &o.ra), 1 << p.mm); let n = sh.k1().max(sh.k2()); let (ei, ea) = (eq_tab(c, &o.ri, sh.pw()), eq_tab(c, &o.ra, n.div_ceil(mu)));
    let cj: Vec<Fv> = o.pin.0.chunks(2).take(p.rho).map(|s| { let (mut u, mut a) = (s[0].f().clone(), s[1].clone()); for (b, k) in ki.iter().enumerate() { if b > 0 { a = c.mulk(&a, &a); } u = c.mul(&u, &k.add(a.f())); } u }).collect();
    let gp: Vec<Fv> = (0..n).map(|i| Fv::pack(&[o.pin.1.get(i).cloned().unwrap_or_default(), o.g2.get(i).cloned().unwrap_or_default(), Kv::default()])).collect();
    let [cj, gp] = [cj, gp].map(|v| (0..mu.min(v.len())).map(|i| c.dot(v[i..].iter().step_by(mu).zip(&ea), &zero)).collect::<Vec<_>>());
    let e: Vec<(Fv, Fv)> = o.col.iter().zip(&o.gam[1..]).map(|((u, s), g)| { let one = c.ck(1); let tb: Vec<Vec<Fv>> = tens(c, &s[..p.mm], one, Cx::mulk).iter().map(|x| fs(x)).collect();
        let (u, a, b) = (c.dot(fs(u).iter().zip(&ei), &zero), tfold(c, &cj, &tb), tfold(c, &gp, &tb)); let f: Vec<Fv> = s[p.mm..].iter().zip(&ka).map(|(a, b)| b.add(a.f())).chain([g.clone()]).collect(); (c.mul_add(&u, &a, &b), prod(c, &f)) }).collect();
    let (e, pa, pi) = (c.dot(e.iter().map(|x| (&x.0, &x.1)), &zero), prod(c, &o.ra), prod(c, &o.ri)); let u = c.dot([(&e, &pa), (&fe, &wt)], &zero); c.enforce(&u, &pi, t); }
/// v3 at its points
pub fn region_value(q: &crate::region::Region, alpha: [F; 2], z: F, x: &[F], y: &[F], s: &[F]) -> (F, Vec<F>, Vec<F>) { let a = q.pl.back([alpha[0], alpha[1], F::ONE], x); let g = q.pl.lanes(&a, x, y); (bil(&g, &lagrange(z), s), a, g) }
/// v4 at its points
pub fn product_value(t: &crate::product::Xl, lane: &[F], row: &[F], y: &[F], s: &[F]) -> F { let e = |r: &[F]| eq_table(r, F::ONE); t.eval(&e(&row[..4])[..9], &row[4..8], &[lane, &row[8..]].concat(), &e(&y[..8])[..t.nw], &e(&y[8..]), s) }
/// The hints v3 and v4; adds psi1 v1 + psi3 v3 + psi4 v4 to the claim t. ap[o] is the power of alpha at slot 0.
fn region_claims(c: &mut Cx, q: &crate::region::Region, ap: &[Fv], o: usize, xz: &[Fv], xq: &[Fv], rl: &[Fv], rs: &[Fv], z: F, s: &[F], v1: &Fv, t: &mut Fv) -> RegionClaims {
    let (x, y) = (xz[..8 + q.s].to_vec(), [rl, &rs[..q.s]].concat()); let live = c.mode != Mode::Setup;
    let (v, a, g) = if live { region_value(q, [ap[1].v, ap[2].v], z, &vals(&x), &vals(&y), s) } else { Default::default() }; let v3 = (v + c.hint3).0.map(|w| c.word(w));
    // psi1 sums eq(xz, blk) eq(rs, blk) over the blocks outside the region; lt[i] sums those below a bound
    let (mut all, mut lt, mut u) = (ap[0].clone(), [Fv::default(), Fv::default()], Fv::pack(&v3));
    for b in 0..rs.len() { let p1 = c.mul(&xz[8 + b], &rs[b]); let e = c.not(&xz[8 + b].add(&rs[b])); let p0 = e.add(&p1); if b >= q.s { u = c.mul(&u, &p0); }
        for (l, n) in lt.iter_mut().zip([q.base, q.base + q.nblk]) { *l = if n >> b & 1 == 1 { c.dot([(&p0, &all), (&p1, &*l)], &Fv::default()) } else { c.mul(&p0, l) }; } all = c.mul(&all, &e); }
    *t = c.mul_add(v1, &all.add(&lt[0]).add(&lt[1]), &t.add(&u));
    let product = q.x.as_ref().map(|xl| { let (mut p, mut k) = (vec![], vec![ap[o].clone()]);
        for b in [1, 2, 4, 8] { let n = c.not(&ap[b]); p.push(c.div(&ap[b], &n)); k.push(n); } // alpha = 1 is rejected here
        let (lane, row) = (xq[4..10].to_vec(), [&p, &xq[..4], &xq[10..]].concat());
        let e = |r: &[Fv]| eq_table(&vals(r), F::ONE); let g = (c.mode == Mode::Witness || c.folding).then(|| xl.lanes(F::ONE, &vals(&row), &e(&y[..8]), &e(&y[8..])));
        let v = if let Some(g) = &g { bil(g, &e(&lane), s) } else if live { product_value(xl, &vals(&lane), &vals(&row), &vals(&y), s) } else { F::ZERO }; let v4 = (v + c.hint4).0.map(|w| c.word(w));
        k.extend(rs[q.s..].iter().map(|r| c.not(r))); let k = prod(c, &k); *t = c.mul_add(&k, &Fv::pack(&v4), t); ProductClaim { lane, row, v4, g } });
    RegionClaims { x, y, v3, a, g, product } }
pub fn verify_in(c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; 7], proof: &[u64]) -> Claims {
    let sh = &ci.sh; sh.check(); c.ok &= x[5].v() < ci.kdf.ranks(); let (nb, ng, ln, k0, lo, zk) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk);
    let rd = &mut Rd { p: proof, i: 0 }; let tr = &mut Tr::of(c, ci, key, &x[5]); assert!(sh.lv.iter().all(|l| l.t << l.d < 1 << 28)); let mut pp = PadPos(P_STAR); let mut ops = vec![];
    let mut xs = vec![c.ck(1)]; xs.extend_from_slice(x); tr.wired(c, &xs);
    let f0 = fmt(sh, 0); let mut root = tr.fresh(c, &rd.n(4 + sh.nkey())); let ha = root.split_off(4); if sh.keyed() { tr.seal = ha.clone(); }
    let fr = sh.wide().then(|| crate::wide::front(c, sh, tr, rd));
    let xe = ci.reg.as_ref().and_then(|g| g.x.as_ref()).map_or(0, |x| x.e()); let (mut ww, mut xq, mut c2, mut g16, mut n2w): (Vec<Fv>, Vec<Fv>, Fv, Fv, usize) = Default::default();
    macro_rules! wround { ($n:expr, $r:expr, $t:expr) => {{ let m = tr.elems(c, rd, $n); let x = tr.chal(); let w: Vec<Fv> = powers(c, &x, $n)[1..].iter().map(|y| y.add($r)).collect(); $t = c.dot(w.iter().zip(&m), &$t); (x, w) }} }
    let (mut t, ap, mu, xz, z, s6) = if let Some(f) = &fr { (f.t.clone(), f.ap.clone(), f.mu.clone(), f.xz.clone(), Fv::default(), Fv::default()) } else {
    let mut r: Vec<Fv> = (0..6).map(|b| c.cf(F::k(fixed_r(b)))).collect(); let mut p = tr.chal();
    if xe > 0 { let (mut t, mut x1) = (Fv::default(), vec![]); for b in 0..xe { let (x, w) = wround!(5, &p, t); ww.extend(w); x1.push(x); if b + 1 < xe { p = c.mul(&p, &p); } }
        let v = tr.elems(c, rd, 10); let mut gr = vec![tr.chal()]; for b in 0..4 { let u = c.mul(&gr[b], &gr[b]); gr.push(u); }
        let (a, b) = (prod(c, &[0, 2, 4, 6].map(|i| v[i].clone())), prod(c, &[1, 3, 5, 7].map(|i| v[i].clone()))); t = c.dot([(&a, &v[8]), (&b, &v[9])], &t);
        if c.dropped == 1 { gr[4] = Fv::default(); } let (a, b) = (fold(c, &v[..8], &gr[..3]), fold(c, &v[8..], &gr[..1])); c2 = c.dot([(&gr[3], &a.add(&b)), (&gr[4], &t)], &a); g16 = gr.pop().unwrap(); let ex = xe.saturating_sub(ng);
        for rb in gr.iter().chain(&x1[..ex]) { let (x, w) = wround!(8, rb, c2); ww.extend(w); xq.push(x); } p = xq.last().unwrap().clone(); r.extend_from_slice(&x1[ex..]); }
    while r.len() < ng + 6 { r.push(p.clone()); p = c.mul(&p, &p); }
    let mut mu = powers(c, &p, ln + 1 + (xe > 0) as usize); if c.dropped == 2 { mu[ln + 2] = Fv::default(); } n2w = ww.len();
    let rc = tr.elems(c, rd, 63); let z = tr.chal(); let mut zp = vec![z.clone()]; for i in 0..6 { let t = c.mul(&zp[i], &zp[i]); zp.push(t); }
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]); c.div(&mu[0], &s6); let t = horner(c, &rc, &z); let mut t = c.mul(&t, &s6); if xe > 0 { t = c.mul_add(&mu[ln + 2], &c2, &t); }
    let mut xz = vec![];
    for rb in &r { if xz.len() >= 6 && xe > 0 && xq.len() < xe + 4 { let (x, mut w) = wround!(8, rb, t); ww.extend(w.split_off(2)); xq.push(x.clone()); xz.push(x); if zk { for w in w { ops.push(Op::Add(pp.next(), w)); } } continue; }
        let m = tr.elems(c, rd, 2); let x = tr.chal(); let w1 = rb.add(&x); let w2 = c.mul_add(&x, &x, rb);
        t = c.dot([(&w1, &m[0]), (&w2, &m[1])], &t); xz.push(x);
        if zk { ops.push(Op::Add(pp.next(), w1)); ops.push(Op::Add(pp.next(), w2)); } }
    let mut l1 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l1 = tr.chal(); let u = c.mul_add(&l1, &m[1], &m[0]); t = c.mul_add(&l1, &u, &t);
        ops.push(Op::Add(pp.next(), l1.clone())); ops.push(Op::Add(pp.next(), c.mul(&l1, &l1))); }
    let nx = if xe > 0 { 9 } else { 0 }; let ev = tr.elems(c, rd, 4 + 2 * ln + nx); let ap = powers(c, &tr.chal(), 5 + 3 * ln + nx);
    if xe > 0 { let v = &ev[4 + 2 * ln..]; let f: Vec<Fv> = (0..4).map(|j| c.mul_add(&v[2 * j], &v[2 * j + 1], &v[8])).collect(); let f = prod(c, &f); t = c.dot(v.iter().zip(&ap[6 + 3 * ln..]).chain([(&f, &mu[ln + 2])]), &t); }
    for q in 0..ln + 2 { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        let u = if q == 0 { ev[1].add(&ap[ca]) } else { c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) }; t = c.dot([(&ev[2 * q], &u), (&ev[2 * q + 1], &ap[cb])], &t);
        if zk { for i in [ca, cb] { ops.push(Op::Add(pp.next(), c.mul(&l1, &ap[i]))); } } }
    (t, ap, mu, xz, z, s6) };
    let xp = fold(c, &xs.iter().map(|k| k.f().clone()).collect::<Vec<_>>(), &xz[..3]); t = c.mul_add(&xp, &ap[5 + 3 * ln], &t);
    let coef = slot_coef(c, ln, &ap, &mu, &xz[3..6]); let tab = |r: &[Fv]| eq_table(&vals(r), F::ONE);
    macro_rules! padded { () => {{ let r = round(c, tr, rd, &mut t);
        if zk { ops.push(Op::Scale(r.clone())); ops.push(Op::Add(pp.next(), c.cf(F::ONE))); ops.push(Op::Add(pp.next(), c.mul_add(&r, &r, &r))); } r }} }
    let rs: Vec<Fv> = (0..nb * ci.reg.is_some() as usize).map(|_| padded!()).collect();
    let rl: Vec<Fv> = (0..8).map(|_| padded!()).collect(); let sc = prod(c, &[&rl[..], &rs].concat());
    let mut l2 = Fv::default();
    if zk { let m = tr.elems(c, rd, 1); l2 = tr.chal(); t = c.mul_add(&l2, &m[0], &t); ops.push(Op::Add(pp.next(), l2.clone())); } let wst = l2.clone();
    let s = tr.elems(c, rd, 64); let sg = [tr.chal(), Fv::pack(&tr.more(c))];
    let mv1 = if let Some(f) = &fr { Pv::at(&vals(&f.gp), &vals(&rl), &[]) } else { Pv::new(tab(&xz[..8]), lagrange(z.v), &vals(&rl), &[]) }.raw(vals(&s)).block_by(fr.is_some() as usize, if fr.is_some() { crate::wide::right2 } else { sh.block.right }, [ap[1].v, ap[2].v, F::ONE]); let v = mv1.val();
    if let (Some(q), true) = (&ci.reg, c.trade > 0) { let psi = |a: F, b: F, d: F| { let mut n = Cx::native(); (n.hint3, n.hint4) = (b, d); let (mut t, a) = (Fv::default(), n.cf(a)); region_claims(&mut n, q, &ap, 6 + 3 * ln, &xz, &xq, &rl, &rs, z.v, &vals(&s), &a, &mut t); t.v };
        let (o, i) = (F::ZERO, F::ONE); (c.hint3, c.hint4) = if c.trade == 1 { (i, o) } else { (o, i) }; c.hint = (psi(o, c.hint3, c.hint4) + psi(o, o, o)) * (psi(i, o, o) + psi(o, o, o)).inv(); }
    let v = v + c.hint; let v1: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i]));
    let reg = ci.reg.as_ref().map(|q| region_claims(c, q, &ap, 6 + 3 * ln, &xz, &xq, &rl, &rs, z.v, &vals(&s), &Fv::pack(&v1), &mut t)); if reg.is_none() { t.acc(&Fv::pack(&v1)); }
    let mut a = Fv::default();
    let ys = moore_mul(&vals(&s));
    for j in (0..64).rev() { let mut y = Fv::default(); if c.mode != Mode::Setup { y.v = ys[j]; } else { for i in 0..64 { y.acc(&s[i].scalek(moore()[j][i])); } } a = c.dot([(&sg[j / 32], &y), (&a, &a)], &Fv::default()); }
    t.acc(&a);
    let rr: Vec<Fv> = (0..k0).map(|_| padded!()).collect();
    let mut comb = eq_tab(c, &rr, sh.rows); let mut l3 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l3 = tr.chal(); let u = c.mul_add(&l3, &m[1], &t); t = c.mul_add(&l3, &u, &m[0]); comb.extend([l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]); }
    let us: Vec<Fv> = (0..if sh.keyed() { 0 } else { f0.ns }).map(|k| c.dot(comb.iter().zip(ha[k..].iter().map(|x| x.f())), &Fv::default())).collect();
    if zk { comb.truncate(sh.rows + 1); } let star = comb[star_row(sh)].clone();
    let rowc: Vec<Fv> = if xe > 0 && zk { [42, 45].map(|q| comb[q].add(&comb[q + 1].scale(F::Y)).add(&comb[q + 2].scale(F::Y2))).to_vec() } else { vec![] }; let comb = [us, comb].concat();
    let op = opening(c, sh, tr, rd, &mut t, root, comb, Default::default()); let rp = &op.rp;
    c.ok &= rd.i == proof.len(); c.n.read = c.n.read.wrapping_add(rd.i); assert!(!zk || pp.0 >= sh.lv[0].t, "a G-pad among the masks of the opened columns");
    // final weight
    let rw: Vec<Fv> = rp[..lo].iter().chain(&rr).chain(&rp[lo..]).cloned().collect();
    let mv2 = Pv::at(&vals(&xz[6..]), &vals(&rw[..8]), &vals(&rw[8..])).glue(0, ci, &vals(&coef)); let v = mv2.val() + c.hint2; let v2: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i]));
    let u = eq_pt(c, &xz[..3], &rw[..3]); let w = eq_at(c, &rw[3..], sh.one() as usize >> 3); let u = c.mul(&u, &w); let u = c.mul_add(&u, &ap[5 + 3 * ln], &Fv::pack(&v2));
    let mut wt = c.mul(&u, &sc);
    let mut cv: Vec<Fv> = rl[..8].iter().chain(if rs.is_empty() { &xz[8..] } else { &rs[..] }).cloned().collect(); let nv = 8 + nb; let (n1, n2) = (8 + k0 - 3, 8 + k0);
    let (mut zh, mut ih) = (Fv::default(), Fv::default());
    if zk { let k = eq_at(c, &cv[n2..], 0); cv.push(k); cv.push(l2); zh = eq_at(c, &rw[n2..], 0); let u = eq_at(c, &rw[n1..n2], 2); ih = c.mul(&u, &zh); }
    cv.push(sg[1].clone()); cv.push(sg[0].clone()); let rw1: Vec<Fv> = rw.iter().map(|x| c.not(x)).collect();
    if let Some(f) = &fr { wt.acc(&crate::wide::ring(c, f, &rl[..8], &sg, &rw)); }
    for j in 0..if fr.is_some() { 0 } else { 64 } { if j == 32 { cv.pop(); } if j > 0 { for x in cv.iter_mut() { *x = c.mul(x, x); } }
        let f: Vec<Fv> = (0..nv).map(|b| cv[b].add(&rw1[b])).collect(); let mut u;
        if zk { u = prod(c, &f[n2..]); u = c.mul_add(&cv[nv], &zh, &u); for b in n1..n2 { u = c.mul(&u, &f[b]); } u = c.mul_add(&cv[nv + 1], &ih, &u); for b in 0..n1 { u = c.mul(&u, &f[b]); } }
        else { u = prod(c, &f); }
        wt = c.mul_add(&u, cv.last().unwrap(), &wt); }
    if zk { let et = eq_tab(c, &rp[..8], 256); let u = c.mul(&wst, &star); let mut u = c.mul(&u, &et[P_STAR]);
        if xe > 0 { let z = Fv::default(); // weights of the W-pads: X1, X3, the dummies, the merged rounds
            let part = |c: &mut Cx, w: &[Fv], o: usize, a: &Fv| { let s = [0, 1].map(|k| c.dot(w.iter().enumerate().filter(|(i, _)| (i + o) % 2 == k).map(|(i, w)| (w, &et[wpad(i + o).1])), &z)); c.dot(s.iter().zip(&rowc), a) };
            let e = eq_tab(c, &xq[..3], 8); let (n3, n0, n4) = (c.not(&xq[3]), c.not(&xq[0]), c.not(&xq[4])); let mut gw: Vec<Fv> = e.iter().map(|e| c.mul(e, &n3)).collect(); gw.push(c.mul(&n0, &xq[3])); gw.push(gw[8].add(&xq[3]));
            let k = [c.mul(&n4, &ap[6 + 3 * ln]), c.mul(&xq[4], &ap[6 + 3 * ln]), c.mul(&n4, &gw[0])];
            let dw: Vec<Fv> = (0..NPAD).map(|i| { let (q, g, s) = dummy(i); if s == 0 { c.mul(&k[q], &gw[g]) } else { c.mul(&k[2], &ap[6 + 3 * ln + s]) } }).collect();
            let a = part(c, &ww[..5 * xe], NPAD, &z); let a = c.mul(&a, &g16); let a = part(c, &ww[5 * xe..n2w], NPAD + 5 * xe, &a); let (d, h) = (part(c, &dw, 0, &z), eq_at(c, &xq[5..], 0));
            let a = c.dot([(&a, &mu[ln + 2]), (&d, &h)], &z); let a = part(c, &ww[n2w..], NPAD + n2w, &a); u = c.mul_add(&a, &sc, &u); }
        wt = c.mul_add(&u, &zh, &wt);
        let mut b = Fv::default();
        let u = horner(c, &et[P_SKIP..P_SKIP + 63], &z); let mut q = vec![(u, s6.clone())];
        for o in &ops { match o { Op::Add(p, w) => q.push((w.clone(), et[*p].clone())), Op::Scale(r) => { let u = c.dot(q.iter().map(|x| (&x.0, &x.1)), &b); q = vec![(u, r.clone())]; } } }
        b = c.dot(q.iter().map(|x| (&x.0, &x.1)), &b);
        let u = c.mul(&b, &zh); wt = c.mul_add(&wt, &l3, &u); }
    closing(c, sh, &op, wt, &t);
    Claims { alpha: [ap[1].clone(), ap[2].clone()], z, s6, xw: fr.map_or(xz[..8].to_vec(), |f| f.gp), rl, s, v1, coef, xg: xz[6..].to_vec(), rw, v2, st: tr.st.clone(), mv: [mv1, mv2], reg, steps: tr.n }
}
pub fn verify(ci: &Circuit, x: &[u64; 8], proof: &[u64]) -> (bool, Count) { let mut c = Cx::native(); let key = c.cd(&ci.vk);
    let xs = std::array::from_fn(|i| c.ck(x[i + 1])); verify_in(&mut c, ci, key, &xs, proof); (c.ok && x[0] == 1, c.n) }
