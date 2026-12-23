//! Sync (Sections A.5.4, BS.1 and BS.2): the operations on registers and the three ids that arrange them.
//! Each operation here has its own register, and a bit that switches it on.
pub mod cache; pub mod service; pub mod sieve;
use crate::registry::*;
use facts::{epoch::{Birth, Exclusion}, gadgets::*, values::Path, *};
use prover::{circuit::*, field::*, hash::LF};
use std::any::Any; use step::Entry;

/// Registers in a cache page; notes in a tail.
pub const PAGE: usize = 8; pub const TAIL_NOTES: usize = 4;
/// Depths of imports: loads and absorbs in mg, and the absorb in tail.
pub const LOAD_DEPTH: usize = 5; pub const TAIL_DEPTH: usize = 25;

/// The state of a register, or the arguments of a NOTE (ns = 0, a = e0) or NS (ns = 1).
#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct State { pub ns: u64, pub a: u64, pub te: u64, pub lambda: Dg, pub k: Dg, pub t0: Dg, pub t: Dg }
impl State { pub fn fact(&self) -> Dg { if self.ns == 1 { values::fact_ns(self.a, self.te, &self.lambda, &self.k, &self.t0, &self.t) } else { values::fact_note(self.a, self.te, &self.lambda, &self.k, &self.t) } } }
#[derive(Clone, Default)] pub struct Read { pub on: u64, pub gap: Exclusion }
#[derive(Clone, Default)] pub struct Init { pub on: u64, pub cm: Dg, pub birth: Birth }
#[derive(Clone, Default)] pub struct Absorb { pub on: u64, pub ns: State, pub path: Path }
/// One register's part of a step. An id reads the fields of the operations that it runs.
#[derive(Clone, Default)]
pub struct Lane { pub start: State, pub load: (u64, Path), pub open: u64, pub init: Init, pub absorb: Absorb, pub reads: Vec<Read>, pub export: u64 }
#[derive(Clone, Default)] pub struct SyncWit { pub lanes: Vec<Lane>, /** keep the children beside the page */ pub keep: u64 }

thread_local!(/** for tests: what the last run exported, and the links that it computed */ pub static TRACE: std::cell::RefCell<Option<(Vec<Option<State>>, Vec<Dg>)>> = const { std::cell::RefCell::new(None) });
fn trace(f: impl FnOnce(&mut (Vec<Option<State>>, Vec<Dg>))) { TRACE.with_borrow_mut(|t| if let Some(t) = t { f(t) }) }

struct Reg { ns: Kv, a: Kv, te: Kv, lambda: Dv, k: Dv, t0: Dv, t: Dv, /** parity of loads, opens and inits */ live: Kv }
fn state(c: &mut Cx, s: &State) -> Reg { Reg { ns: bit(c, "sync.kind.bit", s.ns), a: c.word(s.a), te: c.word(s.te), lambda: c.digest(&s.lambda), k: c.digest(&s.k), t0: c.digest(&s.t0), t: c.digest(&s.t), live: Kv::default() } }
fn holds_if(c: &mut Cx, name: &'static str, on: &Kv, b: &Kv) { chk(c, name, |c| { let n = not(c, b); c.enforce(on.f(), n.f(), &Fv::default()) }) }
fn link(c: &mut Cx, t: A, s: &Dv) -> Dv { let o = kh(c, "ec", &[t, W(s)]).1; trace(|x| x.1.push(val(&o))); o }
/// The register as a fact, with the range tests on the fields of its first word.
fn fact(c: &mut Cx, r: &Reg, range: &'static str) -> Dv {
    below(c, range, &r.a, 20); below(c, range, &r.te, 20);
    let tt = kh(c, "tt", &[W(&r.t0), W(&r.t)]).1; let last = seld(c, &r.ns, &r.t, &tt);
    let head = c.ck(5).xor(&r.ns.scale(5 ^ 6)).xor(&r.a.scale(1 << 8)).xor(&r.te.scale(1 << 32));
    kh(c, "st", &[W(&[head]), W(&r.lambda), W(&r.k), W(&last)]).1
}
/// (j + 1, j mod 2, floor(j / 2))
fn next(c: &mut Cx, j: &Kv) -> (Kv, Kv, Kv) { let one = c.ck(1); let (n, _, b) = c.alu(j, &one, &Kv::default()); let h = j.xor(&b).scale(kinv(2)); (n, b, h) }
/// nf_j from one parity bit: output block 1 and block 0 or 2.
fn nullifier(c: &mut Cx, lambda: &Dv, k: &Dv, odd: &Kv, half: &Kv) -> Dv {
    let one = c.ck(1); let (mid, end) = (xof_block(c, k, &[half.clone()], 3, &one), xof_block(c, k, &[half.clone()], 3, &odd.scale(2)));
    let mask = sel(c, odd, &[&end[..], &mid[..4]].concat(), &[&mid[4..], &end[..]].concat()); com(c, "cm", lambda, W(&mask)).1
}
/// The root over a gap leaf that, if on, holds x strictly.
fn gap(c: &mut Cx, p: &Params, x: &Dv, w: &Exclusion, on: &Kv) -> Dv {
    let (m, leaf) = kh(c, "gl", &[N(&w.lo), N(&w.hi)]);
    for (name, a, b) in [("read.above", &m[..4], &x[..]), ("read.below", &x[..], &m[4..])] {
        let l = c.less(a, b); holds_if(c, name, on, &l); }
    climb(c, "gn", &leaf, &w.path, p.dg).1
}

impl Reg {
    fn load(&mut self, c: &mut Cx, w: &(u64, Path), root: &Dv) { let on = bit(c, "load.bit", w.0); let f = fact(c, self, "load.range");
        import(c, &f, &w.1, LOAD_DEPTH, &on, root); self.live = self.live.xor(&on); }
    fn open(&mut self, c: &mut Cx, w: u64) { let on = bit(c, "open.bit", w); holds_if(c, "open.kind", &on, &self.ns);
        chk(c, "open.epoch", |c| eq_if(c, &on, &[self.a.clone()], &[self.te.clone()])); chk(c, "open.link", |c| eq_if(c, &on, &self.t0, &self.t)); self.live = self.live.xor(&on); }
    fn init(&mut self, c: &mut Cx, p: &Params, w: &Init) { let on = bit(c, "init.bit", w.on); let b = &w.birth;
        let (e0, one) = ([self.a.clone(), Kv::default(), Kv::default(), c.ck(1)], c.ck(1));
        let (m, lambda) = kh(c, "cm", &[N(&w.cm), W(&e0)]); let cm = dv(&m); nonzero_if(c, "init.cm", &on, &cm);
        let (sides, r) = climb(c, "nt", &cm, &b.at, p.dr());
        let (suffix, key) = (c.digest(&b.suffix.0), c.cd(&base::kdom("gx"))); let mut sr = if p.sx == 0 { zero() } else { suffix.clone() };
        for l in 0..p.sx { let (side, sib) = b.suffix.1.get(l).copied().unwrap_or_default();
            let side = if base::on("init.period") { sides[p.dr() - p.sx + l].clone() } else { c.bit(side) }; sr = c.node2l(&Kv::default(), LF, &key, &sr, &side, &sib); }
        let (aux, max, key) = (kh(c, "gx", &[W(&r), W(&sr)]).1, c.cd(&MAX_DIGEST), c.cd(&base::kdom("gn"))); let mut s = kh(c, "gl", &[W(&max), W(&aux)]).1;
        for l in 0..p.dg { s = c.node2l(&Kv::default(), LF, &key, &s, &one, &b.ones.get(l).map_or(Z, |x| x.1)); }
        let t = link(c, N(&b.prev), &s); let (te, odd, half) = next(c, &self.a);
        let nf = nullifier(c, &self.lambda, &self.k, &odd, &half); let top = gap(c, p, &nf, &b.gap, &on);
        let tree = if p.sx == 0 { s } else { let whole = bit(c, "init.whole.bit", b.whole as u64); seld(c, &whole, &suffix, &s) };
        chk(c, "init.tree", |c| eq_if(c, &on, &top, &tree)); chk(c, "init.note", |c| eq_if(c, &on, &lambda, &self.lambda)); chk(c, "init.link", |c| eq_if(c, &on, &t, &self.t));
        chk(c, "init.epoch", |c| eq_if(c, &on, &[te], &[self.te.clone()])); chk(c, "init.kind", |c| c.enforce(on.f(), self.ns.f(), &Fv::default())); self.live = self.live.xor(&on); }
    fn read(&mut self, c: &mut Cx, p: &Params, w: &Read) { let on = bit(c, "read.bit", w.on); let (te, odd, half) = next(c, &self.te);
        let nf = nullifier(c, &self.lambda, &self.k, &odd, &half); let s = gap(c, p, &nf, &w.gap, &on); let t = link(c, W(&self.t), &s);
        self.t = seld(c, &on, &self.t, &t); self.te = c.selk(&on, &self.te, &te); }
    fn absorb(&mut self, c: &mut Cx, w: &Absorb, depth: usize, root: &Dv) { let on = bit(c, "absorb.bit", w.on); let mut o = state(c, &w.ns);
        if base::on("absorb.kind") { o.ns = c.ck(1); } let f = fact(c, &o, "absorb.range"); import(c, &f, &w.path, depth, &on, root);
        chk(c, "absorb.note", |c| eq_if(c, &on, &[&o.lambda[..], &o.k].concat(), &[&self.lambda[..], &self.k].concat()));
        chk(c, "absorb.epoch", |c| eq_if(c, &on, &[o.a.clone()], &[self.te.clone()])); chk(c, "absorb.link", |c| eq_if(c, &on, &o.t0, &self.t));
        self.t = seld(c, &on, &self.t, &o.t); self.te = c.selk(&on, &self.te, &o.te); }
    fn export(&self, c: &mut Cx, w: u64) -> Dv { let on = bit(c, "export.bit", w); holds_if(c, "export.live", &on, &self.live); let f = fact(c, self, "export.range");
        trace(|x| x.0.push((w != 0).then(|| State { ns: self.ns.v(), a: self.a.v(), te: self.te.v(), lambda: val(&self.lambda), k: val(&self.k), t0: val(&self.t0), t: val(&self.t) })));
        seld(c, &on, &zero(), &f) }
}
fn tree(c: &mut Cx, mut v: Vec<Dv>) -> Dv { while v.len() > 1 { v = v.chunks(2).map(|p| if p.len() == 2 { sn(c, &p[0], &p[1]) } else { p[0].clone() }).collect(); } v.pop().unwrap() }
/// Run n lanes as parallel copies at the end of the shape's blocks, and export sn(page, kept or Z).
fn page(c: &mut Cx, n: usize, parallel: bool, w: &SyncWit, kept: &Dv, lane: impl Fn(&mut Cx, &mut Reg, &Lane)) -> Dv {
    let run = |c: &mut Cx, l: &Lane| { let mut r = state(c, &l.start); lane(c, &mut r, l); r.export(c, l.export) }; let idle = Lane::default();
    if parallel && c.mode != Mode::Native { let mut x = Cx::native(); let t = TRACE.take(); run(&mut x, &idle); TRACE.set(t); base::failed(); let cap = c.shape().cap(); c.parallel(cap - n * x.n.hash, n); }
    let out = (0..n).map(|i| { let l = w.lanes.get(i).unwrap_or(&idle); if parallel { c.copy(i, |c| run(c, l)) } else { run(c, l) } }).collect();
    let (t, keep) = (tree(c, out), bit(c, "keep.bit", w.keep)); let u = seld(c, &keep, &zero(), kept); sn(c, &t, &u)
}
fn reads(c: &mut Cx, p: &Params, r: &mut Reg, l: &Lane, n: usize) { for i in 0..n { r.read(c, p, l.reads.get(i).unwrap_or(&Read::default())); } }

/// Open eight registers and make un reads in each.
pub fn flat(c: &mut Cx, p: &Params, w: &SyncWit) -> Dv { page(c, PAGE, true, w, &zero(), |c, r, l| { r.open(c, l.open); reads(c, p, r, l, p.un) }) }
/// Load from the first child or open, and absorb from the second; or keep both children.
pub fn mg(c: &mut Cx, roots: &[Dv], w: &SyncWit) -> Dv { let both = sn(c, &roots[0], &roots[1]);
    page(c, PAGE, false, w, &both, |c, r, l| { r.load(c, &l.load, &roots[0]); r.open(c, l.open); r.absorb(c, &l.absorb, LOAD_DEPTH, &roots[1]) }) }
/// For four notes: an init, an absorb and un - 1 reads.
pub fn tail(c: &mut Cx, p: &Params, roots: &[Dv], w: &SyncWit) -> Dv {
    page(c, TAIL_NOTES, true, w, &roots[0], |c, r, l| { r.init(c, p, &l.init); r.absorb(c, &l.absorb, TAIL_DEPTH, &roots[0]); reads(c, p, r, l, p.un - 1) }) }

fn wit<T: Default + 'static, R>(w: Option<&dyn Any>, f: impl FnOnce(&T) -> R) -> R { match w { Some(w) => f(w.downcast_ref().expect("witness of another application")), None => f(&T::default()) } }
/// The rows of the registry for sync.
pub fn entries(cf: &Config) -> Vec<Entry> { let (p, s, band) = (cf.p, cf.shapes, (1, 54));
    vec![Entry::new(FLAT, "flat", s.b, band, &[], 1, 4, move |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| wit(w, |w| flat(c, &p, w))),
        Entry::new(MG, "mg", s.b, band, &[FLAT, MG], 2, 4, |c: &mut Cx, r: &[Dv], w: Option<&dyn Any>| wit(w, |w| mg(c, r, w))).shared(320),
        Entry::new(TAIL, "tail", s.b, band, &[FLAT, MG, TAIL], 1, 4, move |c: &mut Cx, r: &[Dv], w: Option<&dyn Any>| wit(w, |w| tail(c, &p, r, w)))] }
