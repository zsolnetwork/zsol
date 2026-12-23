//! The registry (Sections A.1 and BA.2): ids, shapes, bands, slots and applications.
use crate::{agg::{agg, AggWit}, wallet::{apps, sig::Scheme}}; use facts::*; use prover::circuit::*; use std::any::Any; use step::{Entry, Registry, System};

pub const NULL: usize = 1; pub const J: usize = 2; pub const MG: usize = 3; pub const FLAT: usize = 4; pub const ARR: usize = 5; pub const PAY: usize = 6; pub const CELL2: usize = 7;
pub const CO: usize = 8; pub const SIGF: usize = 9; pub const TAIL: usize = 10; pub const ML: usize = 11; pub const MLW: usize = 12;
pub const WR: usize = 16; pub const WS: usize = 17; pub const WM: usize = 18; pub const WC: usize = 19; pub const WA: usize = 20; pub const DN: usize = 21; pub const DR: usize = 22; pub const DA: usize = 23;
pub const REL: usize = 24; pub const TOP: usize = 32; pub const SEAL: usize = 64;

/// Shape strings, and the sizes of the aggregation steps.
#[derive(Clone, Copy)]
pub struct Shapes { pub c: &'static str, pub b: &'static str, pub w: &'static str, pub d: &'static str, pub a: &'static str, pub s: &'static str,
    /** children of wr, ws, wm (also wc, wa), dr (also da) */ pub arity: [usize; 4], /** (slots, depth) of wc, wa, da */ pub canon: [(usize, usize); 3] }
impl Shapes {
    /// The small parameter set, at a round error of 2^-132.
    pub const SMALL: Shapes = Shapes { c: "12,52,1,1,8,1,304,6,13,43,21,5,13,15,15/70,550,4@1", b: "12,54,1,0,0,1,512,6,13,49,19,5,13,16,17/105,874,4@2",
        w: "17,106,1,0,0,1,864,7,11,222,17,4,10,88,14,4,9,31,14/90,1132,5@3", d: "14,106,1,0,0,1,640,7,12,63,17,5,11,21,16/99,935,5@4",
        a: "12,52,1,1,8,1,400,6,14,40,19,5,13,16,12/87,709,4@5", s: "11,52,1,0,0,1,464,6,14,36,19,4,13,16,15/95,805,4@6", arity: [64, 16, 8, 4], canon: [(2048, 20), (2048, 14), (128, 10)] };
    pub const LARGE: Shapes = Shapes { c: "12,52,1,1,8,1,320,6,13,44,20,5,13,15,16/73,562,4@1", ..Shapes::SMALL };
    /// The narrow shapes and D without the pin; a wide step then has room for 32 versions.
    pub const UNPINNED: Shapes = Shapes { c: "12,52,1,1,8,1,340,6,13,44,21,5,13,25,17@1", d: "14,106,1,0,0,1,640,7,12,62,20,5,11,34,17@4", a: "12,52,1,1,8,1,428,6,14,40,21,5,13,25,21@5",
        s: "12,52,1,0,0,1,512,6,14,36,21,4,13,26,19@6", arity: [32, 16, 8, 4], ..Shapes::SMALL };
    /// A faster shape for versions over a child in the default shape, and one faster shape for all wallet steps.
    pub const RF: &'static str = "12,52,1,1,8,1,304,6,12,51,20,5,12,16,19/63,491,4@7";
    pub const FAST: &'static str = "12,52,1,1,8,1,328,6,12,52,20,5,12,17,14/66,547,3@1";
    /// Small and insecure, for tests.
    pub const TEST: Shapes = Shapes { c: "12,53,1,1,8,1,256,6,11,8,0,5,7,4,0@1", b: "12,64,1,0,0,1,512,6,11,9,0,5,7,5,0@2", w: "14,106,1,0,0,1,128,7,12,10,0,4,9,5,0,4,6,4,0@3",
        d: "13,106,1,0,0,1,48,7,10,19,0,4,7,12,0,4,5,6,0@4", a: "11,53,1,1,8,1,256,6,11,8,0,5,7,4,0@5", s: "11,64,1,0,0,1,120,6,9,8,0,5,5,4,0@6", arity: [8, 4, 4, 4], canon: [(64, 12), (64, 8), (16, 6)] };
}

#[derive(Clone, Copy)]
pub struct Config { pub p: Params, pub shapes: Shapes, pub system: System, pub cyclic: bool, /** list the aggregation tower */ pub tower: bool }

/// The highest rank.
pub const TOP_RANK: u64 = 255;
pub fn version_rank(rung: u64) -> u64 { 168 + 4 * rung }
pub fn grade(n: usize) -> u64 { n.ilog2() as u64 }
pub fn aggregate_rank(n: usize) -> u64 { 188 + 5 * grade(n) }

fn wit<T: Default + Clone + 'static, R>(w: Option<&dyn Any>, f: impl FnOnce(&T) -> R) -> R { match w { Some(w) => f(w.downcast_ref().expect("witness of another application")), None => f(&T::default()) } }
fn pass(_: &mut Cx, r: &[Dv], _: Option<&dyn Any>) -> Dv { r[0].clone() }

pub fn tower(s: &Shapes, versions: &[usize]) -> Vec<Entry> {
    let merge = |slots: usize, depth: usize| move |c: &mut Cx, r: &[Dv], w: Option<&dyn Any>| wit(w, |w: &AggWit| agg(c, r, slots, depth, w));
    let (wide, down, band, [r, small, m, d], [wc, wa, da]) = ([WR, WS, WM, WC, WA], [DN, DR, DA], (185, 253), s.arity, s.canon); let shared = |k: usize| 168 + 6 * k;
    let e = |id, name, shape, ids: &[usize], k: usize, (n, depth): (usize, usize)| Entry::new(id, name, shape, band, ids, k, 5, merge(n, depth)).shared(shared(k));
    vec![e(WR, "wr", s.w, versions, r, (0, 0)), e(WS, "ws", s.w, versions, small, (0, 0)), e(WM, "wm", s.w, &wide, m, (0, 0)), e(WC, "wc", s.w, &wide, m, wc), e(WA, "wa", s.w, &[REL], m, wa),
        Entry::new(DN, "dn", s.d, band, &wide, 1, 5, pass), e(DR, "dr", s.d, versions, d, (0, 0)), e(DA, "da", s.d, &[REL], d, da),
        Entry::new(REL, "rel", s.a, (193, 243), &down, 1, 5, pass), Entry::new(TOP, "top", s.a, (254, 254), &down, 1, 5, pass), Entry::new(SEAL, "seal", s.s, (TOP_RANK, TOP_RANK), &[TOP], 1, 6, pass)]
}

/// The wallet's circuits.
/// plain: the ids that arr takes; hiding: further ids of shape C that wallet steps take.
pub fn wallet(cf: &Config, plain: &[usize], hiding: &[usize]) -> Vec<Entry> { let (s, p, sg, band) = (&cf.shapes, cf.p, scheme(cf), (56, 184)); let kids = [&[NULL, ARR, PAY, CELL2, CO, SIGF], hiding].concat();
    type R<'a> = &'a [Dv]; type W<'a> = Option<&'a dyn Any>;
    vec![Entry::new(NULL, "null", s.c, (0, 0), &[], 1, 4, |c: &mut Cx, _: R, _: W| c.cd(&Z)),
        Entry::new(J, "j", s.b, band, &kids, 2, 4, |c: &mut Cx, r: R, w: W| wit(w, |w| apps::join(c, r, w))).shared(800),
        Entry::new(ARR, "arr", s.c, (1, 184), plain, 1, 4, move |c: &mut Cx, r: R, w: W| wit(w, |w| apps::pick8(c, &p, &r[0], w))),
        Entry::new(PAY, "pay", s.c, band, &kids, 1, 4, move |c: &mut Cx, r: R, w: W| wit(w, |w| apps::pay(c, &p, sg, &r[0], w))),
        Entry::new(CELL2, "cell2", s.c, band, &kids, 1, 4, move |c: &mut Cx, r: R, w: W| wit(w, |w| apps::cell2(c, &p, &r[0], w))),
        Entry::new(CO, "co", s.c, band, &kids, 1, 4, move |c: &mut Cx, r: R, w: W| wit(w, |w| apps::co(c, sg, &r[0], w))),
        Entry::new(SIGF, "sigf", s.c, band, &[], 1, 4, move |c: &mut Cx, _: R, w: W| wit(w, |w| apps::sigf(c, sg, w)))]
}
/// The stand-in also accepts ideal signatures.
pub fn scheme(cf: &Config) -> Scheme { if cf.system == System::StandIn { Scheme::Ideal } else { Scheme::Real } }

pub fn from_table(cf: &Config, table: Vec<Entry>) -> Registry { Registry::new(step::Params { kdf: Kdf::Words(1), cyclic: cf.cyclic, system: cf.system, pers: "pq hash-node reg" }, table) }
pub fn table(cf: &Config, hiding: &[usize]) -> Vec<Entry> { let mut t = wallet(cf, &[J, TAIL], hiding); t.extend(crate::sync::entries(cf)); if cf.tower { t.extend(tower(&cf.shapes, &[PAY])); } t }
pub fn build(cf: &Config) -> Registry { from_table(cf, table(cf, &[])) }
