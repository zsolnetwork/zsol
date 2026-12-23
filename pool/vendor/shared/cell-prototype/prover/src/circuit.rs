//! Circuit builder. The same gadget code runs natively (checking), as witness generation, or as setup (recording matrices).
use crate::block::*; use crate::field::*; use crate::hash::*; use crate::region::Region; use std::sync::Arc;
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Level { pub k: usize, pub d: usize, pub t: usize, pub g: u32 }
#[derive(Clone, Debug, PartialEq)]
pub struct Shape { pub nb: usize, pub rows: usize, pub lanes: usize, pub zk: bool, pub ns: usize, pub bin: usize, pub nfin: usize, pub dom: u64, pub lv: Vec<Level>, pub pin: Option<Pin>, pub block: &'static Kind, /** the verifier reads only the first 32 bytes of each call's output */ pub half: bool }
/// Last level pinned: rho seed pairs, agreement threshold a, 2^mm positions per entry of the final vector.
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Pin { pub rho: usize, pub a: usize, pub mm: usize }
fn lc(n: usize, k: usize) -> f64 { (0..k).map(|i| ((n - i) as f64 / (k - i) as f64).log2()).sum() }
pub fn lg(n: usize) -> usize { n.next_power_of_two().trailing_zeros() as usize }
impl Shape {
    /// nb,rows,lanes,zk,ns,bin,nfin,(k,d,t,grind)*, an optional /rho,a,mm and an optional @dom; hiding shapes have ns = 8 coset words, others ns = 0; bin = 1 (the standard mode; 0 and 2 are in keyed.rs, 3 in sponge.rs)
    pub fn parse(s: &str) -> Shape { let (s, dom) = s.split_once('@').map_or((s, 0), |x| (x.0, x.1.parse().unwrap())); let (s, pin) = s.split_once('/').map_or((s, None), |x| (x.0, Some(x.1)));
        let num = |s: &str| -> Vec<usize> { s.split(',').map(|x| x.parse().unwrap()).collect() }; let (a, pin) = (num(s), pin.map(num).map(|p| Pin { rho: p[0], a: p[1], mm: p[2] }));
        Shape { nb: a[0], rows: a[1], lanes: a[2], zk: a[3] == 1, ns: a[4], bin: a[5], nfin: a[6], dom, pin, block: &BLAKE3, half: false, lv: a[7..].chunks(4).map(|c| Level { k: c[0], d: c[1], t: c[2], g: c[3] as u32 }).collect() } }
    pub fn pinned(&self, l: usize) -> Option<Pin> { self.pin.filter(|_| l + 1 == self.lv.len()) }
    /// pinned level: rows under the pin, lengths of g and g2, log size of their index space
    pub fn pw(&self) -> usize { if self.lv.len() == 1 { self.rows + 3 * self.zk as usize } else { 3 << self.lv.last().unwrap().k } }
    pub fn k1(&self) -> usize { self.nfin + self.pin.unwrap().rho - 1 } pub fn k2(&self) -> usize { self.nfin + (3 << self.pin.unwrap().mm) - 1 }
    pub fn mp(&self) -> usize { lg(self.k1().max(self.k2())).max(self.m(self.lv.len() - 1)) }
    /// words of the leaf-coding key
    pub fn nkey(&self) -> usize { match self.ns { 0 => 0, _ if self.keyed() => crate::keyed::SEAL_KEY, n => self.rows + 2 + n } }
    /// 128-row shapes use the carry block and the embedded-skip front end (wide.rs)
    pub fn wide(&self) -> bool { self.lv[0].k == 7 }
    pub fn k0(&self) -> usize { self.lv[0].k }
    pub fn lo(&self) -> usize { 8 - self.k0() }
    pub fn words(&self) -> usize { self.rows << self.lo() }
    pub fn stride(&self) -> usize { (self.words() + 7) & !7 }
    pub fn zb(&self) -> usize { if self.zk { 256 >> self.lo() } else { 0 } }
    /// log length of the message of the level-l code
    pub fn m(&self, l: usize) -> usize { self.nb + 8 - self.lv[..=l].iter().map(|x| x.k).sum::<usize>() }
    /// dimension of the level-l code, and the number of usable blocks
    pub fn dim(&self, l: usize) -> usize { self.nfin << (self.m(l) - self.m(self.lv.len() - 1)) }
    pub fn cap(&self) -> usize { self.dim(0) >> self.lo() }
    /// Least round-by-round security level over the folding, ring-switch, out-of-domain and query rounds (Johnson radius; a pinned level uses the bound of the pin).
    /// The term in 8/3 is part 2 of the theorem in notes/short-proofs/johnson-correlated-agreement.md. The pin is in notes/recursion/pinned-folding-level.md.
    pub fn bits(&self) -> f64 { self.lv.iter().enumerate().map(|(l, v)| { let (n, d) = ((v.t << v.d) as f64, self.dim(l) as f64 - 1.); let rho = d / n;
        if let Some(p) = self.pinned(l) { let (k, r, w) = (self.nfin, p.rho - 1, self.pw()); return (v.g as f64 - v.t as f64 * ((p.a.max(self.k2() + r) - 1) as f64 / n).log2()).min(p.rho as f64 * (64. - (w as f64).log2()) + lc(p.a - p.rho, k + r) - lc(v.t << v.d, k + 2 * r + 1)); }
        (2..=10).map(|e| { let m = (1 << e) as f64; let a = (rho.sqrt() * (1. + 0.5 / m) * n).ceil();
            (v.g as f64 - v.t as f64 * ((a - 1.) / n).log2()).min(192. - (8. / 3. * n * (m + 0.5).powi(3) / rho + n * (a - d) / (a * a - n * d) * if l == 0 { 2f64.powi(if self.wide() { 31.max(3 * (self.nb as i32 - 5)) } else { 31 }) } else { n * (a - d) / (a * a - n * d) * (1u64 << self.m(l - 1)) as f64 }).log2()) }).fold(0., f64::max) }).fold(1e9, f64::min) }
    /// shape id from which the tree and transcript keys are derived (dom if set, e.g. one per recursion level, else a hash); distinct shapes must have distinct ids
    pub fn sid(&self) -> u64 { if self.dom > 0 { return self.dom << 32; } let mut s = [0; 4]; for c in self.encode().chunks(8) { s = h(tweak(T_TR, 13, 0, 0), &s, &std::array::from_fn(|i| *c.get(i).unwrap_or(&0))); } (s[0] & if self.keyed() { 15 } else { 255 }) << 32 }
    /// Side conditions of the theorems (security level aside: see bits).
    pub fn check(&self) { let k0 = self.k0();
        let last = self.lv.len() - 1; assert!(self.lv[1..].iter().all(|v| v.k <= 5) && self.bin <= 3 && (self.keyed() || self.rows + 11 * (self.zk as usize) < 128) && self.ns == 8 * self.zk as usize, "one chunk a leaf, coset masks");
        assert!(!self.wide() || !self.zk && self.nb >= 12 && self.cap() % 2048 == 0 && self.lv[0].t << self.lv[0].d <= 1 << 19 && (6..=12).contains(&self.lv[0].d) && self.dim(0) >> self.lv[0].d <= 1024);
        assert!((3..=7).contains(&k0) && self.nb >= 6.max(k0 + 1) && self.nb <= 19 && (1..=2).contains(&self.lanes) && last < 13 && self.dom < 256 && (!self.keyed() || last < 8 && self.dom < 16));
        assert!(self.lv.iter().map(|v| v.k).sum::<usize>() <= self.nb + 8 && (!self.zk || 114 + 2 * (self.nb + self.lanes + k0) <= 159));
        assert!(self.rows <= 1 << k0 && self.words() >= self.aux() && self.nfin >= 1 && self.nfin <= 1 << self.m(last) && self.cap() > self.zb() && self.dim(0) % (1 << self.lo()) == 0);
        for (l, v) in self.lv.iter().enumerate() { assert!((4..=24).contains(&v.d) && (2..=1024).contains(&v.t) && (1..=6 + (l == 0) as usize).contains(&v.k) && v.g <= 28 && v.t << v.d <= 1 << 30 && v.t << v.d >= self.dim(l) + 2); }
        if let Some(p) = self.pin { let (v, m) = (self.lv[last], self.m(last)); assert!(p.rho >= 1 && p.a >= self.nfin + 3 * p.rho - 2 && p.a.max(1 << self.mp()) <= v.t << v.d && p.mm < m && self.nfin % (1 << p.mm) == 0 && self.mp() <= m + 1 && last > 0); }
        if self.zk { assert!(self.lv.iter().all(|v| v.g <= 24) && self.rows >= 16 && self.lv[0].t <= 64); } }
    pub fn aux(&self) -> usize { if self.wide() { crate::wide::W_AUX } else { self.block.aux } }
    pub fn io(&self) -> usize { self.block.io }
    pub fn ng(&self) -> usize { self.nb + 2 }
    pub fn one(&self) -> u32 { (self.zb() * 256 + self.block.public) as u32 }
    pub fn encode(&self) -> Vec<u64> { let mut v = vec![self.nb as u64, self.rows as u64, self.lanes as u64, self.zk as u64 | (self.pin.is_some() as u64) << 1 | (self.half as u64) << 2, self.ns as u64, self.bin as u64, self.nfin as u64 | self.dom << 32, self.lv.len() as u64];
        for l in &self.lv { v.extend([l.k as u64, l.d as u64, l.t as u64, l.g as u64]); } if let Some(p) = self.pin { v.extend([p.rho as u64, p.a as u64, p.mm as u64]); } v }
}
#[derive(Clone, Copy, PartialEq)] pub enum Mode { Native, Witness, Setup }
#[derive(Default)] pub struct Lc(Option<Box<Vec<(u32, F)>>>);
impl Clone for Lc { #[inline(always)] fn clone(&self) -> Lc { match &self.0 { None => Lc(None), Some(_) => self.slow(|a| a) } } }
impl Lc { #[cold] #[inline(never)] fn slow(&self, f: impl Fn(F) -> F) -> Lc { Lc(Some(Box::new(self.s().iter().map(|&(i, a)| (i, f(a))).collect()))) }
    fn s(&self) -> &[(u32, F)] { self.0.as_ref().map_or(&[], |v| &v[..]) } fn one(i: u32, c: F) -> Lc { Lc(Some(Box::new(vec![(i, c)]))) }
    #[inline(always)] fn map(&self, f: impl Fn(F) -> F) -> Lc { if self.0.is_none() { Lc(None) } else { self.slow(f) } }
    #[cold] #[inline(never)] fn ext2(&mut self, o: &Lc, f: impl Fn(F) -> F) { self.0.get_or_insert_with(Default::default).extend(o.s().iter().map(|&(i, a)| (i, f(a)))); }
    #[inline(always)] fn ext(&mut self, o: &Lc, f: impl Fn(F) -> F) { if o.0.is_some() { self.ext2(o, f) } } }
/// F-valued linear combination of committed words.
#[derive(Clone, Default)] pub struct Fv { pub v: F, lc: Lc }
/// K-valued linear combination (all coefficients in K).
#[derive(Clone, Default)] pub struct Kv(Fv);
pub type Dv = [Kv; 4];
impl Fv {
    pub fn lc(&self) -> &[(u32, F)] { self.lc.s() }
    #[inline(always)] pub fn add(&self, o: &Fv) -> Fv { let mut r = self.clone(); r.acc(o); r }
    #[inline(always)] pub fn acc(&mut self, o: &Fv) { self.v += o.v; self.lc.ext(&o.lc, |a| a); }
    pub fn scale(&self, c: F) -> Fv { Fv { v: self.v * c, lc: self.lc.map(|a| a * c) } }
    #[inline(always)] pub fn scalek(&self, c: u64) -> Fv { Fv { v: self.v.mulk(c), lc: self.lc.map(|a| a.mulk(c)) } }
    #[inline(always)] pub fn pack(w: &[Kv]) -> Fv { let mut r = w[0].0.clone(); r.v = F([w[0].v(), w[1].v(), w[2].v()]);
        r.lc.ext(&w[1].0.lc, |a| F([0, a.0[0], 0])); r.lc.ext(&w[2].0.lc, |a| F([0, 0, a.0[0]])); r }
}
impl Kv {
    pub fn v(&self) -> u64 { self.0.v.0[0] }
    pub fn f(&self) -> &Fv { &self.0 }
    #[inline(always)] pub fn xor(&self, o: &Kv) -> Kv { Kv(self.0.add(&o.0)) }
    pub fn raw_acc(&mut self, o: &Kv) { self.0.acc(&o.0); } pub fn acc(&mut self, o: &Kv) { self.0.acc(&o.0); }
    pub fn scale(&self, c: u64) -> Kv { Kv(self.0.scalek(c)) }
    /// self += c * bit, for a value known to be 0 or 1
    #[inline(always)] pub fn acc_bit(&mut self, b: &Kv, c: u64) { self.0.v.0[0] ^= c & 0u64.wrapping_sub(b.v() & 1); self.0.lc.ext(&b.0.lc, |a| a.mulk(c)); }
}
pub enum In<'a> { New(u64), Wire(&'a Kv), Zero }
#[derive(Default, Clone, PartialEq)] pub struct Csr { pub ptr: Vec<u32>, pub ent: Vec<(u32, F)> }
impl Csr { fn push(&mut self, lc: &Lc) { assert!(lc.s().iter().all(|e| e.0 != !0), "region word is not wired to the glue"); let mut v = lc.s().to_vec(); v.sort_by_key(|e| e.0); let s = self.ent.len();
        for e in v { if self.ent.len() > s && self.ent.last().unwrap().0 == e.0 { self.ent.last_mut().unwrap().1 += e.1; } else { self.ent.push(e); } }
        let mut k = s; for i in s..self.ent.len() { if !self.ent[i].1.is_zero() { self.ent[k] = self.ent[i]; k += 1; } } self.ent.truncate(k);
        self.ptr.push(k as u32); }
    pub fn row(&self, n: usize) -> &[(u32, F)] { &self.ent[if n == 0 { 0 } else { self.ptr[n - 1] as usize }..self.ptr[n] as usize] } }
/// Glue matrices by slot: 4l + (a, b, c, L) for plain lane l; S_DC, S_DA + i, S_DB + i for the dot lane (sum_i a_i b_i = c).
/// Row r of rep stands for the 2^kb rows r*2^kb + copy; its columns in blocks >= tb are shifted by copy. Rows of top follow from base.
pub const NS: usize = 32; pub const S_DC: usize = 8; pub const S_DA: usize = 16; pub const S_DB: usize = 24;
#[derive(Clone)] pub struct Circuit { pub sh: Shape, pub kb: usize, pub tb: usize, pub rep: Vec<Csr>, pub top: Vec<Csr>, pub vk: Dg, pub id: u64, pub cache: crate::fast::Cache, pub kdf: Kdf, pub reg: Option<Arc<Region>> }
/// Key material of a proof's own hashes; public word 6 is the level or rank, and the number is that of the registry.
/// Level: one tag word with a level below 16. Words: the words [registry, shape, rank]. Tagged: one tag word with registry (not for folds), shape and rank, then the initial state.
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub enum Kdf { #[default] Level, Words(u64), Tagged(u64) }
impl Kdf { pub fn ranks(&self) -> u64 { if *self == Kdf::Level { 16 } else { 1 << 16 } } }
impl Circuit { pub fn empty(sh: &Shape) -> Circuit { Circuit { sh: sh.clone(), kb: 0, tb: 0, rep: vec![Csr::default(); NS], top: vec![Csr::default(); NS], vk: [0; 4], id: 0, cache: Default::default(), kdf: Kdf::Level, reg: None } }
    pub fn base(&self, s: usize) -> usize { self.rep[s].ptr.len() << self.kb } pub fn nnz(&self) -> usize { self.rep.iter().chain(&self.top).map(|m| m.ent.len()).sum() } }
/// ab[l] = rows of plain lane l; the last entry holds 8 pairs per dot row
pub struct Witness { pub w: Vec<u64>, pub ab: Vec<Vec<(F, F)>>, pub used: usize, pub x: [u64; 8], pub ok: bool, /** factors of the region's rows */ pub rab: Vec<(u64, u64)> }
#[derive(Default, Clone, Debug)] pub struct Count { pub hash: usize, pub mul: usize, pub dot: usize, pub lin: usize, pub aux: usize, pub alu: usize, /** proof length in words */ pub read: usize }
/// Allocation state of one region: slots lo..hi, block = slot * step + off.
#[derive(Default)] struct St { step: usize, off: usize, a0: usize, a1: usize, hi: usize, next: usize, aux: (usize, usize), aux2: (usize, usize), alu: usize, free: Vec<u32>, pend: Vec<Kv>, ab: Vec<Vec<(F, F)>>, m: Vec<Csr>, mul: usize, lin: usize }
impl St { fn new(lo: usize, hi: usize, step: usize, off: usize, ln: usize, ax: usize) -> St { St { step, off, hi, next: lo, aux: (lo, ax), aux2: (hi, 2), alu: lo, ab: vec![vec![]; ln + 1], m: vec![Csr::default(); NS], ..Default::default() } } }
/// A hash call computed ahead (key, message, tweak, output); used only if the inputs match.
#[derive(Clone, Copy, Default)] pub struct Pre { pub x: [u64; 12], pub t: u64, pub lf: u64, pub o: Dg }
#[inline(always)] fn pf<T>(v: &[T], i: usize) { unsafe { crate::arch::_mm_prefetch::<{ crate::arch::_MM_HINT_ET0 }>(v.as_ptr().wrapping_add(i) as *const i8) } }
pub struct Cx { pub mode: Mode, sh: Shape, w: Vec<u64>, st: usize, nw: usize, cp: bool, pub pre: Vec<Pre>, pub pi: usize, s: St, par: Vec<St>, tb: usize, top: usize, set: u8, reg: Option<Arc<Region>>, rab: Vec<(u64, u64)>, /** the region's words */ pub rw: Vec<u64>, pub id: u64, pub ok: bool, pub n: Count, /** test hooks: shift of the hint v1; the claim before the final vector */ pub hint: F, pub mark: F, /** shifts of v2, v3 and v4 */ pub hint2: F, pub hint3: F, pub hint4: F, /** shift v3 (1) or v4 (2) by one, and v1 so that the claim stays */ pub trade: u8, /** verify_in keeps the tables that folding needs */ pub folding: bool, /** test hook: the verifier leaves out the claim of X1 (1) or the whole product lane's claim (2) */ pub dropped: u8, /** width of a comparison in wide shapes */ pub wide_bits: u32 }
impl Cx {
    pub fn native() -> Cx { Cx::new(Mode::Native, &Shape { nb: 0, rows: 0, lanes: 1, zk: false, ns: 0, bin: 1, nfin: 0, dom: 0, pin: None, block: &BLAKE3, half: false, lv: vec![Level { k: 5, d: 0, t: 0, g: 0 }] }) }
    pub fn new(mode: Mode, sh: &Shape) -> Cx { Cx::with(mode, sh, sh.wide().then(Vec::new)) }
    /// Witness mode storing only words J_IO.. of each block (stride words - J_IO): blocks below tb in order, then copy by copy; ab holds the lanes of each copy, then of the rest.
    /// buf: empty, or the words of an earlier run of the same circuit (every used word is rewritten).
    pub fn compact(sh: &Shape, buf: Vec<u64>) -> Cx { Cx::with(Mode::Witness, sh, Some(buf)) }
    fn with(mode: Mode, sh: &Shape, buf: Option<Vec<u64>>) -> Cx { let cp = buf.is_some(); let st = if cp { sh.words() - J_IO } else { sh.stride() }; let zb = sh.zb();
        let mut c = Cx { mode, sh: sh.clone(), w: vec![], st, nw: sh.words(), cp, pre: vec![], pi: 0, s: St::new(zb, sh.cap(), 1, 0, sh.lanes, sh.aux()), par: vec![], tb: 0, top: zb + 1, set: 1, reg: None, rab: vec![], rw: vec![], id: 0, ok: true, n: Count::default(), hint: F::ZERO, mark: F::ZERO, hint2: F::ZERO, hint3: F::ZERO, hint4: F::ZERO, trade: 0, folding: false, dropped: 0, wide_bits: 4 }; c.s.next += 1;
        if mode != Mode::Native { sh.check(); assert!(!cp || *sh.block == BLAKE3); c.w = match buf { Some(b) if !b.is_empty() => b, _ => vec![0; if cp { st * sh.cap() } else { st << sh.nb }] }; (c.s.a0, c.s.a1) = (0usize.wrapping_sub(J_IO * cp as usize), st); let o = c.at(zb, sh.block.public); c.w[o] = 1; } c }
    #[inline(always)] fn at(&self, slot: usize, j: usize) -> usize { (slot * self.s.a1 + j).wrapping_add(self.s.a0) }
    /// Keep blocks below tb for ordinary use and split the rest among k (a power of two) copies that must run identical gadget code.
    pub fn parallel(&mut self, tb: usize, k: usize) { assert!(k.is_power_of_two() && self.par.is_empty() && self.reg.is_none()); self.tb = (tb + k - 1) / k * k; assert!(self.top <= self.tb && self.tb > self.sh.zb()); self.s.hi = self.tb; self.s.aux2.0 = self.tb;
        self.par = (0..k).map(|c| St::new(self.tb / k, self.sh.cap() / k, k, c, self.sh.lanes, self.sh.aux())).collect(); let (st, lo, n) = (self.st, self.tb / k, (self.sh.cap() - self.tb) / k);
        for (c, p) in self.par.iter_mut().enumerate() { (p.a0, p.a1) = if self.cp { (((self.tb + c * n - lo) * st).wrapping_sub(J_IO), st) } else { (c * st, k * st) }; if self.mode == Mode::Witness { for a in &mut p.ab { a.reserve(6 * n); } } } }
    /// Set the region's blocks aside. Call first: ordinary blocks start after the region. Word 0 is wired to all ones.
    pub fn reserve(&mut self, r: &Arc<Region>) {
        let placed = r.rpos.len() == r.rows.len() && r.pos.len() == r.io.len() && r.x.as_ref().map_or(true, |x| x.placed == x.rows.len());
        assert!(placed && self.reg.is_none() && (self.mode != Mode::Setup || r.digest() == r.dg), "region changed after place");
        let (sh, end, e) = (&self.sh, r.base + r.nblk, r.x.as_ref().map_or(6, |x| x.e()));
        if self.mode != Mode::Native {
            assert!(!sh.wide() && r.base == sh.zb() + 1 && end < sh.cap() && (6..=sh.nb).contains(&r.s) && (6..=20).contains(&e) && r.pos.iter().chain(&r.unused).all(|p| (*p as usize & 255) < sh.words()));
            assert!(self.par.is_empty() && self.n.hash + self.n.aux + self.n.alu == 0, "the region comes first");
            assert!(!sh.zk || 2 * (2 * sh.nb + sh.lanes + sh.k0()) + sh.lv[0].t <= 121 && (r.x.is_none() || sh.k0() == 6 && sh.rows >= 48), "the pads do not fit");
            if sh.zk && r.x.is_some() { let (mut p, last) = (crate::verify::PadPos(crate::verify::P_STAR), crate::product::wpad(49 + 11 * e + 2 * e.saturating_sub(sh.ng())).1);
                assert!((0..4 * sh.nb + 2 * sh.lanes + 2 * sh.k0() + 39).map(|_| p.next()).skip(4 * sh.nb + 2 * sh.lanes + 38).all(|q| q < 64 || q > last), "a late G-pad among the W-pads"); }
            (self.s.next, self.s.aux, self.s.alu, self.s.free, self.top) = (end, (end, sh.aux()), end, r.unused.clone(), end); }
        self.reg = Some(r.clone()); self.rw = vec![0; r.io.len()]; self.rw[0] = !0; let (o, f) = (self.wire(0), self.ck(!0)); self.eqk(&o, &f); }
    pub fn reserved(&self) -> bool { self.reg.is_some() }
    /// Region word i as a glue wire, with the value that rw holds now.
    pub fn wire(&mut self, i: usize) -> Kv { let r = self.reg.as_ref().unwrap(); assert!(r.io[i], "region word is not wired to the glue"); let p = r.pos[i] as usize; self.var(p >> 8, p & 255, self.rw[i]) }
    /// Compute the derived words from the inputs in rw, and test the rows. In witness mode the prover tests the product rows.
    pub fn run_region(&mut self) { let r = self.reg.clone().unwrap(); let (ab, ok) = r.run(&mut self.rw);
        self.ok &= ok && (self.mode != Mode::Native || r.x.as_ref().map_or(true, |x| x.ok(&self.rw)));
        if self.mode != Mode::Native { self.rab = vec![(0, 0); RW * r.nblk]; for (x, q) in ab.iter().zip(&r.rpos) { self.rab[*q as usize] = *x; }
            for (x, q) in self.rw.iter().zip(&r.pos) { self.w[(*q as usize >> 8) * self.st + (*q as usize & 255)] = *x; } } }
    /// All of it at once: w holds the input words; returns the wires by index.
    pub fn region(&mut self, r: &Arc<Region>, w: &[u64]) -> Vec<Kv> { if self.reg.is_none() { self.reserve(r); } self.ok &= w[0] == !0; self.rw.copy_from_slice(w); self.run_region();
        (0..w.len()).map(|i| if r.io[i] { self.wire(i) } else { Kv(Fv { v: F::ZERO, lc: if self.mode == Mode::Setup { Lc::one(!0, F::ONE) } else { Lc(None) } }) }).collect() }
    /// Run f in copy i; usize::MAX names the blocks outside the copies.
    pub fn copy<T>(&mut self, i: usize, f: impl FnOnce(&mut Cx) -> T) -> T { if self.par.is_empty() || i == usize::MAX { self.mark(); let r = f(self); self.mark(); return r; }
        std::mem::swap(&mut self.s, &mut self.par[i]); self.mark(); let r = f(self); std::mem::swap(&mut self.s, &mut self.par[i]); self.mark(); r }
    /// Records the next blocks for hash calls and adders (export.rs).
    #[inline(always)] pub fn mark(&self) { if self.mode == Mode::Setup { crate::export::mark([self.s.next, self.s.alu].map(|b| (b * self.s.step + self.s.off) as u32)); } }
    #[inline(always)] fn var(&mut self, slot: usize, j: usize, v: u64) -> Kv { let blk = slot * self.s.step + self.s.off; if self.mode != Mode::Native { let i = self.at(slot, j); self.w[i] = v; self.top = self.top.max(blk + 1); if self.mode == Mode::Setup { ORDER.with_borrow_mut(|o| if let Some(o) = o { o.push((blk * 256 + j) as u32) }); } }
        Kv(Fv { v: F::k(v), lc: if self.mode == Mode::Setup { Lc::one((blk * 256 + j) as u32, F::ONE) } else { Lc(None) } }) }
    #[inline(always)] pub fn cf(&self, c: F) -> Fv { Fv { v: c, lc: if self.mode == Mode::Setup && !c.is_zero() { Lc::one(self.sh.one(), c) } else { Lc(None) } } }
    #[inline(always)] pub fn ck(&self, c: u64) -> Kv { Kv(self.cf(F::k(c))) }
    pub fn cd(&self, d: &Dg) -> Dv { std::array::from_fn(|i| self.ck(d[i])) }
    pub fn not(&self, a: &Fv) -> Fv { a.add(&self.cf(F::ONE)) }
    /// Digest of the input, output and auxiliary words written so far (witness mode).
    pub fn witness_digest(&self) -> Dg { let mut h = blake3::Hasher::new(); if self.cp { h.update(by(&self.w)); } else { let v: Vec<u64> = self.w.chunks(self.st.max(1)).take(self.top).flat_map(|b| b[self.sh.io()..].iter().copied()).collect(); h.update(by(&v)); } h.update(by(&self.rw));
        unsafe { std::mem::transmute(*h.finalize().as_bytes()) } }
    /// The same words, for a shape that is not wide.
    pub fn witness_words(&self) -> Vec<u64> { assert!(!self.cp); self.w.chunks(self.st.max(1)).take(self.top).flat_map(|b| &b[self.sh.io()..]).chain(&self.rw).copied().collect() }
    pub fn shape(&self) -> &Shape { &self.sh }
    /// Blocks taken outside the copies and in one copy: (hash calls, last block with auxiliary words).
    pub fn usage(&self) -> [(usize, usize); 2] { [(self.s.next, self.s.aux.0 + 1), self.par.first().map_or((0, 0), |p| (p.next - self.tb / p.step, p.aux.0 + 1 - self.tb / p.step))] }
    /// Public word i in 1..8.
    pub fn public(&mut self, i: usize, v: &Kv) { assert!(i < 8 && self.set >> i & 1 == 0); self.set |= 1 << i; let p = self.var(self.sh.zb(), self.sh.block.public + i, v.v()); self.eqk(&p, v); }
    /// A fresh unconstrained word.
    #[inline(always)] pub fn word(&mut self, v: u64) -> Kv { let k = self.alloc(v); self.fresh(k) }
    #[inline(always)] fn fresh(&self, k: Kv) -> Kv { if self.mode == Mode::Setup { FRESH.with_borrow_mut(|o| if let Some(o) = o { o.push(k.0.lc()[0].0) }); } k }
    #[inline(always)] fn alloc(&mut self, v: u64) -> Kv { self.n.aux += 1;
        if self.mode == Mode::Native { return self.ck(v); }
        let s = &mut self.s; if let Some(i) = s.free.pop() { return self.var(i as usize >> 8, i as usize & 255, v); }
        if s.aux.1 >= self.nw { s.aux = (s.aux.0 + 1, self.sh.aux()); }
        if s.aux.0 < s.hi && s.aux.1 < self.nw { s.aux.1 += 1; let a = s.aux; return self.var(a.0, a.1 - 1, v); }
        if s.aux2.1 == 2 { assert!(s.aux2.0 > s.alu && !self.sh.wide(), "out of auxiliary words"); s.aux2 = (s.aux2.0 - 1, 0); }
        s.aux2.1 += 1; let a = s.aux2; self.var(a.0, self.sh.block.adder + a.1 - 1, v) }
    #[inline(always)] pub fn elem(&mut self, v: F) -> Fv { if self.mode == Mode::Native { self.n.aux += 3; return Fv { v, lc: Lc(None) }; } let s = &self.s;
        if self.mode == Mode::Witness && s.free.is_empty() && s.aux.1 + 3 <= self.nw && s.aux.0 < s.hi { self.top = self.top.max(s.aux.0 * s.step + s.off + 1); let i = self.at(s.aux.0, s.aux.1); self.s.aux.1 += 3; self.n.aux += 3; pf(&self.w, i + 2 * self.s.a1); self.w[i..i + 3].copy_from_slice(&v.0); return Fv { v, lc: Lc(None) }; } self.elem3(v) }
    fn elem3(&mut self, v: F) -> Fv { let n = self.s.free.len(); if self.mode == Mode::Witness && n >= 3 { for k in 0..3 { let i = self.s.free[n - 1 - k] as usize; let i = self.at(i >> 8, i & 255); self.w[i] = v.0[k]; } self.s.free.truncate(n - 3); self.n.aux += 3; return Fv { v, lc: Lc(None) }; }
        let w = [self.word(v.0[0]), self.word(v.0[1]), self.word(v.0[2])]; Fv::pack(&w) }
    pub fn digest(&mut self, d: &Dg) -> Dv { std::array::from_fn(|i| self.word(d[i])) }
    /// a * b = c
    pub fn enforce(&mut self, a: &Fv, b: &Fv, c: &Fv) { self.ok &= a.v * b.v == c.v; self.rec(a, b, c); }
    #[inline(always)] fn rec(&mut self, a: &Fv, b: &Fv, c: &Fv) { self.n.mul += 1; if self.mode == Mode::Native { return; } let l = self.s.mul & (self.sh.lanes - 1); self.s.mul += 1; let u = &mut self.s.ab[l]; pf(u, u.len() + 24); u.push((a.v, b.v));
        if self.mode == Mode::Setup { for (k, x) in [a, b, c].iter().enumerate() { self.s.m[4 * l + k].push(&x.lc); } } }
    /// c + sum of products, one gate and one fresh element per 8 products
    pub fn dot<'a>(&mut self, p: impl IntoIterator<Item = (&'a Fv, &'a Fv)>, c: &Fv) -> Fv { let mut p = p.into_iter().fuse(); let mut c = c.clone();
        while let Some(f) = p.next() { let (mut g, mut n) = ([f; 8], 1); while n < 8 { let Some(x) = p.next() else { break }; g[n] = x; n += 1; } let g = &g[..n]; if g.len() == 1 { return self.mul_add(g[0].0, g[0].1, &c); } let mut s = Wide::zero(); for (a, b) in g { s.acc(a.v.wide(&b.v)); } let o = self.elem(s.red() + c.v); self.recd(g, &o.add(&c)); c = o; } c }
    #[inline(always)] fn recd(&mut self, g: &[(&Fv, &Fv)], c: &Fv) { self.n.dot += 1;
            if self.mode != Mode::Native { let l = self.sh.lanes; for i in 0..8 { pf(&self.s.ab[l], self.s.ab[l].len() + 24 + i); } self.s.ab[l].extend((0..8).map(|i| g.get(i).map_or((F::ZERO, F::ZERO), |x| (x.0.v, x.1.v)))); }
            if self.mode == Mode::Setup { self.s.m[S_DC].push(&c.lc); for i in 0..8 { let z = Lc(None); self.s.m[S_DA + i].push(g.get(i).map_or(&z, |x| &x.0.lc)); self.s.m[S_DB + i].push(g.get(i).map_or(&z, |x| &x.1.lc)); } }
            }
    /// sum of up to 8 products = c
    pub fn dot_eq(&mut self, g: &[(&Fv, &Fv)], c: &Fv) { self.dot_is(g, c) }
    pub fn dot_is(&mut self, g: &[(&Fv, &Fv)], c: &Fv) { assert!(g.len() <= 8); self.ok &= g.iter().fold(F::ZERO, |s, x| s + x.0.v * x.1.v) == c.v; self.recd(g, c); }
    /// The 64-byte output block of one compression on wired words.
    pub fn xofl(&mut self, t: &Kv, lf: u64, w: &[Kv]) -> Vec<Kv> { let blk = self.take(&BLAKE3);
        for i in 0..12 { self.inp(blk, if i < 4 { J_K + i } else { J_M + i - 4 }, &In::Wire(&w[i])); } self.inp(blk, J_T, &In::Wire(t)); let ctl = self.ck(lf | if self.sh.wide() { 1 } else { 129 } << CTL); let hi = if self.sh.wide() { self.s.free.extend((0..4).map(|w| (blk * 256 + J_CUR + w) as u32)); crate::wide::J_HI } else { J_CUR }; self.inp(blk, J_LF, &In::Wire(&ctl));
        let o = compress64(&std::array::from_fn(|i| w[i].v()), &std::array::from_fn(|i| w[4 + i].v()), t.v(), lf); (0..8).map(|i| self.var(blk, [J_OUT, hi][i / 4] + i % 4, o[i / 4][i % 4])).collect() }
    #[inline(always)] pub fn mul(&mut self, a: &Fv, b: &Fv) -> Fv { let c = self.elem(a.v * b.v); self.rec(a, b, &c); c }
    /// a * b + c as a fresh element
    #[inline(always)] pub fn mul_add(&mut self, a: &Fv, b: &Fv, c: &Fv) -> Fv { let o = self.elem(a.v * b.v + c.v); let t = o.add(c); self.rec(a, b, &t); o }
    pub fn mulk(&mut self, a: &Kv, b: &Kv) -> Kv { let c = self.word(kmul(a.v(), b.v())); self.rec(&a.0, &b.0, &c.0); c }
    /// a / b; unsatisfiable when b = 0 and a != 0
    pub fn div(&mut self, a: &Fv, b: &Fv) -> Fv { let q = self.elem(a.v * b.v.inv()); self.enforce(&q, b, a); q }
    /// a / b with the quotient supplied
    pub fn div_by(&mut self, a: &Fv, b: &Fv, q: F) -> Fv { let q = self.elem(q); self.enforce(&q, b, a); q }
    pub fn zero(&mut self, a: &Fv) { self.ok &= a.v.is_zero(); self.n.lin += 1; if self.mode == Mode::Setup { self.s.m[4 * (self.s.lin % self.sh.lanes) + 3].push(&a.lc); self.s.lin += 1; } }
    pub fn eq(&mut self, a: &Fv, b: &Fv) { self.zero(&a.add(b)); }
    #[inline(always)] pub fn eqk(&mut self, a: &Kv, b: &Kv) { self.ok &= a.v() == b.v(); if self.mode != Mode::Setup { return; }
        self.s.pend.push(a.xor(b)); if self.s.pend.len() == 3 { let p = Fv::pack(&self.s.pend); self.s.pend.clear(); self.zero(&p); } }
    pub fn eqd(&mut self, a: &Dv, b: &Dv) { for i in 0..4 { self.eqk(&a[i], &b[i]); } }
    #[inline(always)] pub fn bit(&mut self, v: bool) -> Kv { let b = self.word(v as u64); self.rec(&b.0, &b.0, &b.0); b }
    /// Bits lo..hi of a word whose other bits are forced to zero.
    pub fn bits(&mut self, w: &Kv, lo: u32, hi: u32) -> Vec<Kv> { let mut s = Kv::default();
        let b: Vec<Kv> = (lo..hi).map(|i| { let b = self.bit(w.v() >> i & 1 == 1); s.acc_bit(&b, 1 << i); b }).collect(); self.eqk(&s, w); b }
    /// if b { y } else { x }, b a bit
    pub fn selk(&mut self, b: &Kv, x: &Kv, y: &Kv) -> Kv { self.mulk(b, &x.xor(y)).xor(x) }
    #[inline(always)] fn inp(&mut self, blk: usize, j: usize, i: &In) -> Kv { match i { In::New(v) => { let k = self.var(blk, j, *v); self.fresh(k) }
        In::Wire(k) => { let p = self.var(blk, j, k.v()); self.eqk(&p, k); p } In::Zero => { let p = self.var(blk, j, 0); self.eqk(&p, &Kv::default()); p } } }
    /// The next block, which must be of the given kind.
    #[inline(always)] pub fn take(&mut self, kind: &Kind) -> usize { self.n.hash += 1; let blk = self.s.next; if self.mode != Mode::Native { self.s.next += 1; assert!(blk < self.s.hi, "out of blocks"); assert!(kind.io == self.sh.io(), "not this table's block"); } blk }
    /// Word j of a block from take: fresh, or equal to a wire or to zero.
    pub fn put(&mut self, blk: usize, j: usize, i: &In) -> Kv { self.inp(blk, j, i) }
    /// One compression with inputs (key 4 words, message 8 words). With sel = (cur, e), input words 2h, 2h+1 equal cur[2h % 4..] for each set bit h < 6 of e.
    pub fn compress(&mut self, t: &Kv, lf: &Kv, inp: &[In; 12], sel: Option<(&Dv, Kv)>) -> ([Kv; 12], Dv) {
        let blk = self.take(&BLAKE3);
        if self.mode != Mode::Setup { let x: [u64; 12] = std::array::from_fn(|i| match &inp[i] { In::New(v) => *v, In::Wire(k) => k.v(), In::Zero => 0 }); let o = match self.pre.get(self.pi) { Some(p) if (0..12).fold((p.t ^ t.v()) | (lf.v() ^ p.lf), |s, i| s | p.x[i] ^ x[i]) == 0 => { self.pi += 1; p.o } _ => compress(x[..4].try_into().unwrap(), x[4..].try_into().unwrap(), t.v(), lf.v()) };
            self.ok &= lf.v() & !0xff_0000_00ff == 0; if let Some((cur, e)) = &sel { self.ok &= e.v() < 64; for i in 0..12 { self.ok &= e.v() >> (i / 2) & 1 == 0 || x[i] == cur[i % 4].v(); } }
            if self.mode == Mode::Witness { self.top = self.top.max(blk * self.s.step + self.s.off + 1); let i = self.at(blk, J_T); for k in 0..4 { pf(&self.w, i + 3 * self.s.a1 + 7 * k); } let z = &mut self.w[i..i + 22]; z[10..14].copy_from_slice(&x[..4]); z[2..10].copy_from_slice(&x[4..]); z[0] = t.v(); z[1] = lf.v() ^ 1 << CTL; z[18..].copy_from_slice(&o);
                if let Some((cur, e)) = &sel { z[1] ^= kmul(e.v(), 2 << CTL); for w in 0..4 { z[14 + w] = cur[w].v(); } } else { self.s.free.extend((0..4).map(|w| (blk * 256 + J_CUR + w) as u32)); } }
            let k = |v: u64| Kv(Fv { v: F::k(v), lc: Lc(None) }); return (x.map(k), o.map(k)); }
        let iv: [Kv; 12] = std::array::from_fn(|i| self.inp(blk, if i < 4 { J_K + i } else { J_M + i - 4 }, &inp[i]));
        self.inp(blk, J_T, &In::Wire(t));
        let mut ctl = lf.xor(&self.ck(1 << CTL)); // the caller keeps lf inside 0xff_0000_00ff
        if let Some((cur, e)) = sel { self.ok &= e.v() < 64; ctl = ctl.xor(&e.scale(2 << CTL)); for w in 0..4 { self.inp(blk, J_CUR + w, &In::Wire(&cur[w])); }
            for i in 0..12 { self.ok &= e.v() >> (i / 2) & 1 == 0 || iv[i].v() == cur[i % 4].v(); } }
        else if self.mode != Mode::Native { for w in 0..4 { self.s.free.push((blk * 256 + J_CUR + w) as u32); } }
        self.inp(blk, J_LF, &In::Wire(&ctl));
        self.ok &= lf.v() & !0xff_0000_00ff == 0;
        let o = compress(&std::array::from_fn(|i| iv[i].v()), &std::array::from_fn(|i| iv[4 + i].v()), t.v(), lf.v());
        let out = std::array::from_fn(|w| self.var(blk, J_OUT + w, o[w])); (iv, out) }
    pub fn h(&mut self, t: &Kv, inp: &[In; 12]) -> ([Kv; 12], Dv) { let lf = self.ck(LF); self.compress(t, &lf, inp, None) }
    /// h_t of up to 12 wired words, zero padded
    pub fn hw(&mut self, t: u64, w: &[Kv]) -> Dv { let t = self.ck(t); self.h(&t, &std::array::from_fn(|i| if i < w.len() { In::Wire(&w[i]) } else { In::Zero })).1 }
    /// Ternary node: cur sits at position e1 + 2 e2 (e1, e2 bits, not both 1), the siblings fill the other two in order.
    pub fn node(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> Dv { self.node_iv(t, cur, e1, e2, s).1 }
    pub fn node_iv(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> ([Kv; 12], Dv) { let p = (e1.v() + 2 * e2.v()) as usize; let lf = self.ck(LF);
        let inp = std::array::from_fn(|i| In::New(if i / 4 == p { cur[i % 4].v() } else { s[i / 4 - (i / 4 > p) as usize][i % 4] }));
        let mut e = self.ck(3); e.acc_bit(e1, 15); e.acc_bit(e2, 51); self.compress(t, &lf, &inp, Some((cur, e))) }
    /// 128-bit children collide at 2^64: only for trees with their own target-collision argument.
    /// 4-ary node over 128-bit children in the message, position b0 + 2 b1 (bits); m holds all four children, key is wired or fresh.
    pub fn node4(&mut self, t: &Kv, key: [In; 4], cur: &[Kv; 2], b0: &Kv, b1: &Kv, m: &[u64; 8]) -> ([Kv; 12], Dv) { let (lf, p) = (self.ck(LF), self.mulk(b0, b1)); let mut k = key.into_iter();
        let mut e = self.ck(4); e.acc_bit(b0, 12); e.acc_bit(b1, 20); e.acc_bit(&p, 60);
        self.compress(t, &lf, &std::array::from_fn(|i| k.next().unwrap_or_else(|| In::New(m[i - 4]))), Some((&std::array::from_fn(|i| cur[i % 2].clone()), e))) }
    pub fn kx(&self, k: &Dv, i: usize) -> Dv { let c = cls(i); std::array::from_fn(|j| k[j].xor(&self.ck(c[j]))) }
    /// parent nodes over chunk values
    pub fn parents(&mut self, k: &Dv, cv: &[Dv], root: bool) -> Dv { if cv.len() == 1 { return cv[0].clone(); } let h = cv.len().next_power_of_two() / 2; let (a, b) = (self.parents(k, &cv[..h], false), self.parents(k, &cv[h..], false)); let lf = self.ck(64 | (20 | 8 * root as u64) << 32);
        self.compress(&Kv::default(), &lf, &std::array::from_fn(|i| In::Wire([k, &a, &b][i / 4].get(i % 4).unwrap())), None).1 }
    /// keyed_hash of any length
    pub fn kh(&mut self, k: &Dv, v: Vec<In>) -> (Vec<Kv>, Dv) { let n = v.len(); let mut it = v.into_iter(); let (mut s, mut o, mut cv) = (k.clone(), vec![], vec![]); let nb = n.max(1).div_ceil(8);
        for i in 0..nb { let (t, l, q) = (self.ck(i as u64 / 16), self.ck(lfk(i, n)), s.clone()); let r = self.compress(&t, &l, &std::array::from_fn(|j| if j < 4 { In::Wire(&q[j]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } }), None); o.extend_from_slice(&r.0[4..]); s = r.1; if i % 16 == 15 || i + 1 == nb { cv.push(std::mem::replace(&mut s, k.clone())); } }
        o.truncate(n); (o, self.parents(k, &cv, true)) }
    /// Binary node under the key k; b is the position bit.
    pub fn node2k(&mut self, t: &Kv, k: &Dv, cur: &Dv, b: &Kv, s: &Dg) -> Dv { self.node2l(t, LF, k, cur, b, s) }
    pub fn node2l(&mut self, t: &Kv, lf: u64, k: &Dv, cur: &Dv, b: &Kv, s: &Dg) -> Dv { let (lf, mut e) = (self.ck(lf), self.ck(12)); e.acc_bit(b, 60);
        let inp = std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(if i as u64 / 4 == 1 + b.v() { cur[i % 4].v() } else { s[i % 4] }) }); self.compress(t, &lf, &inp, Some((cur, e))).1 }
    /// (x + y + cin mod 2^64, carry out, x & y); cin must be a bit.
    pub fn alu(&mut self, x: &Kv, y: &Kv, cin: &Kv) -> (Kv, Kv, Kv) { self.n.alu += 1; assert!(!self.sh.wide()); let blk = self.s.alu;
        if self.mode != Mode::Native { self.s.alu += 1; assert!(blk < self.s.aux2.0, "out of adders"); }
        let at = |j: usize| j - J_X + self.sh.block.adder; let [jx, jy, jc, jo, ja] = [J_X, J_Y, J_C, J_CO, J_AND].map(at); let xx = self.inp(blk, jx, &In::Wire(x)); let yy = self.inp(blk, jy, &In::Wire(y));
        let cb = kmul(cin.v(), 2) >> 1 & 1; let s = x.v() as u128 + y.v() as u128 + cb as u128;
        let c = self.var(blk, jc, s as u64 ^ x.v() ^ y.v()); let co = self.var(blk, jo, (s >> 64) as u64 | cb << 1).xor(&cin.scale(2)); self.rec(&co.0, &co.0, &co.0); let an = self.var(blk, ja, x.v() & y.v());
        (xx.xor(&yy).xor(&c), co, an) }
    /// bit [x < y] for little-endian multi-word integers
    pub fn less(&mut self, x: &[Kv], y: &[Kv]) -> Kv { if self.sh.wide() { assert!(x.len() == 1); let n = self.wide_bits; let (a, b) = (self.bits(&x[0], 0, n), self.bits(&y[0], 0, n)); let mut l = Kv::default(); for i in 0..n as usize { l = self.selk(&a[i].xor(&b[i]), &l, &b[i]); } return l; } // no adder: both below 2^wide_bits
        let mut c = self.ck(1); let f = self.ck(!0);
        for i in 0..x.len() { c = self.alu(&x[i], &y[i].xor(&f), &c).1; } c.xor(&self.ck(1)) }
    /// Publish x in words 1..4, equal to inner unless h(s) = tau, and zero in words 5..7 (simulation branch; honest provers pass any s; use tau = 0).
    pub fn publish_or_preimage(&mut self, x: &Dg, inner: &Dv, s: [u64; 12], tau: &Dg) { let t = self.ck(tweak(T_APP + 7, 15, 0, 0)); let hs = self.h(&t, &s.map(In::New)).1; let (x, tau) = (self.digest(x), self.cd(tau));
        let sim = self.bit((0..4).any(|i| x[i].v() != inner[i].v())); let real = self.not(sim.f()); let z = Fv::default();
        for (p, q, g) in [(&x, inner, &real), (&hs, &tau, sim.f())] { let d: Vec<Kv> = (0..4).map(|i| p[i].xor(&q[i])).collect(); self.enforce(g, &Fv::pack(&d), &z); self.enforce(g, d[3].f(), &z); }
        for i in 0..7 { self.public(1 + i, x.get(i).unwrap_or(&Kv::default())); } }
    pub fn finish(mut self) -> (Witness, Option<Circuit>) { assert!(self.reg.is_none() || self.mode == Mode::Native || !self.rab.is_empty(), "the region has not run"); let fl = |c: &mut Cx| while !c.s.pend.is_empty() { c.eqk(&Kv::default(), &Kv::default()); };
        for i in 1..8 { if self.set >> i & 1 == 0 { let v = self.ck(if i == 5 { self.id } else { 0 }); self.public(i, &v); } } // unset public words: the id in word 5, else zero
        fl(&mut self); let k = self.par.len(); for i in 0..k { self.copy(i, fl); } let ln = self.sh.lanes;
        let ab: Vec<Vec<(F, F)>> = if self.cp && self.mode == Mode::Witness { self.par.iter_mut().chain([&mut self.s]).flat_map(|p| std::mem::take(&mut p.ab)).collect() } else { (0..=ln).map(|l| { let u = if l == ln { 8 } else { 1 }; let mut v = Vec::with_capacity(self.par.iter().chain([&self.s]).map(|p| p.ab[l].len()).sum()); if k > 0 { for r in 0..self.par[0].ab[l].len() / u { for p in &self.par { v.extend(&p.ab[l][r * u..(r + 1) * u]); } } }
            v.extend(&self.s.ab[l]); assert!(v.len() <= u << self.sh.ng(), "out of glue rows {:?}", self.n); v }).collect() };
        let o = self.at(self.sh.zb(), self.sh.block.public); let x = std::array::from_fn(|i| self.w[o + i]);
        let c = (self.mode == Mode::Setup).then(|| { let mut c = Circuit::empty(&self.sh); c.id = self.id; c.top = std::mem::take(&mut self.s.m);
            if k > 0 { (c.kb, c.tb, c.rep) = (k.trailing_zeros() as usize, self.tb, self.par[0].m.clone());
                for (i, p) in self.par.iter_mut().enumerate() { for m in &mut p.m { for e in &mut m.ent { if e.0 as usize >> 8 >= c.tb { assert_eq!(e.0 as usize >> 8 & (k - 1), i); e.0 -= 256 * i as u32; } } } assert!(p.m == c.rep, "copies differ"); } }
            let mut v = self.sh.encode(); v.extend([c.kb as u64, c.tb as u64]); for s in 0..NS { assert!(c.base(s) + c.top[s].ptr.len() <= 1 << self.sh.ng(), "out of glue rows {:?}", self.n); }
            for m in c.rep.iter().chain(&c.top) { v.push(m.ptr.len() as u64); v.extend(m.ptr.iter().map(|&p| p as u64)); for e in &m.ent { v.push(e.0 as u64); v.extend(e.1 .0); } }
            if self.sh.wide() { v.extend(crate::wide::digest()); } let bm = (self.sh.block.mats)(); for k in 0..3 { v.extend(bm.ptr[k].iter().map(|&p| p as u64)); v.extend(bm.col[k].iter().map(|&p| p as u64)); }
            c.reg = self.reg.clone(); if let Some(r) = &c.reg { v.extend(r.dg); } let vk = plain(&v);
            c.vk = vk; c });
        (Witness { w: self.w, ab, used: self.top, x, ok: self.ok, rab: self.rab }, c) }
}
thread_local!(/** when set, setup records the columns in the order of allocation */ pub static ORDER: std::cell::RefCell<Option<Vec<u32>>> = const { std::cell::RefCell::new(None) });
thread_local!(/** likewise the columns that no wire fixes at allocation */ pub static FRESH: std::cell::RefCell<Option<Vec<u32>>> = const { std::cell::RefCell::new(None) });
