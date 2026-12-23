//! The ranked recursive step: a registry of circuits, objects, the step that verifies children and folds their claims, and Check.
//! It follows Section A.1 of notes/systems/hash-node-design.md; the sealed-cell and standard-parts designs use the same step.
pub mod fold;
use base::{chk, need, val, A::{N, W}, Dg, Z};
pub use fold::Format;
use fold::{Claim, Row, Second, Sel};
use prover::{circuit::*, fast::Pv, field::*, hash::{by, prg, T_ACC}, prove::*, region::Region, verify::*};
use std::{any::Any, collections::HashSet, sync::{Arc, Mutex, OnceLock}};

pub const IDS: usize = 256;

/// A child slot: the ids that it accepts, which share a shape and an accumulator format.
#[derive(Clone, Default, Debug)]
pub struct Slot { pub ids: Vec<usize>, /** least rank of the child */ pub least: u64, /** the child's rank, if the slot fixes it */ pub exact: Option<u64>,
    /** the fold absorbs a digest of the child's statement and of every element of its two matrix claims */ pub bind: bool }
impl Slot { pub fn of(ids: &[usize]) -> Slot { Slot { ids: ids.to_vec(), ..Default::default() } } }

/// The relation that a step runs on its children's roots. Its output is the step's root.
/// The witness is None in setup. The sequence of gates must not depend on the witness.
/// With several copies, roots[i] lives in copy i / slots, and work done under c.copy(i, ..) must be the same in every copy.
pub trait App: Send + Sync { fn run(&self, c: &mut Cx, roots: &[Dv], w: Option<&dyn Any>) -> Dv; }
impl<T: Fn(&mut Cx, &[Dv], Option<&dyn Any>) -> Dv + Send + Sync> App for T { fn run(&self, c: &mut Cx, roots: &[Dv], w: Option<&dyn Any>) -> Dv { self(c, roots, w) } }

/// One row of the registry's table.
#[derive(Clone)]
pub struct Entry { pub id: usize, pub name: &'static str, pub shape: Shape, pub band: (u64, u64),
    /** the slots of one copy */ pub slots: Vec<Slot>, /** a power of two */ pub copies: usize, /** blocks kept outside the copies */ pub shared: usize,
    /** id bits of the accumulator format; None for a circuit without accumulator, which has no children */ pub ib: Option<usize>,
    pub padded: bool, pub trapdoor: bool, pub app: Arc<dyn App>,
    /** reserved before the step starts; the application fills and runs it */ pub region: Option<Arc<Region>> }
impl Entry {
    /// A step with one slot per copy. A hiding shape gets the padded fold and the trapdoor branch.
    pub fn new(id: usize, name: &'static str, shape: &str, band: (u64, u64), ids: &[usize], copies: usize, ib: usize, app: impl App + 'static) -> Entry {
        let shape = Shape::parse(shape); let zk = shape.zk;
        Entry { id, name, shape, band, slots: if ids.is_empty() { vec![] } else { vec![Slot::of(ids)] }, copies, shared: 140 + 4 * copies, ib: Some(ib), padded: zk, trapdoor: zk, app: Arc::new(app), region: None }
    }
    pub fn shared(mut self, n: usize) -> Entry { self.shared = n; self }
    pub fn children(&self) -> usize { self.slots.len() * self.copies }
}

#[derive(Clone, Default, PartialEq, Debug)]
pub struct Object { pub id: usize, pub rank: u64, pub root: Dg, pub acc: Vec<u64>, pub proof: Vec<u64> }
impl Object {
    /// id (1 byte), rank (2), accumulator, proof. The root is not sent.
    pub fn encode(&self) -> Vec<u8> { [&[self.id as u8][..], &(self.rank as u16).to_le_bytes(), &base::bytes(&self.acc), &base::bytes(&self.proof)].concat() }
}

/// The prover's randomness (rule E8). A step for the rank table leaves tag empty, and reads the operating system's generator beside the session tag in session.
/// The other steps give the session tag as tag, which replaces the fresh bytes and those of the system. The default has a zero hedge key, for tests.
#[derive(Clone, Default)]
pub struct Coins { pub hedge: Dg, pub fresh: Dg, pub view: Dg, pub session: Dg, pub tag: Option<Dg>, /** xor every mask with bytes from the operating system */ pub tape: bool,
    /** another generator for the masks, from the step's seed */ pub stream: Option<fn(&Dg, usize) -> Vec<u64>> }

/// H2 (tag, fields, bytes) and F (key, tag, input, words) of the standard-parts design, whose provers draw from them alone (its A.11).
#[derive(Clone, Copy)] pub struct Hashes { pub h2: fn(&str, &[&[u8]], usize) -> Vec<u8>, pub f: fn(&[u8], &str, &[u8], usize) -> Vec<u64> }

/// Hooks for attacks: a dishonest prover's choices. force proves a witness that fails, and skips the output check.
#[derive(Clone, Default)]
pub struct Cheat { pub force: bool, pub pick: Option<Vec<u64>>, pub reg: Option<Dg>, pub pads: Option<Vec<u64>>, pub commitment: Option<Dg>, pub shift: Option<Dg>, pub masked: Option<Dg>, pub own_reg: Option<Dg>, pub sim: Option<u64>,
    pub root: Option<Dg>, pub preimage: [u64; 8], pub value: F, /** the second value solves the last equation */ pub solve: bool, /** see Cx::trade */ pub trade: Option<u8>, /** shift of each child's second hint */ pub hint: F, pub seed: Option<Dg>, pub circuit: Option<usize> }

#[derive(Clone, Copy, PartialEq)] pub enum System { Real, /** the stand-in: relations are checked outside the circuit and logged */ StandIn }
#[derive(Clone, Copy)] pub struct Params { pub kdf: Kdf, pub cyclic: bool, pub system: System, /** personalization of reg */ pub pers: &'static str }

pub struct Registry { pub p: Params, pub e: Vec<Option<Entry>>, pub c: Vec<Option<Circuit>>, pub format: Vec<Option<Format>>, pub reg: Dg,
    /** gates of each circuit; hash calls of its application alone */ pub n: Vec<(Count, usize)>, /** of each circuit's shape and matrices */ pub digest: Vec<Dg>, absent: Vec<usize>,
    zero: Mutex<Vec<(Format, F)>>, dense: Vec<OnceLock<Vec<u64>>>, log: Mutex<HashSet<Dg>>, /** benchmarks switch the prover's output check off */ pub output_check: std::sync::atomic::AtomicBool, pub hashes: Option<Hashes>, binary: OnceLock<Vec<u8>>,
    /** the tests of Check that were deleted at set-up; they are hashed into reg */ off: Vec<&'static str> }
/// The named tests of Check.
const CHECKS: [&str; 5] = ["check.length", "check.band", "check.proof", "check.decide", "check.decide.second"];

fn kh(c: &mut Cx, key: &'static str, a: &[base::A]) -> (Vec<Kv>, Dv) { let k = c.cd(&base::kdom(key)); c.kh(&k, base::ins(a)) }
fn at_most(c: &mut Cx, x: &Kv, y: &Kv) { let l = c.less(&[y.clone()], &[x.clone()]); c.eqk(&l, &Kv::default()); }
fn os_bytes(n: usize) -> Vec<u8> { let mut b = vec![0; n]; assert!(prover::os::random(&mut b)); b }
/// cSHAKE256
pub fn cshake(custom: &str, x: &[u8], n: usize) -> Vec<u8> { use tiny_keccak::Hasher; let mut h = tiny_keccak::CShake::v256(b"", custom.as_bytes()); h.update(x); let mut o = vec![0; n]; h.finalize(&mut o); o }
/// The build digest: a hash of the running program's file.
pub fn build() -> Dg { static B: OnceLock<Dg> = OnceLock::new(); *B.get_or_init(|| prover::hash::plain(&base::words(&prover::os::program()))) }
/// Proof length in words.
pub fn proof_len(sh: &Shape) -> usize { verifier(sh).read }
/// Gates of the verifier of a shape. The caches here hold no lock while they compute, since a thread that waits for parallel jobs may take up another call.
pub fn verifier(sh: &Shape) -> Count { static M: Mutex<Vec<(Shape, Count)>> = Mutex::new(vec![]);
    if let Some(x) = M.lock().unwrap().iter().find(|x| x.0 == *sh) { return x.1.clone(); }
    let mut c = Cx::native(); verify_in(&mut c, &Circuit::empty(sh), Default::default(), &Default::default(), &[]); M.lock().unwrap().push((sh.clone(), c.n.clone())); c.n }

/// Gates of the verifier of a circuit, whose region adds rounds.
pub fn verifier_of(ci: &Circuit) -> Count { if ci.reg.is_none() { return verifier(&ci.sh); }
    static M: Mutex<Vec<(Shape, Dg, Count)>> = Mutex::new(vec![]); let q = ci.reg.clone().unwrap();
    if let Some(x) = M.lock().unwrap().iter().find(|x| x.0 == ci.sh && x.1 == q.dg) { return x.2.clone(); }
    let mut c = Cx::native(); verify_in(&mut c, &Circuit { reg: Some(q.clone()), ..Circuit::empty(&ci.sh) }, Default::default(), &Default::default(), &[]); M.lock().unwrap().push((ci.sh.clone(), q.dg, c.n.clone())); c.n }

/// One child: pick its id, test its rank, recompute its statement, verify its proof. Returns its root.
fn child(c: &mut Cx, r: &Registry, me: &Entry, slot: &Slot, a: &Object, kept: Option<Pv>, key: &Dv, rank: &Kv, copy: usize, ch: &Cheat, cl: &mut Vec<Claim>, sec: &mut Vec<Second>, bind: &mut [Vec<Kv>; 3]) -> Dv {
    let (ci, one, dm) = (r.c[a.id].as_ref().unwrap(), c.ck(1), r.format[me.id].unwrap());
    // after the first nonzero word all are zero, and the sum is 1
    let s: Vec<Kv> = if slot.ids.len() == 1 { vec![one.clone()] } else { let mut run = Kv::default();
        let s = slot.ids.iter().enumerate().map(|(j, i)| { let b = c.word(ch.pick.as_ref().map_or((*i == a.id) as u64, |p| p[j]));
            if j > 0 { chk(c, "step.pick.one", |c| c.enforce(run.f(), b.f(), &Fv::default())); } run = run.xor(&b); b }).collect();
        chk(c, "step.pick.some", |c| c.eqk(&run, &one)); s };
    let mix = |f: &dyn Fn(usize) -> u64| { let mut o = Kv::default(); for (b, i) in s.iter().zip(&slot.ids) { o.acc_bit(b, f(*i)); } o };
    let cid = mix(&|i| i as u64);
    let (w, st) = kh(c, "agg", &[W(&[cid.clone()]), N(&[a.rank]), N(&ch.reg.unwrap_or(r.reg)), N(&a.root), N(&a.acc)]);
    let hc = w[1].clone();
    chk(c, "step.child.reg", |c| for i in 0..4 { c.eqk(&w[2 + i], &key[i]); });
    chk(c, "step.child.rank", |c| if r.p.cyclic { at_most(c, &hc, rank) } else { let l = c.less(&[hc.clone()], &[rank.clone()]); c.eqk(&l, &one) });
    if let Some(x) = slot.exact { chk(c, "step.child.exact", |c| { let x = c.ck(x); c.eqk(&hc, &x) }); }
    else if slot.least > 0 { chk(c, "step.child.least", |c| { let x = c.ck(slot.least); at_most(c, &x, &hc) }); }
    if let Some(d) = r.format[slot.ids[0]] { let Format { ng, ib, nb, n2 } = d; let p: Vec<Fv> = w[10..].chunks(3).map(Fv::pack).collect(); let o = ng + nb + 8;
        cl.push(Claim { row: Row::Eq(p[..ng].to_vec()), sel: Sel::Eq(p[o..o + 5 + ib].to_vec()), blk: p[ng..ng + nb].to_vec(), word: p[ng + nb..o].to_vec(), v: p[d.rounds()].clone(), tables: kept.map(|t| (0, t)), copy });
        if n2 > 0 { sec.push(Second::Value { point: p[..n2].to_vec(), v: p[d.rounds() + 1].clone(), copy }); } }
    let x = [st[0].clone(), st[1].clone(), st[2].clone(), st[3].clone(), cid.clone(), hc.clone(), Kv::default()];
    (c.trade, c.hint2) = (ch.trade.unwrap_or(0), ch.hint); let k = verify_in(c, ci, key.clone(), &x, &a.proof); (c.hint, c.hint2, c.hint3, c.hint4, c.trade) = Default::default();
    let idb: Vec<Fv> = (0..dm.ib).map(|b| mix(&|i| (i >> b & 1) as u64).f().clone()).collect();
    if slot.bind { c.div(&c.cf(F::ONE), &k.s6);
        let e: Vec<&Fv> = k.alpha.iter().chain([&k.z, &k.s6]).chain(&k.xw).chain(&k.rl).chain(&k.s).chain(&k.coef).chain(&k.xg).chain(&k.rw)
            .chain(k.reg.iter().filter(|_| base::on("step.bind.region")).flat_map(|q| q.product.iter().flat_map(|x| x.row[4..8].iter().chain(&x.lane).chain(&x.row[8..]).chain(&x.row[..4])).chain(&q.y[8..]))).collect();
        if c.mode == Mode::Setup { let mut read = k.reg.iter().flat_map(|q| q.x.iter().chain(&q.y).chain(q.product.iter().flat_map(|x| x.lane.iter().chain(&x.row))));
            assert!(read.all(|x| e.iter().any(|y| x.lc() == y.lc())), "Bind omits an element of the region's claims"); }
        let (m, d) = kh(c, "fb", &[W(&st), N(&e.iter().flat_map(|x| x.v.0).collect::<Vec<_>>())]);
        chk(c, "step.bind.tie", |c| for (x, y) in e.iter().zip(m[4..].chunks(3)) { c.eq(x, &Fv::pack(y)); });
        bind[0].extend(d); }
    bind[0].extend(k.st); bind[0].push(cid.xor(&hc.scale(256))); bind[0].extend(k.v1.clone()); bind[1].extend(k.v2.clone());
    if let Some(q) = k.reg { bind[2].extend(q.v3.iter().chain(q.product.iter().flat_map(|x| &x.v4)).cloned());
        sec.push(Second::Region { k: q, alpha: k.alpha.clone(), z: k.z.clone(), s: k.s.clone(), skip: cl.len() }); }
    let ([m1, m2], wide) = (k.mv, ci.sh.wide());
    cl.push(Claim { row: if wide { Row::Eq(k.xw) } else { Row::Skip(k.xw, k.z, k.s6) },
        sel: Sel::Tab([vec![Fv::default(); 3 * wide as usize], vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)]].concat(), vec![]), blk: k.s, word: k.rl, v: Fv::pack(&k.v1), tables: Some((0, m1)), copy });
    cl.push(Claim { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), tables: Some((a.id, m2.id(a.id))), copy });
    std::array::from_fn(|i| w[6 + i].clone())
}

/// Commit to the pads p by d' = KH_fc((KH_fp(p) + k' + T's) || s). Returns the pads and (T', k', d').
/// rnd holds p, T' (11 words), k' (4) and s (8).
fn commit_pads(c: &mut Cx, n: usize, rnd: &[u64], ch: &Cheat) -> (Vec<Kv>, Vec<Kv>) {
    let (t, k, s) = (&rnd[n..n + 11], ch.shift.as_ref().map_or(&rnd[n + 11..n + 15], |x| &x[..]), &rnd[n + 15..]);
    let (p, h) = kh(c, "fp", &[N(ch.pads.as_ref().map_or(&rnd[..n], |x| &x[..]))]);
    let y: Vec<u64> = (0..4).map(|q| (0..8).fold(h[q].v() ^ k[q], |a, i| a ^ kmul(t[q + i], s[i]))).collect();
    let (m, d) = kh(c, "fc", &[N(ch.masked.as_ref().map_or(&y[..], |x| &x[..])), N(s)]);
    let tk: Vec<Kv> = t.iter().chain(k).map(|x| c.word(*x)).collect();
    chk(c, "step.pad.mask", |c| for q in 0..4 { let g: Vec<(&Fv, &Fv)> = (0..8).map(|i| (tk[q + i].f(), m[4 + i].f())).collect(); c.dot_is(&g, m[q].xor(&h[q]).xor(&tk[11 + q]).f()); });
    let sent = c.digest(&ch.commitment.unwrap_or(val(&d)));
    chk(c, "step.pad.commit", |c| c.eqd(&sent, &d));
    (p, [tk, sent.to_vec()].concat())
}

/// The circuit of a step. live is false in setup. Returns the object without its proof.
fn circuit(c: &mut Cx, r: &Registry, live: bool, id: usize, rank: u64, kids: &[&Object], mut kept: Vec<Option<Pv>>, w: Option<&dyn Any>, draw: &dyn Fn(&Cx, &Dg, usize) -> Vec<u64>, ch: &Cheat) -> (Object, usize) {
    let e = r.e[id].as_ref().unwrap(); assert_eq!(kids.len(), e.children()); c.wide_bits = 16; kept.resize_with(kids.len(), || None);
    if let (Some(q), true) = (&e.region, c.mode != Mode::Native) { c.reserve(q); }
    if e.copies > 1 && c.mode != Mode::Native { c.parallel(e.shared, e.copies); }
    let mut t0 = std::time::Instant::now(); let mut lap = |s: &str| { prover::tuned::lap(s, t0.elapsed().as_secs_f64() * 1e3); t0 = std::time::Instant::now(); };
    let (key, ht) = (c.digest(&ch.own_reg.unwrap_or(r.reg)), c.word(rank));
    chk(c, "step.band", |c| if e.band.0 == e.band.1 { let x = c.ck(e.band.0); c.eqk(&ht, &x) } else { let (a, b) = (c.ck(e.band.0), c.ck(e.band.1)); at_most(c, &a, &ht); at_most(c, &ht, &b) });
    let (mut cl, mut sec, mut bind, mut roots) = (vec![], vec![], [vec![], vec![], vec![]], vec![]);
    for (i, (a, k)) in kids.iter().zip(kept).enumerate() { let copy = if e.copies > 1 { i / e.slots.len() } else { usize::MAX }; roots.push(c.copy(copy, |c| child(c, r, e, &e.slots[i % e.slots.len()], a, k, &key, &ht, copy, ch, &mut cl, &mut sec, &mut bind))); }
    lap("children"); let before = c.n.hash; let out = e.app.run(c, &roots, w); let calls = c.n.hash - before;
    let root = if e.trapdoor { let root = c.digest(&ch.root.unwrap_or(val(&out))); let td = kh(c, "td", &[N(&ch.preimage)]).1;
        let sim = base::bit(c, "step.td.bit", ch.sim.unwrap_or((val(&root) != val(&out)) as u64)); let real = base::not(c, &sim);
        chk(c, "step.td.root", |c| base::eq_if(c, &real, &root, &out)); chk(c, "step.td.zero", |c| base::eq_if(c, &sim, &td, &<Dv>::default())); root } else { out };
    lap("application"); let acc: Vec<Kv> = match r.format[id] { None => vec![],
        Some(dm) if kids.is_empty() => { let mut a = vec![0; 3 * dm.rounds()]; a.extend(r.at_zero(dm).0);
            if dm.n2 > 0 { a.extend(prover::second::value(fold::region(&r.c).unwrap(), &vec![F::ZERO; dm.n2]).0); } a.iter().map(|x| c.ck(*x)).collect() }
        Some(dm) => { let mut tr = Tr::derive(c, r.p.kdf, key.clone(), T_ACC, id as u64, &ht); let mut b = bind.concat();
            let pads = if e.padded { let n = 3 * dm.rounds(); let rnd = draw(c, &val(&root), n + 23); let (p, com) = commit_pads(c, n, &rnd, ch); if base::on("step.pad.absorb") { b.extend(com); } p } else { vec![] };
            tr.wired(c, &b); fold::fold(c, live.then_some(&r.c[..]), dm, &mut tr, &mut cl, &mut sec, &pads, ch.value, ch.solve) } };
    lap("accumulate"); let k = c.ck(id as u64); let st = kh(c, "agg", &[W(&[k.clone(), ht.clone()]), W(&key), W(&root), W(&acc)]).1;
    for i in 0..4 { c.public(1 + i, &st[i]); } c.public(5, &k); c.public(6, &ht); c.public(7, &Kv::default());
    (Object { id, rank, root: val(&root), acc: acc.iter().map(|x| x.v()).collect(), proof: vec![] }, calls)
}

impl Registry {
    /// Ids start at 1. With the stand-in no matrices are written.
    pub fn new(p: Params, table: Vec<Entry>) -> Registry { Registry::partial(p, table, &[]) }
    /// The circuits listed in stored, with their digests, are not set up. Check refuses every object that needs one of them.
    pub fn partial(p: Params, mut table: Vec<Entry>, stored: &[(usize, Dg)]) -> Registry { use rayon::prelude::*; if matches!(p.kdf, Kdf::Tagged(_)) { table.sort_by_key(|e| e.id); }
        let mut r = Registry { p, e: vec![None; IDS], c: vec![None; IDS], format: vec![None; IDS], reg: Z, n: vec![Default::default(); IDS], digest: vec![Z; IDS], absent: stored.iter().map(|s| s.0).collect(), zero: Default::default(), dense: (0..IDS).map(|_| OnceLock::new()).collect(), log: Default::default(), output_check: true.into(), hashes: None, binary: OnceLock::new(), off: CHECKS.into_iter().filter(|n| base::deleted(n)).collect() };
        for e in &table { assert!(e.id > 0 && r.e[e.id].is_none() && e.shape.dom > 0 && e.band.0 <= e.band.1 && e.band.1 < 1 << 16 && e.copies.is_power_of_two());
            assert!(e.shape.bin == 1 && *e.shape.block == prover::block::BLAKE3, "the standard mode, whose keys depend on the rank and whose block is the table of id 0");
            let mut c = Circuit::empty(&e.shape); c.kdf = p.kdf; c.reg = e.region.clone(); r.c[e.id] = Some(c); r.e[e.id] = Some(e.clone()); }
        for e in &table { r.format[e.id] = e.ib.map(|ib| { let nb = r.c[..1 << ib].iter().flatten().map(|c| c.sh.nb).max().unwrap(); Format { ng: (nb + 2).max(14), ib, nb, n2: fold::region(&r.c[..1 << ib]).map_or(0, prover::second::vars) } }); }
        assert!(table.iter().filter_map(|e| e.region.as_ref()).all(|q| q.dg == fold::region(&r.c).unwrap().dg), "one region");
        for e in &table { assert!(e.ib.is_some() || e.slots.is_empty()); assert!(e.shape.zk || !(e.padded || e.trapdoor));
            for o in &table { assert!(o.shape == e.shape || o.shape.dom != e.shape.dom, "two shapes with one name"); assert!(o.shape != e.shape || o.region.is_some() == e.region.is_some(), "a shape fixes its region"); }
            for s in &e.slots { for (i, j) in s.ids.iter().enumerate() { let (a, b) = (r.e[*j].as_ref().unwrap(), r.e[s.ids[0]].as_ref().unwrap());
                assert!(*j < 1 << e.ib.unwrap() && !s.ids[..i].contains(j) && a.shape == b.shape && a.region.is_some() == b.region.is_some() && a.ib == b.ib && a.ib <= e.ib, "slot of {}", e.name); } } }
        let real = p.system == System::Real; let off = base::any_off();
        let setup = |e: &Entry| { if r.absent.contains(&e.id) { return (Default::default(), None); } let mut c = if real { Cx::new(Mode::Setup, &e.shape) } else { Cx::native() }; let calls = r.write(&mut c, e.id);
            if std::env::var("STEP_LOG").is_ok() { eprintln!("{} room {} {:?} application {calls} usage {:?}", e.name, e.shape.cap() - e.shape.zb() - 1, c.n, c.usage()); }
            let n = (c.n.clone(), calls); base::failed(); (n, real.then(|| { let mut ci = c.finish().1.unwrap(); ci.kdf = p.kdf; ci.id = e.id as u64; ci })) };
        // deleted checks are per thread
        let done: Vec<_> = if off { table.iter().map(setup).collect() } else { table.par_iter().map(setup).collect() };
        let gen = match p.kdf { Kdf::Words(g) | Kdf::Tagged(g) => g, Kdf::Level => panic!("ranks need their own keys") };
        // Tagged: the layout of A.11 of the sealed-cell design, where the circuits' digests alone bind the slots
        let short = matches!(p.kdf, Kdf::Tagged(_));
        // the second word is the flag for test hooks
        let mut w = vec![gen, !base::HOOKS as u64, p.cyclic as u64]; if short { w.extend(base::kdom("agg")); w.extend(prover::hash::plain(prover::wide::digest())); } else { w.extend(prover::wide::digest()); }
        for (e, (n, c)) in table.iter().zip(done) { r.n[e.id] = n; if c.is_some() { r.c[e.id] = c; }
            if short { w.extend([e.id as u64, e.band.0, e.band.1, e.children() as u64, e.ib.unwrap_or(0) as u64]); }
            else { w.extend([e.id as u64, e.band.0, e.band.1, e.copies as u64, e.ib.map_or(0, |x| x as u64 + 1), e.padded as u64 | 2 * e.trapdoor as u64, e.slots.len() as u64]); }
            for s in e.slots.iter().filter(|_| !short) { w.extend([s.least, s.exact.map_or(0, |x| x + 1), s.bind as u64, s.ids.len() as u64]); w.extend(s.ids.iter().map(|i| *i as u64)); }
            r.digest[e.id] = stored.iter().find(|s| s.0 == e.id).map_or(r.c[e.id].as_ref().unwrap().vk, |s| s.1); w.extend(r.digest[e.id]); } // vk digests the shape and the matrices
        r.reg = base::b2(p.pers, &[base::bytes(&w), r.off.concat().into_bytes()].concat()); for c in r.c.iter_mut().flatten() { c.vk = r.reg; } r }
    /// A test of Check. Only a deletion made before set-up, which changes reg, switches it off.
    fn need(&self, name: &'static str, ok: bool) -> bool { ok || self.off.contains(&name) || base::without(&[], || need(name, false)) }
    /// Write the constraints of a circuit; returns the hash calls of its application.
    pub fn write(&self, c: &mut Cx, id: usize) -> usize { let e = self.entry(id);
        let d: Vec<Object> = (0..e.children()).map(|i| { let id = e.slots[i % e.slots.len()].ids[0]; Object { id, acc: vec![0; 3 * self.format[id].map_or(0, |d| d.len())], ..Default::default() } }).collect();
        circuit(c, self, false, id, 0, &d.iter().collect::<Vec<_>>(), vec![], None, &|_, _, n| vec![0; n], &Cheat::default()).1 }
    /// Run a step's circuit on a witness, with pads from a fixed seed (tests).
    pub fn assign(&self, c: &mut Cx, id: usize, rank: u64, kids: &[&Object], w: &dyn Any, ch: &Cheat) -> Object { circuit(c, self, true, id, rank, kids, vec![], Some(w), &|_, _, n| prg(&Z, 0, n), ch).0 }
    pub fn id(&self, name: &str) -> usize { self.e.iter().flatten().find(|e| e.name == name).unwrap_or_else(|| panic!("no circuit {name}")).id }
    pub fn entry(&self, id: usize) -> &Entry { self.e[id].as_ref().unwrap() }
    /// Mx(0), an entry of the table of id 0, which no circuit changes.
    fn at_zero(&self, d: Format) -> F { if let Some(x) = self.zero.lock().unwrap().iter().find(|x| x.0 == d) { return x.1; }
        let v = fold::tables(&vec![None; IDS], d, &vec![0; 3 * d.len()]).val(); self.zero.lock().unwrap().push((d, v)); v }
    /// Bytes of an object with this id.
    pub fn size(&self, id: usize) -> usize { 3 + 24 * self.format[id].map_or(0, |d| d.len()) + 8 * self.proof_words(id) }
    pub fn proof_words(&self, id: usize) -> usize { verifier_of(self.c[id].as_ref().unwrap()).read }
    pub fn decode(&self, b: &[u8], root: &Dg) -> Option<Object> { let id = *b.first()? as usize; self.e[id].as_ref()?;
        if !self.need("check.length", b.len() == self.size(id)) { return None; } let (w, n) = (base::words(&b[3..]), 3 * self.format[id].map_or(0, |d| d.len()));
        Some(Object { id, rank: u16::from_le_bytes([b[1], b[2]]) as u64, root: *root, acc: w[..n].to_vec(), proof: w[n..].to_vec() }) }
    pub fn statement(&self, a: &Object) -> Dg { base::keyed(&base::kdom("agg"), &[&[a.id as u64, a.rank][..], &self.reg, &a.root, &a.acc].concat()) }
    fn formed(&self, a: &Object) -> bool { let Some(Some(e)) = self.e.get(a.id) else { return false };
        if self.absent.iter().any(|i| *i == a.id || e.ib.is_some_and(|ib| i >> ib == 0)) { return false; }
        a.acc.len() == 3 * self.format[a.id].map_or(0, |d| d.len()) && a.proof.len() == self.proof_words(a.id) && self.need("check.band", e.band.0 <= a.rank && a.rank <= e.band.1) && a.rank < 1 << 16 }
    /// Form and proof, without the accumulator.
    pub fn verify(&self, a: &Object) -> bool { if !self.formed(a) { return false; } let st = self.statement(a);
        if self.p.system == System::StandIn { return self.need("check.proof", self.log.lock().unwrap().contains(&st)); }
        self.need("check.proof", verify(self.c[a.id].as_ref().unwrap(), &[1, st[0], st[1], st[2], st[3], a.id as u64, a.rank, 0], &a.proof).0) }
    /// Check: form, proof, accumulator.
    pub fn check(&self, a: &Object) -> bool { self.verify(a) && self.format[a.id].filter(|_| self.p.system == System::Real).is_none_or(|d| self.need("check.decide", fold::decide_first(&self.c, d, &a.acc)) && self.need("check.decide.second", fold::decide_second(&self.c, d, &a.acc))) }
    /// Check, keeping the accumulator's tables for a step over this object.
    pub fn check_keep(&self, a: &Object) -> Option<Option<Pv>> { if !self.verify(a) { return None; }
        match self.format[a.id] { Some(d) if self.p.system == System::Real => { let t = fold::tables(&self.c, d, &a.acc); (self.need("check.decide", t.val().0 == a.acc[3 * d.rounds()..][..3]) && self.need("check.decide.second", fold::decide_second(&self.c, d, &a.acc))).then_some(Some(t)) } _ => Some(None) } }
    pub fn check_bytes(&self, b: &[u8], root: &Dg) -> bool { self.decode(b, root).is_some_and(|a| self.check(&a)) }
    /// A true accumulator at a fixed dense point, computed entry by entry.
    pub fn dense(&self, id: usize) -> &[u64] { let Some(d) = self.format[id] else { return &[] }; let first = self.format.iter().position(|x| *x == Some(d)).unwrap();
        if self.dense[first].get().is_none() { let _ = self.dense[first].set(self.summed(d)); } self.dense[first].get().unwrap() }
    fn summed(&self, d: Format) -> Vec<u64> { let mut a = prg(&self.reg, 0, 3 * d.rounds()); let p = fold::elems(&a); a.extend(fold::evaluate(&self.c, d, &p).0);
        if d.n2 > 0 { a.extend(prover::second::value_from_text(fold::region(&self.c).unwrap(), &p[..d.n2]).0); } a }
    /// Start-up: both ways in which Check decides an accumulator agree with sums over the entries, in each format whose circuits are loaded.
    pub fn deciders_agree(&self) -> bool { let mut all: Vec<Format> = vec![];
        for d in self.format.iter().flatten() { if !all.contains(d) && self.absent.iter().all(|i| i >> d.ib > 0) { all.push(*d); } }
        all.iter().all(|d| { let a = self.summed(*d); fold::decide(&self.c, *d, &a) && fold::tables(&self.c, *d, &a).val().0 == a[3 * d.rounds()..][..3] }) }
    /// The least rank in the band that the children allow.
    pub fn least_rank(&self, id: usize, kids: &[&Object]) -> u64 { self.entry(id).band.0.max(kids.iter().map(|a| a.rank + !self.p.cyclic as u64).max().unwrap_or(0)) }
    /// Run the application outside the circuit.
    pub fn apply(&self, id: usize, roots: &[Dg], w: &dyn Any) -> Option<Dg> { let mut c = Cx::native(); c.wide_bits = 16; let r: Vec<Dv> = roots.iter().map(|x| c.cd(x)).collect(); let o = self.entry(id).app.run(&mut c, &r, Some(w)); c.ok.then(|| val(&o)) }
    /// One step. The caller has run Check on every child.
    pub fn step(&self, id: usize, rank: u64, kids: &[&Object], w: &dyn Any, coins: &Coins) -> Option<Object> { self.step_with(id, rank, kids, vec![], w, coins, &Cheat::default()) }
    /// kept: tables from check_keep, by child.
    pub fn step_with(&self, id: usize, rank: u64, kids: &[&Object], mut kept: Vec<Option<Pv>>, w: &dyn Any, coins: &Coins, ch: &Cheat) -> Option<Object> {
        let e = self.e.get(id)?.as_ref()?; if kids.len() != e.children() || !base::HOOKS && (ch.force || ch.seed.is_some()) { return None; }
        for (i, a) in kids.iter().enumerate() { let s = &e.slots[i % e.slots.len()]; let (x, y) = (self.e.get(a.id)?.as_ref()?, self.entry(s.ids[0]));
            if !(s.ids.contains(&a.id) || ch.force && x.shape == y.shape) || a.acc.len() != 3 * self.format[s.ids[0]].map_or(0, |d| d.len()) { return None; } }
        if self.p.system == System::StandIn { return self.stand_in(e, rank, kids, w); }
        let ci = self.c[ch.circuit.unwrap_or(id)].as_ref()?; let zk = e.shape.zk;
        for attempt in 0..8u64 {
            let (os, gh) = match coins.tag { Some(t) => (base::bytes(&t), cshake("pq shielded zsol Gh prover", &base::bytes(&[coins.hedge, t, coins.view, t].concat()), 32)),
                None if zk => (os_bytes(32), cshake("pq shielded zsol Gh prover", &base::bytes(&[coins.hedge, coins.fresh, coins.view, coins.session].concat()), 32)), None => Default::default() };
            // pads are drawn before the fold is written; the words so far fix the children and the witness
            let seed = |tag: &str, c: &Cx, root: &Dg| -> Dg { let s = base::words(&cshake(tag, &[&os[..], &gh, &base::bytes(&[&self.reg[..], &build(), &[id as u64, rank], root, &c.witness_digest(), &[attempt]].concat())].concat(), 32));
                ch.seed.unwrap_or(s.try_into().unwrap()) };
            let own = self.hashes.filter(|_| zk && ch.seed.is_none() && !coins.tape && coins.stream.is_none()); let kept_z = std::cell::RefCell::new(vec![]);
            // s0, and z = F(s0; attempt), which supplies the pads
            let first = |h: Hashes, c: &Cx, root: &Dg, n: usize| { let b = self.binary.get_or_init(|| (h.h2)("pc.binary", &[&prover::os::program()], 32));
                let s0 = (h.h2)("pc.s0", &[&os, by(&coins.hedge), by(&self.reg), b, by(src_id()), by(root), by(&[id as u64, rank]), &(h.h2)("pc.trace", &[by(&c.witness_words())], 32)], 32);
                let z = (h.f)(&s0, "pc.z", &[attempt as u8], n); kept_z.replace([&s0, by(&z[..4])].concat()); z };
            let draw = |c: &Cx, root: &Dg, n: usize| { if let Some(h) = own { return first(h, c, root, n); } let s = seed("pq shielded zsol/H/pads", c, root); let mut v = coins.stream.map_or_else(|| prg(&s, 0, n), |f| f(&s, n));
                if coins.tape { for (a, b) in v.iter_mut().zip(base::words(&os_bytes(8 * n))) { *a ^= b; } } v };
            let mut c = if e.shape.wide() { Cx::compact(&e.shape, ci.cache.1.lock().unwrap().pop().unwrap_or_default()) } else { Cx::new(Mode::Witness, &e.shape) };
            let mut a = circuit(&mut c, self, true, id, rank, kids, std::mem::take(&mut kept), Some(w), &draw, ch).0;
            if !c.ok && !ch.force { return None; }
            let given = own.map(|h| { if kept_z.borrow().is_empty() { first(h, &c, &a.root, 4); } let more = coins.tag.map_or_else(|| os_bytes(32), |t| base::bytes(&t));
                let pc = (h.h2)("pc", &[&(h.h2)("pc.os", &[&more], 32), &kept_z.borrow(), by(&self.digest[id]), by(&c.witness_words()), by(&self.statement(&a))], 64);
                let (sh, f) = (&e.shape, |tag, n| (h.f)(&pc, tag, &[], n)); let mut tape = f("salt", 8 * sh.lv[0].t << sh.lv[0].d); let n = tape.len(); tape.extend(f("lkey", sh.nkey())); tape.resize(n + 128, 0);
                Dbg { tape, rnd: Some((f("zone", sh.zb() * sh.stride()), fold::elems(&f("mask", 3 << sh.m(0))))), plain: true, force: ch.force, ..Default::default() } });
            let s = if zk && given.is_none() { seed("pq shielded zsol/H/masks", &c, &a.root) } else { Z }; let wit = c.finish().0;
            let p = if let Some(mut d) = given { prove_dbg(ci, &self.reg, wit, &s, false, &mut d) } else if coins.tape && zk { prove_tape(ci, &self.reg, wit, &s, base::words(&os_bytes(8 * tape_len(&e.shape)))) } else if let (Some(f), true) = (coins.stream, zk) { prove_tape(ci, &self.reg, wit, &s, f(&s, tape_len(&e.shape))) } else { prove_dbg(ci, &self.reg, wit, &s, false, &mut Dbg { nonce0: if zk { 0 } else { attempt << 40 }, force: ch.force, ..Default::default() }) };
            let Some(p) = p else { continue }; a.proof = p;
            // the output check, whose failure starts a new attempt; wide-form steps that stay with their maker leave it to their parent
            if ch.force || e.shape.wide() || base::HOOKS && !self.output_check.load(std::sync::atomic::Ordering::Relaxed) || self.check(&a) && need("step.dense", self.format[id].map_or(true, |d| fold::decide(&self.c, d, self.dense(id)))) { return Some(a); } }
        None }
    fn stand_in(&self, e: &Entry, rank: u64, kids: &[&Object], w: &dyn Any) -> Option<Object> {
        let mut ok = need("step.band", e.band.0 <= rank && rank <= e.band.1);
        for (i, a) in kids.iter().enumerate() { let s = &e.slots[i % e.slots.len()];
            ok &= need("step.pick.some", s.ids.contains(&a.id)) & need("step.child.rank", a.rank < rank + self.p.cyclic as u64) & need("step.child.exact", s.exact.map_or(true, |x| x == a.rank)) & need("step.child.least", a.rank >= s.least)
                & need("step.child.proof", self.log.lock().unwrap().contains(&self.statement(a))); }
        let root = self.apply(e.id, &kids.iter().map(|a| a.root).collect::<Vec<_>>(), w)?; if !ok { return None; }
        let a = Object { id: e.id, rank, root, acc: vec![0; 3 * self.format[e.id].map_or(0, |d| d.len())], proof: vec![0; self.proof_words(e.id)] };
        self.log.lock().unwrap().insert(self.statement(&a)); Some(a) }
}
impl Registry {
    /// The accumulator of a step without children.
    pub fn initial(&self, id: usize) -> Vec<u64> { circuit(&mut Cx::native(), self, false, id, 0, &[], vec![], None, &|_, _, n| vec![0; n], &Cheat::default()).0.acc }
}
