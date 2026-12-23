//! The applications of Section A.5.2.
use super::{gadgets::*, open::Desc, sig::Scheme};
use facts::{values::{Anchor, Mask, Path}, *}; use prover::circuit::*;

/// A stage passes its child's root on if it is skipped.
fn stage(c: &mut Cx, skip: &Kv, root: &Dv, out: &Dv) -> Dv { seld(c, skip, out, root) }
fn bundle(c: &mut Cx, n1: &Kv, vbal: &Kv, m: &[Kv], d: &[Kv]) -> Dv { let head = pack(c, 4, &[(n1, 8)]); kh(c, "st", &[W(&[head, vbal.clone()]), W(m), W(d)]).1 }

/// The source of Pay: at(sn(sn(prev, quad), b), anc).
#[derive(Clone, Default, Debug)] pub struct Source { pub imp: Imp, pub lift: u64, pub prev: Dg, pub quad: [Dg; 4], pub b: Dg, pub anc: Dg, pub ring: Path }
#[derive(Clone, Default, Debug)]
pub struct PayWit { pub anc: Anchor, pub x: u64, pub acts: [ActWit; 3], pub fee: FeeWit, pub m: Dg, pub com: Dg, pub flo: u64, /** the mask in msg */ pub mask: Dg,
    pub ok: OkWit, pub signer: SignerWit, pub walk: WalkWit, pub keys: [[u64; 4]; 4], pub src: Source, /** prev', or sn(prev', quad') */ pub prev: [u64; 2], pub kept: [u64; 4],
    pub n1: u64, pub vbal: u64, pub d: Dg, /** b is the source's, is imported, or is proved (Join) */ pub ground: [u64; 3], pub bare: u64 }
pub fn pay(c: &mut Cx, p: &Params, s: Scheme, root: &Dv, w: &PayWit) -> Dv {
    let (n, x) = (near(c, &w.anc), expiry(c, p, w.x));
    let mut new: Vec<_> = w.acts.iter().map(|a| act(c, p, &n, &x, root, a)).collect(); new.push(fee(c, &x, &w.fee));
    let (g, msg) = kh(c, "msg", &[N(&w.m), N(&w.mask), N(&w.com), N(&[w.flo])]);
    let ok = Ok::start(c, &msg, root, &w.ok); let k = check(c, s, 0, &w.signer); let (ok, sig, want_sig) = signer(c, &ok, Some(k), &w.signer);
    let (ground, has_b) = choice(c, "pay.ground", &w.ground); let (join, one) = (&ground[2], c.ck(1)); carry_bit(c, join);
    let walk = Walk::start(c, &ok.ak, root, &w.walk).cell(c, &one, &new.iter().map(|a| a.1.a.clone()).collect::<Vec<_>>(), &vec![join.clone(); 4], &new.iter().map(|a| &a.1).collect::<Vec<_>>(), &w.keys);
    let f = fresh(c, &[&[w.n1, w.vbal][..], &w.d].concat()); below(c, "pay.n1.range", &f[0], 8); let b = bundle(c, &f[0], &f[1], &g[..4], &f[2..]);
    is_zero(c, "join.need", join, &[ok.need.clone()]); same(c, "join.mask", join, &g[4..8], &walk.cov); same(c, "join.pos", join, &[walk.pos.clone()], &f[..1]);
    same(c, "join.cnt", join, &[walk.cnt.clone()], &f[..1]); same(c, "join.val", join, &[walk.val.clone()], &f[1..2]); same(c, "join.list", join, &walk.d, &f[2..]);
    // one path serves the SIG or b
    chk(c, "pay.path.one", |c| c.enforce(want_sig.f(), ground[1].f(), &Fv::default())); let y = seld(c, &ground[1], &sig, &b); import(c, &y, &w.signer.path, 5, &want_sig.xor(&ground[1]), root);
    // the source
    let (u, l) = kh(c, "st", &[N(&w.src.quad[0]), N(&w.src.quad[1])]); let (v, r) = kh(c, "st", &[N(&w.src.quad[2]), N(&w.src.quad[3])]); let q = sn(c, &l, &r);
    let (pv, ch) = kh(c, "st", &[N(&w.src.prev), W(&q)]); let (bb, t) = kh(c, "st", &[W(&ch), N(&w.src.b)]); let old = c.digest(&w.src.anc); let src = at(c, &t, &old);
    let imported = import_if(c, "pay.source.bit", &src, &w.src.imp, 5, root); let lifted = bit(c, "pay.source.bit", w.src.lift); lift(c, &old, &w.src.ring, &n.a, Some(&lifted));
    let (sp, any) = choice(c, "pay.prev", &w.prev); let prev = pick(c, &sp, &[&dv(&pv), &ch]); let kept: Vec<Kv> = w.kept.iter().map(|b| bit(c, "pay.kept.bit", *b)).collect();
    for b in kept.iter().chain([&any]) { implies(c, "pay.source.lifted", b, &lifted); } for b in [&lifted, &ground[0]] { implies(c, "pay.source.imported", b, &imported); }
    let e: Vec<Dv> = (0..4).map(|i| { let o = muld(c, &kept[i], &dv(&[&u, &v][i / 2][4 * (i % 2)..])); seld(c, &new[i].0, &o, &new[i].2) }).collect();
    same(c, "pay.b.source", &ground[0], &b, &bb[4..]); let b = seld(c, &ground[0], &b, &dv(&bb[4..])); let b = muld(c, &has_b, &b);
    let q = quad(c, &e); let t = sn(c, &prev, &q); let t = sn(c, &t, &b); let t = at(c, &t, &n.a.d); let bare = bit(c, "pay.bare.bit", w.bare); seld(c, &bare, &t, &b)
}

#[derive(Clone, Default, Debug)]
pub struct CellWit { pub skip: u64, pub anc: Anchor, pub x: u64, pub acts: [ActWit; 4], pub chain: ChainWit, pub ak: [Dg; 4], pub walk: WalkWit, pub list: [Dg; 4], pub open: [u64; 4], pub keys: [[u64; 4]; 4], pub keep: KeepWit }
pub fn cell(c: &mut Cx, p: &Params, root: &Dv, w: &CellWit) -> Dv {
    let (skip, n, x, one) = (bit(c, "cell.bit", w.skip), near(c, &w.anc), expiry(c, p, w.x), c.ck(1));
    let new: Vec<_> = w.acts.iter().map(|a| act(c, p, &n, &x, root, a)).collect(); let e: Vec<Dv> = new.iter().map(|a| muld(c, &a.0, &a.2)).collect();
    let prev = chain(c, &n.a, root, &w.chain); let q = quad(c, &e); let t = sn(c, &prev, &q); let t = sn(c, &t, &zero()); let t = at(c, &t, &n.a.d);
    let (ak, list) = (fresh(c, &w.ak.concat()), w.list.map(|a| c.digest(&a))); let open: Vec<Kv> = w.open.iter().map(|b| bit(c, "cell.bit", *b)).collect();
    for i in 0..4 { same(c, "cell.open", &open[i], &list[i], &new[i].1.a); }
    let walk = Walk::start(c, &ak, root, &w.walk).cell(c, &one, &list, &open, &new.iter().map(|a| &a.1).collect::<Vec<_>>(), &w.keys);
    walk.ranges(c, "walk.range.out"); let f = walk.fact(c); let t = sn(c, &t, &f); let out = keep(c, root, 1, &t, &w.keep); stage(c, &skip, root, &out)
}
pub type Cell2Wit = [CellWit; 2];
pub fn cell2(c: &mut Cx, p: &Params, root: &Dv, w: &Cell2Wit) -> Dv { let r = cell(c, p, root, &w[0]); cell(c, p, &r, &w[1]) }

#[derive(Clone, Default, Debug)] pub struct SigWit { pub skip: u64, pub msg: Dg, pub ok: OkWit, pub signers: Vec<SignerWit>, pub keep: KeepWit }
/// Sig(n, n'): the signers with a check come first.
pub fn sig(c: &mut Cx, s: Scheme, n: usize, more: usize, root: &Dv, w: &SigWit) -> Dv {
    let (skip, msg, idle) = (bit(c, "sig.bit", w.skip), c.digest(&w.msg), SignerWit::default()); let mut ok = Ok::start(c, &msg, root, &w.ok);
    for i in 0..n + more { let u = w.signers.get(i).unwrap_or(&idle); let k = (i < n).then(|| check(c, s, i, u)); let (o, f, on) = signer(c, &ok, k, u); import(c, &f, &u.path, 5, &on, root); ok = o; }
    let f = ok.fact(c); let out = keep(c, root, 2, &f, &w.keep); stage(c, &skip, root, &out)
}
/// Blocks for one signature check.
const CHECK_ROOM: usize = 360;
pub fn sigf(c: &mut Cx, s: Scheme, w: &SigWit) -> Dv { if c.mode != Mode::Native { let cap = c.shape().cap(); c.parallel(cap - 4 * CHECK_ROOM, 4); } sig(c, s, 4, 0, &zero(), w) }

struct Terms { m: Vec<Kv>, com: Vec<Kv>, flo: Kv, shared: Dv }
fn terms(c: &mut Cx, m: &Dg, com: &Dg, flo: u64) -> Terms { let (w, shared) = kh(c, "sc", &[N(m), N(com), N(&[flo])]); Terms { m: w[..4].to_vec(), com: w[4..8].to_vec(), flo: w[8].clone(), shared } }
fn part_fact(c: &mut Cx, n1: &Kv, cnt: &Kv, p: &Kv, z: &Kv, cov: &[Kv], m: &Dv, d: &[Kv], row: &[Kv]) -> Dv { let head = pack(c, 10, &[(n1, 8), (cnt, 16), (p, 24)]);
    kh(c, "st", &[W(&[head, z.clone()]), W(cov), W(m), W(d), W(row)]).1 }

#[derive(Clone, Default, Debug)] pub struct PartCell { pub used: u64, pub list: [Dg; 4], pub open: [u64; 4], pub desc: [Desc; 4], pub keys: [[u64; 4]; 4] }
#[derive(Clone, Default, Debug)]
pub struct PartWit { pub skip: u64, pub m: Dg, pub com: Dg, pub flo: u64, pub ak: [Dg; 4], pub walk: WalkWit, pub cells: Vec<PartCell>, pub finish: u64, pub need: u64, pub last: u64, pub ok: Imp,
    /** flo = 0, cov = com, or the sign test */ pub floor: [u64; 3], pub keep: KeepWit }
pub fn part(c: &mut Cx, n: usize, root: &Dv, w: &PartWit) -> Dv {
    let (skip, fin, t, ak, one) = (bit(c, "part.bit", w.skip), bit(c, "part.bit", w.finish), terms(c, &w.m, &w.com, w.flo), fresh(c, &w.ak.concat()), c.ck(1));
    below(c, "part.flo.range", &t.flo, 52); let (mut s, mut beta, idle) = (Walk::start(c, &ak, root, &w.walk), Kv::default(), PartCell::default());
    let used: Vec<Kv> = (0..=n).map(|j| if j == 0 { one.clone() } else if j == n { Kv::default() } else { bit(c, "part.bit", w.cells.get(j).map_or(0, |x| x.used)) }).collect();
    for j in 0..n { let u = w.cells.get(j).unwrap_or(&idle); if j > 0 && j + 1 < n { implies(c, "part.unused.last", &used[j + 1], &used[j]); }
        let last = c.mulk(&fin, &used[j].xor(&used[j + 1])); let list = u.list.map(|a| c.digest(&a)); let open: Vec<Kv> = u.open.iter().map(|b| bit(c, "part.bit", *b)).collect();
        let d: Vec<Opened> = (0..4).map(|i| { let y = if u.desc[i].y == 0 { 2 } else { u.desc[i].y }; let h = if y == 1 { base::hint("part.type", &[1, 0]) } else { vec![y & 1, y >> 1 & 1] }; let (b0, b1) = (bit(c, "part.type", h[0]), bit(c, "part.type", h[1])); let fee = c.mulk(&b0, &b1);
            chk(c, "part.type", |c| c.eqk(&b0.xor(&b1).xor(&fee), &one)); chk(c, "part.fee.last", |c| c.eqk(&fee, &if i == 3 { last.clone() } else { Kv::default() }));
            carry_bit(c, &b0.xor(&fee)); if i == 3 { beta.acc(&c.mulk(&fee, &open[3])); } let d = descriptor(c, &b0.xor(&b1.scale(2)), &b0.xor(&fee), &u.desc[i]); same(c, "part.open", &open[i], &list[i], &d.a); d }).collect();
        let next = s.cell(c, &used[j], &list, &open, &d.iter().collect::<Vec<_>>(), &u.keys);
        let flat = |x: &Walk| [&[x.pos.clone(), x.cnt.clone(), x.val.clone()][..], &x.d, &x.cov].concat(); let f = if j == 0 { flat(&next) } else { sel(c, &used[j], &flat(&s), &flat(&next)) };
        s = Walk { pos: f[0].clone(), cnt: f[1].clone(), val: f[2].clone(), d: dv(&f[3..]), cov: dv(&f[7..]), ak: ak.clone() }; }
    let msg = kh(c, "msg", &[W(&t.m), W(&s.cov), W(&t.com), W(&[t.flo.clone()])]).1;
    let ok = Ok { need: c.word(w.need), last: c.word(w.last), msg, ak }; below(c, "ok.range", &ok.need, 8); below(c, "ok.range", &ok.last, 8);
    let f = ok.fact(c); let got = import_if(c, "part.bit", &f, &w.ok, 5, root); implies(c, "part.ok", &fin, &got); is_zero(c, "part.need", &fin, &[ok.need.clone()]);
    s.ranges(c, "walk.range.out"); nonzero_if(c, "part.cnt", &fin, &[s.cnt.clone(), Kv::default(), Kv::default(), Kv::default()]);
    let (fl, any) = choice(c, "part.floor", &w.floor); chk(c, "part.floor.some", |c| c.eqk(&any, &fin)); is_zero(c, "part.floor.off", &fl[0], &[t.flo.clone()]); same(c, "part.floor.com", &fl[1], &s.cov, &t.com);
    let gain = sub(c, &t.flo, &one); let gain = c.mulk(&beta, &gain); let sum = add(c, &s.val, &gain); below_if(c, "part.floor.sign", &fl[2], &sum, 63);
    let (walk, done) = (s.fact(c), part_fact(c, &s.pos, &s.cnt, &Kv::default(), &s.val, &s.cov, &t.shared, &s.d, &zero())); let f = seld(c, &fin, &walk, &done);
    let out = keep(c, root, 2, &f, &w.keep); stage(c, &skip, root, &out)
}

/// An imported PART's own fields.
#[derive(Clone, Default, Debug)] pub struct PartIn { pub imp: Imp, pub cnt: u64, pub z: u64, pub cov: Dg }
struct Sum { cnt: Kv, z: Kv, cov: Dv }
impl Sum { fn take(&mut self, c: &mut Cx, root: &Dv, depth: usize, n1: &Kv, p: &Kv, m: &Dv, d: &Dv, row: &Dv, w: &PartIn) -> Kv {
    let f = fresh(c, &[&[w.cnt, w.z][..], &w.cov].concat()); below(c, "parts.cnt.range", &f[0], 8); let x = part_fact(c, n1, &f[0], p, &f[1], &f[2..], m, d, row);
    let on = import_if(c, "parts.bit", &x, &w.imp, depth, root); let off = not(c, &on); is_zero(c, "parts.zero", &off, &f); nonzero_if(c, "parts.cnt", &on, &[f[0].clone(), Kv::default(), Kv::default(), Kv::default()]);
    chk(c, "parts.disjoint", |c| for i in 0..4 { let a = base::and(c, &self.cov[i], &f[2 + i]); c.eqk(&a, &Kv::default()); });
    (self.cnt, self.z, self.cov) = (add(c, &self.cnt, &f[0]), add(c, &self.z, &f[1]), xord(&self.cov, &dv(&f[2..]))); on } }

#[derive(Clone, Default, Debug)] pub struct Edge { pub on: u64, pub u: Dg, pub s: Mask }
#[derive(Clone, Default, Debug)]
pub struct MixWit { pub skip: u64, pub m: Dg, pub com: Dg, pub flo: u64, pub n1: u64, pub d: Dg, pub parts: Vec<PartIn>, pub bundle: u64, pub party: [u64; 16], pub edges: [Edge; 16], pub bare: u64, pub keep: KeepWit }
pub fn mix(c: &mut Cx, n: usize, root: &Dv, w: &MixWit) -> Dv {
    let (skip, t, n1, d, o) = (bit(c, "mix.bit", w.skip), terms(c, &w.m, &w.com, w.flo), c.word(w.n1), c.digest(&w.d), Kv::default()); below(c, "parts.n1.range", &n1, 8);
    let mut s = Sum { cnt: o.clone(), z: o.clone(), cov: zero() };
    for i in 0..n { let on = s.take(c, root, 5, &n1, &o, &t.shared, &d, &zero(), &w.parts.get(i).cloned().unwrap_or_default()); if i == 0 { let run = not(c, &skip); implies(c, "mix.some", &run, &on); } }
    let mk = bit(c, "mix.bit", w.bundle); same(c, "mix.full", &mk, &[s.cnt.clone()], &[n1.clone()]); let b = bundle(c, &n1, &s.z, &t.m, &d);
    let (party, has) = choice(c, "edge.party", &w.party); let (mut above, mut p, mut z, mut tags) = (o.clone(), o.clone(), s.z.clone(), vec![]);
    for q in 0..16 { let e = &w.edges[q]; above.acc(&party[q]); carry_bit(c, &above); p.acc(&party[q].scale(q as u64 + 1)); let on = bit(c, "edge.bit", e.on); implies(c, "edge.party.some", &on, &has);
        let u = c.digest(&e.u); let g = com(c, "ed", &u, N(&e.s)).1; tags.extend(muld(c, &on, &g)); let (v, neg) = (c.mulk(&on, &u[0]), not(c, &above)); z = c.alu(&z, &v.xor(&neg.scale(!0)), &neg).0; }
    let row = kh(c, "row", &[W(&tags)]).1; let row = muld(c, &has, &row); below(c, "mix.cnt.range", &s.cnt, 8);
    let f = part_fact(c, &n1, &s.cnt, &p, &z, &s.cov, &t.shared, &d, &row); let f = seld(c, &mk, &f, &b);
    let (k, bare) = (keep(c, root, 2, &f, &w.keep), bit(c, "mix.bit", w.bare)); let out = seld(c, &bare, &k, &f); stage(c, &skip, root, &out)
}
#[derive(Clone, Default, Debug)] pub struct CoWit { pub sig: SigWit, pub part: PartWit, pub mix: MixWit }
pub fn co(c: &mut Cx, s: Scheme, root: &Dv, w: &CoWit) -> Dv { let r = sig(c, s, 1, 1, root, &w.sig); let r = part(c, 6, &r, &w.part); mix(c, 4, &r, &w.mix) }

#[derive(Clone, Default, Debug)]
pub struct CloseWit { pub skip: u64, pub m: Dg, pub com: Dg, pub flo: u64, pub n1: u64, pub d: Dg, /** tags[i][j] is read for j < i */ pub tags: [[Dg; 16]; 16], pub parts: Vec<PartIn>, pub keep: KeepWit }
pub fn close(c: &mut Cx, root: &Dv, w: &CloseWit) -> Dv {
    let (skip, t, n1, d, o) = (bit(c, "close.bit", w.skip), terms(c, &w.m, &w.com, w.flo), c.word(w.n1), c.digest(&w.d), Kv::default()); below(c, "parts.n1.range", &n1, 8);
    let low: Vec<Vec<Dv>> = (0..16).map(|i| (0..i).map(|j| c.digest(&w.tags[i][j])).collect()).collect(); let mut s = Sum { cnt: o.clone(), z: o.clone(), cov: zero() };
    for i in 0..16 { let tags: Vec<Kv> = (0..16).flat_map(|j| if j < i { low[i][j].clone() } else if j > i && base::on("close.symmetric") || j == i && base::on("close.diagonal") { low[j].get(i).cloned().unwrap_or_default() } else { c.digest(&w.tags[i][j]) }).collect();
        let (row, p) = (kh(c, "row", &[W(&tags)]).1, c.ck(i as u64 + 1)); let on = s.take(c, root, 6, &n1, &p, &t.shared, &d, &row, &w.parts.get(i).cloned().unwrap_or_default());
        let off = not(c, &on); is_zero(c, "close.absent", &off, &tags); }
    let run = not(c, &skip); same(c, "close.full", &run, &[s.cnt.clone()], &[n1.clone()]); nonzero_if(c, "close.some", &run, &[n1.clone(), o.clone(), o.clone(), o]);
    let b = bundle(c, &n1, &s.z, &t.m, &d); let out = keep(c, root, 0, &b, &w.keep); stage(c, &skip, root, &out)
}

#[derive(Clone, Default, Debug)] pub struct AsmSource { pub imp: Imp, pub t: Dg, pub anc: Dg, pub ring: Path }
#[derive(Clone, Default, Debug)] pub struct AsmEntry { pub v: Dg, pub from: [u64; 4], pub path: Path }
#[derive(Clone, Default, Debug)] pub struct AsmWit { pub skip: u64, pub anc: Anchor, pub src: [AsmSource; 4], pub entries: Vec<AsmEntry>, pub add: Vec<u64>, pub chain: ChainWit, pub keep: KeepWit }
pub fn asm(c: &mut Cx, n: usize, root: &Dv, w: &AsmWit) -> Dv { let (skip, anc) = (bit(c, "asm.bit", w.skip), anchor(c, &w.anc));
    let src: Vec<(Kv, Dv)> = w.src.iter().map(|s| { let (t, old) = (c.digest(&s.t), c.digest(&s.anc)); let a = at(c, &t, &old); let on = import_if(c, "asm.bit", &a, &s.imp, 6, root);
        chk(c, "asm.lift", |c| lift(c, &old, &s.ring, &anc, Some(&on))); (on, t) }).collect();
    let e: Vec<Dv> = (0..4 * n).map(|i| { let u = w.entries.get(i).cloned().unwrap_or_default(); let (s, on) = choice(c, "asm.from", &u.from); for j in 0..4 { implies(c, "asm.from.on", &s[j], &src[j].0); }
        let (t, v) = (pick(c, &s, &src.iter().map(|x| &x.1).collect::<Vec<_>>()), c.digest(&u.v)); import(c, &v, &u.path, 8, &on, &t); muld(c, &on, &v) }).collect();
    let mut t = chain(c, &anc, root, &w.chain);
    for (j, q) in e.chunks(4).enumerate() { let q = quad(c, q); let (u, b) = (sn(c, &t, &q), bit(c, "asm.bit", w.add.get(j).copied().unwrap_or(0))); t = seld(c, &b, &t, &u); }
    let t = sn(c, &t, &zero()); let t = at(c, &t, &anc.d); let out = keep(c, root, 1, &t, &w.keep); stage(c, &skip, root, &out)
}
#[derive(Clone, Default, Debug)] pub struct FinWit { pub close: CloseWit, pub asm: AsmWit }
pub fn fin(c: &mut Cx, root: &Dv, w: &FinWit) -> Dv { let r = close(c, root, &w.close); asm(c, 4, &r, &w.asm) }
#[derive(Clone, Default, Debug)] pub struct JoinWit { pub both: u64, pub fin: FinWit }
pub fn join(c: &mut Cx, roots: &[Dv], w: &JoinWit) -> Dv { let (u, b) = (sn(c, &roots[0], &roots[1]), bit(c, "join.bit", w.both)); let r = seld(c, &b, &roots[0], &u); fin(c, &r, &w.fin) }

#[derive(Clone, Default, Debug)] pub struct PickWit { pub entries: Vec<(Dg, Imp)>, /** the first entry alone, or the child's whole root */ pub form: [u64; 2] }
pub fn pick8(c: &mut Cx, p: &Params, root: &Dv, w: &PickWit) -> Dv {
    let e: Vec<Dv> = (0..8).map(|i| { let (v, imp) = w.entries.get(i).cloned().unwrap_or_default(); let v = c.digest(&v); let on = import_if(c, "pick.bit", &v, &imp, p.dr().min(32), root); muld(c, &on, &v) }).collect();
    let (l, r) = (quad(c, &e[..4]), quad(c, &e[4..])); let t = sn(c, &l, &r); let (s, any) = choice(c, "pick.form", &w.form); let none = not(c, &any); pick(c, &[s[0].clone(), s[1].clone(), none], &[&e[0], root, &t])
}
