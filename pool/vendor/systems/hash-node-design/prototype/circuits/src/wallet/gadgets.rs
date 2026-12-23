//! Gadgets of Section A.5.1. Selectors are words in the witness, so that a test can offer one that is not a bit.
use super::{open::Desc, sig::{Scheme, Sig}};
pub use facts::gadgets::*; use facts::{values::{Mask, Path, ALG_AP, PN}, *}; use prover::{circuit::*, field::kinv};

pub fn mul(c: &mut Cx, b: &Kv, x: &[Kv]) -> Vec<Kv> { sel(c, b, &vec![Kv::default(); x.len()], x) }
pub fn muld(c: &mut Cx, b: &Kv, x: &Dv) -> Dv { dv(&mul(c, b, x)) }
pub fn xord(a: &Dv, b: &Dv) -> Dv { std::array::from_fn(|i| a[i].xor(&b[i])) }
pub fn is_zero(c: &mut Cx, name: &'static str, g: &Kv, x: &[Kv]) { chk(c, name, |c| eq_if(c, g, x, &vec![Kv::default(); x.len()])) }
pub fn same(c: &mut Cx, name: &'static str, g: &Kv, x: &[Kv], y: &[Kv]) { chk(c, name, |c| eq_if(c, g, x, y)) }
/// A carry into an adder is proved to be a bit where it is read. Other checks already imply this.
pub fn carry_bit(c: &mut Cx, x: &Kv) { chk(c, "carry.bit", |c| c.enforce(x.f(), x.f(), x.f())) }
/// a implies b, for bits
pub fn implies(c: &mut Cx, name: &'static str, a: &Kv, b: &Kv) { let n = not(c, b); chk(c, name, |c| c.enforce(a.f(), n.f(), &Fv::default())) }
/// if g, then x <= y
pub fn leq_if(c: &mut Cx, name: &'static str, g: &Kv, x: &Kv, y: &Kv) { chk(c, name, |c| { let l = c.less(&[y.clone()], &[x.clone()]); c.enforce(g.f(), l.f(), &Fv::default()) }) }
pub fn below_if(c: &mut Cx, name: &'static str, g: &Kv, x: &Kv, n: u32) { chk(c, name, |c| { let h = base::andc(c, x, !0 << n); c.enforce(g.f(), h.f(), &Fv::default()) }) }
/// The first word of a fact: its kind and fields at the given shifts.
pub fn pack(c: &Cx, kind: u64, f: &[(&Kv, u32)]) -> Kv { f.iter().fold(c.ck(kind), |a, (x, s)| a.xor(&x.scale(1 << s))) }
pub fn fresh(c: &mut Cx, w: &[u64]) -> Vec<Kv> { w.iter().map(|x| c.word(*x)).collect() }
/// Selectors given word by word: at most one is nonzero. Returns them and their sum, which is proved to be a bit.
pub fn choice(c: &mut Cx, name: &'static str, w: &[u64]) -> (Vec<Kv>, Kv) { let mut run = Kv::default();
    let v = w.iter().enumerate().map(|(i, x)| { let b = c.word(*x); if i > 0 { chk(c, name, |c| c.enforce(run.f(), b.f(), &Fv::default())); } run = run.xor(&b); b }).collect();
    chk(c, name, |c| c.enforce(run.f(), run.f(), run.f())); (v, run) }
/// The value named by the selectors, or Z.
pub fn pick(c: &mut Cx, s: &[Kv], v: &[&Dv]) -> Dv { s.iter().zip(v).fold(zero(), |a, (b, x)| { let m = muld(c, b, x); xord(&a, &m) }) }

/// An import that may be off.
#[derive(Clone, Default, Debug)] pub struct Imp { pub on: u64, pub path: Path }
pub fn import_if(c: &mut Cx, name: &'static str, x: &Dv, w: &Imp, depth: usize, root: &Dv) -> Kv { let on = bit(c, name, w.on); import(c, x, &w.path, depth, &on, root); on }

/// Keep: drops = (on, l, r).
#[derive(Clone, Default, Debug)] pub struct KeepWit { pub drops: Vec<(u64, Dg, Dg)>, pub keep: u64 }
pub fn keep(c: &mut Cx, root: &Dv, n: usize, new: &Dv, w: &KeepWit) -> Dv { let mut u = root.clone();
    for i in 0..n { let (on, l, r) = w.drops.get(i).copied().unwrap_or_default(); let on = bit(c, "keep.bit", on); let (m, d) = kh(c, "st", &[N(&l), N(&r)]);
        same(c, "keep.open", &on, &d, &u); u = seld(c, &on, &u, &dv(&m)); }
    let k = bit(c, "keep.bit", w.keep); let u = muld(c, &k, &u); sn(c, &u, new) }

/// The expiry, with its epoch e = 2 half + odd, and even = half + odd.
pub struct Expiry { pub x: Kv, pub e: Kv, half: Kv, odd: Kv, even: Kv, lg: u32 }
pub fn expiry(c: &mut Cx, p: &Params, x: u64) -> Expiry { let h = base::hint("expiry.parts", &[x & (p.e() - 1), x >> p.lg_e & 1, x >> (p.lg_e + 1)]);
    let (lo, odd, half) = (c.word(h[0]), bit(c, "expiry.bit", h[1]), c.word(h[2])); below(c, "expiry.low", &lo, p.lg_e); below(c, "expiry.high", &half, 31 - p.lg_e);
    let e = odd.xor(&half.scale(2)); let even = c.alu(&half, &Kv::default(), &odd).0; Expiry { x: lo.xor(&e.scale(p.e())), e, half, odd, even, lg: p.lg_e } }
fn deadline(c: &mut Cx, name: &'static str, g: &Kv, dl: &Kv, x: &Expiry) { let d = sub(c, dl, &x.x); below_if(c, name, g, &d, x.lg + 1) }

/// A descriptor with its type's sign.
#[derive(Clone)] pub struct Opened { pub a: Dv, pub v: Kv, pub au: Dv, pub id: Dv, pub spend: Kv }
pub fn descriptor(c: &mut Cx, y: &Kv, spend: &Kv, d: &Desc) -> Opened { let (m, h) = kh(c, "cm", &[W(&[y.clone()]), N(&[d.v]), N(&d.au), N(&d.id)]);
    below(c, "value.max", &m[1], 51); Opened { a: com(c, "cm", &h, N(&d.s)).1, v: m[1].clone(), au: dv(&m[2..]), id: dv(&m[6..]), spend: spend.clone() } }

#[derive(Clone, Default, Debug)]
pub struct ActWit { pub on: u64, pub spend: u64, pub d: Desc, pub kind: u64, pub psi: Dg, pub rcm: (Dg, Mask), pub pk: Dg, pub l: [u64; 7], pub nk: (Dg, Mask), pub bl: (Dg, Mask),
    pub s1: Mask, pub dl: u64, pub theta0: [u64; 3], /** r_{k-1}, r_k, r_{k+1}, T_{k-1}, T_{k-2} */ pub field: [u64; 5], pub te: u64, pub path: Path }
/// An anchor with k - 1 and k + 1.
pub struct Near { pub a: Anc, pub km: Kv, pub kp: Kv }
pub fn near(c: &mut Cx, a: &values::Anchor) -> Near { let a = anchor(c, a); let (f, one) = (c.ck(!0), c.ck(1)); Near { km: add(c, &a.k, &f), kp: add(c, &a.k, &one), a } }

/// Act. Returns the bit on, the descriptor and the fact d.
pub fn act(c: &mut Cx, p: &Params, n: &Near, x: &Expiry, root: &Dv, w: &ActWit) -> (Kv, Opened, Dv) {
    let (on, spend) = (bit(c, "act.bit", w.on), bit(c, "act.type", w.spend)); let mut y = c.ck(2); y.acc(&spend.scale(3));
    let (sp, d) = (c.mulk(&on, &spend), descriptor(c, &y, &spend, &w.d)); let out = on.xor(&sp);
    let (m, h) = kh(c, "cm", &[N(&[w.kind]), W(&[d.v.clone()]), N(&w.psi), N(&w.rcm.0), N(&w.pk)]); let cm = com(c, "cm", &h, N(&w.rcm.1)).1;
    let (l, lam) = kh(c, "cm", &[N(&w.l), W(&[y])]);
    let (o, h) = kh(c, "ow", &[N(&w.nk.0), W(&d.au)]); let ow = com(c, "ow", &h, N(&w.nk.1)).1;
    let (b, h) = kh(c, "pk", &[W(&ow), N(&w.bl.0)]); let pk = com(c, "pk", &h, N(&w.bl.1)).1;
    let k = [(&o[..4], 0), (&m[6..10], 1), (&b[4..], 2)].iter().fold(zero(), |a, (key, j)| { let t = xof_half(c, key, &lam, *j, 0); xord(&a, &t) });
    let [t0, t1, t2] = [0, 1, 2].map(|t| c.ck(t));
    let even = [xof_block(c, &k, &[x.even.clone()], 3, &t0), xof_half(c, &k, &[x.even.clone()], 3, 1).to_vec()].concat();
    let odd = [xof_block(c, &k, &[x.half.clone()], 3, &t1)[4..].to_vec(), xof_block(c, &k, &[x.half.clone()], 3, &t2)].concat();
    let now = sel(c, &x.odd, &even, &odd); let next: Vec<Kv> = (0..12).map(|i| now[i].xor(&even[i]).xor(&odd[i])).collect();
    let nf = com(c, "cm", &lam, W(&now)).1; let (s1, tg1) = com(c, "cm", &lam, N(&w.s1)); let tg0 = seld(c, &spend, &cm, &nf);
    let (i, id) = kh(c, "id", &[W(&lam), N(&[w.dl]), N(&w.theta0)]);
    let head = pack(c, 2, &[(&x.x, 8)]); let fact = kh(c, "st", &[W(&[head]), W(&d.a), W(&tg0), W(&tg1)]).1;
    // an output
    is_zero(c, "act.out.kind", &out, &m[..1]); same(c, "act.out.au", &out, &l[..4], &d.au); same(c, "act.out.psi", &out, &m[2..6], &tg1); same(c, "act.out.id", &out, &d.id, &cm);
    // a spend
    same(c, "act.spend.cm", &sp, &l[..4], &cm); is_zero(c, "act.spend.zero", &sp, &l[5..7]); let e0 = c.mulk(&sp, &l[4]); below(c, "act.e0.range", &e0, 20);
    let (ones, one) = (c.ck(!0), c.ck(1)); let (age, fits, _) = c.alu(&x.e, &e0.xor(&ones), &one); chk(c, "act.e0.order", |c| c.eqk(&fits, &one));
    same(c, "act.spend.pk", &sp, &m[10..14], &pk); same(c, "act.spend.mask", &sp, &s1, &next); same(c, "act.spend.id", &sp, &d.id, &id); deadline(c, "act.spend.deadline", &sp, &i[4], x);
    let (f, any) = choice(c, "act.field", &w.field); chk(c, "act.field.spend", |c| c.eqk(&any, &sp)); let old = f[3].xor(&f[4]); let new = any.xor(&old);
    // a new note
    chk(c, "act.new.epoch", |c| for (s, j) in f.iter().zip([&n.km, &n.a.k, &n.kp]) { eq_if(c, s, &[e0.clone()], &[j.clone()]); }); below_if(c, "act.new.age", &new, &age, 1);
    // an old note
    let te = c.word(w.te); below(c, "act.te.range", &te, 20); chk(c, "act.old.te", |c| for (s, j) in f[3..].iter().zip([&n.a.k, &n.km]) { eq_if(c, s, &[te.clone()], &[j.clone()]); });
    let t = pick(c, &f[3..], &[&n.a.t[0], &n.a.t[1]]); nonzero_if(c, "act.old.link", &old, &t); let up1 = add(c, &te, &one); leq_if(c, "act.old.gap", &old, &x.e, &up1);
    let head = pack(c, 5, &[(&e0, 8), (&te, 32)]); let note = kh(c, "st", &[W(&[head]), W(&lam), W(&k), W(&t)]).1;
    // one climb serves both
    let (nt, st) = (base::kdom("nt"), base::kdom("st")); let key: Dv = std::array::from_fn(|i| c.ck(nt[i]).xor(&old.scale(nt[i] ^ st[i])));
    let mut v = vec![seld(c, &old, &cm, &note)]; for i in 0..p.dr() { let u = up(c, &key, &v[i], w.path.get(i)).1; v.push(u); }
    chk(c, "act.new.root", |c| for (s, r) in f.iter().zip(&n.a.r) { eq_if(c, s, &v[p.dr()], r); }); reaches(c, &v, w.path.len().min(p.dr()), &old, root);
    (on, d, fact)
}

#[derive(Clone, Default, Debug)] pub struct FeeWit { pub on: u64, pub d: Desc, pub rcm: Dg, pub pk: Dg, pub kf: Dg, pub cap: u64, pub dl: u64, pub fee: u64 }
pub fn fee(c: &mut Cx, x: &Expiry, w: &FeeWit) -> (Kv, Opened, Dv) { let (on, y) = (bit(c, "fee.bit", w.on), c.ck(3)); let d = descriptor(c, &y, &Kv::default(), &w.d);
    let (f, fo) = kh(c, "fo", &[N(&w.rcm), N(&w.pk), N(&w.kf), N(&[w.cap, w.dl])]); let fee = c.word(w.fee); let rest = sub(c, &d.v, &fee);
    let (u, z, one) = ([&d.a[..], &[fee.clone(), x.x.clone()]].concat(), Kv::default(), c.ck(1)); let s = [xof_block(c, &f[8..12], &u, 4, &z), xof_half(c, &f[8..12], &u, 4, 1).to_vec()].concat();
    let h = kh(c, "cm", &[W(&[one, rest]), W(&d.a), W(&f[..8])]).1; let cm = com(c, "cm", &h, W(&s)).1;
    let head = pack(c, 3, &[(&x.x, 8)]); let fact = kh(c, "st", &[W(&[head, fee.clone()]), W(&d.a), W(&cm)]).1;
    same(c, "fee.id", &on, &d.id, &fo); leq_if(c, "fee.cap", &on, &fee, &f[12]); leq_if(c, "fee.room", &on, &f[12], &d.v); deadline(c, "fee.deadline", &on, &f[13], x);
    (on, d, fact) }

/// The state of a walk.
#[derive(Clone)] pub struct Walk { pub pos: Kv, pub cnt: Kv, pub val: Kv, pub d: Dv, pub cov: Dv, pub ak: Vec<Kv> }
#[derive(Clone, Default, Debug)] pub struct WalkWit { pub imp: Imp, pub pos: u64, pub cnt: u64, pub val: u64, pub d: Dg, pub cov: Dg }
impl Walk {
    pub fn fact(&self, c: &mut Cx) -> Dv { let head = pack(c, 9, &[(&self.pos, 8), (&self.cnt, 16)]); kh(c, "st", &[W(&[head, self.val.clone()]), W(&self.d), W(&self.cov), W(&self.ak)]).1 }
    pub fn ranges(&self, c: &mut Cx, name: &'static str) { below(c, name, &self.pos, 8); below(c, name, &self.cnt, 8); }
    pub fn start(c: &mut Cx, ak: &[Kv], root: &Dv, w: &WalkWit) -> Walk { let f = fresh(c, &[&[w.pos, w.cnt, w.val][..], &w.d, &w.cov].concat());
        let s = Walk { pos: f[0].clone(), cnt: f[1].clone(), val: f[2].clone(), d: dv(&f[3..]), cov: dv(&f[7..]), ak: ak.to_vec() }; s.ranges(c, "walk.range.in");
        let d = s.fact(c); let on = import_if(c, "walk.bit", &d, &w.imp, 5, root); let off = not(c, &on); is_zero(c, "walk.zero", &off, &f); s }
    /// One cell. list: its descriptors; open: which are opened, with their openings; key: which account key each has. The test of pos is on if used.
    pub fn cell(&self, c: &mut Cx, used: &Kv, list: &[Dv], open: &[Kv], d: &[&Opened], key: &[[u64; 4]]) -> Walk { let (top, four) = (c.ck(236), c.ck(4));
        leq_if(c, "walk.room", used, &self.pos, &top); let pos = add(c, &self.pos, &four); let dd = kh(c, "D", &[W(&self.d), W(&list.concat())]).1;
        let mut carry = (0..4).fold(Kv::default(), |a, i| a.xor(&open[i].scale(1 << i)));
        let cov = std::array::from_fn(|i| { let lo = base::andc(c, &self.cov[i], !0 >> 4); let w = lo.scale(16).xor(&carry); carry = self.cov[i].xor(&lo).scale(kinv(1 << 60)); w });
        let mut val = self.val.clone();
        for i in 0..4 { let (s, any) = choice(c, "walk.key", &key[i]); chk(c, "walk.key.some", |c| c.eqk(&any, &open[i]));
            chk(c, "walk.key.same", |c| for j in 0..4 { eq_if(c, &s[j], &d[i].au, &self.ak[4 * j..4 * j + 4]); }); nonzero_if(c, "walk.key.nonzero", &open[i], &d[i].au);
            let (u, neg) = (c.mulk(&open[i], &d[i].v), not(c, &d[i].spend)); val = c.alu(&val, &u.xor(&neg.scale(!0)), &neg).0; }
        let cnt = c.alu(&self.cnt, &open[0], &open[1]).0; let cnt = c.alu(&cnt, &open[2], &open[3]).0; Walk { pos, cnt, val, d: dd, cov, ak: self.ak.clone() } }
}

/// The state of the signers on one message.
#[derive(Clone)] pub struct Ok { pub need: Kv, pub last: Kv, pub msg: Dv, pub ak: Vec<Kv> }
#[derive(Clone, Default, Debug)] pub struct OkWit { pub imp: Imp, pub need: u64, pub last: u64, pub ak: [Dg; 4] }
impl Ok {
    pub fn fact(&self, c: &mut Cx) -> Dv { let head = pack(c, 8, &[(&self.need, 8), (&self.last, 16)]); kh(c, "st", &[W(&[head]), W(&self.msg), W(&self.ak)]).1 }
    pub fn start(c: &mut Cx, msg: &Dv, root: &Dv, w: &OkWit) -> Ok { let f = fresh(c, &[&[w.need, w.last][..], &w.ak.concat()].concat());
        let s = Ok { need: f[0].clone(), last: f[1].clone(), msg: msg.clone(), ak: f[2..].to_vec() }; below(c, "ok.range", &s.need, 8); below(c, "ok.range", &s.last, 8);
        let d = s.fact(c); let on = import_if(c, "ok.bit", &d, &w.imp, 5, root); let off = not(c, &on); is_zero(c, "ok.zero", &off, &f); s }
}
#[derive(Clone, Default, Debug)]
pub struct SignerWit { pub on: u64, pub start: u64, /** the SIG is imported */ pub imported: u64, pub alg: u64, pub t: u64, pub kd: Dg, pub uw: Dg, pub leaf: Path, pub path: Path,
    /** key, message and signature of the check */ pub check: (Dg, Dg, Sig) }
/// The key and message of a signature check, in copy i if the circuit has copies.
pub fn check(c: &mut Cx, s: Scheme, i: usize, w: &SignerWit) -> (Dv, Dv) {
    c.copy(i, |c| { let (k, m) = (c.digest(&w.check.0), c.digest(&w.check.1)); s.verify_in(c, &w.check.2, &k, &m); (k, m) }) }
/// Signer. Returns the new state, and the SIG with the bit that says it must be imported.
pub fn signer(c: &mut Cx, s: &Ok, checked: Option<(Dv, Dv)>, w: &SignerWit) -> (Ok, Dv, Kv) {
    let (on, start, one) = (bit(c, "signer.bit", w.on), bit(c, "signer.bit", w.start), c.ck(1)); implies(c, "signer.start.on", &start, &on);
    let (m, mut u) = kh(c, "pl", &[N(&w.kd), N(&w.uw)]); let mut i = Kv::default();
    for l in 0..4 { let k = c.cd(&base::kdom(PN[l])); let (b, n) = up(c, &k, &u, w.leaf.get(l)); i.acc(&b.scale(1 << l)); u = n; }
    let (a, ak) = kh(c, "pol", &[N(&[w.alg, w.t]), W(&u)]); below(c, "signer.alg.range", &a[0], 8); below(c, "signer.t.range", &a[1], 4);
    is_zero(c, "signer.start.need", &start, &[s.need.clone()]); let go_on = on.xor(&start); same(c, "signer.policy", &go_on, &ak, &s.ak[..4]);
    let keys = sel(c, &start, &s.ak, &[&ak[..], &s.ak[..12]].concat()); let from = sel(c, &start, &[s.need.clone(), s.last.clone()], &[a[1].clone(), Kv::default()]);
    let ones = c.ck(!0); let (need, fits, _) = c.alu(&from[0], &on.xor(&ones), &one); chk(c, "signer.need", |c| c.eqk(&fits, &one));
    leq_if(c, "signer.rising", &on, &from[1], &i); let next = add(c, &i, &one); let last = c.selk(&on, &from[1], &next);
    let head = pack(c, 7, &[(&a[0], 8)]); let sig = kh(c, "st", &[W(&[head]), W(&m[..4]), W(&s.msg)]).1;
    let imp = match checked { None => on, Some((k, g)) => { let imp = bit(c, "signer.bit", w.imported); implies(c, "signer.import.on", &imp, &on); let (own, alg) = (on.xor(&imp), c.ck(ALG_AP));
        same(c, "signer.check.alg", &own, &a[..1], &[alg]); same(c, "signer.check.key", &own, &m[..4], &k); same(c, "signer.check.msg", &own, &s.msg, &g); imp } };
    (Ok { need, last, msg: s.msg.clone(), ak: keys }, sig, imp)
}

/// A source in the form at(sn(chain, rest), anc), lifted if on. Returns the chain, or Z.
#[derive(Clone, Default, Debug)] pub struct ChainWit { pub imp: Imp, pub chain: Dg, pub rest: Dg, pub anc: Dg, pub ring: Path }
pub fn chain(c: &mut Cx, anc: &Anc, root: &Dv, w: &ChainWit) -> Dv { let (m, t) = kh(c, "st", &[N(&w.chain), N(&w.rest)]); let old = c.digest(&w.anc); let s = at(c, &t, &old);
    let on = import_if(c, "chain.bit", &s, &w.imp, 5, root); chk(c, "chain.lift", |c| lift(c, &old, &w.ring, anc, Some(&on))); muld(c, &on, &dv(&m)) }
pub fn quad(c: &mut Cx, f: &[Dv]) -> Dv { let (l, r) = (sn(c, &f[0], &f[1]), sn(c, &f[2], &f[3])); sn(c, &l, &r) }
