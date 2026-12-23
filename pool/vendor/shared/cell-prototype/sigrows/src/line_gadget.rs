//! Line signature verifier as a gadget. Fr = how the byte transposition is checked: Sq unpacks every word column, Fold four columns from host hints.
use crate::line::*; use crate::*; use prover::{circuit::*, field::{kmul as km, F}}; use std::{array::from_fn as ar, cell::Cell};
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Fr { Sq, Fold }
pub const GB: u32 = 5; pub const GR: u32 = 7; type Ev = [Kv; 2];
thread_local!(pub static MUT: Cell<(usize, u64)> = const { Cell::new((!0, 0)) }; pub static HIT: Cell<&'static str> = const { Cell::new("") }; pub static CNT: Cell<usize> = const { Cell::new(0) });
thread_local!(/** if set, collects the words named ls.fold; the first 47 are the hints o', o, the nonce and y */ pub static HINTS: std::cell::RefCell<Option<Vec<u64>>> = const { std::cell::RefCell::new(None) });
/// every prover-chosen value passes here; MUT = (number, xor) changes one of them, n names the check that must catch it (empty: a later check)
fn mv(n: &'static str, v: u64) -> u64 { if n == "ls.fold" { HINTS.with_borrow_mut(|h| h.as_mut().map(|h| h.push(v))); } let k = CNT.get(); CNT.set(k + 1); if MUT.get().0 == k { HIT.set(n); v ^ MUT.get().1 } else { v } }
fn v2(a: &Ev) -> E { [a[0].v(), a[1].v()] } fn add(a: &Ev, b: &Ev) -> Ev { [a[0].xor(&b[0]), a[1].xor(&b[1])] } fn p3(w: &[Kv]) -> Fv { let mut v = w.to_vec(); v.resize(3, Kv::default()); Fv::pack(&v) }
fn sc(k: &Kv, c: u64) -> Kv { if c == 0 { Kv::default() } else { k.scale(c) } } fn kc(k: &Kv, c: E) -> Ev { [sc(k, c[0]), sc(k, c[1])] } fn mc(a: &Ev, c: E) -> Ev { add(&kc(&a[0], c), &kc(&a[1], em(c, [0, 1]))) }
fn sum(l: impl Iterator<Item = Ev>) -> Ev { let mut s = Ev::default(); for a in l { s[0].acc(&a[0]); s[1].acc(&a[1]); } s } fn ev(w: &[Kv]) -> Ev { [w[0].clone(), w[1].clone()] }
/// monomial coefficients over GF(256) of the Lagrange basis on the points 0..n
fn lag(n: usize) -> Vec<Vec<u8>> { (0..n as u8).map(|r| { let (mut p, mut d) = (vec![1u8], 1); for k in (0..n as u8).filter(|&k| k != r) { p.insert(0, 0); for j in 0..p.len() - 1 { p[j] ^= mul(k, p[j + 1]); } d = mul(d, r ^ k); } p.iter().map(|&a| mul(a, inv(d))).collect() }).collect() }
struct Kc { fm: Vec<[[E; 16]; 3]>, bi: Vec<Vec<E>>, dl: Vec<Vec<u64>>, zi: Vec<E>, l10: Vec<Vec<u8>>, l19: Vec<Vec<u8>> }
/// fm[i] = the forms on (s^(r+1), s^0, t^r) under the 2^i-th root; index u = i + 3 for the power phi^i, -3 <= i <= 4
fn kk() -> &'static Kc { static K: std::sync::OnceLock<Kc> = std::sync::OnceLock::new(); K.get_or_init(|| Kc { fm: (0..5).map(|i| { let mut f = [[[0; 2]; 16]; 3]; for p in 0..16 { let n = ef(es(io(NC[i]), be(p)), 128 - i); f[1][p] = n; f[2][sr(p)] = ef(es(io(MC[i]), be(p)), 128 - i);
        for d in 0..4 { let q = p / 4 * 4 + (p + d) % 4; f[0][q] = ea(f[0][q], es(io(IM[d]), n)); } } f }).collect(),
    bi: (0..8).map(|u| (0..TAU).map(|e| ef(be(e), (152 - 8 * u) % 128)).collect()).collect(), dl: (0..8).map(|u| (0..8).map(|j| kf(tb().dl[j], 8 * u + 40)).collect()).collect(), zi: (0..8).map(|u| ef([0, 1], 8 * u + 104)).collect(), l10: lag(10), l19: lag(19) }) }
struct G<'a> { nc: Kv, c: &'a mut Cx, fr: Fr, q: [Vec<(Kv, Kv)>; 2] }
impl G<'_> { fn w(&mut self, n: &'static str, v: u64) -> Kv { let v = mv(n, v); self.c.word(v) } fn e(&mut self, n: &'static str, v: E) -> Ev { [self.w(n, v[0]), self.w(n, v[1])] } fn ce(&self, v: E) -> Ev { [self.c.ck(v[0]), self.c.ck(v[1])] }
    /// a^2 = b, three words per gate
    fn isq(&mut self, i: usize, a: &Kv, b: &Kv) { self.q[i].push((a.clone(), b.clone())); if self.q[i].len() == 3 { self.flush(i) } }
    fn flush(&mut self, i: usize) { let mut q = std::mem::take(&mut self.q[i]); if q.is_empty() { return; } q.resize(3, Default::default()); let dl = self.fr == Fr::Sq; let a = Fv::pack(&[q[0].0.clone(), q[1].0.clone(), q[2].0.clone()]); let b = Fv::pack(&[q[0].1.clone(), q[2].1.clone(), q[1].1.xor(&q[2].1)]);
        chk(self.c, ["ls.sq", "ls.bit"][i], |c| if dl && (c.n.mul + c.n.dot) % 5 < 3 { c.dot_eq(&[(&a, &a)], &b) } else { c.enforce(&a, &a, &b) }); }
    fn sq(&mut self, a: &Kv, n: usize) -> Kv { let mut a = a.clone(); for _ in 0..n { let b = self.w("ls.sq", km(a.v(), a.v())); self.isq(0, &a, &b); a = b; } a }
    fn esq(&mut self, a: &Ev, n: usize) -> Ev { let (x, y) = (self.sq(&a[0], n), self.sq(&a[1], n)); add(&[x, Kv::default()], &kc(&y, ef([0, 1], n))) }
    fn phi(&mut self, a: &Kv, u: usize) -> Kv { if u == 3 { return a.clone(); } let o = kf(a.v(), 8 * u + 40);
        if u > 3 { return self.sq(a, 8 * (u - 3)); } let o = self.w("ls.sq", o); let t = self.sq(&o, 8 * (3 - u) - 1); self.isq(0, &t, a); o }
    /// y[u] = left component u of a word column; returns the eight merged byte rows
    fn switch(&mut self, y: &[Ev]) -> Vec<Ev> { let k = kk(); let m: Vec<Ev> = (0..8).map(|u| { let (a, b) = (self.phi(&y[u][0], u), self.phi(&y[u][1], u)); add(&[a, Kv::default()], &kc(&b, k.zi[u])) }).collect(); (0..8).map(|j| sum((0..8).map(|u| [m[u][0].scale(k.dl[u][j]), m[u][1].scale(k.dl[u][j])]))).collect() }
    /// sum of products in E: 8 per gate unreduced (3 words), at most 4 reduced (2 words, or none if the value is given)
    fn dot(&mut self, n: &'static str, p: &[(Ev, Ev)], out: Option<&Ev>) -> Ev { let (mut s, mut p) = (Ev::default(), p);
        while p.len() > 4 { let (g, r) = p.split_at(p.len().min(8)); p = r; let f: Vec<(Fv, Fv)> = g.iter().map(|x| (p3(&x.0), p3(&x.1))).collect(); let v = f.iter().fold(F::ZERO, |s, x| s + x.0.v * x.1.v); let o = v.0.map(|x| self.w(n, x));
            chk(self.c, n, |c| c.dot_eq(&f.iter().map(|x| (&x.0, &x.1)).collect::<Vec<_>>(), &Fv::pack(&o))); s = add(&s, &[o[0].xor(&o[2].scale(CZ)), o[1].xor(&o[2])]); }
        if p.is_empty() { if let Some(o) = out { chk(self.c, n, |c| c.eq(&p3(&s), &p3(o))); } return s; }
        let o = match out { Some(o) => add(o, &s), None => { let v = esum(p.iter().map(|x| em(v2(&x.0), v2(&x.1)))); self.e(n, v) } }; let f: Vec<(Fv, Fv)> = p.iter().flat_map(|x| [(x.0[0].f().clone(), p3(&x.1)), (x.0[1].f().clone(), p3(&mc(&x.1, [0, 1])))]).collect();
        chk(self.c, n, |c| c.dot_eq(&f.iter().map(|x| (&x.0, &x.1)).collect::<Vec<_>>(), &p3(&o))); add(&o, &s) }
    fn mul(&mut self, n: &'static str, a: &Ev, b: &Ev) -> Ev { self.dot(n, &[(a.clone(), b.clone())], None) }
    fn pw(&mut self, a: &Ev, n: usize) -> Vec<Ev> { let mut p = vec![self.ce([1, 0]), a.clone()]; for i in 2..=n { let x = if i & 1 == 0 { self.esq(&p[i / 2], 1) } else { self.mul("ls.pw", &p[i - 1], a) }; p.push(x); } p }
    fn inv(&mut self, n: &'static str, a: &Ev) -> Ev { let (i, o) = (self.e(n, einv(v2(a))), self.ce([1, 0])); self.dot(n, &[(i.clone(), a.clone())], Some(&o)); i }
    fn horner(&mut self, n: &'static str, co: &[Ev], x: &Ev) -> Ev { let mut s = co[co.len() - 1].clone(); for a in co.iter().rev().skip(1) { s = add(&self.mul(n, &s, x), a); } s }
    fn zero(&mut self, n: &'static str, x: &Kv, m: &Kv) { let a = and(self.c, x, m); chk(self.c, n, |c| c.eqk(&a, &Kv::default())); } fn low(&mut self, n: &'static str, x: &Kv, g: u32) { let m = self.c.ck((1 << g) - 1); self.zero(n, x, &m) }
    fn h(&mut self, z: Set, l: usize, e: usize, i: &Kv, mut w: Vec<In>, sel: Option<(&Dv, Kv)>) -> (Vec<Kv>, Dv) { let a = self.c.ck(z.ad(l, e)).xor(&i.scale(1 << 38)).xor(&self.nc); w.resize_with(12, || In::Zero); let w: [In; 12] = w.try_into().ok().unwrap();
        let lf = self.c.ck(prover::hash::LF); let (iv, o) = self.c.compress(&a, &lf, &w, sel); (iv.to_vec(), o) }
    fn chn(&mut self, z: Set, l: usize, st: &Dv, w: Vec<In>) -> (Vec<Kv>, Dv) { let (mut st, mut o, n, mut w) = (st.clone(), vec![], w.len().div_ceil(8), w.into_iter());
        for i in 0..n { let (k, ix) = (st.clone(), self.c.ck(i as u64)); let r = self.h(z, l, 15, &ix, k.iter().map(In::Wire).chain(w.by_ref().take(8).map(|x| x)).collect(), None); o.extend_from_slice(&r.0[4..]); st = r.1; } (o, st) }
    fn onehot(&mut self, a: usize, d: usize) -> Vec<Kv> { let mut o = vec![self.c.ck(1)]; for k in 1..a { let b = self.w("ls.digit", (k == d) as u64); o[0].acc(&b); o.push(b); } let t: Vec<Kv> = (0..a).map(|k| o[k].scale(1 << k)).collect(); let e = comb(&o, |k| 1 << k);
        chk(self.c, "ls.digit", |c| for (x, y) in o[1..].chunks(3).zip(t[1..].chunks(3)) { c.enforce(e.f(), &p3(x), &p3(y)) }); o } }
fn comb(o: &[Kv], f: impl Fn(usize) -> u64) -> Kv { let mut s = Kv::default(); for (k, b) in o.iter().enumerate() { s.acc(&sc(b, f(k))); } s }
fn new<'a>(n: &'static str, w: &[u64]) -> Vec<In<'a>> { w.iter().map(|&x| In::New(mv(n, x))).collect() }
fn form(f: &[E; 16], q: &[Ev]) -> Ev { sum((0..16).map(|p| mc(&q[p], f[p]))) } fn formv(f: &[E; 16], q: &[E; 16]) -> E { esum((0..16).map(|p| em(q[p], f[p]))) }
/// Host side of the fold: the six tables h[j][k] at the points k < 19 (j < 5: factor of beta_j; 5: products).
fn host(psi: &[E], ia: E, a10: E, v: &[&[u64]]) -> Vec<Vec<E>> { let (k, (qs, qt, _)) = (kk(), merge(v)); let mut h = vec![vec![]; 6]; let et: Vec<Vec<E>> = (0..5).map(|i| pw(em(psi[i], ia), 9)).collect(); let p10: Vec<E> = psi.iter().map(|&p| pw(p, 10)[10]).collect();
    for x in 0..19u8 { let l: Vec<u64> = k.l10.iter().map(|p| io(p.iter().rev().fold(0, |s, &c| mul(s, x) ^ c))).collect(); let f = |q: &Q| -> [E; 16] { ar(|p| esum((0..10).map(|r| es(l[r], q[r][p])))) }; let (s, t) = (f(&qs), f(&qt));
        for i in 0..5 { let la = esum((1..10).map(|r| es(l[r], et[i][r]))); h[i].push(ea(ea(em(la, formv(&k.fm[i][0], &s)), em(es(l[0], p10[i]), formv(&k.fm[i][1], &s))), em(em(psi[i], ea(la, [l[0], 0])), formv(&k.fm[i][2], &t)))); }
        h[5].push(em(a10, esum((0..16).map(|p| em(be(p), em(s[p], t[p])))))); } h }
pub fn verify_in(c: &mut Cx, z: Set, fr: Fr, ak: &[Kv], m: &Dv, s: &[u64]) { let mut s = s.to_vec(); s.resize(z.len(), 0); let (o_r, k, zk, lw) = (z.o_r(), kk(), Kv::default(), z.lw()); let four = z == Set::Four; let mut g = G { nc: Kv::default(), c, fr, q: Default::default() };
    let s0 = g.c.cd(&z.st0()); let (kap, a) = g.chn(z, 0, &s0, new("ls.ak", &s[..20])); chk(g.c, "ls.ak", |c| for i in 0..4 { c.eqk(&a[i], &ak[i]) });
    let (w, hi) = (g.w(if MUT.get().1 > M36 { "ls.salt" } else { "" }, s[o_r + 29]), g.c.ck(!M36)); g.zero("ls.salt", &w, &hi); g.nc = w;
    let (mut v, mut xb, mut oh, mut top): (Vec<Vec<Kv>>, Vec<Vec<Kv>>, Vec<Vec<Vec<Kv>>>, Vec<Dv>) = Default::default();
    for e in 0..TAU { let (t, x) = (&s[20 + e * z.tl()..][..z.tl()], s[o_r + 14 + e] as usize % z.n()); let b: Vec<Kv> = (0..8).map(|i| { let b = g.w("ls.bit", x as u64 >> i & 1); g.isq(1, &b, &b); b }).collect(); let xi = comb(&b, |i| 1 << i);
        let o: Vec<Vec<Kv>> = (0..=z.ht()).map(|l| if four && l < 4 { let (p, q) = (&b[2 * l], &b[2 * l + 1]); let r = g.w("ls.digit", km(p.v(), q.v())); chk(g.c, "ls.digit", |c| c.enforce(p.f(), q.f(), r.f())); vec![not(g.c, &p.xor(q).xor(&r)), p.xor(&r), q.xor(&r), r] } else { g.onehot(z.ar()[l], z.dg(x, l)) }).collect();
        let tv: Vec<u64> = z.ord().iter().map(|&i| t[i]).collect(); let (mut ve, mut y) = g.h(z, 0, e, &xi, new("", &tv[..12]), None);
        for (j, ch) in tv[12..].chunks(12 - lw).enumerate() { let r = g.h(z, j + 1, e, &xi, y[..lw].iter().map(In::Wire).chain(new("", ch)).collect(), None); ve.extend_from_slice(&r.0[lw..]); y = r.1; }
        let mut sb = t[z.vl()..].chunks(lw);
        for l in 0..z.ht() { let d = z.dg(x, l); let w: Vec<u64> = (0..z.ar()[l]).flat_map(|i| if i == d { (0..lw).map(|j| mv("ls.link", y[j].v())).collect() } else { sb.next().unwrap().iter().map(|&x| mv("", x)).collect::<Vec<_>>() }).collect();
            let a = z.nad(l + 1, l + 1); let mut ix = g.c.ck(a.1 as u64); for i in l + 1..=z.ht() { ix.acc(&comb(&o[i], |q| (q << z.nad(l + 1, i).2) as u64)); }
            let sel = (!four && on("ls.link")).then(|| (&y, comb(&o[l], |q| 3 << 2 * q))); let was = g.c.ok; let (iv, out) = g.h(z, a.0, e, &ix, w.iter().map(|&x| In::New(x)).collect(), sel); need("ls.link", g.c.ok == was);
            if four { let f: Vec<Fv> = iv.chunks(3).take(4).map(p3).collect(); chk(g.c, "ls.link", |c| c.dot_eq(&(0..4).map(|q| (o[l][q].f(), &f[q])).collect::<Vec<_>>(), &p3(&y[..3]))); } y = out; }
        v.push((0..52).map(|i| ve[z.ord().iter().position(|&j| j == i).unwrap()].clone()).collect()); xb.push(b); oh.push(o); top.push(y); }
    let st: Dv = ar(|i| ak[i].clone()); let c1 = g.chn(z, 1, &st, m.iter().chain(top.iter().flat_map(|y| &y[..lw])).map(In::Wire).collect()).1; g.nc = zk.clone();
    let (r, c2) = g.chn(z, 2, &c1, new("", &[&s[o_r..o_r + 4], &[s[o_r + 12]]].concat())); g.low("ls.g2", &c2[3], G2);
    let gp = [g.pw(&ev(&c1), 24), g.pw(&ev(&c1[2..]), 24)]; let gm = p3(&c2[..3]); let rv = (p3(&r[..3]).v + gm.v.mulk(r[3].v())).0.map(|x| g.w("ls.gr", x)); let rp = p3(&rv); chk(g.c, "ls.gr", |c| c.enforce(&gm, r[3].f(), &rp.add(&p3(&r[..3]))));
    let xf: Vec<Kv> = xb.iter().map(|b| comb(b, |i| io(1 << i))).collect(); let gv: Vec<Vec<Kv>> = v.iter().map(|v| (0..2).flat_map(|h| add(&g.dot("ls.g", &(0..24).map(|q| (gp[h][q + 1].clone(), ev(&v[py(q)..]))).collect::<Vec<_>>(), None), &ev(&v[8 + 2 * h..]))).collect()).collect();
    let mut psi = vec![ev(&c2)]; for _ in 0..4 { let p = g.esq(&psi[0], 1); psi.insert(0, p); } let al = g.pw(&psi[0], 10); let mut d = vec![sum((0..TAU).map(|e| kc(&xf[e], be(e))))]; for i in 0..3 { let p = g.esq(&d[i], 1); d.push(p); }
    let left = |p: usize, u: usize| sum((0..TAU).map(|e| kc(&v[e][p], k.bi[u][e]))); let quad = |g: &mut G, s: &[Ev], t: &[Ev]| g.dot("ls.quad", &(0..16).map(|p| (mc(&s[p], be(p)), t[p].clone())).collect::<Vec<_>>(), None);
    let (ia, c0, o, mut hv): (Ev, Ev, Vec<Ev>, Vec<Vec<E>>); let b0;
    let iv = g.inv("ls.inv", &al[1]); g.inv("ls.dnz", &d[0]); if fr == Fr::Fold { ia = iv; b0 = g.mul("ls.b0", &d[0], &ia); let vv: Vec<Vec<u64>> = v.iter().map(|v| v.iter().map(|x| x.v()).collect()).collect();
        hv = host(&psi.iter().map(v2).collect::<Vec<_>>(), v2(&ia), v2(&al[10]), &vv.iter().map(|x| &x[..]).collect::<Vec<_>>()); let t: Vec<E> = hv.iter().map(|h| esum((0..10).map(|r| em(v2(&al[r]), h[r])))).collect();
        let t = [ea(t[5], em(v2(&b0), t[0])), t[1], t[2], t[3], t[4]].concat(); o = t.chunks(2).map(|t| g.e("ls.fold", [t[0], t[1]])).collect(); c0 = o[0].clone();
    } else { let mut q = |p: usize| -> Vec<Ev> { (0..2).flat_map(|j| g.switch(&(0..8).map(|u| left(p + j, u)).collect::<Vec<_>>())).collect() }; let (qs, qt): (Vec<_>, Vec<_>) = (0..10).map(|r| (q(ps(r)), q(pt(r)))).unzip();
        let co = |i: usize| -> Vec<Ev> { (0..10).map(|r| add(&form(&k.fm[i][r / 9], &qs[(r + 1) % 10]), &form(&k.fm[i][2], &qt[r]))).collect() }; let qq: Vec<Ev> = (0..10).map(|r| quad(&mut g, &qs[r], &qt[r])).collect();
        o = (0..5).map(|i| g.horner("ls.lin", &co(i), &psi[i])).collect(); let q = g.horner("ls.quad", &qq, &al[1]); c0 = g.dot("ls.quad", &[(q, al[10].clone()), (d[0].clone(), o[0].clone())], None); ia = al[0].clone(); b0 = ia.clone(); hv = vec![]; }
    let aw: Vec<Kv> = s[o_r + 4..o_r + 12].iter().map(|&x| g.w("", x)).collect(); let mut y = add(&ev(&kap), &g.dot("ls.z", &(1..10).map(|r| (al[r].clone(), ev(&kap[2 * r..]))).chain([(mc(&al[10], [255, 255]), sum(al[..10].iter().cloned()))]).collect::<Vec<_>>(), None));
    y = add(&g.mul("ls.z", &y, &d[0]), &ev(&aw));
    for i in 0..4 { let u = g.esq(&sum((0..TAU).map(|e| mc(&ev(&v[e][pu(i)..]), be(e)))), i); let t = g.esq(&o[i + 1], i + 1); y = add(&g.dot("ls.z", &[(y, d[i].clone()), (ia.clone(), t)], None), &u); if i == 0 { y = add(&y, &c0) } if i < 3 { y = add(&y, &ev(&aw[2 * i + 2..])) } }
    let pv: Vec<u64> = (0..TAU).flat_map(|e| (p3(&gv[e][..3]).v + gm.v.mulk(gv[e][3].v()) + rp.v.mulk(xf[e].v())).0).collect();
    let (p, c3) = g.chn(z, 3, &c2, new("ls.p", &pv).into_iter().chain(aw.iter().chain(&y).map(In::Wire)).chain(new("", &[s[o_r + 13]])).collect());
    chk(g.c, "ls.p", |c| for e in 0..TAU { c.dot_eq(&[(&gm, gv[e][3].f()), (&rp, xf[e].f())], &p3(&gv[e][..3]).add(&p3(&p[3 * e..3 * e + 3]))) }); g.low("ls.g3", &c3[2], G3 - 8);
    for h in 0..2 { let es = 8 * h..TAU.min(8 * h + 8); let x = comb(&xb[es.clone()].concat(), |i| 1 << i); chk(g.c, "ls.x", |c| c.eqk(&x, &c3[h]));
        if !four { let mut t: Option<Kv> = None; for l in (0..=z.ht()).filter(|&l| z.ar()[l] > 1) { let mut u = zk.clone(); for e in es.clone() { u.acc(&comb(&oh[e][l], |q| ((q * z.pw(l)) as u64) << 8 * (e % 8))); } t = Some(t.map_or(u.clone(), |t| g.c.alu(&t, &u, &zk).0)); } chk(g.c, "ls.radix", |c| c.eqk(&t.unwrap(), &x)); } }
    if fr == Fr::Fold { let (ow, live) = (o[1..].concat(), g.c.mode != Mode::Setup); let ov: Vec<u64> = ow.iter().map(|x| x.v()).collect(); hv[5] = (0..19).map(|q| ea(hv[5][q], em(v2(&b0), hv[0][q]))).collect();
        let (nc, hh) = (0..).find_map(|n| { let b = z.hn(4, 15, 0, n, &[&val(&c3), &ov[..]].concat()); if live && (b[3] & (1 << GB) - 1 != 0) == hint("ls.gb", &[]).is_empty() { return None; } let p = pw([b[0], b[1]], 4);
            let h: Vec<u64> = (1..19).flat_map(|q| ea(hv[5][q], esum((1..5).map(|i| em(p[i], hv[i][q]))))).collect(); (!live || (z.chn(5, b, &h)[3] & (1 << GR) - 1 == 0) == hint("ls.grho", &[]).is_empty()).then_some((n, h)) }).unwrap();
        let w = g.w(if MUT.get().1 > M36 { "ls.nonce" } else { "ls.fold" }, nc); g.zero("ls.nonce", &w, &hi); g.nc = w;
        let c4 = g.chn(z, 4, &c3, ow.iter().map(In::Wire).collect()).1; g.nc = zk.clone(); g.low("ls.gb", &c4[3], GB); let (h, c5) = g.chn(z, 5, &c4, new("ls.fold", &hh)); g.low("ls.grho", &c5[3], GR);
        let mut bt = g.pw(&ev(&c4), 4); bt[0] = b0; let h0 = add(&c0, &g.dot("ls.h0", &(1..10).map(|r| (al[r].clone(), ev(&h[2 * r - 2..]))).chain((1..5).map(|i| (bt[i].clone(), o[i].clone()))).collect::<Vec<_>>(), None));
        let mut rho = vec![ev(&c5)]; for _ in 0..7 { let p = g.esq(&rho[0], 8); rho.insert(0, p); } // rho[u] = phi^(3-u) of the challenge rho[3]
        let bas = |l: &Vec<Vec<u8>>, p: &[Ev]| -> Vec<Ev> { l.iter().map(|c| sum(c.iter().zip(p).map(|(&c, p)| [sc(&p[0], io(c)), sc(&p[1], io(c))]))).collect() }; let mut mu = vec![];
        let la: Vec<Vec<Ev>> = (0..8).map(|u| { let p = g.pw(&rho[u], if u == 3 { 18 } else { 9 }); if u == 3 { mu = bas(&k.l19, &p); } bas(&k.l10, &p) }).collect();
        let mut q = |f: fn(usize) -> usize| -> Vec<Ev> { (0..2).flat_map(|j| { let y: Vec<Ev> = (0..8).map(|u| g.dot("ls.left", &(0..10).map(|r| (la[u][r].clone(), left(f(r) + j, u))).collect::<Vec<_>>(), None)).collect(); g.switch(&y) }).collect() }; let (qs, qt) = (q(ps), q(pt));
        let p5 = g.mul("ls.pw", &psi[2], &psi[4]); let mut p10 = vec![g.esq(&p5, 1)]; for _ in 0..3 { let p = g.esq(&p10[0], 1); p10.insert(0, p); } p10.insert(0, al[10].clone()); let l0 = &la[3][0];
        let mut t = vec![(al[10].clone(), quad(&mut g, &qs, &qt))];
        for i in 0..5 { let (l, pl) = if i == 0 { (al[0].clone(), al[1].clone()) } else { let et = g.mul("ls.lin", &psi[i], &ia); let l = g.horner("ls.lin", &la[3], &et); (l.clone(), g.mul("ls.lin", &l, &psi[i])) }; let pi = g.mul("ls.lin", &p10[i], l0);
            t.push((bt[i].clone(), g.dot("ls.lin", &[(form(&k.fm[i][0], &qs), add(&l, l0)), (form(&k.fm[i][1], &qs), pi), (form(&k.fm[i][2], &qt), pl)], None))); }
        t.push((mu[0].clone(), h0)); t.extend((1..19).map(|q| (mu[q].clone(), ev(&h[2 * q - 2..])))); g.dot("ls.fold", &t, Some(&Ev::default())); }
    g.flush(0); g.flush(1); }
