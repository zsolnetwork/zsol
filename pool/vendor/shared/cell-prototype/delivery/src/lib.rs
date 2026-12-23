//! KEM slot and keys, address, label, notes, envelope, scan, disclosure. Pure functions; native code only.
pub mod hash; pub mod slot; pub mod code; pub mod table; pub mod l34; pub mod l35;
pub use slot::{Dk, Mk, Mu, Stock, Toy, D}; pub use l34::L34; pub use l35::L35; use base::*; use hash::*;
pub type Nn = [u8; 24]; pub type Adr = [u8; 48]; pub type Text = [u8; 512]; pub type Mem = [u8; 528]; pub const VMAX: u64 = 1 << 51; pub const VER: u8 = 1;
fn ck(n: &'static str, ok: bool) -> bool { ok | !on(n) }
macro_rules! must { ($n:expr, $c:expr) => { if !ck($n, $c) { return Err($n); } } }
// ---- circuit hashes
pub fn h_ow(nk: &Dg, pol: &Dg) -> Dg { hk("ow", &[*nk, *pol].concat()) } pub fn h_pk(ow: &Dg, bl: &Dg) -> Dg { hk("pk", &[*ow, *bl].concat()) }
pub fn h_leaf(cm: &Dg, w: [u64; 4]) -> Dg { hk("leaf", &[*cm, w].concat()) } pub fn h_nf(nk: &Dg, rcm: &Dg, lam: &Dg, bl: &Dg) -> Dg { hk("nf", &[*nk, *rcm, *lam, *bl].concat()) }
pub fn h_pol(alg: u64, t: u64, kr: &Dg) -> Dg { hk("pol", &[&[alg, t][..], kr].concat()) } pub const PN: [&str; 4] = ["pn0", "pn1", "pn2", "pn3"];
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Note { pub v: u64, pub rho: Dg, pub rcm: Dg, pub pk: Dg }
impl Note { pub fn cm(&self) -> Dg { hk("cm", &[&[0, self.v][..], &self.rho, &self.rcm, &self.pk].concat()) } }
// ---- keys
#[derive(Clone, Debug, PartialEq)] pub struct Member { pub ak: Dg, pub uw: Dg, pub c: Dg }
/// fvk. alg is fixed by ver and carried for tests.
#[derive(Clone, Debug, PartialEq)] pub struct Fvk { pub alg: u8, pub shared: bool, pub t: u8, pub idx: u8, pub members: Vec<Member> }
#[derive(Clone, Debug, PartialEq)] pub struct Pak { pub nk: Dg, pub alg: u64, pub t: u64, pub leaves: [Dg; 16] }
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Ivk { pub ow: Dg, pub iv: Dg } #[derive(Clone, Copy, Debug, PartialEq)] pub struct Chg { pub chg: Dg, pub ow: Dg }
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Ovk(pub Dg); #[derive(Clone, Copy, Debug, PartialEq)] pub struct Dtk(pub Dg);
#[derive(Clone, Debug)] pub struct Keys { pub pak: Pak, pub pol: Dg, pub ivk: Ivk, pub chg: Chg, pub ovk: Ovk, /** hedge key of a host without hk */ pub hedge: Dg }
impl Pak { pub fn path(&self, mut i: usize) -> ([Dg; 4], Dg) { let (mut l, mut p) = (self.leaves.to_vec(), [Z; 4]); for j in 0..4 { p[j] = l[i ^ 1]; i /= 2; l = l.chunks(2).map(|c| hk(PN[j], &c.concat())).collect() } (p, l[0]) }
    pub fn kr(&self) -> Dg { self.path(0).1 } pub fn pol(&self) -> Dg { h_pol(self.alg, self.t, &self.kr()) } }
pub fn path(shared: bool, idx: u8) -> Vec<u8> { vec![NET, VER, shared as u8, idx] }
/// the upgrade word
pub fn uw(seed: &Dg, path: &[u8]) -> Dg { f(seed, "uw", &[path]) }
pub fn hedge_key(seed: &Dg, acc: &Dg) -> Dg { f(seed, "hedge", &[&by(acc)]) }
/// view bytes c of a member; roster = empty (single) or t and all (ak, uw)
pub fn view_bytes(seed: &Dg, path: &[u8], roster: &[u8]) -> Dg { f(seed, "view", &[path, roster]) }
impl Fvk { pub fn single(alg: u8, seed: &Dg, idx: u8, ak: Dg, uw: Dg) -> Fvk { let p = path(false, idx); Fvk { alg, shared: false, t: 1, idx, members: vec![Member { ak, uw, c: view_bytes(seed, &p, &[]) }] } }
    pub fn enc(&self) -> Vec<u8> { let mut o = [&path(self.shared, self.idx)[..], &[self.alg, self.t, self.members.len() as u8]].concat(); for m in &self.members { o.extend(bytes(&[m.ak, m.uw, m.c].concat())) } o }
    pub fn acc(&self) -> Dg { hh("acc", &[&self.enc()]) }
    pub fn check(&self) -> Result<(), &'static str> { let n = self.members.len(); must!("z.tn", 1 <= self.t && self.t as usize <= n && n <= 15 && self.idx < 64 && (self.shared || n == 1)); must!("z.sorted", self.members.windows(2).all(|w| by(&w[0].ak) < by(&w[1].ak)));
        let a: Vec<Dg> = self.members.iter().flat_map(|m| [m.ak, m.c]).collect(); must!("z.distinct", (0..2 * n).all(|i| !a[..i].contains(&a[i]))); Ok(()) }
    pub fn keys(&self) -> Keys { let vs = hh("view", &[&self.enc()]);
        let leaves = std::array::from_fn(|i| if i == 15 { hk("plf", &hh("bind", &[&by(&vs)])) } else if let Some(m) = self.members.get(i) { hk("pl", &[m.ak, m.uw].concat()) } else { hk("plf", &f(&vs, "fill", &[&[i as u8]])) });
        let mut pak = Pak { nk: Z, alg: self.alg as u64, t: self.t as u64, leaves }; let pol = pak.pol(); pak.nk = hh("nk", &[&fa::<32>(&vs, "nk", &[]), &by(&pol)]); let ow = h_ow(&pak.nk, &pol);
        Keys { pak, pol, ivk: Ivk { ow, iv: f(&vs, "iv", &[]) }, chg: Chg { chg: f(&vs, "chg", &[]), ow }, ovk: Ovk(f(&vs, "ovk", &[])), hedge: f(&vs, "vs.hedge", &[]) } } }
// ---- address
#[derive(Clone, Debug, PartialEq)] pub struct Address { pub pk: Dg, pub d: D, pub sg: Dg, pub ek: Vec<u8>, pub id: u8, pub au: D }
impl Address { pub fn body(&self) -> Vec<u8> { [&[VER, NET, self.id][..], &self.d, &by(&self.sg), &self.ek].concat() } pub fn enc(&self) -> Vec<u8> { [&by(&self.pk)[..], &self.body(), &self.au].concat() }
    pub fn mk_au(&self) -> D { self.fp()[..16].try_into().unwrap() }
    /// what screens show
    pub fn fp(&self) -> Mu { ga("au", &[opt("au.pk", &by(&self.pk)), opt("au.body", &self.body())]) } pub fn fix(mut self) -> Address { self.au = self.mk_au(); self }
    pub fn adr(&self) -> Adr { [&by(&self.pk)[..], &self.au].concat().try_into().unwrap() }
    /// Ok = payable
    pub fn parse<K: Dk>(b: &[u8]) -> Result<Address, &'static str> { let e = 83 + K::EK; if b.len() != e + 16 || !K::valid(&b[83..e]) { return Err("adr.len") } must!("adr.net", b[32..35] == [VER, NET, K::ID]);
        let a = Address { pk: dg(b), d: b[35..51].try_into().unwrap(), sg: dg(&b[51..]), ek: b[83..e].into(), id: b[34], au: b[e..].try_into().unwrap() }; must!("adr.au", a.mk_au() == a.au); Ok(a) } }
/// Expanded keys (a cache, functions of dtk or ivk alone).
pub struct Det<K: Dk> { pub dt: Dg, pub sk: K::Sk } pub struct Inc<K: Dk> { pub ow: Dg, pub dk: Dg, pub det: Det<K> }
impl Dtk { pub fn expand<K: Dk>(&self) -> Det<K> { Det { dt: self.0, sk: K::key(&f(&self.0, "kem", &[K::hid()])) } } }
impl Ivk { pub fn dtk(&self) -> Dtk { Dtk(f(&self.iv, "dt", &[&by(&self.ow)])) } pub fn expand<K: Dk>(&self) -> Inc<K> { Inc { ow: self.ow, dk: f(&self.iv, "dk", &[&by(&self.ow)]), det: self.dtk().expand() } } }
impl<K: Dk> Det<K> { pub fn sg(&self, d: &D) -> Dg { f(&self.dt, "sg", &[opt("sg.id", K::hid()), d]) } pub fn detect(&self, o: &Slot) -> Option<(D, Mu)> { let (ok, d, mu) = K::dec(&self.sk, &|d| self.sg(d), o.c?, &o.ad); ok.then_some((d, mu)) } }
impl<K: Dk> Inc<K> { pub fn bl(&self, d: &D) -> Dg { f(&f(&self.dk, "bk", &[opt("bk.id", K::hid()), d]), "bl", &[&by(&self.ow)]) } pub fn dflt(&self) -> D { fa(&self.dk, "dflt", &[K::hid()]) }
    pub fn d_rnd(&self, z: &Dg) -> D { fa(&self.dk, "rnd", &[K::hid(), &by(z)]) } pub fn d_at(&self, i: u64) -> D { fa(&self.dk, "num", &[K::hid(), &i.to_le_bytes()]) }
    pub fn address(&self, d: &D) -> Address { let sg = self.det.sg(d); Address { pk: h_pk(&self.ow, &self.bl(d)), d: *d, sg, ek: K::addr(&self.det.sk, d, &sg), id: K::ID, au: [0; 16] }.fix() } }
// ---- labels and wire
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Label { pub ad: Dg, pub rho: Dg, pub mint: bool }
pub fn label(nf: &Dg, n: &Nn, j: u8) -> Label { Label { ad: b2("pq.label", &[&[NET, 0][..], opt("ad.nf", &by(nf)), opt("ad.n", n), opt("ad.j", &[j])].concat()), rho: *nf, mint: false } }
pub fn mint_label(height: u64, prev: &Dg, index: u64, mu: u64, n: &Nn) -> Label { let ad = b2("pq.label", &[&[NET, 1][..], opt("ad.height", &height.to_le_bytes()), opt("ad.prev", &by(prev)), opt("ad.index", &index.to_le_bytes()), opt("ad.mu", &mu.to_le_bytes()), opt("ad.n", n)].concat()); Label { ad, rho: ad, mint: true } }
#[derive(Clone, Debug, PartialEq)] pub struct Cell { pub nf: [Dg; 2], pub cm: [Dg; 2], pub n: Nn, pub hdr: [u64; 2], pub c: Vec<u8>, pub out: Adr, pub mem: Mem }
#[derive(Clone, Debug, PartialEq)] pub struct Mint { pub mu: u64, pub cm: Dg, pub n: Nn, pub c: Vec<u8>, pub out: Adr, pub mem: Mem }
/// One output as a scanner sees it; w = the leaf words [mode, amt, w2, w3].
#[derive(Clone, Debug)] pub struct Slot<'a> { pub ad: Dg, pub rho: Dg, pub w: [u64; 4], pub cm: Dg, pub hdr: u64, pub c: Option<&'a [u8]>, pub out: Option<&'a Adr>, pub mem: Option<&'a Mem> }
impl Cell { /// amt0 = phi for cell 0, else 0
    pub fn slot(&self, j: usize, amt0: u64) -> Slot<'_> { let l = label(&self.nf[j], &self.n, j as u8); let k = j == 1; Slot { ad: l.ad, rho: l.rho, w: [0, if k { 0 } else { amt0 }, 0, 0], cm: self.cm[j], hdr: self.hdr[j], c: k.then_some(&self.c[..]), out: k.then_some(&self.out), mem: k.then_some(&self.mem) } }
    pub fn new(nf: [Dg; 2], n: Nn, o0: &Made, o1: &Made) -> Cell { Cell { nf, n, cm: [o0.cm, o1.cm], hdr: [o0.hdr, o1.hdr], c: o1.c.clone(), out: o1.out, mem: o1.mem } } }
impl Mint { pub fn slot(&self, height: u64, prev: &Dg, index: u64) -> Slot<'_> { let l = mint_label(height, prev, index, self.mu, &self.n); Slot { ad: l.ad, rho: l.rho, w: [1, self.mu, height, index], cm: self.cm, hdr: 0, c: Some(&self.c), out: Some(&self.out), mem: Some(&self.mem) } } }
// ---- notes
pub fn pad(k: &Dg, cm: &Dg) -> u64 { u64::from_le_bytes(fa(k, "pad", &[opt("pad.cm", &by(cm))])) }
pub fn derive(k: &Dg, pk: &Dg, v: u64, rho: &Dg) -> Note { Note { v, rho: *rho, pk: *pk, rcm: f(k, "rcm", &[&by(pk), &v.to_le_bytes(), &by(rho)]) } }
pub fn note(k: &Dg, pk: &Dg, v: u64, rho: &Dg) -> (Note, Dg, u64) { let n = derive(k, pk, v, rho); let cm = n.cm(); (n, cm, v ^ pad(k, &cm)) }
/// (verdict, note, value)
pub fn open(k: &Dg, pk: &Dg, o: &Slot) -> (bool, Note, u64) { let mint = o.w[0] == 1; let p = if mint { 0 } else { o.hdr ^ pad(k, &o.cm) }; let n = derive(k, pk, p % VMAX, &o.rho);
    (ck("open.zero", p < VMAX) & ck("open.cm", n.cm() == o.cm) & ck("open.amt", mint | (o.w[1] <= n.v)), n, if mint { o.w[1] } else { n.v.wrapping_sub(o.w[1]) }) }
pub fn text(s: &[u8]) -> Text { let mut t = [0; 512]; t[..s.len()].copy_from_slice(s); t[s.len()] = 128; t } // at most 511 bytes
pub fn untext(t: &Text) -> Option<&[u8]> { let i = t.iter().rposition(|x| *x != 0)?; (t[i] == 128).then(|| &t[..i]) }
fn mac(k: &Dg, ad: &Dg, cm: &Dg, t: &[u8]) -> D { fa(k, "mem.mac", &[&by(ad), opt("mem.cm", &by(cm)), t]) }
pub fn seal(k: &Dg, ad: &Dg, cm: &Dg, t: &Text) -> Mem { let k = &f(k, "mem", &[]); let m = mac(k, ad, cm, t); [&m[..], &xor::<512>(t, &fa::<512>(k, "mem.pad", &[&m]))].concat().try_into().unwrap() }
/// None = "no memo"; credit never depends on it
pub fn memo(k: &Dg, o: &Slot) -> Option<Text> { let m = o.mem?; let k = &f(k, "mem", &[]); let t: Text = xor(&m[16..], &fa::<512>(k, "mem.pad", &[&m[..16]])); ck("mem.mac", eq(&mac(k, &o.ad, &o.cm, &t), &m[..16])).then_some(t) }
#[derive(Clone, Debug, PartialEq)] pub struct Made { pub note: Note, pub cm: Dg, pub hdr: u64, pub k: Dg, pub c: Vec<u8>, pub out: Adr, pub mem: Mem }
#[derive(Clone, Debug, PartialEq)] pub struct Found { pub note: Note, pub bl: Dg, pub w: [u64; 4], pub val: u64, pub k: Dg, pub d: Option<D>, pub mu: Option<Mu> }
impl Found { pub fn lam(&self) -> Dg { h_leaf(&self.note.cm(), self.w) } pub fn nf(&self, nk: &Dg) -> Dg { h_nf(nk, &self.note.rcm, &self.lam(), &self.bl) } }
#[derive(Clone, Debug, PartialEq)] pub struct Sent { pub adr: Adr, pub d: D, pub mu: Mu, pub k: Dg, pub note: Note, pub val: u64 }
pub fn note_key(mu: &Mu, ad: &Dg, d: &D, pk: &Dg) -> Dg { g("note", &[mu, opt("k.ad", &by(ad)), d, opt("k.pk", &by(pk))]) }
/// the note key with the DK's refusal of a non-canonical mu; every caller in this crate uses it
pub fn nkey<K: Dk>(mu: &Mu, ad: &Dg, d: &D, pk: &Dg) -> Dg { assert!(K::canon(mu), "mu refused"); note_key(mu, ad, d, pk) }
impl Chg { fn key(&self, ad: &Dg) -> (Dg, Dg, Dg) { let k = f(&self.chg, "note", &[&by(ad)]); let bl = f(&k, "bl", &[&by(&self.ow)]); (k, bl, h_pk(&self.ow, &bl)) }
    pub fn own0(&self, l: &Label, v: u64) -> Made { let (k, _, pk) = self.key(&l.ad); let (note, cm, hdr) = note(&k, &pk, v, &l.rho); Made { note, cm, hdr, k, c: vec![], out: [0; 48], mem: [0; 528] } }
    /// fill = the build coin r; c and out are F(r; tag, a), a the action index
    pub fn own1<K: Dk>(&self, l: &Label, v: u64, t: &Text, r: &Dg, a: u64) -> Made { let mut m = self.own0(l, v); m.c = K::fill(&f(r, "fill.c", &[&a.to_le_bytes()])); m.out = fa(r, "fill.out", &[&a.to_le_bytes()]); m.mem = seal(&m.k, &l.ad, &m.cm, t); m }
    pub fn scan(&self, o: &Slot) -> Option<Found> { let (k, bl, pk) = self.key(&o.ad); let (ok, note, val) = open(&k, &pk, o); (ok & (o.w[0] == 0)).then_some(Found { note, bl, w: o.w, val, k, d: None, mu: None }) }
    /// dummy input: a zero note of this account, in no tree
    pub fn dummy(&self, n: &Nn, j: u8) -> Found { let x: [u8; 96] = fa(&self.chg, "dum", &[&by(&self.ow), n, opt("dum.j", &[j])]); let bl = dg(&x[64..]); Found { note: Note { v: 0, rho: dg(&x), rcm: dg(&x[32..]), pk: h_pk(&self.ow, &bl) }, bl, w: [0; 4], val: 0, k: Z, d: None, mu: None } }
    /// device check of an own output
    pub fn check(&self, o: &Slot, v: u64) -> Result<(), &'static str> { let m = self.own0(&Label { ad: o.ad, rho: o.rho, mint: false }, v); must!("dev.own.v", v < VMAX); must!("dev.own.cm", m.cm == o.cm); must!("dev.own.hdr", m.hdr == o.hdr); Ok(()) } }
/// The sender's half given the seed (out left zero); mint labels force v = 0.
pub fn send<K: Dk>(a: &Address, l: &Label, mu: &Mu, v: u64, t: &Text) -> Made { let c = K::enc(&a.d, &a.sg, &a.ek, mu, &l.ad); assert_eq!(c.len(), K::CT, "mu refused"); let k = nkey::<K>(mu, &l.ad, &a.d, &a.pk); let (note, cm, hdr) = note(&k, &a.pk, v * !l.mint as u64, &l.rho); Made { note, cm, hdr, k, c, out: [0; 48], mem: seal(&k, &l.ad, &cm, t) } }
impl Ovk { pub fn seed<K: Dk>(&self, ad: &Dg, adr: &Adr, fs: &Dg) -> Mu { K::seed(fa(&self.0, "seed", &[K::hid(), opt("seed.ad", &by(ad)), opt("seed.adr", adr), opt("seed.fs", &by(fs))])) }
    fn mask(&self, ad: &Dg, cm: &Dg, fs: &Dg) -> Adr { fa(&self.0, "out", &[&by(ad), opt("out.cm", &by(cm)), opt("out.fs", &by(fs))]) }
    /// fs = Z keeps a record
    pub fn pay<K: Dk>(&self, a: &Address, l: &Label, v: u64, t: &Text, fs: &Dg) -> Made { let adr = a.adr(); let mut m = send::<K>(a, l, &self.seed::<K>(&l.ad, &adr, fs), v, t); m.out = xor(&adr, &self.mask(&l.ad, &m.cm, fs)); m }
    pub fn mint<K: Dk>(&self, a: &Address, height: u64, prev: &Dg, index: u64, mu: u64, n: Nn, t: &Text, fs: &Dg) -> Mint { let m = self.pay::<K>(a, &mint_label(height, prev, index, mu, &n), 0, t, fs); Mint { mu, n, cm: m.cm, c: m.c, out: m.out, mem: m.mem } }
    pub fn unmask(&self, o: &Slot) -> Option<Adr> { Some(xor(o.out?, &self.mask(&o.ad, &o.cm, &Z))) }
    pub fn scan<K: Dk>(&self, o: &Slot) -> Option<Sent> { let adr = self.unmask(o)?; let mu = self.seed::<K>(&o.ad, &adr, &Z); let d = K::lab(&mu, o.c?, &o.ad); let pk = dg(&adr); let k = nkey::<K>(&mu, &o.ad, &d, &pk); let (ok, note, val) = open(&k, &pk, o); ok.then_some(Sent { adr, d, mu, k, note, val }) }
    /// device check of a payment; returns fp to show
    pub fn check<K: Dk>(&self, addr: &[u8], o: &Slot, v: u64, t: &Text, fs: &Dg) -> Result<Mu, &'static str> { let a = Address::parse::<K>(addr)?; let (Some(c), Some(out), Some(mem)) = (o.c, o.out, o.mem) else { return Err("dev.j") }; must!("dev.v", v < VMAX);
        let m = self.pay::<K>(&a, &Label { ad: o.ad, rho: o.rho, mint: false }, v, t, fs); must!("dev.c", m.c == c); must!("dev.cm", m.cm == o.cm); must!("dev.hdr", m.hdr == o.hdr); must!("dev.out", m.out == *out); must!("dev.mem", m.mem == *mem); Ok(a.fp()) } }
impl<K: Dk> Inc<K> { pub fn finish(&self, (ok, d, mu): (bool, D, Mu), o: &Slot) -> Option<Found> { let bl = self.bl(&d); let pk = h_pk(&self.ow, &bl); let k = nkey::<K>(&mu, &o.ad, &d, &pk); let (ok2, note, val) = open(&k, &pk, o); (ok & ok2).then_some(Found { note, bl, w: o.w, val, k, d: Some(d), mu: Some(mu) }) }
    pub fn scan(&self, o: &Slot) -> Option<Found> { self.finish(K::dec(&self.det.sk, &|d| self.det.sg(d), o.c?, &o.ad), o) } }
impl<K: Dk> Inc<K> { /// the payee takes a note from a disclosure (d, pk, k), whatever c holds
    pub fn claim(&self, d: &D, k: &Dg, o: &Slot) -> Option<Found> { let bl = self.bl(d); let (ok, note, val) = open(k, &h_pk(&self.ow, &bl), o); ok.then_some(Found { note, bl, w: o.w, val, k: *k, d: Some(*d), mu: None }) } }
// ---- disclosure
pub fn check_open(pk: &Dg, k: &Dg, o: &Slot) -> Option<(u64, Option<Text>)> { let (ok, _, val) = open(k, pk, o); ok.then(|| (val, memo(k, o))) }
pub fn check_delivery<K: Dk>(addr: &[u8], mu: &Mu, o: &Slot) -> Result<(Mu, u64, Option<Text>), &'static str> { let a = Address::parse::<K>(addr)?; must!("disc.mu", K::seed(*mu) == *mu); must!("disc.c", Some(&K::enc(&a.d, &a.sg, &a.ek, mu, &o.ad)[..]) == o.c);
    check_open(&a.pk, &nkey::<K>(mu, &o.ad, &a.d, &a.pk), o).map(|x| (a.fp(), x.0, x.1)).ok_or("disc.open") }
