//! Accounts, keys and addresses (Section A.9.1).
use crate::*;
use delivery::{hash::*, Dk, D};
use facts::values::{self as v, Mask};

/// Tags of the derivations that an account version fixes for ever.
pub const TEXT: [&str; 2] = ["ver 1: preimage-proof signature, 24 queries; binary key tree of depth 4; standard BLAKE3; view vr nk iv chg ovk dk dt kem bl sg",
    "ver 2: ML-DSA-87, class F; binary key tree of depth 4; standard BLAKE3; view vr nk iv chg ovk dk dt kem bl sg"];
pub fn text(ver: u8) -> Dg { hh("text", &[TEXT[ver as usize - 1].as_bytes()]) }
pub fn alg(ver: u8) -> u64 { [v::ALG_AP, v::ALG_ML_F][ver as usize - 1] }
/// The tag of the incoming key. A test edits it, as a careless release of a wallet might.
fn tag_iv() -> &'static str { if on("keys.text") { "iv" } else { "iv2" } }
/// A digest of what a fixed seed yields: an account, its default address, a payment to it, an own output, a fee slot and a nullifier key. The KEM has tests of its own.
/// A wallet refuses to start unless its derivations give the value listed for the version.
pub fn vector(ver: u8) -> Dg { use crate::notes::*; let za = crate::device::Device::new([1; 4], circuits::wallet::sig::Scheme::Ideal).single(ver, 2); let k = za.keys().fvk; let inc = k.ivk().expand::<delivery::Toy>();
    let (dv, chg) = (inc.default_dv(), k.chg()); let a = inc.address(&dv); let psi = pad_of(&pay_theta(&k.ovk(), &[3; 4], 2, &Z), &k.ak); let (n, h) = pay::<delivery::Toy>(&k.ovk(), &a, 4, &psi, b"5", &Z).unwrap();
    let (o, slot) = (own(&chg, 6, &psi), FeeSlot::new(&chg, &[7; 4], 8)); let key = v::nf_key(&v::lambda(&n.cm(), 9), &k.nkx.0, &n.rcm, &v::ex("bl", &inc.bl(&dv)).0);
    hh("vector", &[&bytes(&[za.id(), n.cm(), h.digest(), o.0.cm(), slot.change(&[10; 4], 1, 11).cm(), Note::mint(12, 0, 13, &a.pk).cm(), key].concat()), &bytes(&[o.2, slot.ho]), &a.encode()]) }
pub const VECTORS: [Dg; 2] = [[2907574219801441529, 8431072204057401743, 15814818922688980790, 12656237938954397086], [16976076091965329012, 1733568060696093111, 8554307602166258787, 13500772255291838262]];
pub fn derivations_unchanged(ver: u8) -> Res<()> { must!("keys.vector", vector(ver) == VECTORS[ver as usize - 1]); Ok(()) }

#[derive(Clone, Debug, PartialEq)] pub struct Member { pub kd: Dg, pub uw: Dg, pub vb: Dg }
/// The description ZA of an account.
#[derive(Clone, Debug, PartialEq)] pub struct Za { pub ver: u8, pub shared: bool, pub idx: Dg, pub t: u8, pub members: Vec<Member> }
pub fn path(ver: u8, shared: bool, idx: &Dg, t: u8, n: u8) -> Vec<u8> { [&[NET, ver, alg(ver) as u8, shared as u8][..], &by(idx), &[t, n]].concat() }
pub fn small(idx: &Dg) -> bool { idx[0] < 64 && idx[1..] == [0; 3] }
pub fn upgrade_word(seed: &Dg, path: &[u8]) -> Dg { f(seed, "uw", &[path]) }
/// roster: for a shared account, t and all members' keys
pub fn view_bytes(seed: &Dg, path: &[u8], roster: &[u8]) -> Dg { f(seed, "view", &[path, roster]) }
pub fn roster(t: u8, keys: &[(Dg, Dg)]) -> Vec<u8> { [&[t][..], &bytes(&keys.iter().flat_map(|k| [k.0, k.1].concat()).collect::<Vec<_>>())].concat() }
pub fn hedge_key(seed: &Dg, account: &Dg) -> Dg { f(seed, "hedge", &[&by(account)]) }
/// The index of a shared account, from the members' nonces.
pub fn enrol_index(ver: u8, t: u8, text: &[u8], nonces: &[Dg]) -> Dg { let mut s = nonces.to_vec(); s.sort();
    hh("enrol", &[&[NET, ver, t, s.len() as u8], &(text.len() as u32).to_le_bytes(), text, &bytes(&s.concat())]) }

impl Za {
    pub fn encode(&self) -> Vec<u8> { let mut o = path(self.ver, self.shared, &self.idx, self.t, self.members.len() as u8); for m in &self.members { o.extend(bytes(&[m.kd, m.uw, m.vb].concat())); } o }
    pub fn path(&self) -> Vec<u8> { path(self.ver, self.shared, &self.idx, self.t, self.members.len() as u8) }
    pub fn id(&self) -> Dg { hh("acc", &[&self.encode()]) }
    pub fn check(&self) -> Res<()> { let n = self.members.len();
        must!("za.tn", 1 <= self.t && self.t as usize <= n && n <= 15 && (1..=2).contains(&self.ver));
        must!("za.kind", if self.shared { n >= 2 && !small(&self.idx) } else { n == 1 && small(&self.idx) });
        must!("za.sorted", self.members.windows(2).all(|w| v::less(&w[0].kd, &w[1].kd)));
        let a: Vec<Dg> = self.members.iter().flat_map(|m| [m.kd, m.uw, m.vb]).collect(); must!("za.distinct", (0..a.len()).all(|i| !a[..i].contains(&a[i]))); Ok(()) }
    pub fn keys(&self) -> Keys { let vs = hh("view", &[&self.encode()]);
        let leaves = std::array::from_fn(|i| self.members.get(i).map_or_else(|| v::filler_leaf(&f(&vs, "fill", &[&[i as u8]])), |m| v::member_leaf(&m.kd, &m.uw)));
        let tree = v::key_tree(&leaves); let ak = v::ak(alg(self.ver), self.t as u64, &tree[4][0]);
        let nk = hh("nk", &[&by(&f(&vs, "nk", &[])), &by(&ak)]);
        Keys { tree, vs, fvk: Fvk::new(self.ver, ak, nk, f(&vs, "vr", &[])) } }
}
#[derive(Clone, Debug)] pub struct Keys { /** levels of the key tree */ pub tree: Vec<Vec<Dg>>, pub vs: Dg, pub fvk: Fvk }
impl Keys { /// the path of member i in the key tree
    pub fn seat(&self, i: usize) -> v::Path { (0..4).map(|l| (i >> l & 1 == 1, self.tree[l][i >> l ^ 1])).collect() }
    pub fn policy(&self, za: &Za) -> circuits::wallet::open::Policy { circuits::wallet::open::Policy { alg: alg(za.ver), t: za.t as u64, members: za.members.iter().map(|m| (m.kd, m.uw)).collect(), tree: self.tree.clone(), ak: self.fvk.ak } }
    /// hedge key of a host without hk
    pub fn hedge(&self) -> Dg { f(&self.vs, "vs.hedge", &[]) } }
/// The full viewing key (ak, nk, vr), with nk expanded and ow.
#[derive(Clone, Debug, PartialEq)] pub struct Fvk { pub ver: u8, pub ak: Dg, pub nk: Dg, pub vr: Dg, pub nkx: (Dg, Mask), pub ow: Dg }
impl Fvk { pub fn new(ver: u8, ak: Dg, nk: Dg, vr: Dg) -> Fvk { let nkx = v::ex("nk", &nk); Fvk { ver, ak, nk, vr, ow: v::ow(&nkx, &ak), nkx } }
    pub fn ivk(&self) -> Ivk { Ivk { ver: self.ver, ow: self.ow, iv: f(&self.vr, tag_iv(), &[]) } }
    pub fn chg(&self) -> Chg { Chg { chg: f(&self.vr, "chg", &[]), ow: self.ow } }
    pub fn ovk(&self) -> Dg { f(&self.vr, "ovk", &[]) } }
#[derive(Clone, Copy, Debug)] pub struct Chg { pub chg: Dg, pub ow: Dg }
impl Chg { /// the blind of own outputs
    pub fn bl(&self) -> Dg { f(&self.chg, "bl", &[&by(&self.ow)]) }
    pub fn pk0(&self) -> Dg { v::pk(&self.ow, &v::ex("bl", &self.bl())) } }
#[derive(Clone, Copy, Debug)] pub struct Ivk { pub ver: u8, pub ow: Dg, pub iv: Dg }
/// An incoming viewing key with its KEM secret expanded.
pub struct Inc<K: Dk> { pub ver: u8, pub ow: Dg, pub dk: Dg, pub dt: Dg, pub sk: K::Sk }
impl Ivk { pub fn expand<K: Dk>(&self) -> Inc<K> { let dt = f(&self.iv, "dt", &[&by(&self.ow)]);
    Inc { ver: self.ver, ow: self.ow, dk: f(&self.iv, "dk", &[&by(&self.ow)]), dt, sk: K::key(&f(&dt, "kem", &[K::hid()])) } } }
impl<K: Dk> Inc<K> {
    pub fn bl(&self, dv: &D) -> Dg { f(&f(&self.dk, "bk", &[K::hid(), dv]), "bl", &[&by(&self.ow)]) }
    pub fn sg(&self, dv: &D) -> Dg { f(&self.dt, "sg", &[K::hid(), dv]) }
    pub fn pk(&self, dv: &D) -> Dg { v::pk(&self.ow, &v::ex("bl", &self.bl(dv))) }
    pub fn default_dv(&self) -> D { fa(&self.dk, "dflt", &[K::hid()]) }
    pub fn fresh_dv(&self, z: &Dg) -> D { fa(&self.dk, "rnd", &[K::hid(), &by(z)]) }
    pub fn address(&self, dv: &D) -> Address { let sg = self.sg(dv); let mut a = Address { pk: self.pk(dv), ver: self.ver, id: K::ID, dv: *dv, sg, ek: K::addr(&self.sk, dv, &sg), check: [0; 16] };
        a.check = a.fingerprint()[..16].try_into().unwrap(); a }
}
pub type Adr = [u8; 48];
#[derive(Clone, Debug, PartialEq)] pub struct Address { pub pk: Dg, pub ver: u8, pub id: u8, pub dv: D, pub sg: Dg, pub ek: Vec<u8>, pub check: D }
impl Address {
    fn body(&self) -> Vec<u8> { [&[self.ver, NET, self.id][..], &self.dv, &by(&self.sg), &self.ek].concat() }
    pub fn fingerprint(&self) -> [u8; 32] { ga("au", &[&by(&self.pk), &self.body()]) }
    pub fn encode(&self) -> Vec<u8> { [&by(&self.pk)[..], &self.body(), &self.check].concat() }
    pub fn adr(&self) -> Adr { [&by(&self.pk)[..], &self.check].concat().try_into().unwrap() }
    /// Ok if the address is payable on a branch that lists these versions.
    pub fn parse<K: Dk>(b: &[u8], vers: &[u8]) -> Res<Address> { let e = 83 + K::EK; if b.len() != e + 16 || !K::valid(&b[83..e]) { return Err("adr.form"); }
        must!("adr.net", vers.contains(&b[32]) && b[33..35] == [NET, K::ID]);
        let a = Address { pk: dg(b), ver: b[32], id: b[34], dv: b[35..51].try_into().unwrap(), sg: dg(&b[51..]), ek: b[83..e].into(), check: b[e..].try_into().unwrap() };
        must!("adr.check", a.fingerprint()[..16] == a.check); Ok(a) }
}
