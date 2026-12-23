//! Openings: what a host knows about accounts, notes and the positions of a transaction (Section A.2). Secrets are in expanded form.
use super::sig::Sig; use facts::{values::{self, *}, *};

/// An account's policy and key tree.
#[derive(Clone, Debug)] pub struct Policy { pub alg: u64, pub t: u64, /** (kd, uw), by rising kd */ pub members: Vec<(Dg, Dg)>, pub tree: Vec<Vec<Dg>>, pub ak: Dg }
impl Policy {
    /// fill(i) is the input of filler leaf i.
    pub fn new(alg: u64, t: u64, members: Vec<(Dg, Dg)>, fill: impl Fn(usize) -> Dg) -> Policy {
        let tree = key_tree(&std::array::from_fn(|i| members.get(i).map_or_else(|| filler_leaf(&fill(i)), |m| member_leaf(&m.0, &m.1))));
        let ak = ak(alg, t, &tree[4][0]); Policy { alg, t, members, tree, ak } }
    pub fn path(&self, i: usize) -> Path { (0..4).map(|l| (i >> l & 1 == 1, self.tree[l][(i >> l) ^ 1])).collect() }
}
/// One member's signature.
#[derive(Clone, Debug)] pub struct Signed { pub policy: Policy, pub index: usize, pub sig: Sig }

/// A note with all that its spend needs.
#[derive(Clone, Copy, Default, Debug)]
pub struct Note { pub kind: u64, pub v: u64, pub psi: Dg, pub rcm: (Dg, Mask), pub ak: Dg, pub nk: (Dg, Mask), pub bl: (Dg, Mask), pub e0: u64 }
impl Note { pub fn pk(&self) -> Dg { pk(&ow(&self.nk, &self.ak), &self.bl) }
    pub fn cm(&self) -> Dg { cm(self.kind, self.v, &self.psi, &self.rcm.0, &self.pk(), &self.rcm.1) }
    pub fn lambda(&self) -> Dg { lambda(&self.cm(), self.e0) }
    pub fn key(&self) -> Dg { nf_key(&self.lambda(), &self.nk.0, &self.rcm.0, &self.bl.0) } }

#[derive(Clone, Copy, Default, Debug)] pub struct Spend { pub note: Note, pub dl: u64, pub theta0: [u64; 3], pub s_a: Mask }
#[derive(Clone, Copy, Default, Debug)] pub struct Output { pub v: u64, pub au: Dg, pub pk: Dg, pub rcm: (Dg, Mask), pub rnd: [u64; 3], pub s_pad: Mask, pub s_a: Mask }
#[derive(Clone, Copy, Default, Debug)] pub struct FeeSlot { pub w: u64, pub au: Dg, pub pk: Dg, pub rcm: Dg, pub kf: Dg, pub cap: u64, pub dl: u64, pub s_a: Mask }
/// The opening of a descriptor alone.
#[derive(Clone, Copy, Default, Debug)] pub struct Desc { pub y: u64, pub v: u64, pub au: Dg, pub id: Dg, pub s: Mask }
impl Desc { pub fn digest(&self) -> Dg { descriptor(self.y, self.v, &self.au, &self.id, &self.s) } }
impl Output { pub fn pad(&self) -> Dg { pad(&self.au, &self.rnd, &self.s_pad) } pub fn cm(&self) -> Dg { cm(OUTPUT, self.v, &self.pad(), &self.rcm.0, &self.pk, &self.rcm.1) } }
impl FeeSlot { pub fn change(&self, fee: u64, x: u64) -> Dg { change(self.w, fee, x, &Item::Fee(*self).descriptor(), &self.rcm, &self.pk, &self.kf) } }

/// One position of the list L.
#[derive(Clone, Copy, Debug)] pub enum Item { Spend(Spend), Output(Output), Fee(FeeSlot), /** another party's descriptor */ Closed(Dg) }
impl Item {
    pub fn desc(&self) -> Option<Desc> { Some(match self {
        Item::Spend(s) => Desc { y: SPEND, v: s.note.v, au: s.note.ak, id: spend_id(&s.note.lambda(), s.dl, &s.theta0), s: s.s_a },
        Item::Output(o) => Desc { y: OUT, v: o.v, au: o.au, id: o.cm(), s: o.s_a },
        Item::Fee(f) => Desc { y: FEE, v: f.w, au: f.au, id: fo(&f.rcm, &f.pk, &f.kf, f.cap, f.dl), s: f.s_a },
        Item::Closed(_) => return None }) }
    pub fn descriptor(&self) -> Dg { match self { Item::Closed(a) => *a, _ => self.desc().unwrap().digest() } }
    /// The pair of an action in epoch e.
    pub fn pair(&self, e: u64) -> Option<[Dg; 2]> { match self { Item::Spend(s) => { let (l, k) = (s.note.lambda(), s.note.key()); Some([nf(&l, &k, e), nf(&l, &k, e + 1)]) }
        Item::Output(o) => Some([o.cm(), o.pad()]), _ => None } }
    /// The fact d or f.
    pub fn fact(&self, p: &Params, x: u64, fee: u64) -> Option<Dg> { let a = self.descriptor(); match self { Item::Fee(f) => Some(fact_f(x, fee, &a, &f.change(fee, x))),
        _ => self.pair(p.epoch(x)).map(|t| fact_d(x, &a, &t[0], &t[1])) } }
    /// Spends count up, outputs and the fee slot down.
    pub fn signed_value(&self) -> u64 { self.desc().map_or(0, |d| if d.y == SPEND { d.v } else { d.v.wrapping_neg() }) }
}

/// A transaction as one host sees it.
#[derive(Clone, Debug)] pub struct Plan { pub items: Vec<Item>, pub vbal: u64, /** the sighash */ pub m: Dg, pub com: Dg, pub flo: u64 }
impl Plan { pub fn cells(&self) -> usize { self.items.len() / 4 }
    pub fn list(&self) -> Vec<Dg> { self.items.iter().map(|i| i.descriptor()).collect() }
    pub fn mask(&self, positions: &[usize]) -> Dg { values::mask(self.cells(), positions.iter().copied()) }
    pub fn msg(&self, positions: &[usize]) -> Dg { msg(&self.m, &self.mask(positions), &self.com, self.flo) }
    pub fn all(&self) -> Vec<usize> { (0..self.items.len()).collect() }
    pub fn b(&self) -> Dg { fact_b(self.items.len() as u64, self.vbal, &self.m, &list_digest(&self.list())) }
    /// The view of a party that opens only these positions.
    pub fn view(&self, positions: &[usize]) -> Plan { Plan { items: self.items.iter().enumerate().map(|(i, x)| if positions.contains(&i) { *x } else { Item::Closed(x.descriptor()) }).collect(), ..self.clone() } }
    pub fn version_digest(&self, p: &Params, x: u64, fee: u64) -> Option<Dg> { Some(version_digest(&self.items.iter().map(|i| i.fact(p, x, fee)).collect::<Option<Vec<_>>>()?, &self.b())) }
}

/// What a host reads from the chain at the anchor that it has drawn.
pub trait Chain: Sync { fn anchor(&self) -> Anchor;
    /// the path of an earlier anchor in the ring
    fn ring(&self, old: &Dg) -> Option<Path>;
    /// the path of a commitment in the anchor's tree for its epoch, if the note is to be spent as new
    fn member(&self, cm: &Dg, e0: u64) -> Option<Path>; }
/// The unsigned part of a version, with the chain.
#[derive(Clone, Copy)] pub struct Draw<'a> { pub chain: &'a dyn Chain, pub x: u64, pub fee: u64, /** the rung of the fee, which fixes the rank */ pub rung: u64 }
