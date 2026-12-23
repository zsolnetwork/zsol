//! The aggregation tower (Sections BA.2, BA.3 and A.10): which steps to prove, and their witnesses.
use crate::{agg::AggWit, registry::*}; use facts::{tree::{Node, Tree}, values::{at, Anchor, Path}, *};
use prover::fast::Pv; use std::collections::HashMap; use step::{Cheat, Coins, Object, Registry};

/// An object whose root is at(tree, anc). The leaves of the tree are version digests and cuts.
#[derive(Clone)] pub struct Piece { pub obj: Object, pub tree: Tree, pub anc: Dg }
/// The anchor to merge under, and the paths of earlier anchors in its ring.
pub struct Target<'a> { pub anc: Anchor, pub ring: &'a (dyn Fn(&Dg) -> Option<Path> + Sync) }
pub struct Tower<'a> { pub r: &'a Registry, pub s: Shapes, pub coins: Coins, /** by how much the registry raises the tower's ranks */ pub shift: u64, /** (id, milliseconds) of each step */ pub log: std::sync::Mutex<Vec<(usize, f64)>> }

fn paths(t: &Tree, up: &mut Path, o: &mut HashMap<Dg, Path>) { match &*t.node {
    Node::Sn(l, r) => for (a, b, s) in [(l, r, false), (r, l, true)] { up.push((s, b.root)); paths(a, up, o); up.pop(); },
    _ => { let e = o.entry(t.root).or_insert_with(|| up.iter().rev().copied().collect()); if up.len() < e.len() { *e = up.iter().rev().copied().collect(); } } } }
pub fn leaves(t: &Tree) -> Vec<Dg> { match t.halves() { Some((l, r)) => [leaves(l), leaves(r)].concat(), None => vec![t.root] } }

impl<'a> Tower<'a> {
    pub fn new(r: &'a Registry, s: Shapes, coins: Coins) -> Tower<'a> { Tower { r, s, coins, shift: r.e[SEAL].as_ref().map_or(0, |e| e.band.0 - TOP_RANK), log: Default::default() } }
    fn canon(&self, id: usize) -> (usize, usize) { match id { WC => self.s.canon[0], WA => self.s.canon[1], DA => self.s.canon[2], _ => (0, 0) } }
    /// The witness and the tree of a merging step; a Canon step exports the values of want in that order.
    pub fn witness(&self, id: usize, kids: &[&Piece], to: &Target, want: &[Dg]) -> Option<(AggWit, Tree)> {
        let (k, anc, (slots, depth)) = (self.r.entry(id).children(), to.anc.digest(), self.canon(id)); if kids.is_empty() || kids.len() > k || want.len() > slots || (slots > 0) == want.is_empty() { return None; }
        let mut w = AggWit { anc: to.anc, used: kids.len(), ..Default::default() };
        for i in 0..k { let p = kids[i.min(kids.len() - 1)]; w.kids.push((p.tree.root, p.anc, if p.anc == anc { vec![] } else { (to.ring)(&p.anc)? })); }
        let u = Tree::packed(&kids.iter().map(|p| p.tree.clone()).collect::<Vec<_>>()); if slots == 0 { return Some((w, u)); }
        let mut m = HashMap::new(); paths(&u, &mut vec![], &mut m);
        for v in want { w.slots.push((*v, m.get(v).filter(|p| p.len() <= depth)?.clone())); }
        Some((w, Tree::packed(&want.iter().map(|v| Tree::leaf(*v)).collect::<Vec<_>>()))) }
    fn prove(&self, id: usize, rank: u64, kids: &[&Object], kept: Vec<Option<Pv>>, w: &dyn std::any::Any) -> Option<Object> { let t = std::time::Instant::now();
        let o = self.r.step_with(id, rank, kids, kept, w, &self.coins, &Cheat::default()); self.log.lock().unwrap().push((id, t.elapsed().as_secs_f64() * 1e3)); o }
    /// One merging step at the least rank. Idle children repeat the last. kept: tables from Check, by child.
    pub fn merge(&self, id: usize, kids: &[&Piece], kept: Vec<Option<Pv>>, to: &Target, want: &[Dg]) -> Option<Piece> { let (w, tree) = self.witness(id, kids, to, want)?;
        let o: Vec<&Object> = (0..w.kids.len()).map(|i| &kids[i.min(kids.len() - 1)].obj).collect(); let obj = self.prove(id, self.r.least_rank(id, &o), &o, kept, &w)?;
        let anc = to.anc.digest(); (obj.root == at(&tree.root, &anc)).then_some(Piece { obj, tree, anc }) }
    /// A step that passes its child's root on.
    pub fn wrap(&self, id: usize, rank: Option<u64>, p: &Piece) -> Option<Piece> { let o = self.prove(id, rank.unwrap_or(self.r.least_rank(id, &[&p.obj])), &[&p.obj], vec![], &())?; Some(Piece { obj: o, ..p.clone() }) }
    /// First level: versions in the order given, into wide objects.
    pub fn first(&self, v: &[&Piece], to: &Target) -> Option<Vec<Piece>> { v.chunks(self.s.arity[0]).map(|c| self.merge(if c.len() <= self.s.arity[1] { WS } else { WR }, c, vec![], to, &[])).collect() }
    /// Check versions as they arrive and merge them, keeping the tables of each check for the fold.
    pub fn admit(&self, v: &[&Piece], to: &Target) -> Option<Vec<Piece>> { v.chunks(self.s.arity[0]).map(|c| { let kept = c.iter().map(|p| self.r.check_keep(&p.obj)).collect::<Option<_>>()?;
        self.merge(if c.len() <= self.s.arity[1] { WS } else { WR }, c, kept, to, &[]) }).collect() }
    /// Merge in order until at most n wide objects are left.
    fn reduce(&self, mut v: Vec<Piece>, n: usize, to: &Target) -> Option<Vec<Piece>> { while v.len() > n { v = v.chunks(self.s.arity[2]).map(|c| self.merge(WM, &c.iter().collect::<Vec<_>>(), vec![], to, &[])).collect::<Option<_>>()?; } Some(v) }
    /// Sort wide objects into the list want, in slices if it is long, and descend to shape D.
    pub fn sort(&self, wide: Vec<Piece>, to: &Target, want: &[Dg]) -> Option<Piece> { let v = self.reduce(wide, self.s.arity[2], to)?; let k: Vec<&Piece> = v.iter().collect();
        let slices = want.chunks(self.s.canon[0].0).map(|w| self.merge(WC, &k, vec![], to, w)).collect::<Option<Vec<_>>>()?; self.wrap(DN, None, &self.reduce(slices, 1, to)?[0]) }
    /// An object of shape D over the list want, from versions, aggregates and kept wide objects. Versions that the maker holds alone are sorted before they are merged.
    pub fn descend(&self, versions: &[&Piece], aggregates: &[&Piece], wide: &[&Piece], to: &Target, want: &[Dg]) -> Option<Piece> {
        if aggregates.is_empty() && wide.is_empty() { let by: HashMap<Dg, &Piece> = versions.iter().map(|p| (p.tree.root, *p)).collect(); let v: Vec<&Piece> = want.iter().map(|d| by.get(d).copied()).collect::<Option<_>>()?;
            return if v.len() <= self.s.arity[3] { self.merge(DR, &v, vec![], to, &[]) } else { self.wrap(DN, None, &self.reduce(self.first(&v, to)?, 1, to)?[0]) }; }
        if versions.is_empty() && wide.is_empty() {
            if aggregates.len() <= self.s.arity[3] && self.witness(DA, aggregates, to, want).is_some() { return self.merge(DA, aggregates, vec![], to, want); }
            if aggregates.len() <= self.s.arity[2] && self.witness(WA, aggregates, to, want).is_some() { return self.wrap(DN, None, &self.merge(WA, aggregates, vec![], to, want)?); } }
        let mut v: Vec<Piece> = wide.iter().map(|p| (*p).clone()).collect(); let mut left: std::collections::HashSet<Dg> = want.iter().copied().collect(); for p in &v { for d in leaves(&p.tree) { left.remove(&d); } }
        let mut group: (Vec<&Piece>, Vec<Dg>) = Default::default();
        for (i, a) in aggregates.iter().enumerate() { let new: Vec<Dg> = leaves(&a.tree).into_iter().filter(|d| left.remove(d)).collect();
            if group.1.len() + new.len() > self.s.canon[1].0 || group.0.len() == self.s.arity[2] { v.push(self.merge(WA, &group.0, vec![], to, &group.1)?); group = Default::default(); }
            if !new.is_empty() { group.0.push(a); group.1.extend(new); }
            if i + 1 == aggregates.len() && !group.0.is_empty() { v.push(self.merge(WA, &group.0, vec![], to, &group.1)?); } }
        v.extend(self.first(&versions.iter().copied().filter(|p| left.remove(&p.tree.root)).collect::<Vec<_>>(), to)?); if !left.is_empty() { return None; }
        self.sort(v, to, want) }
    /// Release an aggregate at the rank of its grade.
    pub fn release(&self, d: &Piece) -> Option<Piece> { let n = leaves(&d.tree).len(); if n < 2 || n > 2048 { return None; } self.wrap(REL, Some(aggregate_rank(n) + self.shift), d) }
    pub fn top(&self, d: &Piece) -> Option<Piece> { self.wrap(TOP, None, d) }
    /// The object of a stamp.
    pub fn seal(&self, d: &Piece) -> Option<Piece> { self.wrap(SEAL, None, &self.top(d)?) }
}
