//! A host's exclusion paths, its cache of proofs, and Ready (Sections A.8 and BS.3).
use super::*; use facts::{tree::Tree, values::{chain_step, lambda, nf}};
use std::{collections::BTreeMap, sync::Arc}; use step::{Coins, Object, Registry};

/// An object with the tree under its root.
#[derive(Clone)] pub struct Held { pub obj: Arc<Object>, pub tree: Tree }
/// Makes the steps and counts them.
pub struct Prover<'a> { pub r: &'a Registry, pub coins: Coins, /** (id, milliseconds) of each step */ pub log: Vec<(usize, f64)>, /** tests: fail after this many more steps */ pub fail_in: Option<usize> }
impl<'a> Prover<'a> {
    pub fn new(r: &'a Registry, coins: Coins) -> Prover<'a> { Prover { r, coins, log: vec![], fail_in: None } }
    pub fn step(&mut self, id: usize, kids: &[&Held], w: &dyn Any, tree: Tree) -> Option<Held> {
        if let Some(n) = &mut self.fail_in { if *n == 0 { return None; } *n -= 1; }
        let (k, t): (Vec<&Object>, _) = (kids.iter().map(|h| &*h.obj).collect(), std::time::Instant::now());
        let o = self.r.step(id, self.r.least_rank(id, &k), &k, w, &self.coins)?; self.log.push((id, t.elapsed().as_secs_f64() * 1e3));
        (o.root == tree.root).then(|| Held { obj: Arc::new(o), tree }) }
    /// A step that exports a page of facts beside kept.
    fn page(&mut self, id: usize, kids: &[&Held], lanes: Vec<(Lane, Option<State>)>, kept: Option<Tree>) -> Option<Range> {
        let facts: Vec<Option<State>> = lanes.iter().map(|l| l.1).collect();
        let t = Tree::packed(&facts.iter().map(|f| Tree::leaf(f.map_or(Z, |s| s.fact()))).collect::<Vec<_>>());
        let w = SyncWit { lanes: lanes.into_iter().map(|l| l.0).collect(), keep: kept.is_some() as u64 };
        Some(Range { held: self.step(id, kids, &w, Tree::sn(t, kept.unwrap_or(Tree::empty())))?, facts }) }
    /// The fixed sync object: a flat with every register idle.
    pub fn fixed(&mut self) -> Option<Held> { Some(self.page(FLAT, &[], vec![Default::default(); PAGE], None)?.held) }
    fn merge(&mut self, old: &Range, new: &Range) -> Option<Range> {
        let lanes = old.facts.iter().zip(&new.facts).map(|(a, b)| { let absorb = |n: &State| Absorb { on: 1, ns: *n, path: new.held.tree.find(&n.fact()).unwrap() };
            let load = |a: &State| (1, old.held.tree.find(&a.fact()).unwrap());
            match (a, b) {
                (Some(a), Some(b)) if (a.lambda, a.te) == (b.lambda, b.a) => (Lane { start: *a, load: load(a), absorb: absorb(b), export: 1, ..Default::default() }, Some(State { te: b.te, t: b.t, ..*a })),
                (_, Some(b)) => (Lane { start: State { te: b.a, t: b.t0, ..*b }, open: 1, absorb: absorb(b), export: 1, ..Default::default() }, Some(*b)),
                (Some(a), None) => (Lane { start: *a, load: load(a), export: 1, ..Default::default() }, Some(*a)),
                _ => Default::default() } }).collect();
        self.page(MG, &[&old.held, &new.held], lanes, None) }
    /// The last step of Ready: up to eight facts, or else the whole root, in a hiding object.
    pub fn arr(&mut self, tail: &Held, notes: &[State]) -> Option<Held> { use crate::wallet::{apps::PickWit, gadgets::Imp};
        if notes.len() > 8 { return self.step(ARR, &[tail], &PickWit { entries: vec![], form: [0, 1] }, tail.tree.clone()); }
        let entries = notes.iter().map(|s| Some((s.fact(), Imp { on: 1, path: tail.tree.find(&s.fact())? }))).collect::<Option<_>>()?;
        self.step(ARR, &[tail], &PickWit { entries, form: [0, 0] }, Tree::packed(&(0..8).map(|i| Tree::leaf(notes.get(i).map_or(Z, |s| s.fact()))).collect::<Vec<_>>())) }
    fn join(&mut self, a: &Held, b: &Held) -> Option<Held> { Some(self.page(MG, &[a, b], vec![Default::default(); PAGE], Some(Tree::sn(a.tree.clone(), b.tree.clone())))?.held) }
}

/// A live note, with the evidence of its birth and its paths for the epochs after it.
#[derive(Clone)] pub struct Note { pub cm: Dg, pub e0: u64, pub k: Dg, pub value: u64, /** place in the chain */ pub position: u64, pub birth: Birth, pub paths: Vec<Exclusion> }
impl Note { pub fn lambda(&self) -> Dg { lambda(&self.cm, self.e0) } pub fn nf(&self, j: u64) -> Dg { nf(&self.lambda(), &self.k, j) }
    fn order(&self) -> (u64, std::cmp::Reverse<u64>) { (self.value, std::cmp::Reverse(self.position)) }
    fn reads(&self, a: u64, b: u64) -> Vec<Read> { (a..b).map(|j| Read { on: 1, gap: self.paths[(j - self.e0 - 1) as usize].clone() }).collect() } }

/// The paths that a host has tested, for the epochs from start to below end. An epoch is taken whole or not at all.
#[derive(Clone)] pub struct Paths { pub p: Params, pub start: u64, pub end: u64, /** T_{start-1}, T_start, .. */ links: Vec<Dg>, pub notes: BTreeMap<Dg, Note>, /** notes dropped, with the epoch */ pub gone: Vec<(u64, Dg)> }
impl Paths {
    pub fn new(p: &Params, start: u64, prev: Dg) -> Paths { Paths { p: *p, start, end: start, links: vec![prev], notes: BTreeMap::new(), gone: vec![] } }
    /// T_{j-1}
    pub fn before(&self, j: u64) -> Dg { self.links[(j - self.start) as usize] }
    /// Take epoch end: its link, a path for every note held, and the notes born in it. Nothing changes unless all pass.
    pub fn take(&mut self, t: Dg, paths: &BTreeMap<Dg, Exclusion>, born: Vec<Note>) -> bool { let (j, prev) = (self.end, self.before(self.end));
        let old = self.notes.iter().all(|(l, n)| paths.get(l).and_then(|e| e.excludes(&n.nf(j), self.p.dg)).is_some_and(|s| chain_step(&prev, &s) == t));
        let new = born.iter().all(|n| n.e0 == j && n.paths.is_empty() && n.birth.link(&self.p, &n.cm, &n.nf(j)) == Some(t));
        if !base::need("paths.old", old) || !base::need("paths.born", new) { return false; }
        for (l, n) in &mut self.notes { n.paths.push(paths.get(l).cloned().unwrap_or_default()); }
        self.notes.extend(born.into_iter().map(|n| (n.lambda(), n))); self.links.push(t); self.end += 1; true }
    /// Drop a note whose spend is final.
    pub fn spent(&mut self, lambda: &Dg) { if self.notes.remove(lambda).is_some() { self.gone.push((self.end, *lambda)); } }
}

#[derive(Clone)] struct Range { held: Held, facts: Vec<Option<State>> }
#[derive(Clone, Default)] struct Page { regs: [Option<Dg>; PAGE], /** ranges, oldest first, each with its prefix once that is made */ stack: Vec<(Range, Option<Range>)> }
#[derive(Clone)]
pub struct Cache { pages: Vec<Page>, /** every page works whether it is used or not */ padded: bool, pub settled: u64, top: Option<Held>, facts: BTreeMap<Dg, State>, throwaway: Option<Box<(Vec<Dg>, Cache)>> }

/// Steps in a session over the epochs [a, b), for a cache of m pages started at epoch s.
pub fn due(un: u64, m: u64, s: u64, a: u64, b: u64) -> u64 { let mut k = 0u64; let push = |k: &mut u64, n: u64| { *k -= (n.trailing_ones() as u64).min(*k); *k += 1; *k - 1 };
    for n in s / un..a / un { push(&mut k, n); } let (k0, l) = (k, b / un - a / un); let p = (a / un..b / un).map(|n| push(&mut k, n)).fold(k0, u64::min);
    if l == 0 { 0 } else { m * (2 * l + k0 - p.max(1)) + m - 1 } }

impl Cache {
    /// An empty cache of m pages that starts at epoch s.
    pub fn new(m: usize, padded: bool, s: u64) -> Cache { Cache { pages: vec![Page::default(); m], padded, settled: s, top: None, facts: BTreeMap::new(), throwaway: None } }
    pub fn holds(&self, lambda: &Dg) -> bool { self.pages.iter().any(|p| p.regs.contains(&Some(*lambda))) }
    pub fn rank(&self) -> u64 { self.top.as_ref().map_or(0, |h| h.obj.rank) }
    fn seat(&mut self, h: &Paths, n: &Note) { let regs = self.pages.iter_mut().flat_map(|p| &mut p.regs);
        let least = regs.min_by_key(|r| r.map(|l| h.notes[&l].order())).unwrap(); if least.map_or(true, |l| h.notes[&l].order() < n.order()) { *least = Some(n.lambda()); } }
    fn unit(pv: &mut Prover, h: &Paths, page: &Page, n: u64) -> Option<Range> { let un = h.p.un as u64; let (a, b) = (n * un, (n + 1) * un);
        let span = |l: &Dg| { let x = &h.notes[l]; let a = a.max(x.e0 + 1); (a < b).then(|| (State { ns: 1, a, te: a, lambda: *l, k: x.k, t0: h.before(a), t: h.before(a) }, x)) };
        let done = |s: &State| Some(State { te: b, t: h.before(b), ..*s });
        pv.page(FLAT, &[], page.regs.iter().map(|l| match l.and_then(|l| span(&l)) {
            Some((s, x)) => (Lane { start: s, open: 1, reads: x.reads(s.a, b), export: 1, ..Default::default() }, done(&s)), None => Default::default() }).collect(), None) }
    /// A session up to the epoch that the paths have reached. Its proofs are kept for all pages or for none.
    pub fn session(&mut self, pv: &mut Prover, h: &Paths) -> bool { self.session_with(pv, h, &|_| true) }
    /// admit: which notes may take a register
    pub fn session_with(&mut self, pv: &mut Prover, h: &Paths, admit: &dyn Fn(&Dg) -> bool) -> bool {
        let mut c = self.clone(); c.throwaway = None; let ok = c.advance(pv, h, admit).is_some(); if ok { *self = c; } ok }
    fn advance(&mut self, pv: &mut Prover, h: &Paths, admit: &dyn Fn(&Dg) -> bool) -> Option<()> {
        let (un, mut ended) = (h.p.un as u64, false);
        for r in self.pages.iter_mut().flat_map(|p| &mut p.regs) { if r.is_some_and(|l| !h.notes.contains_key(&l)) { *r = None; } }
        for j in self.settled..h.end {
            let mut born: Vec<&Note> = h.notes.values().filter(|n| n.e0 == j && admit(&n.lambda())).collect(); born.sort_by_key(|n| n.position); for n in born { self.seat(h, n); }
            if (j + 1) % un != 0 { continue; } ended = true;
            for page in &mut self.pages { if !self.padded && page.stack.is_empty() && page.regs.iter().all(|r| r.is_none()) { continue; }
                let mut r = Cache::unit(pv, h, page, j / un)?;
                for _ in 0..(j / un).trailing_ones() { let Some(old) = page.stack.pop() else { break }; r = pv.merge(&old.0, &r)?; }
                page.stack.push((r, None)); } }
        self.settled = h.end; if !ended { return Some(()); }
        let mut last = vec![]; self.facts.clear();
        for page in &mut self.pages { for i in 0..page.stack.len() { if page.stack[i].1.is_none() {
                page.stack[i].1 = Some(if i == 0 { page.stack[0].0.clone() } else { pv.merge(page.stack[i - 1].1.as_ref().unwrap(), &page.stack[i].0)? }); } }
            if let Some((_, Some(p))) = page.stack.last() { self.facts.extend(p.facts.iter().flatten().map(|s| (s.lambda, *s))); last.push(p.held.clone()); } }
        while last.len() > 1 { last = last.chunks(2).map(|p| if p.len() == 2 { pv.join(&p[0], &p[1]) } else { Some(p[0].clone()) }).collect::<Option<_>>()?; }
        self.top = last.pop(); Some(()) }
    /// Prove the first notes, by value and position, from their paths.
    pub fn rebuild(m: usize, padded: bool, pv: &mut Prover, h: &Paths) -> Option<Cache> { let mut v: Vec<&Note> = h.notes.values().collect(); v.sort_by_key(|n| std::cmp::Reverse(n.order())); v.truncate(m * PAGE);
        let (first, mut c): (Vec<Dg>, _) = (v.iter().map(|n| n.lambda()).collect(), Cache::new(m, padded, h.start)); c.session_with(pv, h, &|l| first.contains(l)).then_some(c) }
    /// The chain of tails over at most 64 old inputs. The last object holds their NOTE facts, which are returned; arr comes next.
    pub fn ready(&mut self, pv: &mut Prover, h: &Paths, fixed: &Held, inputs: &[Dg]) -> Option<(Held, Vec<State>)> { let b = self.settled;
        if inputs.is_empty() || inputs.len() > 64 || b > h.end || inputs.iter().any(|l| h.notes.get(l).map_or(true, |n| n.e0 >= b)) { return None; }
        if !inputs.iter().all(|l| self.holds(l)) {
            if self.throwaway.as_ref().map_or(true, |t| t.0 != inputs) { let mut c = Cache::new(inputs.len().div_ceil(PAGE), true, inputs.iter().map(|l| h.notes[l].e0).min()?);
                let mut upto = h.clone(); upto.end = b; if !c.session_with(pv, &upto, &|l| inputs.contains(l)) { return None; } self.throwaway = Some(Box::new((inputs.to_vec(), c))); }
            return self.throwaway.as_mut()?.1.ready(pv, h, fixed, inputs); }
        let (mut child, mut out) = (self.top.clone().unwrap_or(fixed.clone()), vec![]);
        for group in inputs.chunks(TAIL_NOTES) { let mut lanes = vec![];
            for l in group { let n = &h.notes[l]; let s = State { ns: 0, a: n.e0, te: n.e0 + 1, lambda: *l, k: n.k, t0: Z, t: h.before(n.e0 + 1) }; let ns = self.facts.get(l).filter(|f| f.a == s.te);
                let absorb = match ns { Some(f) => Absorb { on: 1, ns: *f, path: child.tree.find(&f.fact())? }, None => Absorb::default() };
                lanes.push((Lane { start: s, init: Init { on: 1, cm: n.cm, birth: n.birth.clone() }, absorb, reads: n.reads(ns.map_or(s.te, |f| f.te), b), export: 1, ..Default::default() }, Some(State { te: b, t: h.before(b), ..s }))); }
            lanes.resize(TAIL_NOTES, Default::default()); let r = pv.page(TAIL, &[&child], lanes, Some(child.tree.clone()))?; out.extend(r.facts.iter().flatten()); child = r.held; }
        Some((child, out)) }
}
/// The wait after a session over [a, b), in the unit of ts, rho and sigma (Section BS.3).
pub fn wait(p: &Params, mn: u64, a: u64, b: u64, rebuild: bool, ts: f64, rho: f64, sigma: f64) -> f64 { let (un, m) = (p.un as u64, mn / PAGE as u64);
    ts * (due(un, m, 0, a, b) + if rebuild { due(un, m, 0, 0, a) } else { 0 }) as f64 + (b - a) as f64 * (2. * mn as f64 * rho + sigma) }
