//! Workflows: which steps a host, a co-payer or a stranger proves, and at which ranks (Sections A.1, A.5.3, A.6, A.7 and A.9.5).
use super::{apps::{CoWit, FinWit, JoinWit}, build::{self, *}, open::*, sig::Scheme};
use crate::registry::*; use facts::{tree::Tree, values::*, *}; use std::{any::Any, sync::Mutex}; use step::{Coins, Object, Registry};

/// An object with the tree that its holder knows.
#[derive(Clone)] pub struct Held { pub obj: Object, pub tree: Tree }
/// The positions of one mask, and its signers grouped by policy, at rising indices.
#[derive(Clone)] pub struct Approval { pub positions: Vec<usize>, pub signers: Vec<Signed> }
/// The rank table of Section A.1.
#[derive(Clone, Copy)] pub struct Ranks { pub notes: u64, pub ok: u64, pub unpadded: u64, pub part: u64, pub b_to_peers: u64, pub hand_off: u64, pub version: u64 }
impl Ranks { pub const AP: Ranks = Ranks { notes: 55, ok: 72, unpadded: 84, part: 94, b_to_peers: 102, hand_off: 103, version: 168 };
    /// With the ML-DSA circuits.
    pub const ML: Ranks = Ranks { notes: 55, ok: 102, unpadded: 114, part: 124, b_to_peers: 132, hand_off: 133, version: 194 }; }
/// A chain of steps under way.
#[derive(Clone)] pub struct Work { pub held: Held, pub ok: Option<OkState>, pub walk: WalkState, /** the source and walk that the last cell exported */ pub last: Option<Tree>, pub part: Option<PartState> }

pub struct Prover<'a> { pub r: &'a Registry, pub p: Params, pub sg: Scheme, pub coins: Coins, pub ranks: Ranks, pub null: Held, /** (id, rank, milliseconds) of each step */ pub log: Mutex<Vec<(usize, u64, f64)>> }
impl<'a> Prover<'a> {
    pub fn new(r: &'a Registry, cf: &Config, coins: Coins) -> Prover<'a> { let obj = r.step(NULL, 0, &[], &(), &coins).unwrap();
        Prover { r, p: cf.p, sg: scheme(cf), coins, ranks: Ranks::AP, null: Held { obj, tree: Tree::empty() }, log: Default::default() } }
    /// One step, at the given rank or the least.
    pub fn step(&self, id: usize, rank: Option<u64>, kids: &[&Held], w: &dyn Any, tree: Tree) -> Option<Held> { let k: Vec<&Object> = kids.iter().map(|h| &h.obj).collect();
        let (rank, t) = (rank.unwrap_or(self.r.least_rank(id, &k)), std::time::Instant::now()); let obj = self.r.step(id, rank, &k, w, &self.coins)?;
        self.log.lock().unwrap().push((id, rank, t.elapsed().as_secs_f64() * 1e3)); (obj.root == tree.root).then_some(Held { obj, tree }) }
    /// The steps since the last call.
    pub fn steps(&self) -> Vec<(usize, u64, f64)> { std::mem::take(&mut self.log.lock().unwrap()) }
    pub fn version_rank(&self, dr: &Draw) -> u64 { self.ranks.version + 4 * dr.rung }
    pub fn start(&self, from: Option<&Held>) -> Work { Work { held: from.unwrap_or(&self.null).clone(), ok: None, walk: WalkState::default(), last: None, part: None } }

    /// Pick: export the named values, or the whole root, of a plain step.
    pub fn pick(&self, plain: &Held, want: &[Tree], rank: Option<u64>) -> Option<Held> { let (w, t) = pick(&self.p, &plain.tree, want)?; self.step(ARR, rank, &[plain], &w, t) }
    /// The plain join, with the stages that fin builds on the joined tree.
    fn j(&self, a: &Held, b: Option<&Held>, fin: impl FnOnce(&Tree) -> Option<(FinWit, Tree)>) -> Option<Held> {
        let t = b.map_or(a.tree.clone(), |b| Tree::sn(a.tree.clone(), b.tree.clone())); let (fin, t) = fin(&t)?; self.step(J, None, &[a, b.unwrap_or(&self.null)], &JoinWit { both: b.is_some() as u64, fin }, t) }
    /// A union: the join and the hiding step above it.
    pub fn join(&self, a: &Held, b: &Held) -> Option<Held> { self.pick(&self.j(a, Some(b), |t| Some((skip_fin(), t.clone())))?, &[], None) }
    /// Hand named values to a prover inside the account: a join with NULL, then Pick.
    pub fn export(&self, h: &Held, want: &[Tree], rank: u64) -> Option<Held> { self.pick(&self.j(h, None, |t| Some((skip_fin(), t.clone())))?, want, Some(rank)) }
    /// Join objects pairwise until two are left.
    fn pairs(&self, mut v: Vec<Held>) -> Option<Vec<Held>> { while v.len() > 2 { v = v.chunks(2).map(|c| if c.len() == 2 { self.join(&c[0], &c[1]) } else { Some(c[0].clone()) }).collect::<Option<_>>()?; } Some(v) }

    fn imported(&self, k: &Work, msg: &Dg, s: &Signed) -> bool { k.held.tree.find(&fact_sig(s.policy.alg, &s.policy.members[s.index].0, msg)).is_some() }
    /// How many of these signers one Sig(1, 1) takes.
    fn next(&self, k: &Work, msg: &Dg, s: &[Signed]) -> usize { s.len().min(1 + (s.len() > 1 && self.imported(k, msg, &s[1])) as usize) }
    /// Count signers toward the OK on msg.
    pub fn signers(&self, mut k: Work, msg: &Dg, mut s: &[Signed]) -> Option<Work> { let bare = k.held.obj.id == NULL;
        if k.ok.is_none() && s.len() >= if bare { 1 } else { 4 } && !s.iter().any(|x| self.imported(&k, msg, x)) { let n = s.len().min(4); let (w, t, ok) = sig(self.sg, 4, &Tree::empty(), None, msg, &s[..n])?;
            let h = self.step(SIGF, None, &[], &w, t)?; (k.held, k.ok, s) = (if bare { h } else { self.join(&k.held, &h)? }, Some(ok), &s[n..]); }
        while !s.is_empty() { let n = self.next(&k, msg, s); let (w, t, ok) = sig(self.sg, 1, &k.held.tree, k.ok.as_ref(), msg, &s[..n])?;
            (k.held, k.ok, s) = (self.step(CO, None, &[&k.held], &CoWit { sig: w, part: skip_part(), mix: skip_mix() }, t)?, Some(ok), &s[n..]); } Some(k) }
    /// Prove the facts of these items, four to a cell and two cells to a step. If walked, they are the next cells of the list.
    pub fn cells(&self, mut k: Work, items: &[Item], walked: bool, dr: &Draw) -> Option<Work> {
        for two in items.chunks(8) { let (mut w, mut t) = ([skip_cell(), skip_cell()], k.held.tree.clone());
            for (i, c) in two.chunks(4).enumerate() { (w[i], t) = cell(&self.p, &t, dr, c, &mut k.walk, walked, k.last.as_ref())?; k.last = Some(t.halves()?.1.clone()); }
            k.held = self.step(CELL2, None, &[&k.held], &w, t)?; } Some(k) }
    fn pay_step(&self, h: &Held, dr: &Draw, q: &Pay, rank: Option<u64>) -> Option<Held> { let (w, t) = build::pay(&self.p, self.sg, &h.tree, dr, q)?; self.step(PAY, rank, &[h], &w, t) }
    fn last<'b>(pl: &'b Plan) -> [Option<&'b Item>; 4] { std::array::from_fn(|i| pl.items.get(pl.items.len() - 4 + i)) }
    fn plain<'b>(pl: &'b Plan, entries: [Entry; 4], source: Option<&'b Tree>, prev: Prev, ground: Ground) -> Pay<'b> {
        Pay { plan: pl, items: Self::last(pl), entries, source, prev, ground, bare: false, ok: None, signer: None, walk: None } }

    /// The cells before the last, with their walk, which need no signature. keys: the account keys in the order in which the signers will leave them.
    pub fn before_approval(&self, mut k: Work, pl: &Plan, keys: [Dg; 4], dr: &Draw) -> Option<Work> { k.walk.ak = keys; self.cells(k, &pl.items[..pl.items.len() - 4], true, dr) }
    /// The remaining signers, the last cell and the Join.
    pub fn after_approval(&self, k: Work, pl: &Plan, s: &[Signed], dr: &Draw) -> Option<Held> { let (l, rest) = s.split_last()?; let k = self.signers(k, &pl.msg(&pl.all()), rest)?; let src = k.last.as_ref().map(|t| t.halves().unwrap().0);
        let q = Pay { ok: k.ok.as_ref(), signer: Some(l), walk: src.map(|_| &k.walk), ..Self::plain(pl, [Entry::New; 4], src, if src.is_some() { Prev::Whole } else { Prev::Empty }, Ground::Join) };
        self.pay_step(&k.held, dr, &q, Some(self.version_rank(dr))) }
    /// A version, proved by one host. ready holds the NOTE facts of the old inputs, or SIG facts.
    pub fn pay(&self, pl: &Plan, ap: &[Approval], ready: Option<&Held>, dr: &Draw) -> Option<Held> {
        if ap.len() > 1 { return self.on_bundle(&self.masks(self.start(ready), pl, ap, None)?.held, pl, dr); }
        let s = &ap[0].signers; let k = self.signers(self.start(ready), &pl.msg(&pl.all()), &s[..s.len() - 1])?;
        self.after_approval(self.before_approval(k, pl, final_keys(s), dr)?, pl, &s[s.len() - 1..], dr) }
    /// A version in the order of Section A.9.5: first all that needs no anchor, then the draw.
    pub fn before_draw(&self, pl: &Plan, ap: &[Approval], ready: Option<&Held>) -> Option<Held> { Some(self.masks(self.start(ready), pl, ap, None)?.held) }
    /// A version over an object that holds b, and the NOTE facts of old inputs. This is also a renewal on b.
    pub fn on_bundle(&self, h: &Held, pl: &Plan, dr: &Draw) -> Option<Held> { let k = self.cells(self.start(Some(h)), &pl.items[..pl.items.len() - 4], false, dr)?; let src = k.last.as_ref().map(|t| t.halves().unwrap().0);
        self.pay_step(&k.held, dr, &Self::plain(pl, [Entry::New; 4], src, if src.is_some() { Prev::Whole } else { Prev::Empty }, Ground::Import), Some(self.version_rank(dr))) }
    /// Walk the first n cells without finishing, six to a step.
    fn walk(&self, mut k: Work, pl: &Plan, mask: &[usize], n: usize) -> Option<Work> {
        while (k.walk.pos as usize) < 4 * n { let m = 6.min(n - k.walk.pos as usize / 4); let (w, t, _) = part(&k.held.tree, pl, mask, &mut k.walk, m, None)?;
            k.held = self.step(CO, None, &[&k.held], &CoWit { sig: skip_sig(self.sg), part: w, mix: skip_mix() }, t)?; } Some(k) }
    /// Finish each mask and merge it with those before. With a seat the last step pads the part and releases it alone; without, it keeps b or the part beside the rest.
    pub fn masks(&self, mut k: Work, pl: &Plan, ap: &[Approval], seat: Option<&Seat>) -> Option<Work> {
        for (i, a) in ap.iter().enumerate() { let (msg, s, c) = (pl.msg(&a.positions), &a.signers, pl.cells()); (k.ok, k.walk) = (None, WalkState { ak: final_keys(s), ..Default::default() });
            let tail = if s.len() > 1 && self.imported(&k, &msg, &s[s.len() - 1]) { 2 } else { 1 }; let early = if k.held.obj.id == NULL { 4.min(s.len() - tail) } else { 0 };
            k = self.signers(k, &msg, &s[..early])?; k = self.walk(k, pl, &a.positions, c.saturating_sub(6))?; k = self.signers(k, &msg, &s[early..s.len() - tail])?;
            let (w1, t, ok) = sig(self.sg, 1, &k.held.tree, k.ok.as_ref(), &msg, &s[s.len() - tail..])?; let (w2, t, new) = part(&t, pl, &a.positions, &mut k.walk, c.min(6), Some(&ok))?;
            let seat = seat.filter(|_| i + 1 == ap.len()); let (w3, t, sum) = mix(&t, pl, &k.part.iter().copied().chain(new).collect::<Vec<_>>(), seat, seat.is_some())?;
            (k.held, k.part) = (self.step(CO, seat.map(|_| self.ranks.part), &[&k.held], &CoWit { sig: w1, part: w2, mix: w3 }, t)?, Some(sum)); } Some(k) }
    /// The fact b alone, as a hand-off.
    pub fn bundle(&self, pl: &Plan, ap: &[Approval], from: Option<&Held>, dr: &Draw) -> Option<Held> { let (off, rank) = ([Entry::Empty; 4], Some(self.ranks.hand_off));
        if ap.len() > 1 { return self.release_b(&self.masks(self.start(from), pl, ap, None)?.held, pl, dr); }
        let (s, mut k, msg) = (&ap[0].signers, self.start(from), pl.msg(&pl.all())); let (l, rest) = s.split_last()?; let early = if from.is_none() { 4.min(rest.len()) } else { 0 }; k.walk.ak = final_keys(s);
        k = self.signers(k, &msg, &rest[..early])?; k = self.walk(k, pl, &pl.all(), pl.cells() - 1)?; k = self.signers(k, &msg, &rest[early..])?;
        self.pay_step(&k.held, dr, &Pay { bare: true, ok: k.ok.as_ref(), signer: Some(l), walk: Some(&k.walk), ..Self::plain(pl, off, None, Prev::Empty, Ground::Join) }, rank) }
    /// Export b again through Pay.
    pub fn release_b(&self, h: &Held, pl: &Plan, dr: &Draw) -> Option<Held> {
        self.pay_step(h, dr, &Pay { bare: true, items: [None; 4], ..Self::plain(pl, [Entry::Empty; 4], None, Prev::Empty, Ground::Import) }, Some(self.ranks.hand_off)) }
    /// All the facts d and f in the shape of the version, without b.
    pub fn facts(&self, pl: &Plan, ready: Option<&Held>, dr: &Draw, rank: Option<u64>) -> Option<Held> { let k = self.cells(self.start(ready), &pl.items[..pl.items.len() - 4], false, dr)?; let src = k.last.as_ref().map(|t| t.halves().unwrap().0);
        self.pay_step(&k.held, dr, &Self::plain(pl, [Entry::New; 4], src, if src.is_some() { Prev::Whole } else { Prev::Empty }, Ground::None), rank) }
    /// The signature after the facts, for one cell: the signers go on top of the facts, and Pay keeps them.
    pub fn sign_after(&self, facts: &Held, pl: &Plan, s: &[Signed], dr: &Draw) -> Option<Held> { let (l, rest) = s.split_last()?; let k = self.signers(self.start(Some(facts)), &pl.msg(&pl.all()), rest)?;
        self.pay_step(&k.held, dr, &Pay { ok: k.ok.as_ref(), signer: Some(l), ..Self::plain(pl, [Entry::Kept; 4], Some(&facts.tree), Prev::Below, Ground::Join) }, Some(self.version_rank(dr))) }
    /// Anyone joins facts and b, lifting to the anchor of the draw. The plan may be closed at every position.
    pub fn join_halves(&self, facts: &Held, b: &Held, pl: &Plan, dr: &Draw) -> Option<Held> {
        self.pay_step(&self.join(facts, b)?, dr, &Pay { items: [None; 4], ..Self::plain(pl, [Entry::Kept; 4], Some(&facts.tree), Prev::Below, Ground::Import) }, Some(self.version_rank(dr))) }
    /// A higher fee, from the version's object.
    pub fn bump(&self, version: &Held, pl: &Plan, dr: &Draw) -> Option<Held> { let mut q = Self::plain(pl, [Entry::Kept, Entry::Kept, Entry::Kept, Entry::New], Some(&version.tree), Prev::Below, Ground::Source);
        q.items[..3].fill(None); self.pay_step(version, dr, &q, Some(self.version_rank(dr))) }
    /// The same public part again; only the cyclic profile admits it.
    pub fn rerandomize(&self, version: &Held, pl: &Plan, dr: &Draw) -> Option<Held> {
        self.pay_step(version, dr, &Pay { items: [None; 4], ..Self::plain(pl, [Entry::Kept; 4], Some(&version.tree), Prev::Below, Ground::Source) }, Some(version.obj.rank)) }

    /// A co-payer's third send: its padded part.
    pub fn part(&self, view: &Plan, ap: &[Approval], seat: &Seat, from: Option<&Held>) -> Option<(Held, PartState)> { let k = self.masks(self.start(from), view, ap, Some(seat))?; Some((k.held, k.part?)) }
    /// Close the parts, and send b to the co-payers.
    pub fn close(&self, pl: &Plan, parts: &[(Held, PartState, [Dg; 16])]) -> Option<Held> { let v = self.pairs(parts.iter().map(|x| x.0.clone()).collect())?;
        let j = self.j(&v[0], v.get(1), |t| { let (w, t) = close(t, pl, &parts.iter().map(|x| (x.1, x.2)).collect::<Vec<_>>())?; Some((FinWit { close: w, ..skip_fin() }, t)) })?;
        self.pick(&j, &[Tree::leaf(pl.b())], Some(self.ranks.b_to_peers)) }
    /// A co-payer's fourth send: the facts of the positions that its view opens, 19 to an object beside f. With one cell they stay in their places.
    pub fn own_facts(&self, view: &Plan, ready: Option<&Held>, dr: &Draw) -> Option<Vec<Held>> { let rank = Some(self.ranks.hand_off); let new = |i: &Option<&Item>| if i.is_some() { Entry::New } else { Entry::Empty };
        if view.cells() == 1 { let items = Self::last(view).map(|i| i.filter(|x| x.desc().is_some())); return Some(vec![self.pay_step(&self.start(ready).held, dr, &Pay { items, ..Self::plain(view, items.each_ref().map(new), None, Prev::Empty, Ground::None) }, rank)?]); }
        let (acts, mut f): (Vec<Item>, _) = (view.items.iter().filter(|i| i.pair(0).is_some()).copied().collect(), view.items.last().filter(|i| i.desc().is_some()));
        let groups: Vec<&[Item]> = if acts.is_empty() { vec![&[]] } else { acts.chunks(19).collect() };
        groups.iter().map(|g| { let (early, l) = g.split_at(g.len().saturating_sub(3)); let k = self.cells(self.start(ready), early, false, dr)?; let src = k.last.as_ref().map(|t| t.halves().unwrap().0); let items = [l.first(), l.get(1), l.get(2), f.take()];
            self.pay_step(&k.held, dr, &Pay { items, ..Self::plain(view, items.each_ref().map(new), src, if src.is_some() { Prev::Whole } else { Prev::Empty }, Ground::None) }, rank) }).collect() }
    /// Two parties in one cell: the joiner proves its own facts in the last Pay.
    pub fn join_cell(&self, other: &Held, b: &Held, view: &Plan, ready: Option<&Held>, dr: &Draw) -> Option<Held> { let h = self.join(other, &match ready { Some(r) => self.join(b, r)?, None => b.clone() })?;
        let items = Self::last(view).map(|i| i.filter(|x| x.desc().is_some())); let e = items.map(|i| if i.is_some() { Entry::New } else { Entry::Kept });
        self.pay_step(&h, dr, &Pay { items, ..Self::plain(view, e, Some(&other.tree), Prev::Empty, Ground::Import) }, Some(self.version_rank(dr))) }
    /// Assemble the parties' facts in the order of the list. facts: the version's facts d and f, which its body gives.
    pub fn assemble(&self, objects: &[Held], b: &Held, pl: &Plan, facts: &[Dg], dr: &Draw) -> Option<Held> { let late = objects.len() > 16;
        let v = self.pairs(objects.to_vec())?; let mut v = if late || v.len() == 1 { v } else { vec![self.join(&v[0], &v[1])?] }; if !late { v.push(b.clone()); }
        let (mut rest, mut last): (&[Dg], Option<Tree>) = (facts, None);
        while !rest.is_empty() { let j = self.j(&v[0], v.get(1), |t| { let (n, (w, t)) = (1..=4.min(rest.len() / 4)).rev().find_map(|n| Some((n, asm(t, dr, &rest[..4 * n], last.as_ref())?)))?;
                (rest, last) = (&rest[4 * n..], Some(t.halves()?.1.clone())); Some((FinWit { asm: w, ..skip_fin() }, t)) })?; v = vec![self.pick(&j, &[], None)?]; }
        let h = if late { self.join(&v[0], b)? } else { v.pop()? };
        self.pay_step(&h, dr, &Pay { items: [None; 4], ..Self::plain(pl, [Entry::Kept; 4], last.as_ref(), Prev::Below, Ground::Import) }, Some(self.version_rank(dr))) }
}
