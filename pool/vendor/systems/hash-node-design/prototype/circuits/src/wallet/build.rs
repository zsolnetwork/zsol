//! Witnesses of honest steps. Each builder reads the child's tree, and returns the witness with the tree that the step exports.
use super::{apps::*, gadgets::{ActWit, ChainWit, FeeWit, Imp, KeepWit, OkWit, SignerWit, WalkWit}, open::*, sig::Scheme};
use facts::{tree::{Node, Tree}, values::*, *};

pub fn imp(t: &Tree, x: &Dg, depth: usize) -> Option<Imp> { t.find(x).filter(|p| p.len() <= depth).map(|path| Imp { on: 1, path }) }
fn hot<const N: usize>(i: Option<usize>) -> [u64; N] { std::array::from_fn(|j| (Some(j) == i) as u64) }
/// Drop up to n used values from the right, and put the new tree beside the rest.
pub fn keep(t: &Tree, n: usize, used: &[Dg], new: Tree) -> (KeepWit, Tree) { let (mut u, mut w) = (t.clone(), KeepWit { drops: vec![], keep: 1 });
    while w.drops.len() < n { let Some((l, r)) = u.halves().filter(|h| used.contains(&h.1.root) || h.1.halves().is_some_and(|g| g.0.root == Z && used.contains(&g.1.root))) else { break }; w.drops.push((1, l.root, r.root)); u = l.clone(); } (w, Tree::sn(u, new)) }
pub fn quad(f: &[Tree]) -> Tree { Tree::sn(Tree::sn(f[0].clone(), f[1].clone()), Tree::sn(f[2].clone(), f[3].clone())) }

#[derive(Clone, Copy, Default, Debug)] pub struct OkState { pub need: u64, pub last: u64, pub msg: Dg, pub ak: [Dg; 4] }
impl OkState { pub fn fact(&self) -> Dg { fact_ok(self.need, self.last, &self.msg, &self.ak) }
    fn wit(s: Option<&OkState>, t: &Tree) -> Option<OkWit> { Some(match s { None => OkWit::default(), Some(s) => OkWit { imp: imp(t, &s.fact(), 5)?, need: s.need, last: s.last, ak: s.ak } }) }
    /// One more signer; a SIG is imported from the tree if it is there.
    fn sign(&mut self, s: &Signed, t: &Tree) -> SignerWit { let (p, start) = (&s.policy, self.need == 0); let (kd, uw) = p.members[s.index];
        if start { (self.need, self.ak) = (p.t, [p.ak, self.ak[0], self.ak[1], self.ak[2]]); } (self.need, self.last) = (self.need.wrapping_sub(1), s.index as u64 + 1);
        let path = imp(t, &fact_sig(p.alg, &kd, &self.msg), 5).map(|i| i.path);
        SignerWit { on: 1, start: start as u64, imported: path.is_some() as u64, alg: p.alg, t: p.t, kd, uw, leaf: p.path(s.index), path: path.unwrap_or_default(), check: (kd, self.msg, s.sig.clone()) } } }
/// The four keys once these signers, grouped by policy, have been counted.
pub fn final_keys(signers: &[Signed]) -> [Dg; 4] { let mut o = OkState::default(); for s in signers { o.sign(s, &Tree::empty()); } o.ak }
fn idle(s: Scheme) -> SignerWit { SignerWit { check: s.filler(), ..Default::default() } }
fn signer(o: &mut OkState, s: Option<&Signed>, sg: Scheme, t: &Tree) -> SignerWit { let Some(s) = s else { return idle(sg) }; let mut w = o.sign(s, t); if w.imported == 1 { w.check = sg.filler(); } w }

#[derive(Clone, Copy, Default, Debug)] pub struct WalkState { pub pos: u64, pub cnt: u64, pub val: u64, pub d: Dg, pub cov: Dg, pub ak: [Dg; 4] }
impl WalkState { pub fn fact(&self) -> Dg { fact_walk(self.pos, self.cnt, self.val, &self.d, &self.cov, &self.ak) }
    fn wit(&self, t: &Tree) -> Option<WalkWit> { Some(WalkWit { imp: if self.pos == 0 { Imp::default() } else { imp(t, &self.fact(), 5)? }, pos: self.pos, cnt: self.cnt, val: self.val, d: self.d, cov: self.cov }) }
    /// Walk one cell; returns the key selectors.
    fn cell(&mut self, items: &[Item], open: [bool; 4]) -> Option<[[u64; 4]; 4]> { let mut k = [[0; 4]; 4];
        self.cov = std::array::from_fn(|i| self.cov[i] << 4 | if i > 0 { self.cov[i - 1] >> 60 } else { 0 }); self.pos += 4; self.d = list_step(&self.d, &items.iter().map(|x| x.descriptor()).collect::<Vec<_>>());
        for i in 0..4 { if open[i] { let au = items[i].desc()?.au; k[i] = hot(Some(self.ak.iter().position(|a| *a == au)?)); self.cov[0] |= 1 << i; self.cnt += 1; self.val = self.val.wrapping_add(items[i].signed_value()); } } Some(k) } }
#[derive(Clone, Copy, Default, Debug)] pub struct PartState { pub n1: u64, pub cnt: u64, pub p: u64, pub z: u64, pub cov: Dg, pub shared: Dg, pub d: Dg, pub row: Dg }
impl PartState { pub fn fact(&self) -> Dg { fact_part(self.n1, self.cnt, self.p, self.z, &self.cov, &self.shared, &self.d, &self.row) }
    fn wit(&self, t: &Tree, depth: usize) -> Option<PartIn> { Some(PartIn { imp: imp(t, &self.fact(), depth)?, cnt: self.cnt, z: self.z, cov: self.cov }) } }

/// Act on an item. If it is off, only the descriptor is filled in.
pub fn act(p: &Params, item: Option<&Item>, on: bool, dr: &Draw, t: &Tree) -> Option<ActWit> { let Some(d) = item.and_then(|i| i.desc()) else { return (!on).then(ActWit::default) };
    let mut w = ActWit { on: on as u64, spend: (d.y == SPEND) as u64, d, ..Default::default() }; if !on { return (d.y != FEE).then_some(w); }
    match item? {
        Item::Output(o) => { (w.psi, w.rcm, w.pk, w.s1) = (o.pad(), o.rcm, o.pk, o.s_pad); w.l = [&o.au[..], &o.rnd].concat().try_into().unwrap(); }
        Item::Spend(s) => { let (n, e, a) = (&s.note, p.epoch(dr.x), dr.chain.anchor()); let (cm, lam, k) = (n.cm(), n.lambda(), n.key());
            (w.kind, w.psi, w.rcm, w.pk, w.nk, w.bl, w.dl, w.theta0) = (n.kind, n.psi, n.rcm, n.pk(), n.nk, n.bl, s.dl, s.theta0); w.l = [cm[0], cm[1], cm[2], cm[3], n.e0, 0, 0];
            w.s1 = xof(&k, &[(e + 1) / 2], 3, 12 * ((e + 1) % 2) as usize, 12).try_into().unwrap();
            let old = (0..2).find_map(|j| { let te = a.k.checked_sub(j)?; (e <= te + 1).then_some(())?; Some((j, te, imp(t, &fact_note(n.e0, te, &lam, &k, &a.t[j as usize]), p.dr())?.path)) });
            if let Some((j, te, path)) = old { (w.field, w.te, w.path) = (hot(Some(3 + j as usize)), te, path); }
            else { let j = (n.e0 + 1).checked_sub(a.k).filter(|j| *j < 3 && e <= n.e0 + 1)?; (w.field, w.path) = (hot(Some(j as usize)), dr.chain.member(&cm, n.e0)?); } }
        _ => return None }
    Some(w) }
pub fn fee(item: Option<&Item>, on: bool, fee: u64) -> Option<FeeWit> { match item { Some(i @ Item::Fee(f)) => Some(FeeWit { on: on as u64, d: i.desc()?, rcm: f.rcm, pk: f.pk, kf: f.kf, cap: f.cap, dl: f.dl, fee }), _ => (!on).then(FeeWit::default) } }
fn ring(dr: &Draw, old: &Dg) -> Option<Path> { if *old == dr.chain.anchor().digest() { Some(vec![]) } else { dr.chain.ring(old) } }
/// The parts of at(sn(chain, rest), anc).
pub fn source(s: &Tree) -> Option<(&Tree, &Tree, Dg)> { let Node::At(t, anc) = &*s.node else { return None }; let (a, b) = t.halves()?; Some((a, b, *anc)) }
fn chain(t: &Tree, s: Option<&Tree>, dr: &Draw) -> Option<(ChainWit, Tree)> { let Some(s) = s else { return Some((ChainWit::default(), Tree::empty())) }; let (a, b, anc) = source(s)?;
    Some((ChainWit { imp: imp(t, &s.root, 5)?, chain: a.root, rest: b.root, anc, ring: ring(dr, &anc)? }, a.clone())) }

#[derive(Clone, Copy, PartialEq)] pub enum Entry { Empty, New, Kept }
#[derive(Clone, Copy, PartialEq)] pub enum Prev { Empty, /** the source's chain without its last quad */ Below, /** the source's whole chain */ Whole }
#[derive(Clone, Copy, PartialEq)] pub enum Ground { None, Source, Import, Join }
/// What one run of Pay does. items: those of its three Acts and its Fee.
pub struct Pay<'a> { pub plan: &'a Plan, pub items: [Option<&'a Item>; 4], pub entries: [Entry; 4], pub source: Option<&'a Tree>, pub prev: Prev, pub ground: Ground, pub bare: bool,
    /** for a Join: the state so far and the last signer, if one is missing */ pub ok: Option<&'a OkState>, pub signer: Option<&'a Signed>, pub walk: Option<&'a WalkState> }
pub fn pay(p: &Params, sg: Scheme, t: &Tree, dr: &Draw, q: &Pay) -> Option<(PayWit, Tree)> { let (anc, pl, join) = (dr.chain.anchor(), q.plan, q.ground == Ground::Join);
    let mut w = PayWit { anc, x: dr.x, m: pl.m, com: pl.com, flo: pl.flo, bare: q.bare as u64, signer: idle(sg), ..Default::default() };
    for i in 0..3 { w.acts[i] = act(p, q.items[i], q.entries[i] == Entry::New, dr, t)?; } w.fee = fee(q.items[3], q.entries[3] == Entry::New, dr.fee)?;
    let (mut prev, mut e, mut b) = (Tree::empty(), vec![Tree::empty(); 4], Z);
    if let Some(s) = q.source { let (ch, sb, old) = source(s)?; let (pv, qd) = ch.halves()?; let (l, r) = qd.halves()?; let (l, r) = (l.halves()?, r.halves()?); let qs = [l.0, l.1, r.0, r.1];
        let lift = q.prev != Prev::Empty || q.entries.contains(&Entry::Kept);
        w.src = Source { imp: imp(t, &s.root, 5)?, lift: lift as u64, prev: pv.root, quad: qs.map(|x| x.root), b: sb.root, anc: old, ring: if lift { ring(dr, &old)? } else { vec![] } };
        match q.prev { Prev::Below => (w.prev, prev) = ([1, 0], pv.clone()), Prev::Whole => (w.prev, prev) = ([0, 1], ch.clone()), _ => () }
        for i in 0..4 { if q.entries[i] == Entry::Kept { (w.kept[i], e[i]) = (1, qs[i].clone()); } } }
    for i in 0..4 { if q.entries[i] == Entry::New { e[i] = Tree::leaf(q.items[i]?.fact(p, dr.x, dr.fee)?); } }
    if q.ground != Ground::None { (w.n1, w.vbal, w.d, b) = (pl.items.len() as u64, pl.vbal, list_digest(&pl.list()), pl.b()); w.ground = hot(Some(q.ground as usize - 1)); }
    if q.ground == Ground::Import { w.signer.path = imp(t, &b, 5)?.path; }
    if join { w.mask = pl.mask(&pl.all()); let mut ok = q.ok.copied().unwrap_or(OkState { msg: pl.msg(&pl.all()), ..Default::default() }); w.ok = OkState::wit(q.ok, t)?; w.signer = signer(&mut ok, q.signer, sg, t);
        let mut s = q.walk.copied().unwrap_or(WalkState { ak: ok.ak, ..Default::default() }); w.walk = s.wit(t)?; w.keys = s.cell(&pl.items[pl.items.len() - 4..], [true; 4])?; }
    let b = Tree::leaf(b); Some((w, if q.bare { b } else { Tree::at(Tree::sn(Tree::sn(prev, quad(&e)), b), anc.digest()) })) }

/// One stage of Cell2: the facts of up to four items join the chain of the source. If walked, the items are the next cell of the list, and all are opened.
/// last: the source and walk that the stage before exported.
pub fn cell(p: &Params, t: &Tree, dr: &Draw, items: &[Item], walk: &mut WalkState, walked: bool, last: Option<&Tree>) -> Option<(CellWit, Tree)> {
    let (anc, src) = (dr.chain.anchor(), last.map(|x| x.halves().unwrap().0)); let mut w = CellWit { anc, x: dr.x, ..Default::default() }; let mut e = vec![Tree::empty(); 4];
    for (i, x) in items.iter().enumerate() { w.acts[i] = act(p, Some(x), true, dr, t)?; e[i] = Tree::leaf(x.fact(p, dr.x, dr.fee)?); }
    let (cw, ch) = chain(t, src, dr)?; w.chain = cw;
    if walked { (w.ak, w.walk, w.open) = (walk.ak, walk.wit(t)?, [1; 4]); w.list = std::array::from_fn(|i| items[i].descriptor()); w.keys = walk.cell(items, [true; 4])?; }
    else { *walk = WalkState::default(); walk.cell(&[Item::Closed(Z); 4], [false; 4]); }
    let new = Tree::sn(Tree::at(Tree::sn(Tree::sn(ch, quad(&e)), Tree::empty()), anc.digest()), Tree::leaf(walk.fact()));
    let (k, out) = keep(t, 1, &last.iter().map(|x| x.root).collect::<Vec<_>>(), new); w.keep = k; Some((w, out)) }
pub fn skip_cell() -> CellWit { CellWit { skip: 1, ..Default::default() } }

/// Sig with n checks: signers beyond them must have a SIG in the tree.
pub fn sig(sg: Scheme, n: usize, t: &Tree, ok: Option<&OkState>, msg: &Dg, signers: &[Signed]) -> Option<(SigWit, Tree, OkState)> { let mut s = ok.copied().unwrap_or(OkState { msg: *msg, ..Default::default() });
    let mut w = SigWit { msg: *msg, ok: OkState::wit(ok, t)?, ..Default::default() }; let mut used: Vec<Dg> = ok.iter().map(|o| o.fact()).collect();
    for i in 0..n.max(signers.len()) { let u = signer(&mut s, signers.get(i), sg, t); if u.imported == 1 { used.push(fact_sig(u.alg, &u.kd, msg)); } else if i >= n { return None; } w.signers.push(u); }
    let (k, out) = keep(t, 2, &used, Tree::leaf(s.fact())); w.keep = k; Some((w, out, s)) }
pub fn skip_sig(sg: Scheme) -> SigWit { SigWit { skip: 1, signers: vec![idle(sg)], ..Default::default() } }

/// Part over the next n cells, opening the positions of the mask. With an OK it finishes.
pub fn part(t: &Tree, pl: &Plan, mask: &[usize], walk: &mut WalkState, n: usize, ok: Option<&OkState>) -> Option<(PartWit, Tree, Option<PartState>)> {
    let mut w = PartWit { m: pl.m, com: pl.com, flo: pl.flo, ak: walk.ak, walk: walk.wit(t)?, finish: ok.is_some() as u64, ..Default::default() }; let mut used = vec![walk.fact()];
    for j in 0..n { let at = walk.pos as usize; let (items, open) = (&pl.items[at..at + 4], std::array::from_fn(|i| mask.contains(&(at + i))));
        let mut u = PartCell { used: 1, list: std::array::from_fn(|i| items[i].descriptor()), open: open.map(|b: bool| b as u64), keys: walk.cell(items, open)?, ..Default::default() };
        for i in 0..4 { if open[i] { u.desc[i] = items[i].desc()?; } } if ok.is_some() && j + 1 == n { u.desc[3].y = FEE; } w.cells.push(u); }
    let Some(ok) = ok else { let (k, out) = keep(t, 2, &used, Tree::leaf(walk.fact())); w.keep = k; return Some((w, out, None)) };
    (w.need, w.last, w.ok) = (ok.need, ok.last, imp(t, &ok.fact(), 5)?); used.push(ok.fact()); w.floor = hot(Some(if pl.flo == 0 { 0 } else if walk.cov == pl.com { 1 } else { 2 }));
    let s = PartState { n1: walk.pos, cnt: walk.cnt, p: 0, z: walk.val, cov: walk.cov, shared: shared(&pl.m, &pl.com, pl.flo), d: walk.d, row: Z };
    let (k, out) = keep(t, 2, &used, Tree::leaf(s.fact())); w.keep = k; Some((w, out, Some(s))) }
pub fn skip_part() -> PartWit { PartWit { skip: 1, ..Default::default() } }

/// A party's seat and its edges (peer, u, s).
#[derive(Clone, Debug)] pub struct Seat { pub p: usize, pub edges: Vec<(usize, Dg, Mask)> }
impl Seat { pub fn tags(&self) -> [Dg; 16] { let mut t = [Z; 16]; for (q, u, s) in &self.edges { t[*q] = com("ed", u, s); } t } }
fn total(parts: &[PartState]) -> PartState { parts[1..].iter().fold(parts[0], |a, b| PartState { cnt: a.cnt + b.cnt, z: a.z.wrapping_add(b.z), cov: xor(&a.cov, &b.cov), ..a }) }
/// Mix. Without a seat it gives b once the parts cover the list.
pub fn mix(t: &Tree, pl: &Plan, parts: &[PartState], seat: Option<&Seat>, bare: bool) -> Option<(MixWit, Tree, PartState)> { let mut s = total(parts);
    let mut w = MixWit { m: pl.m, com: pl.com, flo: pl.flo, n1: s.n1, d: s.d, parts: parts.iter().map(|x| x.wit(t, 5)).collect::<Option<_>>()?, bare: bare as u64, ..Default::default() };
    if let Some(seat) = seat { w.party = hot(Some(seat.p)); (s.p, s.row) = (seat.p as u64 + 1, kh("row", &[&seat.tags().concat()]));
        for (q, u, m) in &seat.edges { w.edges[*q] = Edge { on: 1, u: *u, s: *m }; s.z = if *q >= seat.p { s.z.wrapping_add(u[0]) } else { s.z.wrapping_sub(u[0]) }; } }
    else { w.bundle = (s.cnt == s.n1) as u64; }
    let new = Tree::leaf(if w.bundle == 1 { fact_b(s.n1, s.z, &pl.m, &s.d) } else { s.fact() }); if bare { return Some((w, new, s)); }
    let (k, out) = keep(t, 2, &parts.iter().map(|x| x.fact()).collect::<Vec<_>>(), new); w.keep = k; Some((w, out, s)) }
pub fn skip_mix() -> MixWit { MixWit { skip: 1, ..Default::default() } }

/// Close over padded parts with their tags. It exports sn(Z, b).
pub fn close(t: &Tree, pl: &Plan, parts: &[(PartState, [Dg; 16])]) -> Option<(CloseWit, Tree)> { if parts.is_empty() || parts.iter().any(|x| !(1..=16).contains(&x.0.p)) { return None; }
    let s = total(&parts.iter().map(|x| x.0).collect::<Vec<_>>());
    let mut w = CloseWit { m: pl.m, com: pl.com, flo: pl.flo, n1: s.n1, d: s.d, parts: vec![PartIn::default(); 16], ..Default::default() };
    for (x, tags) in parts { let i = x.p as usize - 1; (w.parts[i], w.tags[i]) = (x.wit(t, 6)?, *tags); }
    Some((w, Tree::sn(Tree::empty(), Tree::leaf(fact_b(s.n1, s.z, &pl.m, &s.d))))) }
/// Asm over up to four cells of facts. last: the chain that the step before exported.
pub fn asm(t: &Tree, dr: &Draw, facts: &[Dg], last: Option<&Tree>) -> Option<(AsmWit, Tree)> { let anc = dr.chain.anchor(); let mut w = AsmWit { anc, add: vec![1; facts.len() / 4], ..Default::default() }; let mut src: Vec<&Tree> = vec![];
    for f in facts { let (s, path) = t.sources().into_iter().find_map(|s| { let Node::At(u, _) = &*s.node else { return None }; Some((s, imp(u, f, 8)?.path)) })?;
        let j = src.iter().position(|x| x.root == s.root).unwrap_or_else(|| { src.push(s); src.len() - 1 }); w.entries.push(AsmEntry { v: *f, from: hot(Some(j)), path }); }
    if src.len() > 4 || facts.len() > 16 { return None; }
    for (j, s) in src.iter().enumerate() { let Node::At(u, old) = &*s.node else { return None }; w.src[j] = AsmSource { imp: imp(t, &s.root, 6)?, t: u.root, anc: *old, ring: ring(dr, old)? }; }
    let (cw, mut ch) = chain(t, last, dr)?; w.chain = cw; for q in facts.chunks(4) { ch = Tree::sn(ch, quad(&q.iter().map(|f| Tree::leaf(*f)).collect::<Vec<_>>())); }
    let (k, out) = keep(t, 1, &last.iter().map(|x| x.root).collect::<Vec<_>>(), Tree::at(Tree::sn(ch, Tree::empty()), anc.digest())); w.keep = k; Some((w, out)) }
pub fn skip_fin() -> FinWit { FinWit { close: CloseWit { skip: 1, ..Default::default() }, asm: AsmWit { skip: 1, ..Default::default() } } }

/// Pick: the whole root if want is empty, one value alone, or the tree over up to eight.
pub fn pick(p: &Params, t: &Tree, want: &[Tree]) -> Option<(PickWit, Tree)> { if want.is_empty() { return Some((PickWit { entries: vec![], form: [0, 1] }, t.clone())); }
    let entries = want.iter().map(|x| Some((x.root, imp(t, &x.root, p.dr().min(32))?))).collect::<Option<_>>()?; if want.len() == 1 { return Some((PickWit { entries, form: [1, 0] }, want[0].clone())); }
    let mut e = want.to_vec(); e.resize(8, Tree::empty()); Some((PickWit { entries, form: [0, 0] }, Tree::sn(quad(&e[..4]), quad(&e[4..])))) }
