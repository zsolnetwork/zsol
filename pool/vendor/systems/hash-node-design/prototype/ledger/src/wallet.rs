//! The host: it scans the chain for its notes (Section A.9.2) and lays out payments (Sections A.3 and A.9.3).
use crate::{body::*, chain::*, device::*, keys::*, notes::*, *};
use circuits::wallet::open::{self, Item};
use delivery::{hash::*, Dk};
use facts::values::{self as v, Mask};
use std::collections::{BTreeMap, HashMap};

/// The text of Build, which changes with the procedure.
const BUILD: &str = "build 1";
pub struct Acct<K: Dk> { pub za: Za, pub keys: Keys, pub inc: Inc<K>, pub hedge: Dg }
impl<K: Dk> Acct<K> { pub fn new(za: Za, hedge: Option<Dg>) -> Acct<K> { let keys = za.keys(); Acct { inc: keys.fvk.ivk().expand(), hedge: hedge.unwrap_or(keys.hedge()), keys, za } }
    pub fn address(&self) -> Address { self.inc.address(&self.inc.default_dv()) }
    pub fn reference(&self) -> Ref { if self.za.shared { Ref::Shared(self.za.clone()) } else { Ref::Single { ver: self.za.ver, idx: self.za.idx[0] } } } }
/// A note that the wallet can spend.
#[derive(Clone, Debug, PartialEq)]
pub struct Owned { pub acct: usize, pub note: Note, pub cm: Dg, pub e0: u64, /** expanded blind of pk */ pub bl: (Dg, Mask), pub lambda: Dg, pub k: Dg, pub height: u64, pub spent: Option<u64>, pub text: Option<Vec<u8>> }
impl Owned { pub fn opening(&self, k: &Fvk) -> open::Note { let n = &self.note; open::Note { kind: n.kind, v: n.v, psi: n.psi, rcm: (n.rcm, n.s), ak: k.ak, nk: k.nkx, bl: self.bl, e0: self.e0 } } }
#[derive(Clone, Debug, PartialEq)] pub struct Sent { pub acct: usize, pub adr: Adr, pub v: u64, pub height: u64, pub txid: Dg }
pub struct Wallet<K: Dk> { pub accts: Vec<Acct<K>>, pub notes: Vec<Owned>, pub sent: Vec<Sent>, /** hashes of the blocks read */ pub read: Vec<Dg> }

impl<K: Dk> Wallet<K> {
    /// Refuses to start if a derivation differs from the text of its version.
    pub fn new(accts: Vec<Acct<K>>) -> Res<Wallet<K>> { for a in &accts { derivations_unchanged(a.za.ver)?; } Ok(Wallet { accts, notes: vec![], sent: vec![], read: vec![] }) }
    fn credit(&mut self, acct: usize, note: Note, bl: &Dg, e0: u64, height: u64, text: Option<Vec<u8>>) { let cm = note.cm();
        if note.v == 0 || on("scan.once") && self.notes.iter().any(|n| n.cm == cm && n.e0 == e0) { return; }
        let (bl, lambda) = (v::ex("bl", bl), v::lambda(&cm, e0)); let k = v::nf_key(&lambda, &self.accts[acct].keys.fvk.nkx.0, &note.rcm, &bl.0);
        self.notes.push(Owned { acct, note, cm, e0, bl, lambda, k, height, spent: None, text }); }
    fn trials(&mut self, p: &Params, vers: &[u8], tx: &Tx, t: u64) { let (c, e0) = (tx.cells(), p.epoch(tx.mt.x as u64));
        for i in 0..self.accts.len() { for (j, s) in tx.slots.iter().enumerate() { let a = &self.accts[i]; let (fvk, [cm, pad]) = (&a.keys.fvk, tx.mt.pairs[4 * j + 2]); let (chg, ad) = (fvk.chg(), label_out(&pad)); let mut found = vec![];
            let (ok, dv, mu) = K::dec(&a.inc.sk, &|d| a.inc.sg(d), &s.pay.ct, &ad); let pk = a.inc.pk(&dv); let kn = note_key(&mu, &ad, &dv, &pk);
            if let Some(n) = open(&kn, &pk, s.pay.hp, &cm, &pad).filter(|_| ok && vers.contains(&a.za.ver)) { found.push((n, a.inc.bl(&dv), unseal(&kn, &ad, &cm, &s.pay.mem))); }
            if let Some(n) = open(&own_key(&chg, &ad), &chg.pk0(), s.pay.hp, &cm, &pad) { found.push((n, chg.bl(), None)); }
            if j + 1 < c { let [cm, pad] = tx.mt.pairs[4 * j + 3]; if let Some(n) = open(&own_key(&chg, &label_out(&pad)), &chg.pk0(), s.ho, &cm, &pad) { found.push((n, chg.bl(), None)); } }
            else { let w = FeeSlot::read(&chg, &tx.l[4 * j], s.ho); let n = FeeSlot::new(&chg, &tx.l[4 * j], w).change(&tx.l[4 * j + 3], tx.mt.fee, tx.mt.x as u64);
                if holds("scan.change", n.cm() == tx.mt.cm_f) { found.push((n, chg.bl(), None)); } }
            let ovk = fvk.ovk(); let adr: Adr = xor(&s.pay.out, &out_mask(&ovk, &ad, &cm, &Z)); let mu = pay_seed::<K>(&ovk, &ad, &adr, &Z); let pk = dg(&adr);
            if let Some(n) = open(&note_key(&mu, &ad, &K::lab(&mu, &s.pay.ct, &ad), &pk), &pk, s.pay.hp, &cm, &pad) {
                if n.v > 0 && holds("scan.sent.pad", (0..4 * c).any(|l| l % 4 < 2 && pad_of(&pay_theta(&ovk, &tx.l[l], 4 * j + 2, &Z), &fvk.ak) == pad)) { self.sent.push(Sent { acct: i, adr, v: n.v, height: t, txid: tx.txid() }); } }
            for (n, bl, text) in found { self.credit(i, n, &bl, e0, t, text); } } } }
    /// Rewind to the newest block that the chain still holds, and read on.
    pub fn scan(&mut self, c: &Chain) { let p = &c.rules.p; let mut keep = self.read.len().min(c.blocks.len()); while keep > 0 && self.read[keep - 1] != c.hash(keep as i64 - 1) { keep -= 1; }
        if on("scan.rewind") { let k = keep as u64; self.notes.retain(|n| n.height < k); self.sent.retain(|s| s.height < k); for n in &mut self.notes { n.spent = n.spent.filter(|h| *h < k); } } self.read.truncate(keep);
        for b in &c.blocks[keep..] { let t = b.header.height; let mut nfs: BTreeMap<u64, HashMap<Dg, usize>> = BTreeMap::new();
            for tx in b.txs.iter().filter(|x| x.cells() > 0) { let j = p.epoch(tx.mt.x as u64);
                let m = nfs.entry(j).or_insert_with(|| self.notes.iter().enumerate().filter(|n| n.1.spent.is_none()).map(|(i, n)| (v::nf(&n.lambda, &n.k, j), i)).collect());
                for q in &tx.mt.pairs { if let Some(i) = m.get(&q[0]) { self.notes[*i].spent = Some(t); } } self.trials(p, &c.rules.vers, tx, t); }
            for (i, m) in b.mints.iter().enumerate() { for a in 0..self.accts.len() { if self.accts[a].inc.pk(&m.dv) == m.pk { let bl = self.accts[a].inc.bl(&m.dv); self.credit(a, Note::mint(t, i as u64, m.v, &m.pk), &bl, p.epoch(t), t, None); } } }
            self.read.push(b.header.hash()); } }
    pub fn unspent(&self) -> impl Iterator<Item = &Owned> { self.notes.iter().filter(|n| n.spent.is_none()) }
    pub fn balance(&self) -> u64 { self.unspent().map(|n| n.note.v).sum() }
    /// The fewest live notes of the accounts, recorded by block h, that are worth the amount: the greatest first.
    pub fn select(&self, r: &Rules, accts: &[usize], h: i64, amount: u64, skip: &[Dg]) -> Res<Vec<Owned>> {
        let mut l: Vec<&Owned> = self.unspent().filter(|n| accts.contains(&n.acct) && n.height as i64 <= h && holds("build.dust", n.note.v > r.b_min) && !skip.contains(&n.cm)).collect(); l.sort_by_key(|n| std::cmp::Reverse(n.note.v));
        let (mut o, mut s) = (vec![], 0); for n in l { if s >= amount { break; } s += n.note.v; o.push(n.clone()); } if s < amount || o.len() > 64 { Err("build.funds") } else { Ok(o) } }
}

#[derive(Clone, Debug)] pub struct Payee { pub to: Address, pub v: u64, pub text: Vec<u8>, pub record: bool }
/// What one mask does: its inputs and payees, under up to four accounts of one wallet. The first account names the payments.
#[derive(Clone, Debug, Default)] pub struct Share { pub accts: Vec<usize>, pub inputs: Vec<Owned>, pub pays: Vec<Payee>, /** what it puts toward the payments in common and vbal */ pub gives: u64 }
/// The terms that all masks share. Mask 0 holds the fee slot and makes the payments in common.
#[derive(Clone, Debug, Default)] pub struct Terms { pub x: X, /** script, amount and key index of the transparent inputs */ pub spent: Vec<(Dg, u64, u32)>, pub com: Vec<Payee>, pub flo: u64, pub dl: u64, pub vbal: i64, pub layout: Vec<Place> }
/// The use of a position: mask, and what it holds.
#[derive(Clone, Copy, Debug, PartialEq)] pub enum Place { Spend(usize, usize), Pay(usize, usize), /** the own output of an account; idle ones have value zero */ Own(usize, Option<usize>), Dummy(usize), Fee, Common(usize) }
impl Place { pub fn mask(&self) -> Option<usize> { match *self { Place::Spend(m, _) | Place::Pay(m, _) | Place::Own(m, _) | Place::Dummy(m) => Some(m), Place::Fee => Some(0), Place::Common(_) => None } } }
/// The counts that a layout needs from a mask: spends, payees, own outputs with value.
pub type Needs = (usize, usize, usize);
/// The number of cells, by the formula of Section A.3.
pub fn cells(needs: &[Needs], com: usize) -> usize { let s: usize = needs.iter().enumerate().map(|(m, n)| n.0.max((m == 0 || n.1 > 0) as usize)).sum();
    let (p, o) = (com + needs.iter().map(|n| n.1).sum::<usize>(), needs.iter().map(|n| n.2).sum::<usize>()); p.max((p + o + 1).div_ceil(2)).max((s + p + o + 1).div_ceil(4)) }
/// Assign positions, uniformly among the layouts that fit, from r. Spends fill the label positions first; idle positions go to mask 0.
pub fn layout(needs: &[Needs], com: usize, c: usize, r: &Dg) -> Res<Vec<Place>> { if c < cells(needs, com) { return Err("build.layout"); }
    fn shuffle<T>(l: &mut [T], r: &Dg, n: &mut u64) { for i in (1..l.len()).rev() { *n += 1; l.swap(i, (f(r, "order", &[&n.to_le_bytes()])[0] % (i as u64 + 1)) as usize); } }
    let each = |count: &dyn Fn(&Needs) -> usize, place: &dyn Fn(usize, usize) -> Place| needs.iter().enumerate().flat_map(|(m, q)| (0..count(q)).map(move |i| (m, i))).map(|(m, i)| place(m, i)).collect::<Vec<_>>();
    let labelled: Vec<usize> = (0..needs.len()).filter(|m| *m == 0 || needs[*m].1 > 0).collect(); let mut n = 0;
    let mut first = each(&|q| q.0, &Place::Spend); first.extend(labelled.iter().filter(|m| needs[**m].0 == 0).map(|m| Place::Dummy(*m))); while first.len() < 2 * c { first.push(Place::Dummy(0)); }
    // the first 2c items take the label positions, the first of them 4c - 4; orders that do not fit are drawn again
    let fits = |l: &[Place]| l[0].mask() == Some(0) && labelled.iter().all(|m| l[..2 * c].iter().any(|x| x.mask() == Some(*m)));
    if !(0..1 << 16).any(|_| { shuffle(&mut first, r, &mut n); fits(&first) }) { return Err("build.layout"); }
    let mut paid: Vec<Place> = (0..com).map(Place::Common).chain(each(&|q| q.1, &Place::Pay)).collect(); let mut pay: Vec<usize> = (0..c).map(|j| 4 * j + 2).collect(); shuffle(&mut pay, r, &mut n);
    let mut rest = [&first[2 * c..], &each(&|q| q.2, &|m, i| Place::Own(m, Some(i)))].concat(); rest.resize(2 * c - 1 - paid.len(), Place::Own(0, None)); shuffle(&mut rest, r, &mut n);
    let mut o = vec![None; 4 * c]; o[4 * c - 1] = Some(Place::Fee); for i in pay.into_iter().take(paid.len()) { o[i] = paid.pop(); }
    for (k, i) in [4 * c - 4].into_iter().chain((0..4 * c).filter(|i| i % 4 < 2 && *i != 4 * c - 4)).enumerate() { o[i] = Some(first[k]); }
    Ok(o.into_iter().map(|x| x.or_else(|| rest.pop()).unwrap()).collect()) }

/// One position: its descriptor and the opening that a prover needs.
#[derive(Clone, Debug)] pub struct Position { pub a: Dg, pub item: Item }
impl Position { fn output(theta: &Dg, au: &Dg, n: &Note) -> Position { let ((rnd, s_pad), (a, s_a)) = (pad_secrets(theta, au), descriptor(theta, v::OUT, n.v, au, &n.cm()));
    Position { a, item: Item::Output(open::Output { v: n.v, au: *au, pk: n.pk, rcm: (n.rcm, n.s), rnd, s_pad, s_a }) } } }
/// One mask, laid out.
#[derive(Clone, Debug, Default)] pub struct Draft { pub accts: Vec<usize>, /** position, index in accts, and its openings */ pub at: BTreeMap<usize, (usize, Position, Opening)>, pub ho: BTreeMap<usize, u64>, pub pay: BTreeMap<usize, PayHalf> }
/// The payments in common, under a throwaway key of their maker.
#[derive(Clone, Debug)] pub struct Made { pub seed: Dg, pub za: Za, pub at: BTreeMap<usize, (Position, Common, PayHalf)> }

impl Share {
    /// The value kept: w for mask 0, and an own output for each other account that keeps change (account index, value).
    pub fn change(&self, m: usize, tin: u64) -> Res<(u64, Vec<(usize, u64)>)> { let inn = |a: usize| self.inputs.iter().filter(|n| n.acct == self.accts[a]).map(|n| n.note.v).sum::<u64>() + if a == 0 { tin } else { 0 };
        let total: u64 = (0..self.accts.len()).map(inn).sum(); let mut left = total.checked_sub(self.pays.iter().map(|p| p.v).sum::<u64>() + self.gives).ok_or("build.funds")?;
        let mut take = |a: usize| { let x = left.min(inn(a)); left -= x; x }; let w = if m == 0 { take(0) } else { 0 };
        Ok((w, ((m == 0) as usize..self.accts.len()).map(|a| (a, take(a))).filter(|x| x.1 > 0).collect())) }
    pub fn needs(&self, m: usize, tin: u64) -> Res<Needs> { Ok((self.inputs.len(), self.pays.len(), self.change(m, tin)?.1.len())) }
}
impl<K: Dk> Wallet<K> {
    /// The randomness r of a plan: fresh bytes, the hedge keys and the whole intent.
    pub fn randomness(&self, c: &Chain, h: i64, s: &Share, t: &Terms, z: &Dg) -> Dg { let r = &c.rules;
        let intent = hh("intent", &[&bytes(&[r.branch as u64, r.p.e(), r.p.g]), &by(&c.hash(h)), K::hid(), &by(&hh("text", &[BUILD.as_bytes()])), &s.accts.iter().flat_map(|a| [&by(&text(self.accts[*a].za.ver))[..], &self.accts[*a].za.encode()].concat()).collect::<Vec<_>>(), opt("build.intent", format!("{s:?}{t:?}").as_bytes())]);
        let mut k: Vec<Dg> = s.accts.iter().map(|a| self.accts[*a].hedge).collect(); k.sort(); g("hedge", &[&by(z), &bytes(&k.concat()), &by(&intent)]) }
    /// Lay out mask m.
    pub fn draft(&self, rules: &Rules, m: usize, s: &Share, t: &Terms, r: &Dg) -> Res<Draft> { let c = t.layout.len() / 4; let (w, own_v) = s.change(m, if m == 0 { t.spent.iter().map(|x| x.1).sum() } else { 0 })?;
        let mut d = Draft { accts: s.accts.clone(), ..Default::default() }; let key = |a: usize| &self.accts[s.accts[a]].keys.fvk; let th = |i: usize| f(r, "theta", &[&[i as u8]]);
        let mine = || t.layout.iter().enumerate().filter(|x| x.1.mask() == Some(m));
        if mine().any(|x| match *x.1 { Place::Spend(_, n) => n >= s.inputs.len(), Place::Pay(_, n) => n >= s.pays.len(), Place::Own(_, Some(n)) => n >= own_v.len(), _ => false }) { return Err("build.layout"); }
        for (i, p) in mine() { match *p {
            Place::Spend(_, n) => { let coin = s.inputs[n].clone(); let a = s.accts.iter().position(|x| *x == coin.acct).ok_or("build.account")?; let theta0: [u64; 3] = f(r, "theta0", &[&[i as u8]])[..3].try_into().unwrap();
                let id = v::spend_id(&coin.lambda, t.dl, &theta0); let (x, s_a) = descriptor(&th(i), v::SPEND, coin.note.v, &key(a).ak, &id);
                let note = coin.opening(key(a)); d.at.insert(i, (a, Position { a: x, item: Item::Spend(open::Spend { note, dl: t.dl, theta0, s_a }) }, Opening::Spend { lambda: coin.lambda, theta0, s_a, v: note.v })); }
            Place::Dummy(_) => { let n = Note::dummy(r, i, &pad_of(&th(i), &key(0).ak)); d.at.insert(i, (0, Position::output(&th(i), &key(0).ak, &n), Opening::Dummy { id: n.cm(), theta: th(i) })); }
            Place::Own(_, n) => { let (a, val) = n.map_or((0, 0), |n| own_v[n]); let (note, kn, h) = own(&key(a).chg(), val, &pad_of(&th(i), &key(a).ak));
                if i % 4 == 3 { d.ho.insert(i / 4, h); } else { let mem = seal(&kn, &label_out(&note.psi), &note.cm(), b""); d.pay.insert(i / 4, PayHalf { hp: h, mem, ..PayHalf::filler::<K>(r, i / 4) }); }
                d.at.insert(i, (a, Position::output(&th(i), &key(a).ak, &note), Opening::Own { v: val, theta: th(i) })); }
            _ => () }
            if let Place::Spend(..) = p { if i % 4 == 2 { d.pay.insert(i / 4, PayHalf::filler::<K>(r, i / 4)); } else if i % 4 == 3 { d.ho.insert(i / 4, f(r, "fill.ho", &[&[i as u8]])[0]); } } }
        let label = mine().map(|x| x.0).find(|i| i % 4 < 2);
        for (i, p) in mine() { match *p {
            Place::Pay(_, n) => { let (q, l, k) = (&s.pays[n], label.ok_or("build.label")?, key(0)); let fs = if q.record { Z } else { f(r, "fs", &[&[i as u8]]) }; let theta = pay_theta(&k.ovk(), &d.at.get(&l).ok_or("build.label")?.1.a, i, &fs);
                let (note, h) = pay::<K>(&k.ovk(), &Address::parse::<K>(&q.to.encode(), &rules.vers)?, q.v, &pad_of(&theta, &k.ak), &q.text, &fs)?; d.pay.insert(i / 4, h);
                d.at.insert(i, (0, Position::output(&theta, &k.ak, &note), Opening::Pay { address: q.to.encode(), v: q.v, text: q.text.clone(), fs, label: l })); }
            Place::Fee => { let (k, phi) = (key(0), rules.phi0(c, &t.x)); let cap = [3 * phi, phi, 0].into_iter().find(|x| *x <= w).unwrap(); let slot = FeeSlot::new(&k.chg(), &d.at.get(&i.wrapping_sub(3)).ok_or("build.label")?.1.a, w);
                let id = slot.fo(cap, t.dl); let (a, s_a) = descriptor(&th(i), v::FEE, w, &k.ak, &id); d.ho.insert(i / 4, slot.ho);
                d.at.insert(i, (0, Position { a, item: Item::Fee(open::FeeSlot { w, au: k.ak, pk: slot.pk, rcm: slot.rcm, kf: slot.kf, cap, dl: t.dl, s_a }) }, Opening::Fee { w, cap, theta: th(i) })); }
            _ => () } } Ok(d) }
}
/// The payments in common, from the maker's randomness (rule E9).
pub fn make_common<K: Dk>(dev: &Device, t: &Terms, r: &Dg) -> Res<Made> { let seed = f(r, "com.seed", &[]); let za = Device::new(seed, dev.scheme.clone()).single(1, 0); let au = za.keys().fvk.ak; let mut at = BTreeMap::new();
    for (i, p) in t.layout.iter().enumerate() { if let Place::Common(n) = *p { let (q, theta, mu) = (&t.com[n], f(r, "com.theta", &[&[i as u8]]), K::seed(fa(r, "com.mu", &[&[i as u8]])));
        let (note, mut h) = send::<K>(&q.to, &mu, q.v, &pad_of(&theta, &au), &q.text)?; h.out = fa(r, "com.out", &[&[i as u8]]);
        at.insert(i, (Position::output(&theta, &au, &note), Common { pos: i, address: q.to.encode(), mu, theta, au, v: q.v, text: q.text.clone() }, h)); } } Ok(Made { seed, za, at }) }

/// A payment laid out for approval.
#[derive(Clone, Debug)] pub struct Plan { pub terms: Terms, pub drafts: Vec<Draft>, pub made: Option<Made>, /** the effecting part; the mutable part is empty */ pub tx: Tx, pub m: Dg, /** the block of Build, and its hash */ pub h: i64, pub block: Dg }
impl Plan {
    pub fn new(chain: &Chain, terms: Terms, drafts: Vec<Draft>, made: Option<Made>, h: i64) -> Plan { let c = terms.layout.len() / 4;
        let mut p = Plan { tx: Tx { branch: chain.rules.branch, x: terms.x.clone(), vbal: terms.vbal, ..Default::default() }, terms, drafts, made, m: Z, h, block: chain.hash(h) }; p.tx.l = (0..4 * c).map(|i| p.position(i).a).collect();
        p.tx.slots = (0..c).map(|j| Slot { ho: *p.drafts.iter().find_map(|d| d.ho.get(&j)).unwrap(), pay: p.drafts.iter().find_map(|d| d.pay.get(&j)).or_else(|| Some(&p.made.as_ref()?.at.get(&(4 * j + 2))?.2)).unwrap().clone() }).collect();
        p.m = sighash_of(&p.tx.effecting(), &p.terms.spent.iter().map(|s| (s.0, s.1)).collect::<Vec<_>>()); p }
    pub fn position(&self, i: usize) -> &Position { self.drafts.iter().find_map(|d| d.at.get(&i).map(|x| &x.1)).or_else(|| Some(&self.made.as_ref()?.at.get(&i)?.0)).unwrap() }
    pub fn cells(&self) -> usize { self.tx.cells() }
    pub fn mask(&self, m: usize) -> Dg { v::mask(self.cells(), self.drafts[m].at.keys().copied()) }
    pub fn com(&self) -> Dg { v::mask(self.cells(), self.made.iter().flat_map(|x| x.at.keys().copied())) }
    /// What the host of mask m shows its device: its own halves and those of the payments in common whole, the others as digests.
    pub fn request<K: Dk>(&self, m: usize, w: &Wallet<K>) -> Request { let d = &self.drafts[m]; let common = |j: usize| self.made.as_ref().is_some_and(|x| x.at.contains_key(&(4 * j + 2)));
        Request { refs: d.accts.iter().map(|a| w.accts[*a].reference()).collect(), branch: self.tx.branch, x: self.tx.x.clone(), spent: self.terms.spent.clone(), vbal: self.tx.vbal, l: self.tx.l.clone(),
            slots: self.tx.slots.iter().enumerate().map(|(j, s)| (if d.ho.contains_key(&j) { Half::Whole(s.ho) } else { Half::Digest(own_half(s.ho)) }, if d.pay.contains_key(&j) || common(j) { Half::Whole(s.pay.clone()) } else { Half::Digest(s.pay.digest()) })).collect(),
            mask: d.at.iter().map(|(i, x)| (*i, x.0, x.2.clone())).collect(), com: self.made.iter().flat_map(|x| x.at.values().map(|y| y.1.clone())).collect(), flo: self.terms.flo, dl: self.terms.dl } }
    /// The transaction as the provers see it.
    pub fn opened(&self) -> open::Plan { open::Plan { items: (0..self.tx.l.len()).map(|i| self.position(i).item).collect(), vbal: self.tx.vbal as u64, m: self.m, com: self.com(), flo: self.terms.flo } }
    /// The version with this expiry and fee.
    pub fn version(&self, p: &Params, x: u64, fee: u64, auth: &[Dg]) -> Tx { let u = self.tx.l.len() - 1; let Item::Fee(slot) = &self.position(u).item else { unreachable!() };
        Tx { mt: Mutable { pairs: (0..u).map(|i| self.position(i).item.pair(p.epoch(x)).unwrap()).collect(), fee, cm_f: slot.change(fee, x), x: x as u32 }, auth: auth.to_vec(), ..self.tx.clone() } }
}
impl<K: Dk> Wallet<K> {
    /// Build for one mask. It chooses the inputs unless they are given, and adds idle cells up to min_cells.
    pub fn build(&self, c: &Chain, accts: &[usize], inputs: Option<Vec<Owned>>, pays: &[Payee], x: X, spent: Vec<(Dg, u64, u32)>, min_cells: usize, z: &Dg) -> Res<Plan> { let r = &c.rules;
        must!("build.read", self.read.last().copied().unwrap_or(Z) == c.hash(c.tip())); let h = r.default_anchor(c.tip());
        let (tin, tout, paid) = (spent.iter().map(|s| s.1).sum::<u64>(), x.outs.iter().map(|o| o.1).sum::<u64>(), pays.iter().map(|p| p.v).sum::<u64>()); let mut n = min_cells.max(1);
        loop { let phi = r.phi0(n, &x); let inputs = match &inputs { Some(i) => i.clone(), None => self.select(r, accts, h, (paid + tout + phi).saturating_sub(tin), &[])? };
            let s = Share { accts: accts.to_vec(), inputs, pays: pays.to_vec(), gives: tout + phi }; let needs = [s.needs(0, tin)?]; let need = cells(&needs, 0); if need > n { n = need; continue; } if n > 60 { return Err("build.cells"); }
            let dl = r.default_x(h) + if accts.iter().any(|a| self.accts[*a].za.shared) { r.long } else { r.step };
            let mut t = Terms { vbal: (phi + tout) as i64 - tin as i64, x, spent, dl, ..Default::default() }; let rnd = self.randomness(c, h, &s, &t, z); t.layout = layout(&needs, 0, n, &rnd)?;
            let d = self.draft(r, 0, &s, &t, &rnd)?; return Ok(Plan::new(c, t, vec![d], None, h)); } }
}
