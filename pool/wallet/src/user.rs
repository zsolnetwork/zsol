//! One seed: its address, what it owns, and payments proved from it.
use crate::{maker::Archive, *};
use circuits::{sync::cache, wallet::{flows::{Approval, Held, Prover, Ranks}, open::Signed, sig::Scheme}};
use delivery::{hash::by, L34};
use facts::values as v;
use ledger::{body::X, device::{careful, Device}, pool::Version, prove::{draw, first, release, Approved, History, View}, wallet::{Acct, Payee, Plan, Wallet}};
use shielded_core::{deposit_address, params, registry, rules};
use std::{collections::HashMap, sync::OnceLock, time::Instant};

pub struct User { dev: Device, pub w: Wallet<L34>, history: History, /** payments made here that no block holds yet */ waiting: Vec<Waiting> }
struct Waiting { txid: Dg, inputs: Vec<(Dg, u64)>, change: u64, x: u64, lamports: u64, out: Out }
#[derive(Clone, Debug, PartialEq)] enum Out { Pay(String), Unshield([u8; 32]) }
#[derive(Clone, Debug, PartialEq)] pub struct Balance { pub spendable: u64, pub pending: u64, pub history: Vec<Entry> }
#[derive(Clone, Debug, PartialEq)] pub struct Entry { pub kind: &'static str, pub lamports: u64, pub memo: Option<String>, /** none while it waits */ pub height: Option<u64>, pub id: Option<[u8; 32]>, pub to: Option<String> }
/// A proved payment, ready for the maker.
pub struct Sent { pub version: Version, pub id: [u8; 32], pub prove_ms: f64, pub proof_bytes: usize, pub fee: u64 }

/// The empty child of every wallet proof. Its maker keeps it private, and it is made once.
fn null() -> &'static Held { static N: OnceLock<Held> = OnceLock::new(); N.get_or_init(|| Prover::new(registry(), &params::config(), coins(fresh())).null) }

/// Make the empty proof now rather than with the first payment.
pub fn prepare() { null(); }

impl User {
    /// A name for a seed that does not reveal it, for caches.
    pub fn fingerprint(seed: &[u8; 32]) -> [u8; 32] { by(&delivery::hash::f(&dg(seed), "cache name", &[])) }
    pub fn new(seed: [u8; 32]) -> User { let dev = Device::new(dg(&seed), Scheme::Real); let za = dev.single(1, 0); let h = dev.hedge(&za);
        User { w: Wallet::new(vec![Acct::new(za, Some(h))]).expect("key derivation changed"), history: History::new(&params::P, 1), dev, waiting: vec![] } }
    pub fn address(&self) -> Address { self.w.accts[0].address() }
    /// Where to send a deposit. Deposits are public, so each one gets a payment key of its own, which only this seed can tie to its address.
    pub fn deposit_address(&self) -> Vec<u8> { let i = &self.w.accts[0].inc; deposit_address(&i.address(&i.fresh_dv(&fresh()))) }
    /// Read new blocks; forget waiting payments that were mined or have expired.
    pub fn scan(&mut self, a: &Archive) { self.w.scan(&a.chain); let t = a.height(); let w = &self.w;
        self.waiting.retain(|p| t <= p.x && p.inputs.iter().all(|(cm, _)| w.notes.iter().any(|n| n.cm == *cm && n.spent.is_none()))); }
    pub fn has_money(&self) -> bool { !self.w.notes.is_empty() || !self.waiting.is_empty() }
    /// Take back a payment that the maker refused.
    pub fn cancel(&mut self, id: &[u8; 32]) { self.waiting.retain(|p| by(&p.txid) != *id); }

    pub fn balance(&mut self, a: &Archive) -> Balance { self.scan(a); let r = rules(); let used = self.used();
        let spendable = self.w.unspent().filter(|n| n.note.v > r.b_min && !used.contains(&n.cm)).map(|n| n.note.v).sum(); let pending = self.waiting.iter().map(|p| p.change).sum(); let mut h = vec![];
        for n in &self.w.notes { let kind = if n.note.kind == v::MINT { "shield" } else if n.text.is_some() { "receive" } else { continue }; h.push(Entry { kind, lamports: n.note.v, memo: n.text.as_ref().filter(|t| !t.is_empty()).map(|t| String::from_utf8_lossy(t).into()), height: Some(n.height), id: None, to: None }); }
        for s in &self.w.sent { h.push(Entry { kind: "send", lamports: s.v, memo: None, height: Some(s.height), id: Some(by(&s.txid)), to: None }); }
        // a withdrawal is a payment that spends one of our notes and has a public output
        let mut spent: HashMap<u64, Vec<&ledger::wallet::Owned>> = HashMap::new(); for n in &self.w.notes { if let Some(h) = n.spent { spent.entry(h).or_default().push(n); } }
        for (t, notes) in spent { for tx in a.chain.blocks[t as usize].txs.iter().filter(|x| !x.x.outs.is_empty()) { let j = params::P.epoch(tx.mt.x as u64);
            if notes.iter().any(|n| { let nf = v::nf(&n.lambda, &n.k, j); tx.mt.pairs.iter().any(|q| q[0] == nf) }) { let id = by(&tx.txid()); for o in &tx.x.outs { h.push(Entry { kind: "unshield", lamports: o.1, memo: None, height: Some(t), id: Some(id), to: Some(hex(&by(&o.0))) }); } } } }
        for p in &self.waiting { let (kind, to) = match &p.out { Out::Pay(a) => ("send", a.clone()), Out::Unshield(d) => ("unshield", hex(d)) }; h.push(Entry { kind, lamports: p.lamports, memo: None, height: None, id: Some(by(&p.txid)), to: Some(to) }); }
        h.sort_by_key(|e| std::cmp::Reverse(e.height.unwrap_or(u64::MAX))); Balance { spendable, pending, history: h } }
    fn used(&self) -> Vec<Dg> { self.waiting.iter().flat_map(|p| p.inputs.iter().map(|i| i.0)).collect() }

    /// The fee of a payment, and whether it can be made, without proving it. `to` is a private address, or none for a withdrawal to dest.
    pub fn quote(&mut self, a: &Archive, to: Option<&str>, dest: [u8; 32], lamports: u64, memo: &str) -> Res<u64> { if memo.len() > 510 { return Err("memo.long"); } self.scan(a);
        let (pays, x) = match to { Some(t) => (vec![Payee { to: read_address(t)?, v: lamports, text: memo.as_bytes().to_vec(), record: true }], X::default()), None => { can_receive(&dest, lamports)?; (vec![], X { outs: vec![(dg(&dest), lamports)], ..Default::default() }) } };
        let (p, _) = self.plan(a, &pays, &x, lamports)?; Ok(rules().phi0(p.cells(), &x)) }
    pub fn send(&mut self, a: &Archive, to: &str, lamports: u64, memo: &str) -> Res<Sent> { if memo.len() > 510 { return Err("memo.long"); }
        let p = Payee { to: read_address(to)?, v: lamports, text: memo.as_bytes().to_vec(), record: true }; self.pay(a, vec![p], X::default(), lamports, Out::Pay(to.into())) }
    /// Out of the pool, to a Solana address. Amount and destination are public; the sender is not.
    pub fn unshield(&mut self, a: &Archive, dest: [u8; 32], lamports: u64) -> Res<Sent> {
        can_receive(&dest, lamports)?;
        self.pay(a, vec![], X { outs: vec![(dg(&dest), lamports)], ..Default::default() }, lamports, Out::Unshield(dest)) }

    fn plan(&self, a: &Archive, pays: &[Payee], x: &X, lamports: u64) -> Res<(Plan, Vec<ledger::wallet::Owned>)> { if lamports == 0 || lamports > ledger::MAX / 2 { return Err("amount"); } let (r, c, used) = (rules(), &a.chain, self.used()); let h = r.default_anchor(c.tip());
        // more inputs need more cells, which cost more: grow until the plan pays for itself
        let mut n = 1; loop { if n > 32 { return Err("build.cells"); } let inputs = self.w.select(&r, &[0], h, lamports + r.phi0(n, x), &used)?;
            match self.w.build(c, &[0], Some(inputs.clone()), pays, x.clone(), vec![], n, &fresh()) { Ok(p) if p.cells() == n => return Ok((p, inputs)), Ok(p) => n = p.cells(), Err("build.funds") => n += 1, Err(e) => return Err(e) } } }
    fn pay(&mut self, a: &Archive, pays: Vec<Payee>, x: X, lamports: u64, out: Out) -> Res<Sent> {
        self.scan(a); let (r, c) = (rules(), &a.chain); let (plan, inputs) = self.plan(a, &pays, &x, lamports)?; let n = plan.cells();
        let t = Instant::now(); let ap = self.approve(&plan)?; first(c, &plan, draw(c, &plan)?.1)?; let version = self.prove(a, &plan, &ap)?; let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        let (txid, fee) = (version.tx.txid(), r.phi0(n, &x)); let total: u64 = inputs.iter().map(|i| i.note.v).sum();
        self.waiting.push(Waiting { txid, inputs: inputs.iter().map(|i| (i.cm, i.note.v)).collect(), change: total - lamports - fee, x: version.tx.mt.x as u64, lamports, out });
        Ok(Sent { id: by(&txid), prove_ms, proof_bytes: version.object.len(), fee, version }) }
    /// The signer recomputes the whole payment from its seed before it signs.
    fn approve(&self, p: &Plan) -> Res<Approved> { let r = rules(); let q = p.request(0, &self.w); let a = self.dev.approve::<L34>(&r, &q, |s| careful(&r, s))?; let mut into = Approved::default();
        let mut sigs: Vec<Signed> = a.sigs.into_iter().enumerate().map(|(i, (index, sig))| { let k = &self.w.accts[p.drafts[0].accts[i]]; Signed { policy: k.keys.policy(&k.za), index, sig } }).collect(); sigs.sort_by_key(|s| (s.policy.ak, s.index));
        into.masks.push(Approval { positions: p.drafts[0].at.keys().copied().collect(), signers: sigs }); Ok(into) }
    fn prove(&mut self, a: &Archive, p: &Plan, ap: &Approved) -> Res<Version> { let (c, reg, cf) = (&a.chain, registry(), params::config()); let hedge = self.w.accts[0].hedge;
        let pv = Prover { r: reg, p: cf.p, sg: Scheme::Real, coins: coins(hedge), ranks: Ranks::AP, null: null().clone(), log: Default::default() };
        let (h, x) = draw(c, p)?; let o = p.opened(); self.history.session(&mut cache::Prover::new(reg, coins(hedge)), c, &self.w)?; let ready = self.history.ready(&mut cache::Prover::new(reg, coins(hedge)), &pv, &o.items)?;
        let (tx, view) = (p.version(&cf.p, x, 0, &[]), View::new(c, h, self.history.settled())); let held = pv.pay(&o, &ap.masks, ready.as_ref(), &view.draw(&tx)).ok_or("no proof")?; Ok(release(tx, h, &held)) }
}
fn can_receive(dest: &[u8; 32], lamports: u64) -> Res<()> { if lamports < params::MIN_UNSHIELD { return Err("out.small"); } if shielded_core::reserved::RESERVED.iter().any(|r| r.1 == *dest) { return Err("out.reserved"); } Ok(()) }
pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
