//! One chain, its waiting payments and its wallets, shared by the HTTP threads and the block maker.
//!
//! Readers take a snapshot (`Arc`) and let go of the lock, so a slow proof never keeps the maker from adding a block.
use crate::{gate::*, node::{Fail, Node}, store::*};
use shielded_core::{params, Ctx, Mint};
use shielded_wallet::{maker::{Kept, Limits}, Archive, Balance, Maker, Sent, User, Version};
use std::{collections::HashMap, path::Path, sync::{Arc, Mutex, RwLock}, time::{Instant, SystemTime, UNIX_EPOCH}};

pub enum Backend { Local, Node(Node) }
struct Slot { user: Arc<Mutex<User>>, used: Instant, /** it owns something or has payments under way */ money: bool }
pub struct Service { pub name: String, pub backend: Backend, a: RwLock<Arc<Archive>>, extra: RwLock<Vec<Extra>>, maker: Mutex<Maker>, queue: Mutex<Vec<Mint>>, pub store: Store, users: Mutex<HashMap<[u8; 32], Slot>>,
    ids: RwLock<HashMap<[u8; 32], (u64, usize)>>, last: Mutex<(f64, usize)>, kept: Mutex<Option<Kept>>, limits: Mutex<Limits>, provers: Gate, scans: Gate, checks: Gate, newcomers: Bucket }
/// Wallets kept in memory. An evicted wallet is rebuilt from its seed; empty ones go first.
const USERS: usize = 256;
pub fn now() -> u64 { SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs()) }
const BUSY: &str = "busy";

impl Service {
    pub fn open(name: String, backend: Backend, data: &Path, archive: Option<&Path>) -> Result<Service, String> {
        let per_minute = std::env::var("SHIELD_NEW_WALLETS_PER_MINUTE").ok().and_then(|x| x.parse().ok()).unwrap_or(120);
        let s = Service { name, backend, a: Default::default(), extra: Default::default(), maker: Default::default(), queue: Default::default(), store: Store::open(data, archive).map_err(|e| e.to_string())?, users: Default::default(), ids: Default::default(), last: Default::default(), kept: Default::default(), limits: Default::default(),
            provers: Gate::new(1, 12), scans: Gate::new(2, 24), checks: Gate::new(1, 32), newcomers: Bucket::new(per_minute) };
        // stored blocks are verified again: the files are a cache, not an authority
        while let Some((b, x)) = s.store.read(s.height()) { s.enter(&b, x, false).map_err(|e| format!("stored block {} is refused: {e}", s.height()))?; } Ok(s) }
    pub fn mode(&self) -> &'static str { match self.backend { Backend::Local => "local", Backend::Node(_) => "node" } }
    pub fn snap(&self) -> Arc<Archive> { self.a.read().unwrap().clone() }
    pub fn height(&self) -> u64 { self.a.read().unwrap().height() }
    pub fn waiting(&self) -> usize { self.maker.lock().unwrap().waiting() }
    pub fn extra(&self, h: u64) -> Option<Extra> { self.extra.read().unwrap().get(h as usize).cloned() }
    pub fn find(&self, id: &[u8; 32]) -> Option<(u64, usize)> { self.ids.read().unwrap().get(id).copied() }

    fn enter(&self, b: &[u8], x: Extra, save: bool) -> Result<(), String> { let mut g = self.a.write().unwrap(); let h = g.height(); let a = Arc::make_mut(&mut g); let r = a.apply(b, &x.mints)?;
        if save { self.store.write(h, b, &x).map_err(|e| format!("block {h} could not be stored: {e}"))?; }
        { let mut ids = self.ids.write().unwrap(); for (i, t) in a.chain.blocks[h as usize].txs.iter().enumerate() { ids.insert(id_of(t), (h, i)); } } self.extra.write().unwrap().push(x);
        self.maker.lock().unwrap().sweep(a); if save { println!("block {h}: {} payments, {} shields, {} unshields, {} B", r.payments, r.mints_used, r.unshields.len(), b.len()); } Ok(()) }

    /// One round of the maker: follow the chain, then make a block if there is anything to put in it. True if a block was added.
    pub fn turn(&self) -> Result<bool, String> { match &self.backend {
        Backend::Local => { let q = self.queue.lock().unwrap().clone(); let Some((b, n)) = self.make(&q)? else { return Ok(false) }; let mints = q[..n].to_vec();
            self.enter(&b, Extra { mints, time: now(), signature: None }, true)?; *self.limits.lock().unwrap() = Limits::default(); self.queue.lock().unwrap().drain(..n); Ok(true) }
        Backend::Node(node) => { let p = node.pool()?; let mine = self.height();
            if p.next() > mine { for (b, x) in node.missing(mine, p.next())? { self.enter(&b, x, true)?; } return Ok(true); }
            if p.next() < mine { return Err(format!("the chain is at height {} but the stored blocks reach {mine}: this data directory belongs to another chain", p.next())); }
            if mine > 0 && p.head != self.snap().head() { return Err("the chain's last block differs from the stored one: this data directory belongs to another chain".into()); }
            // a block that is on its way to being final: wait for it instead of building beside it
            if node.pool_soon()?.next() != mine { return Ok(false); }
            let claimed = node.claim_waiting().unwrap_or_else(|e| { eprintln!("claims: {e}"); 0 }); if claimed > 0 { println!("paid {claimed} unshields"); }
            if p.paused { return Ok(false); } let q = if p.queued_mints() > 0 { node.mints(&p)? } else { vec![] };
            let Some((b, n)) = self.make(&q)? else { return Ok(false) };
            // here first: a refused block costs the maker its upload
            let a = self.snap(); let after = match shielded_core::apply_block(&a.state, &b, &Ctx { mints: &q }) { Ok(x) => x, Err(e) => { self.shrink(&b); return Err(format!("a block was refused here: {e}")); } };
            node.make_room(after.state.len())?; node.wait_turn(&p, after.payments as usize, after.mints_used)?;
            match node.submit(&b) {
                Ok(signature) => { *self.limits.lock().unwrap() = Limits::default(); self.enter(&b, Extra { mints: q[..n].to_vec(), time: now(), signature: Some(signature) }, true)?; Ok(true) }
                // someone else's block came first: the proof is kept, only the header is new
                Err(_) if node.pool_soon().is_ok_and(|p| p.next() != mine) => Ok(false),
                Err(Fail::Block(e)) => { self.shrink(&b); Err(format!("the chain refused a block: {e}")) }
                Err(Fail::Other(e)) => Err(e) } } } }
    /// The next block and its number of deposits, or none if there is nothing to do.
    fn make(&self, q: &[Mint]) -> Result<Option<(Vec<u8>, usize)>, String> { let a = self.snap(); let lim = *self.limits.lock().unwrap(); let snap = self.maker.lock().unwrap().clone();
        if (q.is_empty() || !lim.mints) && snap.waiting() == 0 && a.state.len() <= params::STATE_HIGH { if !lim.mints { *self.limits.lock().unwrap() = Limits::default(); } return Ok(None); }
        let t = Instant::now(); let mut kept = self.kept.lock().unwrap(); let b = snap.make(&a, q, lim, &mut kept)?; let ms = t.elapsed().as_secs_f64() * 1e3; let d = shielded_core::decode_block(&b)?;
        if d.txs.is_empty() && d.mints.is_empty() && a.state.len() <= params::STATE_HIGH { return Ok(None); } if ms > 50.0 { *self.last.lock().unwrap() = (ms, b.len()); } Ok(Some((b, d.mints.len()))) }
    /// After a refusal: without deposits first, then with half the payments, until one stands alone, which is dropped.
    fn shrink(&self, block: &[u8]) { let Ok(d) = shielded_core::decode_block(block) else { return }; let mut l = self.limits.lock().unwrap(); let n = d.txs.len(); *self.kept.lock().unwrap() = None;
        if n > 0 && !d.mints.is_empty() { l.mints = false; } else if n > 1 { l.payments = n / 2; } else if n == 1 { let id = d.txs[0].txid(); self.maker.lock().unwrap().ban(&id); println!("payment {} is dropped: its block is refused", shielded_wallet::user::hex(&id_of(&d.txs[0]))); *l = Limits::default(); } }
    /// Milliseconds and bytes of the last block proof made here.
    pub fn made(&self) -> (f64, usize) { *self.last.lock().unwrap() }
    /// Local mode only: a deposit out of nothing.
    pub fn local_shield(&self, addr: Vec<u8>, lamports: u64) -> Result<(), &'static str> { if !matches!(self.backend, Backend::Local) { return Err("only in local mode"); } if !shielded_core::valid_address(&addr) { return Err("address.form"); } if lamports == 0 || lamports > 1 << 50 { return Err("amount"); } self.queue.lock().unwrap().push(Mint { addr, lamports }); Ok(()) }

    fn user(&self, seed: [u8; 32]) -> Result<([u8; 32], Arc<Mutex<User>>), &'static str> { let key = User::fingerprint(&seed); if let Some(s) = self.users.lock().unwrap().get_mut(&key) { s.used = Instant::now(); return Ok((key, s.user.clone())); }
        if !self.newcomers.take() { return Err(BUSY); } let user = Arc::new(Mutex::new(User::new(seed))); let mut m = self.users.lock().unwrap();
        if m.len() >= USERS { let old = *m.iter().min_by_key(|(_, s)| (s.money, s.used)).unwrap().0; m.remove(&old); } Ok((key, m.entry(key).or_insert(Slot { user, used: Instant::now(), money: false }).user.clone())) }
    fn note(&self, key: &[u8; 32], u: &User) { if let Some(s) = self.users.lock().unwrap().get_mut(key) { s.money = u.has_money(); } }
    /// An address needs no scan and leaves nothing behind.
    pub fn address(&self, seed: [u8; 32]) -> (String, Vec<u8>, Vec<u8>) { let u = User::new(seed); (shielded_wallet::show_address(&u.address()), u.address().encode(), u.deposit_address()) }
    pub fn balance(&self, seed: [u8; 32]) -> Result<Balance, &'static str> { let _p = self.scans.enter().ok_or(BUSY)?; let (k, u) = self.user(seed)?; let mut u = u.lock().unwrap_or_else(|e| e.into_inner()); let b = u.balance(&self.snap()); self.note(&k, &u); Ok(b) }
    pub fn pay(&self, seed: [u8; 32], f: impl Fn(&mut User, &Archive) -> Result<Sent, &'static str>) -> Result<Sent, &'static str> { let _p = self.provers.enter().ok_or(BUSY)?; let (k, u) = self.user(seed)?; let mut u = u.lock().unwrap_or_else(|e| e.into_inner());
        let s = f(&mut u, &self.snap())?; if let Err(e) = self.accept(s.version.clone()) { u.cancel(&s.id); return Err(e); } self.note(&k, &u); Ok(s) }
    /// A payment that a wallet proved on its own machine. The proof is checked, one at a time, before it is kept.
    pub fn submit(&self, v: Version) -> Result<[u8; 32], &'static str> { let _p = self.checks.enter().ok_or(BUSY)?; self.accept(v) }
    /// Take a payment, proved here or elsewhere.
    pub fn accept(&self, v: Version) -> Result<[u8; 32], &'static str> { let id = id_of(&v.tx); let mut m = self.maker.lock().unwrap(); m.admit(&self.snap(), v)?; Ok(id) }
}
pub fn id_of(t: &shielded_wallet::Tx) -> [u8; 32] { shielded_wallet::bytes32(&t.txid()) }

#[cfg(test)] mod tests { use super::*;
    fn service() -> (Service, std::path::PathBuf) { let d = std::env::temp_dir().join(format!("shieldd-test-{}-{}", std::process::id(), shielded_wallet::fresh()[0])); (Service::open("t".into(), Backend::Local, &d, Some(&d.join("second"))).unwrap(), d) }
    fn seed() -> [u8; 32] { shielded_wallet::bytes32(&shielded_wallet::fresh()) }
    /// Real proofs: a refused block shrinks to the culprit, which is dropped; a snapshot does not block the maker; the archive alone restores the chain.
    #[test] fn refusals_snapshots_and_archive() {
        let (s, d) = service(); let users: Vec<_> = (0..3).map(|_| seed()).collect(); for u in &users { s.local_shield(s.address(*u).2, 1_000_000_000).unwrap(); } assert!(s.turn().unwrap()); assert!(!s.turn().unwrap());
        let held = s.snap(); let ids: Vec<_> = users.iter().map(|u| s.pay(*u, |u, a| u.unshield(a, [5; 32], 1_000_000)).unwrap().id).collect(); assert_eq!(held.height(), 1); s.local_shield(s.address(users[0]).2, 7_000_000).unwrap();
        // the chain refuses whatever holds the middle payment
        let culprit = ids[1]; let mut rounds = 0; loop { rounds += 1; assert!(rounds < 12); let q = s.queue.lock().unwrap().clone(); let Some((b, n)) = s.make(&q).unwrap() else { break }; let t = shielded_core::decode_block(&b).unwrap().txs;
            if t.iter().any(|t| id_of(t) == culprit) { s.shrink(&b); continue; } s.enter(&b, Extra { mints: q[..n].to_vec(), time: 1, signature: None }, true).unwrap(); s.queue.lock().unwrap().drain(..n); if s.waiting() > 1 { *s.limits.lock().unwrap() = Limits::default(); } }
        println!("{rounds} rounds"); assert_eq!(s.waiting(), 0); assert!(s.find(&ids[0]).is_some() && s.find(&ids[2]).is_some() && s.find(&culprit).is_none()); assert!(s.queue.lock().unwrap().is_empty());
        assert_eq!(held.height(), 1, "a snapshot stays as it was");
        // lose the data directory; the second copy alone brings everything back, and old coins stay spendable
        let head = s.snap().head(); std::fs::remove_dir_all(d.join("blocks")).unwrap(); let r = Service::open("t".into(), Backend::Local, &d, Some(&d.join("second"))).unwrap(); assert_eq!(r.snap().head(), head); assert!(r.balance(users[1]).unwrap().spendable > 990_000_000); r.pay(users[1], |u, a| u.unshield(a, [6; 32], 2_000_000)).unwrap(); assert!(r.turn().unwrap());
        assert!(d.join("blocks").read_dir().unwrap().count() >= 4); std::fs::remove_dir_all(&d).unwrap(); }
    /// Strangers with random seeds do not push out a wallet with money, and are slowed down.
    #[test] fn random_seeds() { let (s, d) = service(); let me = seed(); s.local_shield(s.address(me).2, 5_000_000).unwrap(); s.turn().unwrap(); s.balance(me).unwrap(); let k = User::fingerprint(&me); let ok = (0..2000).filter(|_| s.user(seed()).is_ok()).count(); println!("{ok} new wallets of 2000"); assert!(ok < 200);
        for i in 0..USERS { let u = Arc::new(Mutex::new(User::new(seed()))); let mut m = s.users.lock().unwrap(); if m.len() < USERS { m.insert([i as u8; 32], Slot { user: u, used: Instant::now(), money: false }); } } let mut m = s.users.lock().unwrap(); while m.len() >= USERS { let old = *m.iter().min_by_key(|(_, s)| (s.money, s.used)).unwrap().0; assert!(old != k); m.remove(&old); } assert!(m.contains_key(&k)); drop(m); std::fs::remove_dir_all(&d).unwrap(); }
}
