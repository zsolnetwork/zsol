//! The archive (all blocks, as wallets read them) beside the consensus state, and the maker of new blocks.
use crate::*;
use circuits::tower::Tower;
use ledger::{chain::{Block, Chain, Mint as PoolMint, Stamp}, pool::{Pool, Version}};
use shielded_core::{apply_block, decode_block, encode_block, params, parse_address, registry, rules, Applied, Ctx, Mint};
use std::{collections::HashSet, sync::Arc};

/// Two validators in step: the consensus function on bytes, and the research validator, which keeps what wallets need.
/// A block enters only if both accept it and agree on the result.
#[derive(Clone)] pub struct Archive { pub chain: Chain, pub state: Vec<u8>, /** encoded size of each block, and what it paid out */ pub meta: Vec<Meta> }
#[derive(Clone, Debug, PartialEq)] pub struct Meta { pub bytes: usize, pub unshields: Vec<([u8; 32], u64)>, pub fees: u64, pub payments: u32, pub verify_ms: f64 }
impl Archive {
    pub fn new() -> Archive { Archive { chain: Chain::new(rules()), state: shielded_core::genesis(), meta: vec![] } }
    pub fn height(&self) -> u64 { self.chain.next() }
    pub fn head(&self) -> [u8; 32] { delivery::hash::by(&self.chain.hash(self.chain.tip())) }
    pub fn apply(&mut self, block: &[u8], mints: &[Mint]) -> Res<Applied> {
        let t = std::time::Instant::now(); let a = apply_block(&self.state, block, &Ctx { mints })?; let ms = t.elapsed().as_secs_f64() * 1e3;
        self.chain.apply(registry(), &Arc::new(decode_block(block)?))?;
        let i = shielded_core::info(&a.state)?; if i.head != self.head() || i.supply as i128 != self.chain.pool || shielded_core::state::State::decode(&a.state)?.tip != self.chain.anchor(self.chain.tip()).digest() { panic!("the two validators disagree at height {}", a.height); }
        self.state = a.state.clone(); self.meta.push(Meta { bytes: block.len(), unshields: a.unshields.clone(), fees: a.fees, payments: a.payments, verify_ms: ms }); Ok(a) }
    /// For a wallet alone: take a block that validators have accepted, without checking its proof again. `state` stays behind.
    pub fn follow(&mut self, block: &[u8]) -> Res<()> { self.chain.follow(&Arc::new(decode_block(block)?)) }
    pub fn block_bytes(&self, h: u64) -> Option<Vec<u8>> { encode_block(self.chain.blocks.get(h as usize)?).ok() }
}
impl Default for Archive { fn default() -> Self { Self::new() } }

/// Payments that wait for a block.
#[derive(Default, Clone)] pub struct Maker { pub pool: Pool, /** ids that made a block fail; they are not taken again */ banned: HashSet<Dg> }
/// A block proof that is already paid for. It stays valid while its payments do and its anchor is recent, whatever other blocks come first.
#[derive(Clone)] pub struct Kept { ids: Vec<Dg>, stamp: Stamp, anchor: Dg }
/// What the next block may hold. A block that the chain refuses is tried again with less, until the culprit stands alone.
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Limits { pub payments: usize, pub mints: bool }
impl Default for Limits { fn default() -> Limits { Limits { payments: PER_BLOCK, mints: true } } }
/// Payments in one block, and in the pool. Bytes of bodies in one block, which leaves room for the proof, deposits and header.
pub const PER_BLOCK: usize = 64;
pub const WAITING: usize = 1024;
pub const BODY_BYTES: usize = params::MAX_BLOCK - (70 << 10);
impl Maker {
    /// Take a payment after checking its proof and the rules that the research relay does not know.
    pub fn admit(&mut self, a: &Archive, v: Version) -> Res<Dg> { if self.pool.versions.len() >= WAITING { return Err("relay.full"); }
        shielded_core::state::admissible(&rules(), &v.tx)?; let id = v.tx.txid(); if self.banned.contains(&id) { return Err("relay.banned"); }
        if v.tx.encode().len() > BODY_BYTES { return Err("relay.large"); } self.pool.admit(registry(), &a.chain, v, false)?; Ok(id) }
    /// Drop what the chain has made impossible.
    pub fn sweep(&mut self, a: &Archive) { self.pool.sweep(&a.chain); }
    pub fn waiting(&self) -> usize { self.pool.versions.len() }
    /// Remove a payment for good.
    pub fn ban(&mut self, id: &Dg) { self.pool.versions.retain(|_, p| p.txid != *id); if self.banned.len() > 100_000 { self.banned.clear(); } self.banned.insert(*id); }
    /// The next block over queued deposits and waiting payments, with its proof. kept holds the proof of the last call and is used again if it can be.
    pub fn make(&self, a: &Archive, mints: &[Mint], lim: Limits, kept: &mut Option<Kept>) -> Res<Vec<u8>> { let (c, r) = (&a.chain, rules());
        let mut b = Block::default(); if lim.mints { for m in mints.iter().take(params::MAX_MINTS) { let (pk, dv) = parse_address(&m.addr)?; b.mints.push(PoolMint { pk, dv, v: m.lamports }); } }
        let ready: HashSet<Dg> = self.pool.ready(c).into_iter().collect();
        if let Some(k) = kept.as_ref().filter(|k| k.ids.len() <= lim.payments && k.ids.iter().all(|i| ready.contains(i)) && r.recent(c.next(), k.stamp.h) && c.anchor(k.stamp.h).digest() == k.anchor) {
            b.txs = k.ids.iter().map(|i| self.pool.versions[i].v.tx.clone()).collect(); b.stamps.push(k.stamp.clone()); return encode_block(&c.finish(b)); }
        // the oldest expiry first, as many as fit
        let mut ids: Vec<Dg> = ready.into_iter().collect(); ids.sort_by_key(|i| (self.pool.versions[i].v.tx.mt.x, *i)); if a.state.len() > params::STATE_FULL { ids.retain(|i| !self.pool.versions[i].v.tx.x.outs.is_empty()); }
        let mut room = BODY_BYTES; ids.retain(|i| { let n = self.pool.versions[i].v.tx.encode().len() + 4; let fits = n <= room; if fits { room -= n; } fits }); ids.truncate(lim.payments);
        if !ids.is_empty() { let t = Tower::new(registry(), params::config().shapes, coins(fresh())); b = self.pool.fill(&t, c, &[ids.clone()], b).ok_or("no block proof")?; let stamp = b.stamps[0].clone(); *kept = Some(Kept { ids, anchor: c.anchor(stamp.h).digest(), stamp }); }
        encode_block(&c.finish(b)) }
}
impl Kept { pub fn ids(&self) -> &[Dg] { &self.ids } }
