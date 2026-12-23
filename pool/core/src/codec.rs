//! Canonical bytes of a block. One value has one encoding, and a parser never allocates more than its input justifies.
use crate::params::*;
use delivery::{hash::{by, dg}, Dk};
use ledger::{body::Tx, chain::{Block, Header, Mint as PoolMint, Stamp}, Dg};

pub type Res<T> = Result<T, &'static str>;
pub const VERSION: u8 = 2;

/// A reader that cannot run past its input.
pub struct Rd<'a>(pub &'a [u8]);
impl<'a> Rd<'a> {
    pub fn n(&mut self, n: usize) -> Res<&'a [u8]> { if self.0.len() < n { return Err("bytes.short"); } let (a, b) = self.0.split_at(n); self.0 = b; Ok(a) }
    pub fn u8(&mut self) -> Res<u8> { Ok(self.n(1)?[0]) }
    pub fn u16(&mut self) -> Res<usize> { Ok(u16::from_le_bytes(self.n(2)?.try_into().unwrap()) as usize) }
    pub fn u32(&mut self) -> Res<u32> { Ok(u32::from_le_bytes(self.n(4)?.try_into().unwrap())) }
    pub fn u64(&mut self) -> Res<u64> { Ok(u64::from_le_bytes(self.n(8)?.try_into().unwrap())) }
    pub fn dg(&mut self) -> Res<Dg> { Ok(dg(self.n(32)?)) }
    /// A count of items that take at least `each` bytes, refused if they cannot be there.
    pub fn count(&mut self, each: usize) -> Res<usize> { let n = self.u32()? as usize; if n > self.0.len() / each { return Err("bytes.count"); } Ok(n) }
    pub fn end(&self) -> Res<()> { if self.0.is_empty() { Ok(()) } else { Err("bytes.trailing") } }
}

/// The order is payments, proof, deposits, header: what changes when another block comes first stands at the end, so a block maker
/// that lost a race uploads only the tail again. Fails on what this chain does not have.
pub fn encode_block(b: &Block) -> Res<Vec<u8>> {
    if !b.coinbase.is_empty() || !b.filler.is_empty() { return Err("block.disabled"); }
    if b.mints.len() > MAX_MINTS || b.txs.len() > u16::MAX as usize || b.stamps.len() > u8::MAX as usize || b.assign.len() > u16::MAX as usize { return Err("block.size"); }
    let mut o = vec![VERSION]; o.extend((b.txs.len() as u16).to_le_bytes()); for t in &b.txs { let e = t.encode(); o.extend((e.len() as u32).to_le_bytes()); o.extend(e); }
    o.push(b.stamps.len() as u8); for s in &b.stamps { o.extend(s.h.to_le_bytes()); o.extend((s.object.len() as u32).to_le_bytes()); o.extend(&s.object); }
    o.extend((b.assign.len() as u16).to_le_bytes()); o.extend(&b.assign);
    o.push(b.mints.len() as u8); for m in &b.mints { o.extend(by(&m.pk)); o.extend(m.dv); o.extend(m.v.to_le_bytes()); }
    let h = &b.header; o.extend(h.height.to_le_bytes()); for d in [&h.prev, &h.wtx, &h.stamps, &h.anchor, &h.stream] { o.extend(by(d)); }
    o.push(h.epoch.is_some() as u8); if let Some((s, l)) = &h.epoch { o.extend(by(s)); o.extend(by(l)); }
    if o.len() > MAX_BLOCK { return Err("block.size"); } Ok(o)
}
pub fn decode_block(b: &[u8]) -> Res<Block> {
    if b.len() > MAX_BLOCK { return Err("block.size"); }
    let r = &mut Rd(b); if r.u8()? != VERSION { return Err("block.version"); } let mut o = Block::default();
    for _ in 0..r.u16()? { let n = r.u32()? as usize; let e = r.n(n)?; no_inputs(e)?; o.txs.push(Tx::parse(e, Kem::CT)?); }
    for _ in 0..r.u8()? { let h = r.u64()? as i64; let n = r.u32()? as usize; o.stamps.push(Stamp { h, object: r.n(n)?.to_vec() }); }
    let n = r.u16()?; o.assign = r.n(n)?.to_vec();
    let n = r.u8()? as usize; if n > MAX_MINTS { return Err("K7.count"); } for _ in 0..n { o.mints.push(PoolMint { pk: r.dg()?, dv: r.n(16)?.try_into().unwrap(), v: r.u64()? }); }
    o.header = Header { height: r.u64()?, prev: r.dg()?, wtx: r.dg()?, stamps: r.dg()?, anchor: r.dg()?, stream: r.dg()?, epoch: None };
    match r.u8()? { 0 => (), 1 => o.header.epoch = Some((r.dg()?, r.dg()?)), _ => return Err("block.flag") } r.end()?; Ok(o)
}
/// Transparent inputs are disabled: the research code signs them with a logged placeholder. Refused before anything else is read.
fn no_inputs(tx: &[u8]) -> Res<()> { if tx.get(4) == Some(&0) { Ok(()) } else { Err("inputs.disabled") } }
