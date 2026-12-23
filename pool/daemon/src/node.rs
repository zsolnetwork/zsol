//! The native program as the maker sees it. Layouts: node/programs/shielded-pool/src/{lib,ledger}.rs; addresses: shared/program.json.
use crate::{chain::now, rpc::*, store::Extra};
use ed25519_dalek::SigningKey;
use serde_json::{json, Value};
use shielded_core::Mint;
use std::{collections::HashMap, fs, io::Write, path::Path, sync::Mutex};

const MINT_SLOT: u64 = 2064; const MINT_SLOTS: u64 = 256; const UNSHIELD_SLOT: usize = 56; const BUFFER_HEADER: usize = 40; const STATE_HEADER: usize = 16;
const GROW: usize = 10 << 10; const SEGMENT: usize = 10 << 20;
pub struct Node { rpc: Rpc, me: SigningKey, program: Key, pool: Key, mints: Key, unshields: Key, states: Vec<Key>, /** what each upload buffer holds, so that only changed parts are sent again */ held: Mutex<HashMap<Key, Vec<u8>>>, /** claims that failed, and when to try again */ later: Mutex<HashMap<u64, u64>> }
pub struct PoolView { pub paused: bool, pub head: [u8; 32], height: u64, blocks: u64, mint_next: u64, mint_done: u64, unclaimed: u64, last_slot: u64 }
/// Why a submission failed: the program refused the block itself, or anything else (network, timing, funds).
#[derive(Debug)] pub enum Fail { Block(String), Other(String) }
impl From<String> for Fail { fn from(e: String) -> Fail { Fail::Other(e) } }
/// Program errors that speak about the block: bad layout, unshield queue, unshield and fee rules, engine refusal. Not: paused, too soon.
fn blames_block(e: &str) -> bool { let Some(n) = e.split("\"Custom\":").nth(1).and_then(|x| x.split(|c: char| !c.is_ascii_digit()).next()?.parse::<u32>().ok()) else { return false }; matches!(n, 6000 | 6009 | 6010 | 6012 | 6013 | 6017..=6020 | 6100) }
impl PoolView { /// height of the next block
    pub fn next(&self) -> u64 { if self.blocks == 0 { 0 } else { self.height + 1 } }
    pub fn queued_mints(&self) -> u64 { self.mint_next - self.mint_done } }

/// The maker's own account pays for uploads. Created once with bytes of the operating system, readable by its owner only, never replaced.
fn keypair(p: &Path) -> Result<SigningKey, String> {
    if !p.exists() { if let Some(d) = p.parent() { fs::create_dir_all(d).map_err(|e| e.to_string())?; } let mut s = [0; 32]; getrandom::fill(&mut s).map_err(|e| e.to_string())?; let k = SigningKey::from_bytes(&s);
        let mut o = fs::OpenOptions::new(); o.write(true).create_new(true); #[cfg(unix)] { use std::os::unix::fs::OpenOptionsExt; o.mode(0o600); }
        let mut f = o.open(p).map_err(|e| e.to_string())?; f.write_all(serde_json::to_string(&k.to_keypair_bytes().to_vec()).unwrap().as_bytes()).and_then(|_| f.sync_all()).map_err(|e| e.to_string())?; }
    let v: Vec<u8> = serde_json::from_slice(&fs::read(p).map_err(|e| e.to_string())?).map_err(|_| "bad keypair file")?; SigningKey::from_keypair_bytes(&v.try_into().map_err(|_| "bad keypair file")?).map_err(|_| "bad keypair file".into())
}

impl Node {
    pub fn new(url: &str, program: &str, key_file: &Path) -> Result<Node, String> { let v: Value = serde_json::from_slice(&fs::read(program).map_err(|e| format!("{program}: {e}"))?).map_err(|e| format!("{program}: {e}"))?;
        let k = |n: &str| key(v[n].as_str().ok_or(format!("{program} has no {n}"))?); let states = v["states"].as_array().ok_or("no states")?.iter().map(|x| key(x.as_str().unwrap_or(""))).collect::<Result<_, _>>()?;
        Ok(Node { rpc: Rpc::new(url), me: keypair(key_file)?, program: k("programId")?, pool: k("pool")?, mints: k("mints")?, unshields: k("unshields")?, states, held: Default::default(), later: Default::default() }) }
    fn id(&self) -> Key { self.me.verifying_key().to_bytes() }
    pub fn address(&self) -> String { b58(&self.id()) }
    fn ix(&self, accounts: Vec<Meta>, data: Vec<u8>) -> Ix { Ix { program: self.program, accounts, data } }
    fn send(&self, units: u32, txs: Vec<Vec<Ix>>) -> Result<Vec<String>, String> { self.send_at(units, txs, SOON) }
    fn send_at(&self, units: u32, txs: Vec<Vec<Ix>>, level: &str) -> Result<Vec<String>, String> { let h = self.rpc.blockhash()?; let t = txs.iter().map(|t| transaction(&self.me, &h, units, t)).collect::<Result<Vec<_>, _>>()?; let mut o = vec![]; for c in t.chunks(64) { o.extend(self.rpc.send_all(c, level)?); } Ok(o) }

    pub fn pool(&self) -> Result<PoolView, String> { self.pool_at(&self.rpc.commitment) }
    /// The pool as of now, which may still change.
    pub fn pool_soon(&self) -> Result<PoolView, String> { self.pool_at(SOON) }
    fn pool_at(&self, level: &str) -> Result<PoolView, String> { let (_, d) = self.rpc.account(&self.pool, level)?.ok_or("the shielded pool does not exist on this chain")?; if d.len() < 216 || &d[..8] != b"SHPOOL01" { return Err("unknown pool layout".into()); } if d[8] != 1 { return Err("the shielded pool is not initialized yet".into()); }
        let u = |i: usize| u64::from_le_bytes(d[i..i + 8].try_into().unwrap()); Ok(PoolView { paused: d[9] == 1, head: d[112..144].try_into().unwrap(), height: u(104), blocks: u(144), mint_next: u(176), mint_done: u(184), unclaimed: u(88), last_slot: u(208) }) }
    /// The oldest queued deposits that one block may take.
    pub fn mints(&self, p: &PoolView) -> Result<Vec<Mint>, String> { let (_, d) = self.rpc.account(&self.mints, &self.rpc.commitment)?.ok_or("no mint queue")?; let end = p.mint_next.min(p.mint_done + shielded_core::params::MAX_MINTS as u64);
        (p.mint_done..end).map(|i| { let at = (i % MINT_SLOTS * MINT_SLOT) as usize; let s = d.get(at..at + MINT_SLOT as usize).ok_or("short mint queue")?; let n = u64::from_le_bytes(s[8..16].try_into().unwrap()) as usize; Ok(Mint { lamports: u64::from_le_bytes(s[..8].try_into().unwrap()), addr: s.get(16..16usize.saturating_add(n)).ok_or("bad mint slot")?.to_vec() }) }).collect() }

    fn segments(&self) -> Result<Vec<usize>, String> { self.states.iter().map(|k| Ok(self.rpc.space(k)?.unwrap_or(0))).collect() }
    /// Grow the state accounts until they hold n bytes.
    pub fn make_room(&self, n: usize) -> Result<(), String> { let len = self.segments()?; let have: usize = len.iter().sum(); let need = n + STATE_HEADER; if have >= need { return Ok(()); } let mut more = (need - have).next_multiple_of(GROW); let mut ixs = vec![];
        for (i, l) in len.iter().enumerate() { let mut room = SEGMENT.saturating_sub(*l); while more > 0 && room > 0 { let g = more.min(room).min(GROW); ixs.push(self.ix(vec![acc(self.id(), true, true), acc(self.states[i], false, true), acc([0; 32], false, false)], [&[7, i as u8][..], &(g as u16).to_le_bytes()].concat())); more -= g; room -= g; } }
        if more > 0 { return Err("the state accounts are full".into()); } let mut it = ixs.into_iter().peekable(); while it.peek().is_some() { self.send(200_000, vec![it.by_ref().take(8).collect()])?; } Ok(()) }

    /// An upload buffer for blocks up to this size. Its address derives from the maker's, so there is no key to keep.
    fn buffer(&self, n: usize) -> Result<Key, String> { let size = [128 << 10, 256 << 10, 512 << 10].into_iter().find(|s| *s >= n).ok_or("block too large")?; let seed = format!("shield-buffer-{size}"); let k = sha256(&[&self.id(), seed.as_bytes(), &self.program]); let space = size + BUFFER_HEADER;
        if self.rpc.space(&k)?.unwrap_or(0) < space { let mut d = 3u32.to_le_bytes().to_vec(); d.extend(self.id()); d.extend((seed.len() as u64).to_le_bytes()); d.extend(seed.as_bytes()); d.extend(self.rpc.rent(space)?.to_le_bytes()); d.extend((space as u64).to_le_bytes()); d.extend(self.program);
            self.send(100_000, vec![vec![Ix { program: [0; 32], accounts: vec![acc(self.id(), true, true), acc(k, false, true)], data: d }, self.write(&k, 0, &[0])]])?; } Ok(k) }
    fn write(&self, b: &Key, at: usize, d: &[u8]) -> Ix { self.ix(vec![acc(*b, false, true), acc(self.id(), true, false)], [&[2][..], &(at as u32).to_le_bytes(), &(d.len() as u32).to_le_bytes(), d].concat()) }
    /// The program wants some slots between blocks: 4 with payments, 25 with deposits only, 1,500 with neither.
    pub fn wait_turn(&self, p: &PoolView, payments: usize, mints: usize) -> Result<(), String> { if p.last_slot == 0 { return Ok(()); } let first = p.last_slot + if payments > 0 { 4 } else if mints > 0 { 25 } else { 1500 };
        loop { let left = first.saturating_sub(self.rpc.slot()?); if left == 0 { return Ok(()); } if left > 100 { return Err(format!("the next empty block may come in {left} slots")); } std::thread::sleep(std::time::Duration::from_millis(400)); } }
    /// Upload what the buffer does not hold yet, then send the last piece and the submission in one transaction, and wait until it counts.
    /// If another block came first, only the end of the block has changed, so a second attempt is that one transaction.
    pub fn submit(&self, block: &[u8]) -> Result<String, Fail> { let b = self.buffer(block.len())?; let old = self.held.lock().unwrap().remove(&b).unwrap_or_default(); let last = (block.len() - 1) / CHUNK;
        let news: Vec<Vec<Ix>> = block.chunks(CHUNK).enumerate().filter(|(i, c)| *i < last && old.get(i * CHUNK..i * CHUNK + c.len()) != Some(c)).map(|(i, c)| vec![self.write(&b, i * CHUNK, c)]).collect(); if !news.is_empty() { self.send(20_000, news)?; }
        let mut now = old; now.resize(now.len().max(block.len()), 0); now[..block.len()].copy_from_slice(block); self.held.lock().unwrap().insert(b, { now.truncate(last * CHUNK); now });
        let mut a = vec![acc(self.id(), true, true), acc(self.pool, false, true), acc(self.mints, false, true), acc(self.unshields, false, true), acc(b, false, true)]; a.extend(self.segments()?.iter().zip(&self.states).filter(|x| *x.0 > 0).map(|x| acc(*x.1, false, true)));
        let done = self.send_at(1_400_000, vec![vec![self.write(&b, last * CHUNK, &block[last * CHUNK..]), self.ix(a, [&[3][..], &(block.len() as u32).to_le_bytes()].concat())]], &self.rpc.commitment);
        done.map(|mut v| v.remove(0)).map_err(|e| if blames_block(&e) { Fail::Block(e) } else { Fail::Other(e) }) }

    /// Pay out finished withdrawals. Anyone may do this; the money only goes to the address that the owner proved.
    pub fn claim_waiting(&self) -> Result<usize, String> { if self.pool()?.unclaimed == 0 { return Ok(0); } let (_, d) = self.rpc.account(&self.unshields, &self.rpc.commitment)?.ok_or("no unshield queue")?; let min = self.rpc.rent(0)?; let mut n = 0;
        for s in d.chunks_exact(UNSHIELD_SLOT) { let u = |i: usize| u64::from_le_bytes(s[i..i + 8].try_into().unwrap()); let (index, lamports, dest) = (u(0), u(8), <Key>::try_from(&s[16..48]).unwrap()); if lamports == 0 || self.later.lock().unwrap().get(&index).is_some_and(|t| *t > now()) { continue; }
            // too little to open a new account: it waits until the address exists
            let sent = if lamports < min && self.rpc.account(&dest, SOON)?.is_none() { Err("below the rent minimum of a new address".to_string()) } else { self.send(20_000, vec![vec![self.ix(vec![acc(self.pool, false, true), acc(self.unshields, false, true), acc(dest, false, true)], [&[4][..], &index.to_le_bytes()].concat())]]).map(|_| ()) };
            match sent { Ok(()) => n += 1, Err(e) => { eprintln!("unshield {index} waits: {e}"); self.later.lock().unwrap().insert(index, now() + 300); } } } Ok(n) }

    /// Blocks that others made, or that this machine lost, rebuilt from the chain's own transactions. Calls from other programs count too.
    pub fn missing(&self, from: u64, to: u64) -> Result<Vec<(Vec<u8>, Extra)>, String> { let want = (to - from) as usize; let mut subs = vec![]; let mut before: Option<String> = None;
        'scan: loop { let page = self.history(&self.pool, before.as_deref())?; let Some(l) = page.last() else { break }; before = Some(l.0.clone());
            for (sig, _) in page.iter().filter(|x| x.1) { let Some(t) = self.tx(sig)? else { continue }; for (n, (a, d)) in t.ixs.iter().enumerate().rev() { if d.first() == Some(&3) && d.len() == 5 && a.len() > 5 { subs.push((sig.clone(), n, a[4], u32::from_le_bytes(d[1..5].try_into().unwrap()) as usize, t.time)); if subs.len() == want { break 'scan; } } } } }
        if subs.len() != want { return Err(format!("the node's history has {} of the {want} blocks that are missing here; copy them from another archive (shield-cli export)", subs.len())); } subs.reverse(); let mut histories: HashMap<Key, Vec<String>> = HashMap::new(); let mut out = vec![];
        for (sig, n, buf, len, time) in subs { if len > shielded_core::params::MAX_BLOCK { return Err("block too large".into()); }
            if !histories.contains_key(&buf) { let mut all = vec![]; let mut b: Option<String> = None; loop { let p = self.history(&buf, b.as_deref())?; let Some(l) = p.last() else { break }; b = Some(l.0.clone()); all.extend(p.into_iter().filter(|x| x.1).map(|x| x.0)); } histories.insert(buf, all); }
            // newest first: the writes before the submission in its own transaction, then older transactions
            let mut w = Written::new(len); let own = self.tx(&sig)?.ok_or("a submission disappeared")?; w.walk(&buf, &own.ixs[..n]);
            let h = &histories[&buf]; let at = h.iter().position(|s| *s == sig).ok_or("the submission is missing from its buffer's history")?; for s in &h[at + 1..] { if w.done() { break; } if let Some(t) = self.tx(s)? { w.walk(&buf, &t.ixs); } }
            let holes = w.left; let mints = shielded_core::block_mints(&w.mem).map_err(|e| format!("the block of {sig} cannot be rebuilt ({e}), {holes} of its bytes were never seen; copy it from another archive (shield-cli export)"))?; out.push((w.mem, Extra { mints, time, signature: Some(sig) })); } Ok(out) }
    /// (signature, succeeded), newest first. Failed ones stay in, because the next page starts after the last entry of this one.
    fn history(&self, k: &Key, before: Option<&str>) -> Result<Vec<(String, bool)>, String> { let mut o = json!({ "limit": 1000, "commitment": self.rpc.commitment }); if let Some(b) = before { o["before"] = json!(b); }
        Ok(self.rpc.call("getSignaturesForAddress", json!([b58(k), o]))?.as_array().ok_or("history")?.iter().filter_map(|x| Some((x["signature"].as_str()?.to_string(), x["err"].is_null()))).collect()) }
    fn tx(&self, sig: &str) -> Result<Option<Seen>, String> { let v = self.rpc.call("getTransaction", json!([sig, { "encoding": "json", "commitment": self.rpc.commitment, "maxSupportedTransactionVersion": 2 }]))?; if v.is_null() { return Err(format!("the node no longer has transaction {sig}")); } if !v["meta"]["err"].is_null() { return Ok(None); } Ok(Some(Seen { ixs: calls(&v, &self.program)?, time: v["blockTime"].as_u64().unwrap_or(0) })) }
}
type Call = (Vec<Key>, Vec<u8>);
struct Seen { ixs: Vec<Call>, time: u64 }
/// All calls of a program in a transaction in the order in which they ran: each instruction, then the calls it made.
fn calls(v: &Value, program: &Key) -> Result<Vec<Call>, String> { let m = &v["transaction"]["message"]; let list = |x: &Value| x.as_array().into_iter().flatten().map(|k| key(k.as_str().unwrap_or(""))).collect::<Result<Vec<Key>, _>>();
    let mut keys = list(&m["accountKeys"])?; for w in ["writable", "readonly"] { keys.extend(list(&v["meta"]["loadedAddresses"][w])?); } let mut o = vec![];
    let mut add = |i: &Value| -> Result<(), String> { if keys.get(i["programIdIndex"].as_u64().unwrap_or(9999) as usize) == Some(program) { let a = i["accounts"].as_array().ok_or("accounts")?.iter().map(|x| keys.get(x.as_u64().unwrap_or(9999) as usize).copied().ok_or("account index")).collect::<Result<_, _>>()?; o.push((a, bs58::decode(i["data"].as_str().unwrap_or("")).into_vec().map_err(|e| e.to_string())?)); } Ok(()) };
    for (n, i) in m["instructions"].as_array().ok_or("instructions")?.iter().enumerate() { add(i)?; for g in v["meta"]["innerInstructions"].as_array().into_iter().flatten().filter(|g| g["index"].as_u64() == Some(n as u64)) { for i in g["instructions"].as_array().into_iter().flatten() { add(i)?; } } } Ok(o) }
/// The content of a buffer, read backwards: the last write of each byte counts, and a buffer starts as zeros when it is made or made again.
struct Written { mem: Vec<u8>, set: Vec<bool>, left: usize, born: bool }
impl Written { fn new(n: usize) -> Written { Written { mem: vec![0; n], set: vec![false; n], left: n, born: false } } fn done(&self) -> bool { self.left == 0 || self.born }
    fn walk(&mut self, buf: &Key, ixs: &[Call]) { for (a, d) in ixs.iter().rev() { if self.done() || a.first() != Some(buf) { continue; } match d.first() { Some(8) => self.born = true,
        Some(2) if d.len() >= 9 => { let at = u32::from_le_bytes(d[1..5].try_into().unwrap()) as usize; for (i, x) in d[9..].iter().enumerate() { let k = at.saturating_add(i); if k < self.mem.len() && !self.set[k] { (self.mem[k], self.set[k]) = (*x, true); self.left -= 1; } } } _ => () } } } }
fn sha256(x: &[&[u8]]) -> Key { use sha2::{Digest, Sha256}; let mut h = Sha256::new(); for y in x { h.update(y); } h.finalize().into() }

#[cfg(test)] mod tests { use super::*;
    fn w(b: u8, at: u32, d: &[u8]) -> Call { (vec![[b; 32], [9; 32]], [&[2][..], &at.to_le_bytes(), &(d.len() as u32).to_le_bytes(), d].concat()) }
    #[test] fn the_last_write_counts() { let mut x = Written::new(6); x.walk(&[1; 32], &[w(1, 0, b"abcdef"), w(2, 0, b"zzzzzz"), w(1, 2, b"XY")]); assert_eq!((&x.mem[..], x.left), (&b"abXYef"[..], 0));
        // a buffer that was closed in between forgets, and unwritten bytes are zeros
        let mut x = Written::new(4); x.walk(&[1; 32], &[w(1, 0, b"old!"), (vec![[1; 32]], vec![8]), w(1, 1, b"n")]); assert_eq!((&x.mem[..], x.left, x.done()), (&b"\0n\0\0"[..], 3, true)); }
    #[test] fn calls_from_other_programs_are_seen() { let k = |b: u8| b58(&[b; 32]); let d = |x: &[u8]| bs58::encode(x).into_string();
        let v = json!({ "transaction": { "message": { "accountKeys": [k(1), k(2)], "instructions": [ { "programIdIndex": 1, "accounts": [0], "data": d(b"top") }, { "programIdIndex": 3, "accounts": [0], "data": d(b"proxy") }, { "programIdIndex": 1, "accounts": [2], "data": d(b"end") } ] } },
            "meta": { "loadedAddresses": { "writable": [k(3)], "readonly": [k(4)] }, "innerInstructions": [ { "index": 1, "instructions": [ { "programIdIndex": 1, "accounts": [2, 0], "data": d(b"inner") } ] } ] } });
        let c = calls(&v, &[2; 32]).unwrap(); assert_eq!(c, vec![(vec![[1; 32]], b"top".to_vec()), (vec![[3; 32], [1; 32]], b"inner".to_vec()), (vec![[3; 32]], b"end".to_vec())]); }
    #[test] fn only_block_errors_blame_the_block() { assert!(blames_block(r#"failed: {"InstructionError":[1,{"Custom":6100}]}"#) && blames_block(r#"{"Custom":6009}"#)); for e in [r#"{"Custom":6003}"#, r#"{"Custom":6016}"#, "timed out", r#"{"InstructionError":[0,"ComputationalBudgetExceeded"]}"#] { assert!(!blames_block(e)); } }
}
