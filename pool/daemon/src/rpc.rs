//! The little of the Solana RPC and wire format that the maker needs.
use base64::{engine::general_purpose::STANDARD as B64, Engine};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use std::time::Duration;

pub type Key = [u8; 32];
pub fn b58(k: &[u8]) -> String { bs58::encode(k).into_string() }
pub fn key(s: &str) -> Result<Key, String> { bs58::decode(s).into_vec().ok().and_then(|v| v.try_into().ok()).ok_or(format!("not an address: {s}")) }

/// `commitment` is the level at which a block counts, finalized unless SHIELD_COMMITMENT says otherwise. Uploads only wait for `SOON`.
pub const SOON: &str = "confirmed";
pub struct Rpc { url: String, agent: ureq::Agent, pub commitment: String }
impl Rpc {
    pub fn new(url: &str) -> Rpc { Rpc { url: url.into(), agent: ureq::AgentBuilder::new().timeout(Duration::from_secs(30)).build(), commitment: std::env::var("SHIELD_COMMITMENT").unwrap_or("finalized".into()) } }
    pub fn call(&self, method: &str, params: Value) -> Result<Value, String> {
        let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params }).to_string();
        let r = self.agent.post(&self.url).set("content-type", "application/json").send_string(&body); let text = match r { Ok(r) => r.into_string().map_err(|e| e.to_string())?, Err(ureq::Error::Status(c, r)) => return Err(format!("{method}: HTTP {c} {}", r.into_string().unwrap_or_default())), Err(e) => return Err(format!("{method}: {e}")) };
        let v: Value = serde_json::from_str(&text).map_err(|e| format!("{method}: {e}"))?; if let Some(e) = v.get("error") { return Err(format!("{method}: {e}")); } Ok(v["result"].clone()) }
    /// (lamports, data) of an account
    pub fn account(&self, k: &Key, level: &str) -> Result<Option<(u64, Vec<u8>)>, String> { let v = self.call("getAccountInfo", json!([b58(k), { "encoding": "base64", "commitment": level }]))?; let v = &v["value"]; if v.is_null() { return Ok(None); }
        Ok(Some((v["lamports"].as_u64().unwrap_or(0), B64.decode(v["data"][0].as_str().unwrap_or("")).map_err(|e| e.to_string())?))) }
    pub fn space(&self, k: &Key) -> Result<Option<usize>, String> { let v = self.call("getAccountInfo", json!([b58(k), { "encoding": "base64", "commitment": SOON, "dataSlice": { "offset": 0, "length": 0 } }]))?; Ok(v["value"]["space"].as_u64().map(|x| x as usize)) }
    pub fn rent(&self, n: usize) -> Result<u64, String> { self.call("getMinimumBalanceForRentExemption", json!([n]))?.as_u64().ok_or("rent".into()) }
    pub fn blockhash(&self) -> Result<Key, String> { key(self.call("getLatestBlockhash", json!([{ "commitment": SOON }]))?["value"]["blockhash"].as_str().unwrap_or("")) }
    pub fn slot(&self) -> Result<u64, String> { self.call("getSlot", json!([{ "commitment": SOON }]))?.as_u64().ok_or("slot".into()) }
    /// Send all, then wait until each is confirmed. An execution error comes back with the program's own log line.
    pub fn send_all(&self, txs: &[Vec<u8>], level: &str) -> Result<Vec<String>, String> {
        let mut ids = vec![]; for t in txs { let v = self.call("sendTransaction", json!([B64.encode(t), { "encoding": "base64", "skipPreflight": true, "maxRetries": 20 }]))?; ids.push(v.as_str().unwrap_or("").to_string()); }
        let start = std::time::Instant::now(); let mut sent = start; let want: &[&str] = if level == "finalized" { &["finalized"] } else { &["confirmed", "finalized"] };
        loop { std::thread::sleep(Duration::from_millis(200)); let v = self.call("getSignatureStatuses", json!([ids]))?; let mut open = vec![];
            for (i, s) in v["value"].as_array().ok_or("statuses")?.iter().enumerate() { if !s["err"].is_null() { return Err(format!("transaction {} failed: {} {}", ids[i], s["err"], self.why(&ids[i]))); } if !want.contains(&s["confirmationStatus"].as_str().unwrap_or("")) { open.push((i, s.is_null())); } }
            if open.is_empty() { return Ok(ids); } if start.elapsed() > Duration::from_secs(60) { return Err(format!("{} transactions were not confirmed in 60 s", open.len())); }
            if sent.elapsed() > Duration::from_secs(3) { sent = std::time::Instant::now(); for (i, _) in open.iter().filter(|x| x.1) { let _ = self.call("sendTransaction", json!([B64.encode(&txs[*i]), { "encoding": "base64", "skipPreflight": true }])); } } } }
    fn why(&self, id: &str) -> String { self.call("getTransaction", json!([id, { "encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 2 }])).ok().and_then(|v| Some(v["meta"]["logMessages"].as_array()?.iter().filter_map(|l| l.as_str()).filter(|l| l.contains("shield:")).collect::<Vec<_>>().join("; "))).unwrap_or_default() }
}

pub struct Meta { pub key: Key, pub signer: bool, pub writable: bool }
pub struct Ix { pub program: Key, pub accounts: Vec<Meta>, pub data: Vec<u8> }
pub fn acc(key: Key, signer: bool, writable: bool) -> Meta { Meta { key, signer, writable } }

/// Room for instruction data in a one-instruction transaction with a few accounts.
pub const CHUNK: usize = 3600;
/// A version 1 transaction (SIMD-0385, at most 4,096 bytes): message, then signatures. Compute and data limits are fields of the message.
pub fn transaction(payer: &SigningKey, blockhash: &Key, units: u32, ixs: &[Ix]) -> Result<Vec<u8>, String> {
    let me = payer.verifying_key().to_bytes(); let mut keys: Vec<(Key, bool, bool)> = vec![(me, true, true)];
    let mut add = |k: Key, s: bool, w: bool| match keys.iter_mut().find(|x| x.0 == k) { Some(x) => { x.1 |= s; x.2 |= w; } None => keys.push((k, s, w)) };
    for i in ixs { for a in &i.accounts { add(a.key, a.signer, a.writable); } add(i.program, false, false); }
    keys[1..].sort_by_key(|k| (!k.1, !k.2)); let n = |f: &dyn Fn(&(Key, bool, bool)) -> bool| keys.iter().filter(|k| f(k)).count() as u8; if n(&|k| k.1) != 1 { return Err("one signer only".into()); }
    let mut o = vec![0x81, 1, 0, n(&|k| !k.1 && !k.2)]; o.extend(0b1100u32.to_le_bytes()); o.extend(blockhash); o.push(ixs.len() as u8); o.push(keys.len() as u8); for k in &keys { o.extend(k.0); }
    o.extend(units.to_le_bytes()); o.extend((64u32 << 20).to_le_bytes()); let at = |k: &Key| keys.iter().position(|x| x.0 == *k).unwrap() as u8;
    for i in ixs { o.push(at(&i.program)); o.push(i.accounts.len() as u8); o.extend((i.data.len() as u16).to_le_bytes()); }
    for i in ixs { o.extend(i.accounts.iter().map(|a| at(&a.key))); o.extend(&i.data); }
    let s = payer.sign(&o).to_bytes(); o.extend(s); if o.len() > 4096 { return Err(format!("transaction of {} bytes", o.len())); } Ok(o)
}

#[cfg(test)] mod tests { use super::*;
    /// Against any Solana test validator: TEST_RPC=http://127.0.0.1:8899 cargo test -p shieldd -- --ignored
    #[test] #[ignore] fn a_validator_accepts_our_transactions() { let r = Rpc::new(&std::env::var("TEST_RPC").unwrap()); let k = SigningKey::from_bytes(&{ let mut s = [0; 32]; getrandom::fill(&mut s).unwrap(); s }); let me = k.verifying_key().to_bytes();
        let s = r.call("requestAirdrop", json!([b58(&me), 5_000_000_000u64])).unwrap(); let t = std::time::Instant::now(); while r.account(&me, SOON).unwrap().is_none() { assert!(t.elapsed() < Duration::from_secs(60), "{s}"); std::thread::sleep(Duration::from_millis(300)); }
        let to = [7u8; 32]; let pay = |n: u64| Ix { program: [0; 32], accounts: vec![acc(me, true, true), acc(to, false, true)], data: [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat() }; let h = r.blockhash().unwrap();
        // two transactions at once; one carries two instructions
        let ids = r.send_all(&[transaction(&k, &h, 5_000, &[pay(1_000_000_000)]).unwrap(), transaction(&k, &h, 5_000, &[pay(1_000_000), pay(2_000_000)]).unwrap()], SOON).unwrap(); assert_eq!(r.account(&to, SOON).unwrap().unwrap().0, 1_003_000_000);
        let v = r.call("getTransaction", json!([ids[1], { "encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 2 }])).unwrap(); println!("{v}"); assert_eq!(v["transaction"]["message"]["instructions"].as_array().unwrap().len(), 2);
        let e = r.send_all(&[transaction(&k, &h, 5_000, &[pay(1 << 60)]).unwrap()], SOON).unwrap_err(); println!("refused as it should be: {}", &e[..200.min(e.len())]); }
}
