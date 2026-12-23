//! HTTP on 127.0.0.1 only. Amounts are strings of lamports. Seeds arrive in request bodies, never in a path, and are not logged.
use crate::{chain::*, rpc::{b58, key}, store::unhex};
use serde_json::{json, Value};
use shielded_core::{params, rules};
use shielded_wallet::{read_version, user::hex, Sent};
use std::{io::Read, sync::Arc};
use tiny_http::{Header, Method, Request, Response, Server};

type Out = Result<Value, (u16, String)>;
fn bad(s: &str) -> (u16, String) { (400, s.into()) }
fn missing() -> (u16, String) { (404, "Nothing here.".into()) }
/// The engine names the rule that refused; people get a sentence, with the rule beside it.
fn say(e: &str) -> (u16, String) { let s = match e { "busy" => return (503, "Many people are using this right now. Try again in a moment.".into()), "out.small" => "A withdrawal must be at least 0.00089088 SOL, so that a new address can receive it.", "out.reserved" => "That address cannot receive money.", "relay.banned" => "The chain refused this payment.", "relay.large" => "This payment is too large for a block.", "build.funds" => "The spendable balance is too low for this amount and its fee.", "address.prefix" | "address.text" | "adr.form" | "adr.net" | "adr.check" => "That is not a valid private address.", "amount" => "That amount is not allowed.", "memo.long" => "The memo is longer than 510 bytes.", "relay.full" => "Too many payments are waiting. Try again soon.", "relay.K4" => "These notes were just spent.", _ => return (422, format!("The payment was refused ({e}).")) }; (422, s.into()) }

pub fn serve(s: Arc<Service>, port: u16) {
    let server = Arc::new(Server::http(("127.0.0.1", port)).unwrap_or_else(|e| { eprintln!("port {port}: {e}"); std::process::exit(1) })); println!("listening on 127.0.0.1:{port}");
    let t: Vec<_> = (0..24).map(|_| { let (s, server) = (s.clone(), server.clone()); std::thread::Builder::new().stack_size(16 << 20).spawn(move || loop { let Ok(r) = server.recv() else { continue }; handle(&s, r) }).unwrap() }).collect(); for x in t { let _ = x.join(); }
}
fn header(k: &str, v: &str) -> Header { Header::from_bytes(k, v).unwrap() }
fn handle(s: &Service, mut r: Request) {
    let url = r.url().to_string(); let (path, query) = url.split_once('?').unwrap_or((&url, "")); let path: Vec<&str> = path.trim_matches('/').split('/').collect(); let q = |k: &str| query.split('&').find_map(|p| p.split_once('=').filter(|x| x.0 == k).and_then(|x| x.1.parse::<u64>().ok()));
    // raw bytes
    if let (Method::Get, ["v1", kind @ ("proof" | "raw"), h]) = (r.method(), &path[..]) { let a = s.snap(); let b = h.parse::<u64>().ok().and_then(|h| if *kind == "raw" { a.block_bytes(h) } else { a.chain.blocks.get(h as usize)?.stamps.first().map(|s| s.object.clone()) });
        let _ = match b { Some(b) => r.respond(Response::from_data(b).with_header(header("content-type", "application/octet-stream"))), None => r.respond(Response::from_string("{\"error\":\"This block has no proof or does not exist.\"}").with_status_code(404)) }; return; }
    let o = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match r.method() {
        Method::Get => get(s, &path, &q),
        Method::Post => { let mut b = vec![]; r.as_reader().take(1 << 20).read_to_end(&mut b).map_err(|_| bad("The request could not be read."))?; if path == ["v1", "submit"] { return submit(s, &b); } let v: Value = serde_json::from_slice(&b).map_err(|_| bad("The request is not JSON."))?; post(s, &path, &v) }
        _ => Err((405, "Use GET or POST.".into())) })).unwrap_or(Err((500, "Something went wrong here.".into())));
    let (code, v) = match o { Ok(v) => (200, v), Err((c, e)) => (c, json!({ "error": e })) }; let _ = r.respond(Response::from_string(v.to_string()).with_status_code(code).with_header(header("content-type", "application/json")).with_header(header("cache-control", "no-store")));
}

fn block(s: &Service, h: u64, full: bool) -> Option<Value> { let a = s.snap(); let (b, m) = (a.chain.blocks.get(h as usize)?, a.meta.get(h as usize)?); let x = s.extra(h).unwrap_or_default();
    let mut o = json!({ "height": h, "hash": hex(&shielded_wallet::bytes32(&b.header.hash())), "time": x.time, "payments": m.payments, "shields": b.mints.len(), "unshieldCount": m.unshields.len(), "bytes": m.bytes, "proofBytes": b.stamps.iter().map(|s| s.object.len()).sum::<usize>(), "verifyMs": (m.verify_ms * 10.0).round() / 10.0, "fees": m.fees.to_string(), "signature": x.signature });
    if full { o["prev"] = json!(hex(&shielded_wallet::bytes32(&b.header.prev))); o["anchor"] = json!(hex(&shielded_wallet::bytes32(&b.header.anchor))); o["proofAnchor"] = json!(b.stamps.first().map(|x| hex(&shielded_wallet::bytes32(&a.chain.anchor(x.h).digest()))));
        o["mints"] = b.mints.iter().map(|m| json!({ "lamports": m.v.to_string() })).collect(); o["unshields"] = m.unshields.iter().map(|u| json!({ "dest": b58(&u.0), "lamports": u.1.to_string() })).collect();
        o["txs"] = b.txs.iter().map(|t| json!({ "id": hex(&id_of(t)), "kind": if t.x.outs.is_empty() { "private" } else { "unshield" } })).collect(); } Some(o) }

fn get(s: &Service, path: &[&str], q: &dyn Fn(&str) -> Option<u64>) -> Out { match path {
    ["v1", "health"] => Ok(json!({ "ok": true, "name": s.name, "mode": s.mode(), "height": s.height() })),
    ["v1", "head"] => { let a = s.snap(); Ok(json!({ "height": a.height() as i64 - 1, "next": a.height(), "hash": hex(&a.head()), "supply": a.chain.pool.to_string() })) }
    ["v1", "stats"] => { let made = s.made(); let waiting = s.waiting(); let a = s.snap(); let r = rules(); let sum = |f: &dyn Fn(&shielded_wallet::maker::Meta) -> u64| a.meta.iter().map(|m| f(m) as u128).sum::<u128>(); let last = a.chain.blocks.iter().rev().find_map(|b| b.stamps.first()).map(|x| x.object.len());
        Ok(json!({ "height": a.height() as i64 - 1, "blocks": a.height(), "payments": sum(&|m| m.payments as u64) as u64, "shielded": a.chain.pool.to_string(), "unshielded": sum(&|m| m.unshields.iter().map(|u| u.1).sum()).to_string(), "feesTotal": sum(&|m| m.fees).to_string(),
            "fee": (4 * r.b_min).to_string(), "unshieldFee": (5 * r.b_min).to_string(), "waiting": waiting, "stateBytes": a.state.len(), "lastProofBytes": last, "lastBlockMadeMs": made.0.round(), "minUnshield": params::MIN_UNSHIELD.to_string(), "blockCopies": s.store.copies(), "epochBlocks": params::P.e(), "roundErrorBits": params::round_error_bits().floor(), "circuits": hex(&shielded_core::warm()), "mode": s.mode() })) }
    ["v1", "blocks"] => { let n = s.height(); let limit = q("limit").unwrap_or(20).clamp(1, 100); let from = q("from").unwrap_or(u64::MAX).min(n.saturating_sub(1)); if n == 0 { return Ok(json!({ "blocks": [] })); } let l: Vec<Value> = (0..limit).filter_map(|i| block(s, from.checked_sub(i)?, false)).collect(); let next = from.checked_sub(limit); Ok(json!({ "blocks": l, "next": next })) }
    ["v1", "block", h] => h.parse().ok().and_then(|h| block(s, h, true)).ok_or_else(missing),
    ["v1", "tx", id] => { let id: [u8; 32] = unhex(id).and_then(|v| v.try_into().ok()).ok_or_else(missing)?; let (h, i) = s.find(&id).ok_or_else(missing)?; let a = s.snap(); let t = &a.chain.blocks[h as usize].txs[i]; let outs: Vec<Value> = t.x.outs.iter().map(|o| json!({ "dest": b58(&shielded_wallet::bytes32(&o.0)), "lamports": o.1.to_string() })).collect();
        Ok(json!({ "id": hex(&id), "height": h, "index": i, "time": s.extra(h).unwrap_or_default().time, "signature": s.extra(h).unwrap_or_default().signature, "cells": t.cells(), "expiry": t.mt.x, "bytes": t.encode().len(), "tachygrams": t.tachygrams().map(|x| hex(&shielded_wallet::bytes32(x))).collect::<Vec<_>>(), "unshield": outs.first(), "unshields": outs, "proofBytes": a.chain.blocks[h as usize].stamps.first().map(|x| x.object.len()) })) }
    _ => Err(missing()) } }

fn seed(v: &Value) -> Result<[u8; 32], (u16, String)> { v["seed"].as_str().and_then(unhex).and_then(|x| x.try_into().ok()).ok_or(bad("The seed must be 64 hex characters.")) }
fn lamports(v: &Value) -> Result<u64, (u16, String)> { v["lamports"].as_str().and_then(|x| x.parse().ok()).ok_or(bad("The amount must be a string of lamports.")) }
fn sent(s: Sent) -> Value { json!({ "id": hex(&s.id), "proofMs": s.prove_ms.round(), "proofBytes": s.proof_bytes, "fee": s.fee.to_string() }) }
fn post(s: &Service, path: &[&str], v: &Value) -> Out { match path {
    ["v1", "address"] => { let (a, full, short) = s.address(seed(v)?); Ok(json!({ "address": a, "addressHex": hex(&full), "depositHex": hex(&short) })) }
    ["v1", "balance"] => { let b = s.balance(seed(v)?).map_err(say)?; let h: Vec<Value> = b.history.iter().map(|e| json!({ "id": e.id.map(|x| hex(&x)), "kind": match e.kind { "receive" => "in", "send" => "out", k => k }, "lamports": e.lamports.to_string(), "height": e.height, "time": e.height.and_then(|h| s.extra(h)).map(|x| x.time), "memo": e.memo, "to": e.to.as_ref().map(|t| unhex(t).map_or(t.clone(), |b| b58(&b))) })).collect(); Ok(json!({ "spendable": b.spendable.to_string(), "pending": b.pending.to_string(), "history": h })) }
    ["v1", "send"] => { let (seed, n, to) = (seed(v)?, lamports(v)?, v["to"].as_str().ok_or(bad("Who should receive it?"))?); let memo = v["memo"].as_str().unwrap_or(""); s.pay(seed, |u, a| u.send(a, to, n, memo)).map(sent).map_err(say) }
    ["v1", "unshield"] => { let (seed, n) = (seed(v)?, lamports(v)?); let dest = v["dest"].as_str().and_then(|d| key(d).ok()).ok_or(bad("That is not a Solana address."))?; s.pay(seed, |u, a| u.unshield(a, dest, n)).map(sent).map_err(say) }
    ["v1", "local", "shield"] => { let a = v["addressHex"].as_str().and_then(unhex).ok_or(bad("addressHex is missing."))?; s.local_shield(a, lamports(v)?).map_err(say)?; Ok(json!({ "queued": true })) }
    _ => Err(missing()) } }
/// A payment proved elsewhere, as shield-cli sends it. It carries no seed.
/// No payment is larger than a block, and nothing is parsed or checked before that is known.
fn submit(s: &Service, b: &[u8]) -> Out { if b.len() > params::MAX_BLOCK { return Err((413, "This payment is too large.".into())); } let v = read_version(b).map_err(say)?; s.submit(v).map(|id| json!({ "id": hex(&id) })).map_err(say) }

#[cfg(test)] mod tests { use super::*; use shielded_wallet::{bytes32, fresh, show_address, write_version, User};
    /// A finished payment is taken without a seed; anything else is refused with a sentence, and no byte of the seed is in what is sent.
    #[test] fn finished_payments() { let d = std::env::temp_dir().join(format!("shieldd-submit-{}", fresh()[0])); let s = Service::open("t".into(), Backend::Local, &d, None).unwrap(); let seed = bytes32(&fresh()); let mut u = User::new(seed); s.local_shield(u.deposit_address(), 1_000_000_000).unwrap(); s.turn().unwrap();
        let to = show_address(&User::new(bytes32(&fresh())).address()); let a = s.snap(); assert_eq!(u.quote(&a, Some(&to), [0; 32], 5_000_000, "").unwrap(), 100_000); assert_eq!(u.quote(&a, None, [7; 32], 5_000_000, "").unwrap(), 125_000); assert_eq!(u.quote(&a, None, [7; 32], 5, ""), Err("out.small")); assert_eq!(u.quote(&a, Some(&to), [0; 32], 1_000_000_000, ""), Err("build.funds"));
        let p = u.send(&a, &to, 5_000_000, "hi").unwrap(); assert_eq!(p.fee, 100_000); let b = write_version(&p.version); assert!(!b.windows(32).any(|w| w == seed)); assert!(!b.windows(16).any(|w| w == &seed[..16]));
        let refused = |b: &[u8]| { let e = submit(&s, b).unwrap_err(); assert!(e.1.ends_with('.'), "{e:?}"); e.0 }; assert_eq!(refused(&[]), 422); assert_eq!(refused(&vec![0; 700_000]), 413); assert_eq!(refused(&b[..b.len() - 1]), 422); let mut x = b.clone(); let n = x.len() - 9000; x[n] ^= 1; assert_eq!(refused(&x), 422); x = b.clone(); x[200] ^= 1; assert_eq!(refused(&x), 422); assert_eq!(s.waiting(), 0);
        let mut junk = vec![0u8; 80_000]; for _ in 0..50 { for c in junk.chunks_mut(32) { c.copy_from_slice(&bytes32(&fresh())); } junk[12 + 4] = 0; assert!(submit(&s, &junk).is_err()); }
        assert_eq!(submit(&s, &b).unwrap()["id"], json!(hex(&p.id))); submit(&s, &b).unwrap(); assert_eq!(s.waiting(), 1); s.turn().unwrap(); assert_eq!(refused(&b), 422); assert!(s.find(&p.id).is_some()); std::fs::remove_dir_all(&d).unwrap(); }
}
