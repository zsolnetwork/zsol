//! Judges changed blocks for the mining page.
//!
//! One JSON request per line on stdin, one JSON answer per line on stdout. The verdict always comes from `shielded_core::apply_block`,
//! the function that the native program of every validator calls. This process has no network code and never touches a live state: it
//! replays accepted blocks from genesis and keeps the state in front of each block that holds payments.
//!
//!     {"cmd":"load","files":["block-0.bin", ...]}            accepted blocks, in order, continuing from the last one loaded, or "fresh":true
//!     {"cmd":"describe","height":1}                          the public fields of an accepted block
//!     {"cmd":"test","height":1,"changes":[...],"reseal":true}
mod change;
use change::{apply_changes, describe, reseal, Seen};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use shielded_core::{apply_block, block_mints, decode_block, encode_block, genesis, Ctx, Mint};
use std::{collections::BTreeMap, io::{BufRead, Write}};

/// Blocks with payments that stay ready for tests. Older ones are dropped, newest are kept.
const READY: usize = 16;
pub struct Ready { bytes: Vec<u8>, before: Vec<u8>, after: Vec<u8>, mints: Vec<Mint> }
#[derive(Default)] pub struct Book { next: u64, state: Vec<u8>, ready: BTreeMap<u64, Ready> }

type Out = Result<Value, String>;
fn main() {
    #[cfg(target_arch = "wasm32")] caught();
    // Ctx::mints, the registry and the self-test of the circuits, before the first request
    let circuits = shielded_core::warm();
    let mut book = Book { state: genesis(), ..Default::default() };
    say(json!({ "ready": true, "circuits": hex(&circuits) }));
    for line in std::io::stdin().lock().lines() {
        let Ok(line) = line else { break };
        let out = serde_json::from_str::<Value>(&line).map_err(|_| "The request is not JSON.".to_string()).and_then(|v| match v["cmd"].as_str() {
            Some("load") => load(&mut book, &v), Some("describe") => show(&book, &v), Some("test") => test(&book, &v), _ => Err("Unknown command.".into()) });
        say(match out { Ok(v) => v, Err(e) => json!({ "error": e }) });
    }
}
/// Set while the engine judges a changed block.
static JUDGING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn engine(state: &[u8], bytes: &[u8], ctx: &Ctx) -> Option<&'static str> { use std::sync::atomic::Ordering::Relaxed; JUDGING.store(true, Relaxed); let r = apply_block(state, bytes, ctx).err(); JUDGING.store(false, Relaxed); r }
/// WebAssembly cannot go on after a panic, which elsewhere becomes the rule "panic". Here the same answer is given and the process ends; it is started again for the next test.
#[cfg(target_arch = "wasm32")] fn caught() { std::panic::set_hook(Box::new(|_| if JUDGING.load(std::sync::atomic::Ordering::Relaxed) { say(json!({ "accepted": false, "lawful": false, "rule": "panic", "key": "", "fields": [], "without": [] })) })); }
fn say(v: Value) { let mut o = std::io::stdout().lock(); let _ = writeln!(o, "{v}"); let _ = o.flush(); }
pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn sha(b: &[u8]) -> String { hex(&Sha256::digest(b)) }

/// With "fresh" the blocks are another chain, from genesis. It takes the place of the old one only if all of them are accepted.
fn load(old: &mut Book, v: &Value) -> Out {
    if v["fresh"] == true { let mut new = Book { state: genesis(), ..Default::default() }; let out = read(&mut new, v)?; *old = new; return Ok(out); }
    read(old, v)
}
fn read(book: &mut Book, v: &Value) -> Out {
    for f in v["files"].as_array().ok_or("files is missing")? {
        let bytes = std::fs::read(f.as_str().ok_or("a file name is not text")?).map_err(|e| e.to_string())?;
        let mints = block_mints(&bytes)?; let before = std::mem::take(&mut book.state);
        let done = match apply_block(&before, &bytes, &Ctx { mints: &mints }) { Ok(a) => a, Err(e) => { book.state = before; return Err(format!("block {} is refused: {e}", book.next)); } };
        book.state = done.state.clone(); book.next = done.height + 1;
        if done.payments > 0 { book.ready.insert(done.height, Ready { bytes, before, after: done.state, mints }); while book.ready.len() > READY { book.ready.pop_first(); } }
    }
    Ok(json!({ "next": book.next, "ready": book.ready.keys().collect::<Vec<_>>() }))
}
fn at<'a>(book: &'a Book, v: &Value) -> Result<(u64, &'a Ready), String> { let h = v["height"].as_u64().ok_or("height is missing")?; Ok((h, book.ready.get(&h).ok_or("That block is not ready for tests.")?)) }
fn show(book: &Book, v: &Value) -> Out { let (h, r) = at(book, v)?; let b = decode_block(&r.bytes)?; let mut o = describe(&b); o["height"] = json!(h); o["bytes"] = json!(r.bytes.len()); o["sha256"] = json!(sha(&r.bytes)); Ok(o) }

struct Verdict { rule: Option<&'static str>, bytes: Vec<u8>, seen: Vec<Seen>, replay: bool }
/// Change the accepted block, write it as bytes and hand those bytes to the engine.
fn judge(book: &Book, r: &Ready, changes: &[Value], seal: bool) -> Result<Verdict, String> {
    let mut b = decode_block(&r.bytes)?; let other = |h: u64| book.ready.get(&h).and_then(|r| decode_block(&r.bytes).ok());
    let done = apply_changes(&mut b, changes, &other)?;
    if done.replay { let i = shielded_core::info(&r.after)?; b.header.height = i.next; b.header.prev = delivery::hash::dg(&i.head); b.header.anchor = shielded_core::state::State::decode(&r.after)?.tip; }
    if seal || done.replay { reseal(&mut b); }
    let mut bytes = encode_block(&b).map_err(|e| format!("These changes cannot be written as a block ({e})."))?;
    for (at, with) in &done.raw { let end = at.checked_add(with.len()).filter(|e| *e <= bytes.len()).ok_or("The byte range lies outside the block.")?; bytes[*at..end].copy_from_slice(with); }
    let (state, mints): (&[u8], &[Mint]) = if done.replay { (&r.after, &[]) } else { (&r.before, &r.mints) };
    Ok(Verdict { rule: engine(state, &bytes, &Ctx { mints }), bytes, seen: done.seen, replay: done.replay })
}
fn test(book: &Book, v: &Value) -> Out {
    let (h, r) = at(book, v)?; let seal = v["reseal"].as_bool().unwrap_or(false); let c = v["changes"].as_array().ok_or("changes must be a list")?;
    if c.is_empty() || c.len() > 4 { return Err("Send between one and four changes.".into()); }
    let t = std::time::Instant::now(); let x = judge(book, r, c, seal)?;
    if x.bytes == r.bytes { return Err("These changes leave the block as it was.".into()); }
    // the rule that answers when one change is taken away: shows whether every change matters
    let without: Vec<Value> = if c.len() < 2 { vec![] } else { (0..c.len()).map(|i| { let rest: Vec<Value> = c.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, x)| x.clone()).collect(); match judge(book, r, &rest, seal) { Ok(x) => json!(x.rule.unwrap_or("accepted")), Err(_) => json!("not a block") } }).collect() };
    let lawful = x.rule.is_none() && lawful(r, &x)?;
    let mut keys: Vec<String> = x.seen.iter().map(|s| format!("{} {} {}", s.op, s.path, s.class)).collect(); keys.sort(); keys.dedup();
    Ok(json!({ "height": h, "accepted": x.rule.is_none(), "lawful": lawful, "rule": x.rule, "hash": sha(&x.bytes), "bytes": x.bytes.len(), "key": keys.join(" + "), "fields": x.seen.iter().map(|s| s.path.clone()).collect::<Vec<_>>(), "without": without, "ms": (t.elapsed().as_secs_f64() * 1e4).round() / 10.0 }))
}
/// A changed block may be valid without any fault: a block maker may leave out waiting payments and deposits, or order payments freely.
/// That is so only if every payment in it is one of the original's, byte for byte and at most once, under the original proof, and it is not a replay.
fn lawful(r: &Ready, x: &Verdict) -> Result<bool, String> {
    let (a, b) = (decode_block(&r.bytes)?, decode_block(&x.bytes)?); let mut left: Vec<Vec<u8>> = a.txs.iter().map(|t| t.encode()).collect();
    let known = b.txs.iter().all(|t| { let e = t.encode(); left.iter().position(|x| *x == e).map(|i| left.swap_remove(i)).is_some() });
    Ok(known && (b.txs.is_empty() || !x.replay) && (b.txs.is_empty() && b.stamps.is_empty() || b.stamps == a.stamps && b.assign == a.assign))
}
