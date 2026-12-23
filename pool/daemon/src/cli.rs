//! shield-cli: the same wallet with the seed and the proving on your own machine. The daemon only serves blocks and takes finished proofs.
//!
//!     shield-cli keygen SEEDFILE                          write a new seed (never overwrites)
//!     shield-cli [--url U] [--seed FILE] address | balance
//!     shield-cli [--url U] [--seed FILE] send ADDRESS LAMPORTS [MEMO]
//!     shield-cli [--url U] [--seed FILE] unshield SOLANA_ADDRESS LAMPORTS
//!     shield-cli [--url U] export DIR                     check and save every block; shieldd --archive DIR can start from it
//!     shield-cli verify BLOCKFILE [PROOFANCHOR]                         check the proof in a block (GET /v1/raw/HEIGHT)
use shielded_wallet::{user::hex, write_version, Archive, Sent, User};
use std::{fs, io::{Read, Write}, time::Instant};

#[path = "store.rs"] #[allow(dead_code)] mod store;
type Res<T> = Result<T, String>;
fn main() { if let Err(e) = run() { eprintln!("error: {e}"); std::process::exit(1) } }
fn run() -> Res<()> {
    let mut a: Vec<String> = std::env::args().skip(1).collect(); let mut opt = |k: &str, d: &str| match a.iter().position(|x| x == k) { Some(i) if i + 1 < a.len() => { a.remove(i); a.remove(i) } _ => d.to_string() };
    let (url, seed) = (opt("--url", "http://127.0.0.1:8900"), opt("--seed", "shield-seed.txt")); let a: Vec<&str> = a.iter().map(|x| &x[..]).collect();
    match &a[..] {
        ["keygen", f] => { let mut s = [0u8; 32]; getrandom::fill(&mut s).map_err(|e| e.to_string())?; let mut o = fs::OpenOptions::new(); o.write(true).create_new(true); #[cfg(unix)] { use std::os::unix::fs::OpenOptionsExt; o.mode(0o600); }
            let mut w = o.open(f).map_err(|e| format!("{f}: {e}"))?; w.write_all(hex(&s).as_bytes()).and_then(|_| w.sync_all()).map_err(|e| e.to_string())?; println!("wrote {f}. Whoever has this file has the money. Back it up."); Ok(()) }
        ["export", d] => { let c = sync(&url)?; let s = store::Store::open(std::path::Path::new(d), None).map_err(|e| e.to_string())?; for h in 0..c.height() { let b = c.block_bytes(h).ok_or("block")?; let x = store::Extra { mints: shielded_core::block_mints(&b)?, time: 0, signature: None }; s.write(h, &b, &x).map_err(|e| e.to_string())?; } println!("{} blocks checked and saved in {d}/blocks, head {}", c.height(), hex(&c.head())); Ok(()) }
        ["verify", f, rest @ ..] if rest.len() < 2 => { let anchor = match rest { [a] => Some(store::unhex(a).and_then(|x| x.try_into().ok()).ok_or("the anchor is 64 hex characters")?), _ => None }; let b = fs::read(f).map_err(|e| format!("{f}: {e}"))?; let d = shielded_core::decode_block(&b)?; shielded_core::warm(); let t = Instant::now(); let n = shielded_core::verify_alone(&b, anchor).map_err(|e| format!("REFUSED: {e}"))?;
            println!("valid: block {} proves {n} payments with one proof of {} bytes, checked in {:.1} ms", d.header.height, d.stamps[0].object.len(), t.elapsed().as_secs_f64() * 1e3); println!("relative to anchor {}", hex(&anchor.unwrap_or(shielded_wallet::bytes32(&d.header.anchor)))); Ok(()) }
        ["address"] => { let u = user(&seed)?; println!("{}\ndeposit form (hex): {}", shielded_wallet::show_address(&u.address()), hex(&u.deposit_address())); Ok(()) }
        ["balance"] => { let (mut u, c) = (user(&seed)?, sync(&url)?); let b = u.balance(&c); println!("height {}, head {}\nspendable {} lamports", c.height(), hex(&c.head()), b.spendable); for e in b.history { println!("  block {:>6}  {:<9}{:>20}  {}", e.height.map_or("-".into(), |h| h.to_string()), e.kind, e.lamports, e.memo.unwrap_or_default()); } Ok(()) }
        ["send", to, n, rest @ ..] if rest.len() < 2 => { let (mut u, c) = (user(&seed)?, sync(&url)?); let s = u.send(&c, to, amount(n)?, rest.first().unwrap_or(&""))?; push(&url, s) }
        ["unshield", to, n] => { let (mut u, c) = (user(&seed)?, sync(&url)?); let d = bs58::decode(to).into_vec().ok().and_then(|v| v.try_into().ok()).ok_or("not a Solana address")?; let s = u.unshield(&c, d, amount(n)?)?; push(&url, s) }
        _ => Err("see the top of daemon/src/cli.rs: keygen, address, balance, send, unshield, verify".into()) }
}
fn amount(s: &str) -> Res<u64> { s.parse().map_err(|_| "the amount is a whole number of lamports".into()) }
fn user(f: &str) -> Res<User> { let s = fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?; let s = s.trim(); if s.len() != 64 || !s.is_ascii() { return Err(format!("{f} is not a seed file")); } let mut k = [0; 32]; for i in 0..32 { k[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "not a seed file")?; } Ok(User::new(k)) }
/// Fetch every block and check every one here.
fn sync(url: &str) -> Res<Archive> { let mut c = Archive::new(); loop { let mut b = vec![]; match ureq::get(&format!("{url}/v1/raw/{}", c.height())).call() { Ok(r) => { r.into_reader().take(1 << 20).read_to_end(&mut b).map_err(|e| e.to_string())?; } Err(ureq::Error::Status(404, _)) => return Ok(c), Err(e) => return Err(e.to_string()) }
    let m = shielded_core::block_mints(&b)?; c.apply(&b, &m).map_err(|e| format!("block {} is refused: {e}", c.height()))?; } }
fn push(url: &str, s: Sent) -> Res<()> { println!("proved here in {:.0} ms, {} bytes, fee {} lamports", s.prove_ms, s.proof_bytes, s.fee); match ureq::post(&format!("{url}/v1/submit")).send_bytes(&write_version(&s.version)) { Ok(_) => { println!("sent {}", hex(&s.id)); Ok(()) } Err(ureq::Error::Status(_, r)) => Err(r.into_string().unwrap_or_default()), Err(e) => Err(e.to_string()) } }
