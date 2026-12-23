//! The wallet of the web page: key, scan, proof. It runs in a worker of the visitor's browser and talks only to the script that loaded it.
//!
//! The script passes one request at a time: a first byte that names the call, then its bytes or JSON. The answer is JSON, except for a
//! finished payment, whose bytes the script fetches with `taken`. Nothing here opens a connection.
use serde_json::{json, Value};
use shielded_wallet::{read_address, show_address, user::{self, hex}, write_version, Archive, User};
use std::cell::RefCell;
use zeroize::Zeroize;

#[derive(Default)] struct Wallet { user: Option<User>, chain: Option<Archive>, /** the payment that waits for the network */ last: Vec<u8> }
thread_local!(static W: RefCell<Wallet> = RefCell::default());

fn unhex(s: &str) -> Option<Vec<u8>> { (s.len() % 2 == 0 && s.is_ascii()).then(|| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()).collect()).flatten() }
fn b58(h: &str) -> String { unhex(h).filter(|b| b.len() == 32).map_or(h.into(), |b| bs58::encode(b).into_string()) }
/// The same words that the daemon uses for the same reasons.
fn say(e: &str) -> String { match e { "out.small" => "A withdrawal must be at least 0.00089088 SOL, so that a new address can receive it.", "out.reserved" => "That address cannot receive money.", "build.funds" => "The spendable balance is too low for this amount and its fee.",
    "address.prefix" | "address.text" | "adr.form" | "adr.net" | "adr.check" => "That is not a valid private address.", "amount" => "That amount is not allowed.", "memo.long" => "The note is too long.", _ => return format!("This payment cannot be made ({e}).") }.into() }
fn both(w: &mut Wallet) -> Result<(&mut User, &Archive), String> { Ok((w.user.as_mut().ok_or("No wallet is open.")?, w.chain.get_or_insert_with(Archive::new))) }
fn amount(v: &Value) -> Result<u64, String> { v["lamports"].as_str().and_then(|x| x.parse().ok()).ok_or("Enter an amount above zero.".into()) }

fn answer(w: &mut Wallet, op: u8, b: &mut [u8]) -> Result<Value, String> { match op {
    // the key, once; the copy that came in is wiped
    b'k' => { let mut k: [u8; 32] = b[..].try_into().map_err(|_| "That wallet key is not valid.")?; b.zeroize(); w.user = Some(User::new(k)); k.zeroize(); Ok(json!({})) }
    // every call gives another deposit form
    b'a' => { let u = w.user.as_ref().ok_or("No wallet is open.")?; let a = u.address(); Ok(json!({ "address": show_address(&a), "addressHex": hex(&a.encode()), "depositHex": hex(&u.deposit_address()) })) }
    b'c' => Ok(json!({ "valid": read_address(std::str::from_utf8(b).unwrap_or("")).is_ok() })),
    b'b' => { let a = w.chain.get_or_insert_with(Archive::new); a.follow(b).map_err(|e| format!("A block could not be read ({e})."))?; Ok(json!({ "next": a.height(), "head": hex(&a.head()) })) }
    b'r' => { w.chain = None; Ok(json!({})) }
    b'm' => { let (u, a) = both(w)?; let b = u.balance(a); let h: Vec<Value> = b.history.iter().map(|e| json!({ "id": e.id.map(|x| hex(&x)), "kind": match e.kind { "receive" => "in", "send" => "out", k => k }, "lamports": e.lamports.to_string(), "height": e.height, "memo": e.memo, "to": e.to.as_ref().map(|t| b58(t)) })).collect();
        Ok(json!({ "spendable": b.spendable.to_string(), "pending": b.pending.to_string(), "history": h, "height": a.height() })) }
    // building the circuits is all small allocations, for which threads only wait in line: one thread is faster than many
    b'p' => { if rayon::current_num_threads() > 1 { if let Ok(one) = rayon::ThreadPoolBuilder::new().num_threads(1).stack_size(8 << 20).build() { one.install(|| { shielded_core::registry(); }); } } assert_eq!(hex(&shielded_wallet::bytes32(&shielded_core::registry().reg)), shielded_core::CIRCUITS); user::prepare(); Ok(json!({ "threads": rayon::current_num_threads() })) }
    b's' | b'u' => { let v: Value = serde_json::from_slice(b).map_err(|_| "The request is not JSON.")?; let n = amount(&v)?; let (u, a) = both(w)?;
        let s = if op == b's' { u.send(a, v["to"].as_str().unwrap_or(""), n, v["memo"].as_str().unwrap_or("")) } else { let d: [u8; 32] = v["dest"].as_str().and_then(|d| bs58::decode(d).into_vec().ok()).and_then(|d| d.try_into().ok()).ok_or("That is not a Solana address.")?; u.unshield(a, d, n) }.map_err(|e| say(e))?;
        w.last = write_version(&s.version); Ok(json!({ "id": hex(&s.id), "proofMs": s.prove_ms.round(), "proofBytes": s.proof_bytes, "fee": s.fee.to_string() })) }
    b'x' => { let id = std::str::from_utf8(b).ok().and_then(unhex).and_then(|b| b.try_into().ok()).ok_or("id")?; if let Some(u) = &mut w.user { u.cancel(&id); } Ok(json!({})) }
    b't' => { delivery::l34::self_test()?; Ok(json!({})) }
    _ => Err("unknown call".into()) } }

fn give(b: Vec<u8>) -> *mut u8 { let mut o = (b.len() as u32).to_le_bytes().to_vec(); o.extend(b); Box::leak(o.into_boxed_slice()).as_mut_ptr() }
#[no_mangle] pub extern "C" fn room(n: usize) -> *mut u8 { Box::leak(vec![0u8; n].into_boxed_slice()).as_mut_ptr() }
/// # Safety
/// p and n come from `room`, or p from an answer and n is its length with the four bytes before it.
#[no_mangle] pub unsafe extern "C" fn done(p: *mut u8, n: usize) { let mut b = Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)); b.zeroize(); }
/// # Safety
/// p and n come from `room`.
#[no_mangle] pub unsafe extern "C" fn ask(op: u32, p: *mut u8, n: usize) -> *mut u8 { let b = std::slice::from_raw_parts_mut(p, n);
    let r = W.with_borrow_mut(|w| answer(w, op as u8, b)); give(match r { Ok(v) => v, Err(e) => json!({ "error": e }) }.to_string().into_bytes()) }
#[no_mangle] pub extern "C" fn taken() -> *mut u8 { W.with_borrow(|w| give(w.last.clone())) }
/// Threads for the prover. Without this call, or where the page has none, it works on one.
#[no_mangle] pub extern "C" fn threads(n: usize) -> u32 { rayon::ThreadPoolBuilder::new().num_threads(n).stack_size(4 << 20).build_global().is_ok() as u32 }
