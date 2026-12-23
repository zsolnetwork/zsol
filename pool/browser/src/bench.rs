//! One payment from nothing: a chain with one deposit, the circuits, the empty proof, the payment. `bench check FILE` verifies it.
use shielded_core::*; use shielded_wallet::{maker::*, *}; use std::time::Instant;
fn chain() -> (Archive, Maker, User) { let u = User::new([7; 32]); let m = Maker::default(); let mut a = Archive::new(); let q = [Mint { addr: shielded_core::deposit_address(&u.address()), lamports: 1_000_000_000 }]; let mut m = m;
    let b = m.make(&a, &q, Limits::default(), &mut None).unwrap(); a.apply(&b, &q).unwrap(); (a, m, u) }
fn main() { let arg: Vec<String> = std::env::args().collect(); let mut t = Instant::now(); let mut lap = |s: &str| { println!("{s}: {:.2} s", t.elapsed().as_secs_f64()); t = Instant::now(); };
    if arg.get(1).map(|s| &s[..]) == Some("check") { let (a, mut m, _) = chain(); lap("chain"); let v = read_version(&std::fs::read(&arg[2]).unwrap()).unwrap(); let n = v.object.len(); println!("admitted by the relay: {:?}, proof {n} B", m.admit(&a, v).map(|d| user::hex(&bytes32(&d)))); return; }
    let r = registry(); lap("circuits"); assert_eq!(user::hex(&bytes32(&r.reg)), CIRCUITS); let (a, _, mut u) = chain(); lap("chain with a deposit");
    let to = show_address(&User::new([9; 32]).address()); lap("address"); let n = if arg.len() > 1 { arg[1].parse().unwrap() } else { 1 };
    for i in 0..n { prover::tuned::laps(); let s = u.send(&a, &to, 1_000_000, "note").unwrap(); lap(if i == 0 { "empty proof and payment" } else { "payment" }); println!("  payment alone {:.2} s, {} B", s.prove_ms / 1e3, s.proof_bytes);
        let mut l: Vec<(String, f64)> = vec![]; for (k, v) in prover::tuned::laps() { match l.iter_mut().find(|x| x.0 == k) { Some(x) => x.1 += v, None => l.push((k, v)) } } l.sort_by(|a, b| b.1.total_cmp(&a.1)); println!("  {}", l.iter().take(24).map(|x| format!("{} {:.0}", x.0, x.1)).collect::<Vec<_>>().join(", "));
        if i == 0 { let b = write_version(&s.version); let _ = std::fs::write("/out/payment.bin", &b).or_else(|_| std::fs::write("/tmp/payment.bin", &b)); } u.cancel(&s.id); } }
