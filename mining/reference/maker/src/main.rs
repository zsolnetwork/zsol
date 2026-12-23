//! Writes the reference blocks 0.bin, 1.bin, ... into the folder given: a throwaway chain with real deposits, payments and proofs.
//! Miners test these until our own chain has private payments. Run it again whenever the rules or the circuits in pool/ change:
//!     cargo run --release -- ..        (with --target-dir ../../verifier/target the engine is built only once)
use shielded_core::{decode_block, Mint};
use shielded_wallet::{bytes32, fresh, maker::*, show_address, Sent, User};

fn main() {
    let dir = std::env::args().nth(1).expect("give the folder"); shielded_core::warm();
    let (mut a, mut m) = (Archive::new(), Maker::default()); let (mut u, mut v) = (User::new(bytes32(&fresh())), User::new(bytes32(&fresh())));
    let deposit = |who: &User, lamports| Mint { addr: who.deposit_address(), lamports }; let (to_u, to_v) = (show_address(&u.address()), show_address(&v.address()));
    block(&mut a, &mut m, &dir, &[deposit(&u, 3_000_000_000)], vec![]);
    block(&mut a, &mut m, &dir, &[deposit(&v, 2_000_000_000), deposit(&u, 500_000_000)], vec![]);
    let s = vec![u.send(&a, &to_v, 700_000_000, "").unwrap(), v.send(&a, &to_u, 300_000_000, "").unwrap()]; block(&mut a, &mut m, &dir, &[deposit(&u, 50_000_000), deposit(&v, 60_000_000)], s);
    let s = vec![u.unshield(&a, *b"a reference address, not a user.", 400_000_000).unwrap()]; block(&mut a, &mut m, &dir, &[], s);
    let s = vec![v.send(&a, &to_u, 120_000_000, "").unwrap()]; block(&mut a, &mut m, &dir, &[deposit(&v, 70_000_000)], s);
    let s = vec![u.send(&a, &to_v, 110_000_000, "").unwrap(), v.unshield(&a, *b"another reference address.......", 90_000_000).unwrap()]; block(&mut a, &mut m, &dir, &[], s);
}
fn block(a: &mut Archive, m: &mut Maker, dir: &str, mints: &[Mint], pays: Vec<Sent>) {
    let h = a.height(); for p in pays { m.admit(a, p.version).unwrap(); } let b = m.make(a, mints, Limits::default(), &mut None).unwrap(); a.apply(&b, mints).unwrap(); m.sweep(a);
    let d = decode_block(&b).unwrap(); std::fs::write(format!("{dir}/{h}.bin"), &b).unwrap(); println!("block {h}: {} bytes, {} deposits, {} payments", b.len(), d.mints.len(), d.txs.len());
}
