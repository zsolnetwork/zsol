//! Writes core/fixtures/block.bin, the block that every node verifies when it starts. Run it after any change of circuits, tags or BRANCH:
//!     cargo test --release -p shielded-wallet --test fixture -- --ignored --nocapture
use shielded_core::*; use shielded_wallet::{maker::*, *};
#[test] #[ignore] fn write() { let s = || bytes32(&fresh()); let (mut u, m) = (User::new(s()), Maker::default()); let (mut a, mut m) = (Archive::new(), m); let q = [Mint { addr: u.deposit_address(), lamports: 1_000_000 }];
    let b = m.make(&a, &q, Limits::default(), &mut None).unwrap(); a.apply(&b, &q).unwrap(); let p = u.send(&a, &show_address(&u.address()), 1000, "").unwrap(); m.admit(&a, p.version).unwrap(); let b = m.make(&a, &[], Limits::default(), &mut None).unwrap(); a.apply(&b, &[]).unwrap();
    std::fs::write(concat!(env!("CARGO_MANIFEST_DIR"), "/../core/fixtures/block.bin"), &b).unwrap(); println!("CIRCUITS {}", user::hex(&bytes32(&registry().reg))); for v in [1, 2] { println!("VECTOR {:?}", ledger::keys::vector(v)); } }
