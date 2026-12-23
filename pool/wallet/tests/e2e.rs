//! Real proofs from end to end on one chain: shield, pay A to B, pay B to C, unshield, then every attack we could name.
use shielded_core::*; use shielded_wallet::{maker::*, *}; use std::time::Instant;
struct Net { a: Archive, m: Maker, queue: Vec<Mint> }
impl Net {
    fn block(&mut self) -> (Vec<u8>, Applied) { let t = Instant::now(); let b = self.m.make(&self.a, &self.queue, Limits::default(), &mut None).unwrap(); let made = t.elapsed().as_secs_f64() * 1e3; let q = std::mem::take(&mut self.queue);
        let r = self.a.apply(&b, &q).unwrap(); self.queue = q[r.mints_used..].to_vec(); self.m.sweep(&self.a);
        println!("  block {}: {} B, {} payments, {} shields, made in {made:.0} ms, consensus check {:.1} ms, state {} B", r.height, b.len(), r.payments, r.mints_used, self.a.meta.last().unwrap().verify_ms, r.state.len()); (b, r) } }
fn user() -> User { let mut s = [0; 32]; getrandom_fill(&mut s); User::new(s) }
fn getrandom_fill(b: &mut [u8]) { b.copy_from_slice(&delivery::hash::by(&fresh())); }

#[test] fn everything() {
    let t = Instant::now(); println!("registry {} in {:.1} s", user::hex(&warm()), t.elapsed().as_secs_f64()); println!("round error 2^-{:.2} or less in every shape", params::round_error_bits()); assert!(params::round_error_bits() >= 132.0);
    let mut n = Net { a: Archive::new(), m: Maker::default(), queue: vec![] }; let (mut a, mut b, mut c) = (user(), user(), user());
    assert!(valid_address(&a.address().encode()) && valid_address(&a.deposit_address())); let mut bad = a.deposit_address(); bad[9] ^= 1; assert!(!valid_address(&bad)); let mut bad = a.address().encode(); bad[700] ^= 1; assert!(!valid_address(&bad)); assert!(!valid_address(&[]));
    n.queue = vec![Mint { addr: a.address().encode(), lamports: 5_000_000_000 }, Mint { addr: a.deposit_address(), lamports: 2_000_000_000 }];
    // a deposit cannot be changed, reordered or redirected by the block maker
    let genesis = n.a.state.clone(); let first = n.m.make(&n.a, &n.queue, Limits::default(), &mut None).unwrap(); let q = n.queue.clone();
    for (name, queue) in [("inflated shield", vec![Mint { lamports: 4_999_999_999, ..q[0].clone() }, q[1].clone()]), ("reordered shields", vec![q[1].clone(), q[0].clone()]), ("no such shield", vec![]), ("redirected shield", vec![Mint { addr: b.address().encode(), ..q[0].clone() }, q[1].clone()])] {
        let e = apply_block(&genesis, &first, &Ctx { mints: &queue }).unwrap_err(); println!("  refused {name}: {e}"); assert_eq!(e, "mints.queue"); }
    println!("shield 5 + 2"); n.block(); assert_eq!(a.balance(&n.a).spendable, 7_000_000_000); assert_eq!(info(&n.a.state).unwrap().supply, 7_000_000_000);

    println!("A pays B 6"); let s = a.send(&n.a, &show_address(&b.address()), 6_000_000_000, "for the boat").unwrap(); println!("  proved in {:.0} ms, {} B, fee {}", s.prove_ms, s.proof_bytes, s.fee);
    let bal = a.balance(&n.a); assert_eq!((bal.spendable, bal.pending), (0, 1_000_000_000 - s.fee)); assert!(a.send(&n.a, &show_address(&b.address()), 1_000_000, "").is_err(), "the inputs are in use");
    n.m.admit(&n.a, s.version.clone()).unwrap(); let before = n.a.state.clone(); let (blk, _) = n.block(); let fa = s.fee;
    assert_eq!(a.balance(&n.a).spendable, 1_000_000_000 - fa); let bb = b.balance(&n.a); assert_eq!(bb.spendable, 6_000_000_000); assert_eq!(bb.history[0].memo.as_deref(), Some("for the boat")); assert_eq!(c.balance(&n.a).spendable, 0);
    let none = Ctx { mints: &[] }; let refuse = |name: &str, st: &[u8], b: &[u8]| { let e = apply_block(st, b, &none).unwrap_err(); println!("  refused {name}: {e}"); assert_ne!(e, "panic"); e };
    println!("attacks on that block"); refuse("replayed block", &n.a.state, &blk);
    // rebuild the block around a changed part, with an honest header, so that only the rule or the proof can refuse it
    let remake = |f: &dyn Fn(&mut ledger::chain::Block)| { let mut b = decode_block(&blk).unwrap(); f(&mut b); let mut c = ledger::chain::Chain::new(rules()); c.apply(registry(), &n.a.chain.blocks[0]).unwrap(); encode_block(&c.finish(b)).unwrap() };
    assert_eq!(remake(&|_| ()), blk); assert!(apply_block(&before, &blk, &none).is_ok());
    assert_eq!(refuse("tampered proof", &before, &remake(&|b| b.stamps[0].object[30_000] ^= 1)), "K1.check");
    assert_eq!(refuse("tampered accumulator", &before, &remake(&|b| b.stamps[0].object[20] ^= 1)), "K1.check");
    refuse("double spend inside a block", &before, &remake(&|b| { let t = b.txs[0].clone(); b.txs.push(t); }));
    assert_eq!(refuse("value taken out of the pool", &before, &remake(&|b| { b.txs[0].vbal += 1_025_000; b.txs[0].x.outs.push(([7; 4], 1_000_000)); })), "K1.check");
    assert_eq!(refuse("payment redirected to another key", &before, &remake(&|b| b.txs[0].mt.pairs[2][0][0] ^= 1)), "K1.check");
    assert_eq!(refuse("ciphertext swapped", &before, &remake(&|b| b.txs[0].slots[0].pay.ct[5] ^= 1)), "K1.check");
    assert_eq!(refuse("fee raised by the maker", &before, &remake(&|b| b.txs[0].mt.fee += 1000)), "K1.check");
    assert_eq!(refuse("no proof at all", &before, &remake(&|b| b.stamps.clear())), "K1.covered");
    refuse("transparent input", &before, &{ let mut b = decode_block(&blk).unwrap(); b.txs[0].x.ins.push(([1; 4], 0)); b.txs[0].auth.push([0; 4]); encode_block(&b).unwrap() });
    assert_eq!(n.m.admit(&n.a, s.version.clone()).unwrap_err(), "relay.K4"); println!("  refused spent notes at the pool: relay.K4");
    { // the same payment again in a later block, past the pool's own check
        let mut b = decode_block(&blk).unwrap(); b.stamps[0].h = n.a.chain.tip(); assert!(n.a.chain.conflicts(&b.txs[0])); let e = refuse("double spend in a later block", &n.a.state, &encode_block(&n.a.chain.finish(b)).unwrap()); assert!(e.starts_with("K4."), "{e}"); }

    println!("B pays C 2.5, and A unshields 0.4, in one block"); let s1 = b.send(&n.a, &show_address(&c.address()), 2_500_000_000, "").unwrap(); let dest = [9u8; 32]; let s2 = a.unshield(&n.a, dest, 400_000_000).unwrap();
    println!("  proved in {:.0} and {:.0} ms", s1.prove_ms, s2.prove_ms); n.m.admit(&n.a, s1.version).unwrap(); n.m.admit(&n.a, s2.version).unwrap(); let before = n.a.state.clone(); let (blk2, r) = n.block(); assert_eq!(r.unshields, vec![(dest, 400_000_000)]); assert_eq!(r.fees, s1.fee + s2.fee);
    { let mut c = ledger::chain::Chain::new(rules()); for b in &n.a.chain.blocks[..2] { c.apply(registry(), b).unwrap(); }
      let remake = |f: &dyn Fn(&mut (ledger::Dg, u64))| { let mut b = decode_block(&blk2).unwrap(); f(b.txs.iter_mut().find_map(|t| t.x.outs.first_mut()).unwrap()); encode_block(&c.finish(b)).unwrap() };
      assert_eq!(refuse("unshield to a wrong recipient", &before, &remake(&|o| o.0[0] ^= 1)), "K1.check"); assert_eq!(refuse("unshield of more", &before, &remake(&|o| o.1 += 1)), "fee.low"); assert_eq!(refuse("unshield of less, rest as fee", &before, &remake(&|o| o.1 -= 1)), "K1.check"); }
    println!("C unshields 2.4"); let s3 = c.unshield(&n.a, dest, 2_400_000_000).unwrap(); let id = s3.id; n.m.admit(&n.a, s3.version).unwrap(); let (_, r) = n.block(); assert_eq!(r.unshields, vec![(dest, 2_400_000_000)]);
    let bc = c.balance(&n.a); assert_eq!(bc.history[0].kind, "unshield"); assert_eq!(bc.history[0].id, Some(id));
    let total: u64 = [&mut a, &mut b, &mut c].iter_mut().map(|u| u.balance(&n.a).spendable).sum(); let fees: u64 = n.a.meta.iter().map(|m| m.fees).sum(); println!("inside {total}, out 2800000000, fees {fees}");
    assert_eq!(total + 2_800_000_000 + fees, 7_000_000_000); assert_eq!(info(&n.a.state).unwrap().supply, total);
    // a node that has only bytes agrees with one that replayed everything
    let mut again = Archive::new(); for h in 0..n.a.height() { again.apply(&n.a.block_bytes(h).unwrap(), if h == 0 { &q } else { &[] }).unwrap(); } assert!(again.state == n.a.state);
    let st = state::State::decode(&n.a.state).unwrap(); assert!(st.encode() == n.a.state);
}
