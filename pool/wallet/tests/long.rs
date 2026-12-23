//! Epochs, hostile bytes, and wallets that lie to themselves. Real proofs.
use shielded_core::*; use shielded_wallet::{maker::*, *}; use std::time::Instant;
fn os(b: &mut [u8]) { for c in b.chunks_mut(32) { c.copy_from_slice(&delivery::hash::by(&fresh())[..c.len()]); } }
fn seed() -> [u8; 32] { let mut s = [0; 32]; os(&mut s); s }
fn idle(a: &mut Archive, m: &Maker, to: u64) { // one dust deposit per block to a wallet that is not looked at: blocks without content are refused
    let q = [Mint { addr: sink(), lamports: 1 }]; while a.height() < to { let b = m.make(a, &q, Limits::default(), &mut None).unwrap(); a.apply(&b, &q).unwrap(); } }
fn sink() -> Vec<u8> { static S: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new(); S.get_or_init(|| User::new(seed()).deposit_address()).clone() }
fn pay(a: &mut Archive, m: &mut Maker, s: Sent) -> Vec<u8> { m.admit(a, s.version).unwrap(); let b = m.make(a, &[], Limits::default(), &mut None).unwrap(); a.apply(&b, &[]).unwrap(); m.sweep(a); b }

#[test] fn epochs() {
    let (sa, sb) = (seed(), seed()); let (mut a, mut m) = (Archive::new(), Maker::default()); let (mut u, mut b) = (User::new(sa), User::new(sb)); let e = params::P.e();
    let q = vec![Mint { addr: u.deposit_address(), lamports: 1_000_000_000 }, Mint { addr: u.deposit_address(), lamports: 2_000_000_000 }, Mint { addr: b.deposit_address(), lamports: 3_000_000_000 }];
    let blk = m.make(&a, &q, Limits::default(), &mut None).unwrap(); a.apply(&blk, &q).unwrap(); let to_b = show_address(&b.address()); let to_a = show_address(&u.address());
    let s = u.send(&a, &to_b, 1_500_000_000, "first").unwrap(); pay(&mut a, &mut m, s); // spends the note of 2 SOL
    // versions that straddle the first epoch boundary: their expiry, and so their tree, is in the next epoch
    idle(&mut a, &m, e - 30); let s = b.send(&a, &to_a, 100_000_000, "straddle").unwrap(); assert!(s.version.tx.mt.x as u64 >= e); let straddle = s.version.clone(); pay(&mut a, &mut m, s);
    let t = Instant::now(); idle(&mut a, &m, 3 * e + 10); println!("to height {}: {:.1} s, state {} B, closed epochs {}", a.height(), t.elapsed().as_secs_f64(), a.state.len(), a.chain.closed.len());
    assert!(a.chain.closed.len() >= 2); assert!(a.chain.conflicts(&straddle.tx) || !rules().alive(straddle.tx.mt.x as u64, a.height()));
    // a wallet restored from its seed alone spends notes that are three epochs old
    let mut u = User::new(sa); let before = u.balance(&a).spendable; assert_eq!(before, 1_000_000_000 + 500_000_000 - 100_000 + 100_000_000);
    let s = u.send(&a, &to_b, 1_200_000_000, "old notes").unwrap(); println!("old notes proved in {:.0} ms with history", s.prove_ms); let blk = pay(&mut a, &mut m, s); println!("block {} B, check {:.1} ms, state {} B", blk.len(), a.meta.last().unwrap().verify_ms, a.state.len());
    assert_eq!(b.balance(&a).spendable, 3_000_000_000 + 1_500_000_000 - 100_100_000 + 1_200_000_000);
    // the owner of a note that was spent three epochs ago, whose nullifiers validators have long forgotten, tries again
    let mut thief = User::new(sa); thief.balance(&a); for n in &mut thief.w.notes { if n.spent.is_some() && n.note.v == 2_000_000_000 { n.spent = None; } }
    let forged = ledger_only(&mut thief, &a, &to_b); println!("spending a forgotten note again: {:?}", forged.as_ref().err()); assert!(forged.is_err());
    let total = u.balance(&a).spendable + b.balance(&a).spendable; let dust = a.chain.blocks.iter().flat_map(|b| &b.mints).filter(|m| m.v == 1).count() as u64; assert_eq!(total + dust, info(&a.state).unwrap().supply); assert_eq!(total + a.meta.iter().map(|m| m.fees).sum::<u64>(), 6_000_000_000);
    idle(&mut a, &m, 5 * e); println!("height {}, state {} B after the sets were pruned", a.height(), a.state.len()); assert!(a.state.len() < 8_600 + 80 * 2 * e as usize, "at most two epochs of values");
}
fn ledger_only(t: &mut User, a: &Archive, to: &str) -> Result<(), &'static str> { t.send(a, to, 1_900_000_000, "again").map(|_| ()) }

/// Foreign blocks that come first cost the maker a new header, not a new proof, for as long as the anchor window lasts.
#[test] fn a_proof_survives_foreign_blocks() { let (mut a, mut m) = (Archive::new(), Maker::default()); let (mut u, v) = (User::new(seed()), User::new(seed())); let q = [Mint { addr: u.deposit_address(), lamports: 1_000_000_000 }]; let b = m.make(&a, &q, Limits::default(), &mut None).unwrap(); a.apply(&b, &q).unwrap();
    let s = u.send(&a, &show_address(&v.address()), 1_000_000, "").unwrap(); m.admit(&a, s.version).unwrap(); let mut kept = None; let t = Instant::now(); let one = m.make(&a, &[], Limits::default(), &mut kept).unwrap(); let first = t.elapsed(); let (h, empty) = (a.height(), Maker::default());
    let mut old = a.clone(); idle(&mut a, &empty, h + 20); let t = Instant::now(); let two = m.make(&a, &[], Limits::default(), &mut kept).unwrap(); println!("proof {:.0} ms, header alone {:.1} ms", first.as_secs_f64() * 1e3, t.elapsed().as_secs_f64() * 1e3);
    let same = one.iter().zip(&two).take_while(|x| x.0 == x.1).count(); println!("{} of {} bytes need no new upload", same, one.len()); assert!(one.len() - same < 1200); assert!(kept.as_ref().unwrap().ids().len() == 1); assert_eq!(decode_block(&one).unwrap().stamps, decode_block(&two).unwrap().stamps); a.clone().apply(&two, &[]).unwrap();
    assert_eq!(apply_block(&a.state, &one, &Ctx { mints: &[] }).unwrap_err(), "K0.link"); old.apply(&one, &[]).unwrap();
    idle(&mut a, &empty, h + 34); let three = m.make(&a, &[], Limits::default(), &mut kept).unwrap(); assert_ne!(decode_block(&three).unwrap().stamps, decode_block(&two).unwrap().stamps, "past the window a new proof is made"); let mut late = decode_block(&three).unwrap(); late.stamps = decode_block(&two).unwrap().stamps;
    assert_eq!(apply_block(&a.state, &encode_block(&a.chain.finish(late)).unwrap(), &Ctx { mints: &[] }).unwrap_err(), "K2.anchor"); a.apply(&three, &[]).unwrap(); }

/// The rules that keep the withdrawal queue payable, and blocks worth their place.
#[test] fn chain_rules() { let (mut a, mut m) = (Archive::new(), Maker::default()); let mut u = User::new(seed()); let q = [Mint { addr: u.deposit_address(), lamports: 1_000_000_000 }]; let none = Ctx { mints: &[] };
    let e = m.make(&a, &[], Limits::default(), &mut None).unwrap(); assert_eq!(apply_block(&a.state, &e, &none).unwrap_err(), "block.empty"); let b = m.make(&a, &q, Limits::default(), &mut None).unwrap(); a.apply(&b, &q).unwrap(); let before = a.state.clone();
    let clock = reserved::RESERVED.iter().find(|r| r.0.starts_with("SysvarC1ock")).unwrap().1; assert_eq!(u.unshield(&a, [5; 32], params::MIN_UNSHIELD - 1).err(), Some("out.small")); assert_eq!(u.unshield(&a, clock, 1_000_000).err(), Some("out.reserved"));
    let s = u.unshield(&a, [5; 32], 1_000_000).unwrap(); let base = s.version.clone(); assert_eq!(s.fee, 125_000);
    for (want, f) in [("out.small", (|t: &mut Tx| t.x.outs[0].1 = 890_879) as fn(&mut Tx)), ("out.count", |t| { let o = t.x.outs[0]; t.x.outs.push(o); }), ("fee.low", |t| t.x.outs[0].1 += 1)] { let mut v = base.clone(); f(&mut v.tx); assert_eq!(m.admit(&a, v.clone()).unwrap_err(), want); let mut b = ledger::chain::Block::default(); b.txs.push(v.tx); assert_eq!(apply_block(&before, &encode_block(&a.chain.finish(b)).unwrap(), &none).unwrap_err(), want); }
    { let mut v = base.clone(); v.tx.x.outs[0].0 = delivery::hash::dg(&clock); assert_eq!(m.admit(&a, v).unwrap_err(), "out.reserved"); }
    m.admit(&a, s.version).unwrap(); let good = m.make(&a, &[], Limits::default(), &mut None).unwrap(); assert!(apply_block(&before, &good, &none).is_ok());
    // a state that is nearly full: grow the forward set with values that change nothing else
    let mut s = state::State::decode(&before).unwrap(); s.stuff_for_tests(params::STATE_FULL / 36 + 10); let full = s.encode(); assert!(full.len() > params::STATE_FULL && full.len() < params::MAX_STATE); assert!(apply_block(&full, &good, &none).is_ok(), "a withdrawal passes"); assert!(apply_block(&full, &e2(&a), &none).is_ok(), "an empty block passes, so epochs can roll");
    let mut u2 = User::new(seed()); let _ = &mut u2; let mut m2 = Maker::default(); let mut w = User::new(seed()); let q2 = [Mint { addr: w.deposit_address(), lamports: 1_000_000_000 }]; let mut a2 = Archive::new(); let b = m2.make(&a2, &q2, Limits::default(), &mut None).unwrap(); a2.apply(&b, &q2).unwrap(); let p = w.send(&a2, &show_address(&u.address()), 1, "").unwrap(); m2.admit(&a2, p.version).unwrap(); let b = m2.make(&a2, &[], Limits::default(), &mut None).unwrap(); let mut s = state::State::decode(&a2.state).unwrap(); s.stuff_for_tests(params::STATE_FULL / 36 + 10);
    assert_eq!(apply_block(&s.encode(), &b, &none).unwrap_err(), "state.reserved"); let t = Instant::now(); let _ = apply_block(&full, &good, &none).unwrap(); println!("a {} MB state: {:.0} ms per block", full.len() >> 20, t.elapsed().as_secs_f64() * 1e3); }
fn e2(a: &Archive) -> Vec<u8> { Maker::default().make(a, &[], Limits::default(), &mut None).unwrap() }

#[test] fn hostile_bytes() {
    let (mut a, mut m) = (Archive::new(), Maker::default()); let (mut u, b) = (User::new(seed()), User::new(seed())); let q = vec![Mint { addr: u.address().encode(), lamports: 9_000_000_000 }];
    let blk = m.make(&a, &q, Limits::default(), &mut None).unwrap(); a.apply(&blk, &q).unwrap(); let s = u.send(&a, &show_address(&b.address()), 1_000_000_000, "x").unwrap(); let before = a.state.clone(); let good = pay(&mut a, &mut m, s); let none = Ctx { mints: &[] };
    assert!(apply_block(&before, &good, &none).is_ok()); assert_eq!(encode_block(&decode_block(&good).unwrap()).unwrap(), good);
    let mut r = vec![0u8; 16 * 6000]; os(&mut r); let mut why = std::collections::BTreeMap::<&str, usize>::new(); let word = |c: &[u8], i: usize| u32::from_le_bytes(c[i..i + 4].try_into().unwrap()) as usize; let t = Instant::now();
    for (i, c) in r.chunks(16).enumerate() { let mut x = good.clone(); let at = if i % 2 == 0 { word(c, 0) % 3000 } else { word(c, 0) % x.len() };
        match i % 5 { 0 | 1 => x[at] ^= 1 << (c[4] % 8), 2 => x[at] = c[5], 3 => x.truncate(at), _ => { let n = word(c, 8) % 64; x.splice(at..(at + n).min(good.len()), c.iter().copied().take(word(c, 12) % 17)); } }
        if x == good { continue; } let e = apply_block(&before, &x, &none).expect_err("accepted a changed block"); assert_ne!(e, "panic", "at {at}"); *why.entry(e).or_default() += 1; }
    println!("6000 changed blocks refused in {:.1} s: {why:?}", t.elapsed().as_secs_f64());
    // every byte of the proof matters: past the header digests, the proof itself refuses
    let base = decode_block(&good).unwrap(); let mut c0 = ledger::chain::Chain::new(rules()); c0.apply(registry(), &a.chain.blocks[0]).unwrap(); let mut n = 0;
    for c in r.chunks(16).take(300) { let mut b = base.clone(); let k = word(c, 0) % b.stamps[0].object.len(); b.stamps[0].object[k] ^= 1 << (c[4] % 8); let e = apply_block(&before, &encode_block(&c0.finish(b)).unwrap(), &none).expect_err("accepted a changed proof"); assert_ne!(e, "panic"); n += 1; } println!("{n} changed proofs under honest headers refused");
    // and every byte of a payment: nobody can alter a mined payment, even with every hash around it made anew
    let body = base.txs[0].encode(); let (mut n, mut why) = (0, std::collections::BTreeMap::<&str, usize>::new());
    for c in r.chunks(16).skip(300).take(500) { let mut x = body.clone(); let k = word(c, 0) % x.len(); x[k] ^= 1 << (c[4] % 8); if x[4] != 0 { continue; } let Ok(t) = Tx::parse(&x, <params::Kem as delivery::Dk>::CT) else { continue }; let mut b = base.clone(); b.txs[0] = t;
        let e = apply_block(&before, &encode_block(&c0.finish(b)).unwrap(), &none).expect_err("accepted a changed payment"); assert_ne!(e, "panic", "at {k}"); *why.entry(e).or_default() += 1; n += 1; } println!("{n} changed payments under honest headers refused: {why:?}"); assert!(n > 400);
    let mut junk = vec![0u8; 4096]; for _ in 0..200 { os(&mut junk); junk[0] = 1; assert!(apply_block(&before, &junk, &none).is_err()); assert!(apply_block(&junk, &good, &none).is_err()); }
    for c in r.chunks(16).take(3000) { let mut s = before.clone(); let at = word(c, 0) % s.len(); if c[4] & 1 == 0 { s[at] ^= 1 << (c[5] % 8); } else { s.truncate(at); } if let Ok(x) = state::State::decode(&s) { assert!(x.encode() == s, "two encodings of one state"); } }
    assert_eq!(apply_block(&[], &good, &none).unwrap_err(), "bytes.short"); assert_eq!(apply_block(&before, &[], &none).unwrap_err(), "bytes.short");
}
