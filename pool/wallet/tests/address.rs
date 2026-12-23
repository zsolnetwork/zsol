//! The text form of a private address.
use shielded_wallet::{read_address, show_address, User};
#[test] fn prefix() { let a = User::new([5; 32]).address(); let s = show_address(&a); assert!(s.starts_with("zsol1")); assert_eq!(read_address(&s).unwrap().encode(), a.encode());
    let old = format!("qs1{}", &s[5..]); assert_eq!(read_address(&old).err(), Some("address.prefix")); assert!(read_address(&s[5..]).is_err()); }
/// Someone who knows a private address cannot find its owner's deposits, nor tie two deposits together, and the owner still finds both.
#[test] fn deposits_are_not_linked() { use shielded_core::{parse_address, Mint}; use shielded_wallet::{maker::Limits, Archive, Maker};
    let mut u = User::new([5; 32]); let known = u.address(); let (x, y) = (u.deposit_address(), u.deposit_address()); let (p, q) = (parse_address(&x).unwrap(), parse_address(&y).unwrap());
    assert!(p.0 != known.pk && q.0 != known.pk && p.0 != q.0 && p.1 != known.dv && q.1 != known.dv && p.1 != q.1);
    let mut a = Archive::new(); let m = [Mint { addr: x, lamports: 1_000_000 }, Mint { addr: y, lamports: 2_000_000 }]; let b = Maker::default().make(&a, &m, Limits::default(), &mut None).unwrap(); a.apply(&b, &m).unwrap();
    assert_eq!(u.balance(&a).spendable, 3_000_000); assert_eq!(User::new([6; 32]).balance(&a).spendable, 0); }
