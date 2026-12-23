//! Tests of the one-call signature against a transcript rebuilt with the reference crate.
use super::{recover::{key, *}, *};
fn inl(t: usize, ak: &Dg, m: &Dg, g: &[u64]) -> bool { let mut c = Cx::native(); let (a, m) = (c.cd(ak), c.cd(m)); verify_in(&mut c, t, &a, &m, g); failed(); c.ok }
#[test] fn algebra() { let (mut a, mut s) = (W, 0); for _ in 0..64 { s ^= a; a = kmul(a, a); } assert_eq!(s, 1, "z^2 + z + W irreducible"); let mut p: Vec<u64> = (0..1536).map(omega).collect(); for i in 0..1536 { assert_eq!(ten(i), basis(p[i])); } p.sort(); p.dedup(); assert_eq!(p.len(), 1536);
    for kp in [42, 43] { let mut v: Vec<usize> = (0..kp + 8).map(|i| mixy(kp, i)).collect(); assert!(v.chunks(4).all(|c| c.iter().any(|&i| i < kp))); v.sort(); assert_eq!(v, (0..kp + 8).collect::<Vec<_>>()); }
    let mut tw = std::collections::HashSet::new(); for t in [23u64, 24] { SET.set(t - 23); for k in 0..4 { for n in 0..64 { assert!(tw.insert(super::key(k, n))); } } assert!(tw.insert(cseed(&[1; 4], &[2; 4], &[3; 4])), "coins name the set"); } }
#[test] fn grind_each_bit() { for t in [23, 24] { let (k, m) = ([3; 4], [1; 4]); let ak = akey(&k); let mut n = 0; open(t, &ak, &m, &prove(t, &k, &ak, &m, &Z, Ch::default()).0);
    for (a, (_, g)) in msgs(t).into_iter().enumerate() { for b in 1..=g as usize { let p = prove(t, &k, &ak, &m, &Z, Ch { k: 5, a, b, ..Ch::default() }).0; assert!(!inl(t, &ak, &m, &p) && without(&["ap.grind"], || inl(t, &ak, &m, &p))); n += 1; } } println!("t {t}: {n} single grinding bits refused"); } }
#[test] fn forge() { for t in [23, 24] { let (k, m, d) = ([3; 4], [1; 4], Ch::default()); let ak = akey(&k); let pv = |a: &Dg, c| prove(t, &k, a, &m, &Z, c).0; let g = pv(&ak, d); assert!(inl(t, &ak, &m, &g) && !inl(47 - t, &ak, &m, &g) && !inl(t, &ak, &m, &[]) && !inl(t, &m, &ak, &g));
    for i in 0..256 { let (mut a, mut x) = (ak, m); a[i / 64] ^= 1 << (i % 64); x[i / 64] ^= 1 << (i % 64); assert!(!inl(t, &a, &m, &g) && !inl(t, &ak, &x, &g)); for patch in 0..3 { if i % 16 == patch { assert!(!inl(t, &a, &m, &pv(&a, Ch { patch: patch as u8, ..d }))); } } }
    let m0 = std::array::from_fn(|i| ms(2 * i) as u64 | (ms(2 * i + 1) as u64) << 32); const L: u64 = if KEYED { 64 } else { 60 } | 27 << 32; const T: u64 = TF * KEYED as u64; assert_eq!(compress(&k, &m0, T, L), ak); for (tf, lf) in [(T, L ^ 124), (T + 1, L), (T ^ TF, L), (T, L ^ 1 << 32)] { let a = compress(&k, &m0, tf, lf); assert!(!inl(t, &a, &m, &pv(&a, d))); }
    for i in 0..g.len() { let mut f = g.clone(); f[i] ^= 1 << (i % 64); assert!(!inl(t, &ak, &m, &f)); } for i in 0..240 { assert!(!inl(t, &ak, &m, &pv(&ak, Ch { k: 1, a: i / 4, b: 32 * (i % 4) + i % 32, ..d }))); } for a in 40..55 { assert!(!inl(t, &ak, &m, &pv(&ak, Ch { k: 2, a, ..d }))); }
    for i in 0..34 * 4 { assert!(!inl(t, &ak, &m, &pv(&ak, Ch { k: 3, a: i / 4, b: 65 * i, ..d }))); } } }
/// zero-knowledge rank check with row 11 fixed: full rank with one more point, short with two
#[test] fn zk_rank() { let n: usize = std::env::var("ZKN").map_or(2, |x| x.parse().unwrap()); std::thread::scope(|sc| for s in 0..n { sc.spawn(move || { let t = 24 - (s % 4 == 3) as usize; let k = [s as u64; 4]; let ak = akey(&k); let (kp, h0, z0) = (t + 19, t + 1, t + 9); let v = |d| prove(t, &k, &ak, &Z, &[7; 4], Ch { fix: true, a: s + 1, patch: 4, delta: d, ..Default::default() }).0; let b = v(None);
    let mut m: Vec<Vec<u64>> = (0..25 * kp).filter(|d| { let (c, r) = (d / 25, d % 25); r > 15 || c < h0 || c >= z0 && !(8..12).contains(&r) }).map(|d| v(Some(d)).iter().zip(&b).map(|(x, y)| x ^ y).collect()).collect(); let (mut k, mut at) = (0, vec![]);
    for c in 0..b.len() { if c + 32 == b.len() || c + 16 == b.len() { at.push(k); } if let Some(p) = (k..m.len()).find(|&i| m[i][c] != 0) { m.swap(k, p); let (iv, q) = (kinv(m[k][c]), m[k].clone()); for r in &mut m[k + 1..] { if r[c] != 0 { let g = kmul(r[c], iv); for j in c..q.len() { r[j] ^= kmul(g, q[j]); } } } k += 1; } }
    let e = 9 * kp + 98 + 16 * t; println!("t {t} seed {s}: rank {at:?} {k}, expect {e}, +16"); assert!(at == [e, e + 16] && k < e + 32); }); }); }
#[test] fn leak() { let t = 24; let mut n = [0; 7]; for i in 0..5u64 { let (k, m, cn) = ([i, 9, i * i, 77], [i; 4], [5 + i; 4]); let (ak, d) = (akey(&k), Ch { strict: true, rnd: [1; 4], beta: [2; 4], ..Ch::default() }); let o = |t, m: &Dg, cn: &Dg, c| pts(open(t, &ak, m, &prove(t, &k, &ak, m, cn, c).0)); let a = o(t, &m, &cn, d); let f = Ch { k: 6, a: 1535, ..d };
    for (j, b) in [o(t, &m, &cn, f), o(t, &m, &cn, Ch { rnd: [1, 1, 1, 3], ..f }), o(t, &m, &cn, Ch { beta: [2, 2, 2, 3], ..f }), o(t, &[9; 4], &cn, d), o(23, &m, &cn, d), o(t, &m, &Z, f), o(t, &m, &cn, d)].into_iter().enumerate() { n[j] += [23, 24].iter().any(|&t| key(t, [a.clone(), b.clone()].concat()) == Some(k)) as usize; } }
    println!("keys of 5: one-pass fault + replay, other rnd, build, message, set, cn, plain replay {n:?}"); assert_eq!(n, [5, 0, 0, 0, 0, 0, 0]); }
/// Two builds that start the search for the first nonce at different values: the key falls when they share the build digest and the randomness.
#[test] fn two_builds() {
    let (t, mut n) = (24, [0; 3]);
    for i in 0..5u64 {
        let (k, m, cn) = ([i, 9, i * i, 77], [i; 4], [5 + i; 4]);
        let (ak, first) = (akey(&k), Ch { strict: true, rnd: [1; 4], beta: [2; 4], ..Ch::default() });
        let opened = |c| pts(open(t, &ak, &m, &prove(t, &k, &ak, &m, &cn, c).0));
        let second = Ch { k: 7, a: 0, b: 20, ..first };
        for (j, c) in [second, Ch { beta: [3; 4], ..second }, Ch { rnd: [3; 4], ..second }].into_iter().enumerate() {
            n[j] += (key(t, [opened(first), opened(c)].concat()) == Some(k)) as usize;
        }
    }
    println!("keys of 5: same digest and randomness, other digest, other randomness {n:?}");
    assert_eq!(n, [5, 0, 0]);
}
#[test] fn two_passes() { let r = Rows::new("ap"); let (mut k, d) = (r.gen(&[4; 4]), Ch::default()); let (ak, s) = (k.ak, r.sign(&k, &Z, &Z).0); assert!(inl(24, &ak, &Z, &s)); k.ak[0] ^= 1; assert_eq!(r.sign(&k, &Z, &Z).0, s);
    for f in [(1, 7, 3), (1, 61, 0), (2, 0, 0), (2, 79, 0), (3, 0, 9), (3, 33, 9), (4, 1535, 24), (5, 3, 0), (6, 1535, 0)].map(|(k, a, b)| Ch { k, a, b, ..d }) { assert!(r.twice(&k, &Z, &Z, [f, d]).is_empty() && r.twice(&k, &Z, &Z, [d, f]).is_empty()); }
    assert!(Rows::new("pre").sign(&Rows::new("ap").gen(&Z), &Z, &Z).0.is_empty()); }
#[test] fn nonce_range() { if KEYED { return; } for t in [23, 24] { let (k, m) = ([3; 4], [1; 4]); let ak = akey(&k); for a in 0..34 { for b in [31, 32, 57, 63] { let p = prove(t, &k, &ak, &m, &Z, Ch { k: 7, a, b, ..Ch::default() }).0; assert!(inl(t, &ak, &m, &p) == (b < 32) && without(&["ap.nonce"], || inl(t, &ak, &m, &p))); } } } }
