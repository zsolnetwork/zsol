// The self-test of A.3: each arithmetic step of Key, Addr, Enc and Dec against slow arithmetic written from the set's text.
// Included in the module of each Gaussian set. An error names the step that failed.
use std::{cell::Cell, hint::black_box as bb};
use tiny_keccak::Hasher;
type Res = Result<(), &'static str>;
const QL: i64 = Q as i64;
const CT: usize = LC + 16;
fn want(ok: bool, step: &'static str) -> Res { if ok { Ok(()) } else { Err(step) } }

static PASSED: OnceLock<Res> = OnceLock::new();
thread_local!(static TESTING: Cell<bool> = const { Cell::new(false) });

/// Runs on a thread of its own, which sees no deleted check and leaves the counters alone. A panic is a failure.
fn apart(f: impl FnOnce() -> Res + Send + 'static) -> Res {
    let run = move || { TESTING.set(true); f() };
    #[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))] { let r = run(); TESTING.set(false); return r; }
    #[cfg(not(all(target_arch = "wasm32", not(target_feature = "atomics"))))]
    std::thread::Builder::new().stack_size(16 << 20).spawn(run).unwrap().join().unwrap_or(Err("panic"))
}
/// The quick form, run once per process.
pub fn self_test() -> Res { *PASSED.get_or_init(|| apart(quick)) }
/// Key, Addr, Enc and Fill start here.
/// WebAssembly has one arithmetic on every machine, so there the test belongs to the build (`browser/test`) and not to each visit.
#[inline(always)]
pub(super) fn ready() { if !cfg!(target_arch = "wasm32") && PASSED.get() != Some(&Ok(())) { first_use() } }
#[cold]
fn first_use() { if !TESTING.get() { self_test().expect("the KEM's self-test failed") } }

const QUICK: [fn() -> Res; 16] = [known_id, oracles, reduction, matrix_words, filter, binomials, transform, packing, comparison,
    encoder, rounding_edges, product_edges, tables, decoder, wiring, known_bulk];
fn quick() -> Res { QUICK.iter().try_for_each(|f| f()) }
/// The slower forms, for each release and processor.
pub fn slow_tests() -> Res {
    apart(|| { every_rd()?; every_lf()?; every_product()?; every_flip()?; every_sampler_word() })
}

// ---- slow arithmetic, from the text
mod slow {
    use super::*;
    pub type P = Vec<i64>;
    pub fn o(tag: usize, x: &[u8], n: usize) -> Vec<u8> {
        let name = ["S", "X", "E", "Gc", "Hb", "M", "T"][tag];
        let s = [format!("pq shielded zsol/K/{name}/").as_bytes(), &unhex(KNOWN[0])].concat();
        let (mut h, mut out) = (tiny_keccak::CShake::v256(b"", &s), vec![0; n]);
        h.update(x);
        h.finalize(&mut out);
        out
    }
    pub fn o4(tag: usize, x: &[u8], n: usize) -> Vec<u8> { (0..4).flat_map(|i| o(tag, &[&[i][..], x].concat(), n / 4)).collect() }
    pub fn unpack(b: &[u8], w: usize) -> P {
        (0..8 * b.len() / w).map(|i| (0..w).map(|k| ((b[(i * w + k) / 8] >> ((i * w + k) % 8) & 1) as i64) << k).sum()).collect()
    }
    pub fn pack(v: &[i64], w: usize) -> Vec<u8> {
        let mut b = vec![0; v.len() * w / 8];
        for i in 0..v.len() * w { b[i / 8] |= ((v[i / w] >> (i % w) & 1) as u8) << (i % 8) }
        b
    }
    pub fn power(b: i64, e: usize) -> i64 { (0..e).fold(1, |t, _| t * b % QL) }
    /// powers of 3^128, a primitive 512th root of unity
    pub fn roots() -> P { let g = power(3, 128); (0..512).scan(1, |t, _| { let x = *t; *t = x * g % QL; Some(x) }).collect() }
    fn odd(p: usize) -> usize { 2 * (p as u8).reverse_bits() as usize + 1 }
    pub fn values(a: &[i64]) -> P { let w = roots(); (0..N).map(|p| (0..N).map(|k| a[k] * w[odd(p) * k % 512]).sum::<i64>().rem_euclid(QL)).collect() }
    pub fn interpolate(v: &[i64]) -> P {
        let w = roots();
        (0..N).map(|k| ((0..N).map(|p| v[p] * w[(512 - odd(p) * k % 512) % 512]).sum::<i64>() % QL * (QL - 256)).rem_euclid(QL)).collect() // 256 (q - 256) = 1
    }
    fn dot<'a>(pairs: impl Iterator<Item = (&'a [i64], &'a [i64])>) -> P {
        let mut o = vec![0; N];
        for (a, b) in pairs { for i in 0..N { for j in 0..N { if i + j < N { o[i + j] += a[i] * b[j] } else { o[i + j - N] -= a[i] * b[j] } } } }
        o.iter().map(|x| x.rem_euclid(QL)).collect()
    }
    pub fn rd(b: usize, y: i64, j: i64, t: i64) -> i64 { ((y.rem_euclid(QL) << b) + j + t) / QL % (1 << b) }
    pub fn lf(b: usize, y: i64, t: i64) -> i64 { (QL * y - t + 32768).div_euclid(1 << b).rem_euclid(QL) }
    pub fn t() -> P { unpack(&o(6, &[], 12000), 32).iter().map(|x| x % (1 << 17)).filter(|x| *x < QL).take(1024).collect() }
    pub fn chi(l: usize, w: &[u8]) -> P {
        let y: Vec<u64> = w[4 * l..].chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()) >> 1).collect();
        let pool = |j: usize| C2.iter().filter(|c| [y[j], y[16 + j], y[32 + j]] >= c.map(|x| x as u64)).count() as i64;
        let mut escapes = 0;
        w[..4 * l].chunks(4).map(|c| {
            let x = u32::from_le_bytes(c.try_into().unwrap());
            let mut m = C1.iter().filter(|c| x >> 1 >= **c as u32).count() as i64;
            if m == 139 { if escapes < 11 { m = pool(escapes) } escapes += 1 }
            if x & 1 == 1 { -m } else { m }
        }).collect()
    }
    const LENGTHS: [usize; 6] = [4, 8, 16, 32, 64, 128];
    fn extend(w: &mut P, g: &[i64]) { for i in 0..g.len() { w[i] ^= g[i] } w.extend(g) }
    pub fn encode(mu: &Mu) -> P {
        let b = unpack(mu, 1);
        let (mut w, mut p) = (vec![b[0]; 4], 1);
        for n in LENGTHS { let mut g = b[p..p + n - 1].to_vec(); g.push(g.iter().sum::<i64>() & 1); extend(&mut w, &g); p += n - 1 }
        w
    }
    pub fn decode(top: &[i64]) -> Mu {
        let mut l = vec![top.to_vec()];
        for n in LENGTHS.iter().rev() {
            let u = l.last().unwrap();
            l.push((0..*n).map(|i| u[i].abs().min(u[n + i].abs()) * if (u[i] < 0) != (u[n + i] < 0) { -1 } else { 1 }).collect())
        }
        let mut bits = vec![(l.pop().unwrap().iter().sum::<i64>() < 0) as i64];
        let mut w = vec![bits[0]; 4];
        for n in LENGTHS {
            let u = l.pop().unwrap();
            let y: P = (0..n).map(|i| u[n + i] + if w[i] == 1 { -u[i] } else { u[i] }).collect();
            let mut g: P = y.iter().map(|x| (*x < 0) as i64).collect();
            if g.iter().sum::<i64>() & 1 == 1 { g[(0..n).min_by_key(|i| (y[*i].abs(), *i)).unwrap()] ^= 1 }
            bits.extend(&g[..n - 1]);
            extend(&mut w, &g)
        }
        bits.resize(256, 0);
        pack(&bits, 1).try_into().unwrap()
    }
    fn entry(v: &[i64], i: usize) -> &[i64] { &v[N * i..N * (i + 1)] }
    pub fn key(sd: &[u8]) -> P { chi(768, &o4(0, sd, 3456)) }
    /// (A by rows, t)
    fn matrix(d: &[u8], sg: &[u8]) -> (Vec<P>, P) {
        let w = unpack(&o4(1, &[d, sg].concat(), 2048 * L), 16);
        ((0..3 * L).map(|e| interpolate(&entry(&w, e).iter().map(|x| x + 1).collect::<P>())).collect(), w[768 * L..].to_vec())
    }
    pub fn addr(sd: &[u8], d: &[u8], sg: &[u8]) -> Vec<u8> {
        let ((a, t), s, n) = (matrix(d, sg), key(sd), 1024 * L + 384);
        let w = o4(2, &[sd, d, sg].concat(), n + 32 * BK * L);
        let (e, jk) = (chi(256 * L, &w[..n]), unpack(&w[n..], BK));
        let y: P = (0..L).flat_map(|i| dot((0..3).map(|j| (&a[3 * i + j][..], entry(&s, j))))).collect();
        pack(&(0..256 * L).map(|p| rd(BK, y[p] + e[p], jk[p], t[p])).collect::<P>(), BK)
    }
    pub fn mask(mu: &[u8], ad: &[u8]) -> Vec<u8> { o(5, &[mu, ad].concat(), 16) }
    pub fn enc(d: &[u8], sg: &[u8], ek: &[u8], mu: &Mu, ad: &[u8]) -> Vec<u8> {
        let ((a, t), tt, n0) = (matrix(d, sg), t(), 64 * ETA * (L + 4));
        let g = o4(3, &[&mu[..], ad, d, sg, &o(4, ek, 32)].concat(), n0 + 96 * BU + 32 * BV);
        let r: P = unpack(&g[..n0], 2 * ETA).iter().map(|x| x.count_ones() as i64 - ETA as i64).collect();
        let (ju, jv) = (unpack(&g[n0..n0 + 96 * BU], BU), unpack(&g[n0 + 96 * BU..], BV));
        let b: P = unpack(ek, BK).iter().zip(&t).map(|(b, t)| lf(BK, *b, *t)).collect();
        let y: P = (0..3).flat_map(|j| dot((0..L).map(|i| (entry(&r, i), &a[3 * i + j][..])))).collect();
        let u: P = (0..768).map(|p| rd(BU, y[p] + r[256 * L + p], ju[p], tt[p])).collect();
        let (y, w) = (dot((0..L).map(|i| (entry(&r, i), entry(&b, i)))), encode(mu));
        let v: P = (0..N).map(|p| (rd(BV, y[p] + r[256 * (L + 3) + p], jv[p], tt[768 + p]) + (w[p] << (BV - 1))) % (1 << BV)).collect();
        [pack(&u, BU), pack(&v, BV), xor::<16>(d, &mask(mu, ad)).to_vec()].concat()
    }
    pub fn phase(sd: &[u8], c: &[u8]) -> P {
        let (tt, s) = (t(), key(sd));
        let u: P = unpack(&c[..96 * BU], BU).iter().zip(&tt).map(|(u, t)| lf(BU, *u, *t)).collect();
        let (us, v) = (dot((0..3).map(|j| (entry(&u, j), entry(&s, j)))), unpack(&c[96 * BU..CT - 16], BV));
        (0..N).map(|p| (lf(BV, v[p], tt[768 + p]) - us[p] + 32768).rem_euclid(QL) - 32768).collect()
    }
    /// Dec's verdict and inner values, for a constant tag
    pub fn dec(sd: &[u8], sg: &[u8], c: &[u8], ad: &[u8]) -> (bool, D, Mu) {
        let mu = decode(&phase(sd, c).iter().map(|z| QL - 4 * z.abs()).collect::<P>());
        let d: D = std::array::from_fn(|i| c[CT - 16 + i] ^ mask(&mu, ad)[i]);
        (enc(&d, sg, &addr(sd, &d, sg), &mu, ad) == c, d, mu)
    }
}
fn unhex(s: &str) -> Vec<u8> { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() }
fn stream(n: u64, len: usize) -> Vec<u8> { slow::o(6, &n.to_le_bytes(), len) }
fn wide(a: &[i32]) -> Vec<i64> { a.iter().map(|x| *x as i64).collect() }
fn residues(a: &[i32]) -> Vec<i64> { a.iter().map(|x| (*x as i64).rem_euclid(QL)).collect() }
/// x + y mod q for residues x and y
#[inline(always)] fn step(x: i32, y: i32) -> i32 { let s = x + y - Q; s + (s >> 31 & Q) }
/// whether |r| <= bound and r has the residue e
#[inline(always)] fn same(r: i32, e: i32, bound: i32) -> bool { let d = r - e; (-bound <= r) & (r <= bound) & ((d == 0) | (d == -Q)) }
/// Runs f(x) for x in lo..hi. f gives N values, and value i must have the residue of c[i] + x m[i] and be at most bound.
#[inline(always)]
fn linear(lo: i32, hi: i32, m: &R, c: &R, bound: i32, mut f: impl FnMut(i32) -> R) -> bool {
    let m: R = ff(|i| m[i].rem_euclid(Q));
    let mut e: R = ff(|i| (c[i] as i64 + lo as i64 * m[i] as i64).rem_euclid(QL) as i32);
    let mut bad = [0; N];
    for x in lo..hi {
        let y = f(x);
        for i in 0..N {
            let d = y[i] - e[i];
            bad[i] |= (d + (d >> 31 & Q)) | (bound - y[i].abs()) >> 31;
            e[i] = step(e[i], m[i])
        }
    }
    bad == [0; N]
}
fn in_parallel(parts: usize, f: impl Fn(usize) -> bool + Sync) -> bool {
    let (n, next) = (std::thread::available_parallelism().map_or(1, |x| x.get()), std::sync::atomic::AtomicUsize::new(0));
    let work = || { TESTING.set(true); let mut ok = true; loop { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= parts { return ok } ok &= f(i) } };
    std::thread::scope(|s| (0..n).map(|_| s.spawn(&work)).collect::<Vec<_>>().into_iter().all(|h| h.join().unwrap_or(false)))
}

// ---- the quick form
fn known_id() -> Res { want(Gauss::hid() == unhex(KNOWN[0]), "id") }
fn oracles() -> Res {
    for (t, n) in [(0, LS), (1, LX), (2, LE), (3, LG)] { for len in [32, 48, 80, 134, 135, 136, 144] {
        let (x, mut a) = (stream(len as u64, len), vec![0; n]);
        four(t, &[&x[..16], &x[16..]], &mut a);
        want(a == slow::o4(t, &x, n), "oracle O4")?
    } }
    for (t, n) in [(4, 32), (5, 16)] { for len in [64, 135, 136, 137, EK] {
        let (x, mut a) = (stream(len as u64, len), vec![0; n]);
        one(t, &[&x], &mut a);
        want(a == slow::o(t, &x, n), "oracle O")?
    } }
    want(wide(cs().t.as_flattened()) == slow::t(), "T")
}
/// red on every word to which 2^15 can be added; fr on every value that reaches it
fn reduction() -> Res {
    let mut bad = [0; 64];
    for block in -(1 << 25)..(1 << 25) - 512 {
        let first: i32 = bb(block << 6);
        for i in 0..64 { // x - r = k q, where k is found with the inverse of q modulo 2^32 and has the sign of x
            let x = first + i as i32;
            let r = red(x);
            let k = x.wrapping_sub(r).wrapping_mul(-65535);
            bad[i] |= (65535 - r.abs()) | (32769 - k.wrapping_abs()) | k.wrapping_abs() | ((k ^ x) & (1 - k.wrapping_abs()))
        }
    }
    want(bad.iter().all(|b| *b >= 0), "red")?;
    for x in -(1 << 20)..1 << 20 { want(fr(x) == x.rem_euclid(Q) && red(x).abs() <= 32784, "fr")? }
    Ok(())
}
fn matrix_words() -> Res {
    let mut x = [0; LX];
    for w in 0..1usize << 16 {
        for p in 0..N { x[2 * p..2 * p + 2].copy_from_slice(&((w + p) as u16).to_le_bytes()) }
        x.copy_within(..512, 512 * K * L);
        let (a, t) = (ent(&x, 0, 0), dth(&x, 0));
        want((0..N).fold(true, |ok, p| ok & same(a[p], ((w + p) & 65535) as i32 + 1, H + 1) & (t[p] == ((w + p) & 65535) as i32)), "words of A and t")?
    }
    x.copy_from_slice(&stream(1, LX));
    let w = slow::unpack(&x, 16);
    for i in 0..L {
        for j in 0..K { want(residues(&ent(&x, i, j)).iter().zip(&w[256 * (3 * i + j)..]).all(|(a, w)| *a == w + 1), "places of A")? }
        want(wide(&dth(&x, i)) == w[256 * (3 * L + i)..][..256], "places of t")?
    }
    Ok(())
}
fn filter() -> Res {
    for high in (17..32).map(|b| 1u32 << b).chain([0, !0 << 17]) { for low in 0..1 << 17 {
        want(keep((high | low) as i32) == (low <= 65536).then_some(low as i32), "filter of T")?
    } }
    Ok(())
}
/// f on every value of every byte of an input, the other bytes being 0 or 255; only the values next to that byte can change
fn every_byte(bits: usize, f: impl Fn(&[u8]) -> R, value: impl Fn(i64) -> i64) -> bool {
    [0u8, 255].iter().all(|rest| {
        let (mut b, flat) = (vec![*rest; 32 * bits], value(if *rest == 0 { 0 } else { (1 << bits) - 1 }) as i32);
        (0..32 * bits).all(|p| {
            let g = p / bits;
            let ok = (0..=255).all(|x| {
                b[p] = x;
                let mut e = [flat; N];
                for (e, v) in e[8 * g..].iter_mut().zip(slow::unpack(&b[bits * g..bits * (g + 1)], bits)) { *e = value(v) as i32 }
                f(&b) == e
            });
            b[p] = *rest;
            ok
        })
    })
}
fn binomials() -> Res { want(every_byte(2 * ETA, binomial, |v| v.count_ones() as i64 - ETA as i64), "binomial") }
fn packing() -> Res {
    fn both<const B: usize>() -> bool {
        let mut ok = every_byte(B, unp::<B>, |v| v);
        let mut o = vec![0; 32 * B];
        for j in 0..8 { for v in 0..1 << B { for rest in [0, (1 << B) - 1] {
            let group: [i32; 8] = ff(|i| if i == j { v } else { rest });
            pk::<B>(&mut o, &ff(|i| group[i % 8]));
            let e = &(0..8).map(|i| (group[i] as u128) << (i * B)).sum::<u128>().to_le_bytes()[..B];
            ok &= o.chunks(B).all(|c| c == e)
        } } }
        let b = stream(B as u64, 32 * B);
        pk::<B>(&mut o, &ff(|i| slow::unpack(&b[i / 8 * B..][..B], B)[i % 8] as i32));
        ok && o == b
    }
    want(both::<BK>() && both::<BU>() && both::<BV>(), "packing")
}
/// Each stage on every value of one input of its butterflies, over the range that the stage before can give, and then the whole transform on a basis
fn transform() -> Res {
    let (c, root) = (cs(), slow::roots());
    for s in 0..8 {
        let w = |i: usize, back: bool| { let e = 2 * (i >> s << s); root[if back { (512 - e) % 512 } else { e }] as i32 };
        for side in 0..2 { for other in [-49153, 49153] {
            let sign = 1 - 2 * side as i32;
            let m: R = ff(|p| if p % 2 == 0 { 1 } else { sign * w(p / 2, false) });
            let k: R = ff(|p| if p % 2 == 0 { other } else { ((-sign * other) as i64 * w(p / 2, false) as i64 % QL) as i32 });
            let (mut x, mut y) = ([other; N], [0; N]);
            want(linear(-49153, 49154, &m, &k, 49153, |v| { x[128 * side..][..128].fill(v); st(&mut y, bb(&x), &c.w[0][s]); y }), "forward stage")?
        } }
        for side in 0..2 { for other in [-32770, 32770] {
            let tw = |p: usize| w(p % 128, true) * if p < 128 { 1 } else { -1 };
            let m: R = ff(|p| if side == 0 { 1 } else { tw(p) });
            let k: R = ff(|p| if side == 0 { (other as i64 * tw(p) as i64 % QL) as i32 } else { other });
            let (mut x, mut y) = ([0; N], [other; N]);
            want(linear(-32770, 32771, &m, &k, 32770, |v| { for i in 0..128 { y[2 * i + side] = v } is(&mut x, bb(&y), &c.w[1][s]); x }), "inverse stage")?
        } }
    }
    for p in 0..N { for v in [1, -1, H, -H, Q - 1, 1 - Q, 5 * 49152, -5 * 49152] {
        let unit: R = ff(|i| if i == p { v } else { 0 });
        let (mut a, mut b) = (unit, unit);
        ntt(&mut a);
        inv(&mut b);
        let odd = |i: usize| 2 * (i as u8).reverse_bits() as usize + 1;
        want((0..N).all(|i| same(a[i], (v as i64 * root[odd(i) * p % 512]).rem_euclid(QL) as i32, H + 1)), "transform")?;
        want((0..N).all(|i| same(b[i], (v as i64 * root[(512 - odd(p) * i % 512) % 512] % QL * (QL - 256)).rem_euclid(QL) as i32, 49153)), "inverse transform")?
    } }
    for v in [Q - 1, 1 - Q, H, -H, 5 * 49152, -5 * 49152] { for flip in [0, 1, 128, 170, 255] {
        let x: R = ff(|i| if (i & flip).count_ones() % 2 == 0 { v } else { -v });
        let (mut a, mut b) = (x, x);
        ntt(&mut a);
        inv(&mut b);
        want(residues(&a) == slow::values(&wide(&x)) && residues(&b) == slow::interpolate(&wide(&x)), "transform of extreme vectors")?
    } }
    Ok(())
}
fn comparison() -> Res {
    let a = stream(2, LC);
    let mut b = a.clone();
    for p in 0..LC { for x in 1..=255 { b[p] ^= x; want(!eq(bb(&a), &b), "comparison")?; b[p] ^= x } }
    want(eq(&a, &b) && !eq(&a, &b[..LC - 1]), "comparison")
}
fn encoder() -> Res {
    let unit = |i: usize| -> Mu { ff(|j| if j == i / 8 { 1 << (i % 8) } else { 0 }) };
    let seeds = (0..247).map(unit).chain([[0; 32], Gauss::seed([255; 32])]).chain((0..16).map(|n| Gauss::seed(stream(n, 32).try_into().unwrap())));
    for mu in seeds { want(encode(&mu).map(|x| x as i64)[..] == slow::encode(&mu), "encoder")? }
    for i in 0..256 { want(Gauss::canon(&unit(i)) == (i < 247) && Gauss::seed(unit(i)) == if i < 247 { unit(i) } else { [0; 32] }, "canonical seeds")? }
    Ok(())
}
fn rounding_edges() -> Res {
    for b in [BK, BU, BV] {
        let top = (1 << b) - 1;
        for y in 0..Q { for j in [0, 1, top] { for t in [0, 1, Q - 2, Q - 1] {
            want(rd(b, y, j, t) as i64 == slow::rd(b, y as i64, j as i64, t as i64), "Rd")?
        } } }
        let lift = |v: i32, t: i32| { let z = lf(b, v, t); want(z.abs() <= Q + 4096 && (z as i64).rem_euclid(QL) == slow::lf(b, v as i64, t as i64), "Lf") };
        for t in 0..Q { for v in [0, 1, top / 2, top] { lift(v, t)? } }
        for v in 0..=top { for t in [0, 1, H - 1, H, H + 1, Q - 2, Q - 1] { lift(v, t)? } }
        for k in 0..=top + 1 { for d in -1..=1 { // numerators next to each multiple of q
            let x = (QL * k as i64 + d).clamp(0, ((QL - 1) << b) + top as i64 + QL - 1);
            let y = (x >> b).min(QL - 1);
            let t = (x - (y << b)).min(QL - 1);
            want(rd(b, y as i32, (x - (y << b) - t) as i32, t as i32) as i64 == x / QL % (1 << b), "Rd at multiples of q")?
        } }
    }
    Ok(())
}
fn products(a: &R) -> bool {
    let (mut b, start) = ([0; N], [7; N]);
    linear(-H - 1, H + 1, a, &start, 49160, |v| { b.fill(v); let mut o = start; mac(&mut o, bb(a), bb(&b)); o })
}
fn product_edges() -> Res {
    want(products(&ff(|i| match i % 4 { 0 => i as i32 / 4, 1 => -(i as i32) / 4, 2 => H - i as i32 / 4, _ => i as i32 / 4 - H - 1 })), "products")
}
fn sampled<const M: usize>(w: &[u8]) -> Res { want(wide(chi::<M>(w).as_flattened()) == slow::chi(256 * M, w), "sampler") }
fn tables() -> Res {
    fn at<const M: usize>() -> Res {
        let (l, put) = (256 * M, |w: &mut [u8], i: usize, x: u32| w[4 * i..4 * i + 4].copy_from_slice(&x.to_le_bytes()));
        for shift in 0..32 { // ties with the coarse table, in every lane
            let mut w = stream(shift as u64, 4 * l + 384);
            for i in 0..l { let k = i + shift; put(&mut w, i, 2 * (C1[k / 3 % 139] as u32 + (k % 3) as u32 - 1) + (k / 5 % 2) as u32) }
            sampled::<M>(&w)?
        }
        for entry in 0..400 { for limb in 0..3 { for d in [-1i64, 0, 1] { // ties with the fine table, limb by limb, in every place of the pool
            let mut w = vec![0; 4 * l + 384];
            for j in 0..13 { put(&mut w, (59 * j + entry) % l, !1 | (j as u32 & 1)) }
            for j in 0..16 { for k in 0..3 {
                let c = C2[(entry + 37 * j) % 400][k];
                let y = if k == limb { c.wrapping_add(d) & i64::MAX } else if k > limb && d != 0 { (d < 0) as i64 * i64::MAX } else { c };
                w[4 * l + 128 * k + 8 * j..][..8].copy_from_slice(&((y as u64) << 1 | j as u64 & 1).to_le_bytes())
            } }
            if M == K || entry % 8 == 0 { sampled::<M>(&w)? }
        } } }
        for escapes in [0, 1, 10, 11, 12, 33, l] { for first in [0, l - 33] {
            let mut w = stream(escapes as u64, 4 * l + 384);
            for i in 0..escapes { put(&mut w, (first + i) % l, !1 | (i as u32 & 1)) }
            sampled::<M>(&w)?
        } }
        Ok(())
    }
    at::<K>()?;
    at::<L>()
}
fn decoder() -> Res {
    for n in 0..3000 {
        let m = [1, 2, 3, 4, 5, 7, 64, 2 * Q][n % 8];
        let x: R = slow::unpack(&stream(n as u64, 1024), 32).iter().map(|v| (v % m as i64) as i32 - m / 2).collect::<Vec<_>>().try_into().unwrap();
        want(decode(&x) == slow::decode(&wide(&x)), "decoder")?
    }
    for p in 0..N { for v in [Q, -Q] { for small in [0, 1, -1, -v] { // one weak or wrong place
        let x: R = ff(|i| if i == p { small } else { v });
        want(decode(&x) == slow::decode(&wide(&x)), "decoder, one place")?
    } } }
    Ok(())
}
fn wiring() -> Res {
    for n in 0..4u64 {
        let x = stream(100 + n, 144);
        let (sd, d, sg, ad): (_, D, _, _) = (&x[..32], x[32..48].try_into().unwrap(), &x[48..80], &x[80..112]);
        let (mu, k) = (Gauss::seed(x[112..].try_into().unwrap()), Gauss::key(&dg(sd)));
        want(residues(Gauss::secret(&k).as_flattened()) == slow::key(sd).iter().map(|v| v.rem_euclid(QL)).collect::<Vec<_>>(), "Key")?;
        let ek = Gauss::addr(&k, &d, &dg(sg));
        want(ek == slow::addr(sd, &d, sg), "Addr")?;
        let c = Gauss::enc(&d, &dg(sg), &ek, &mu, &dg(ad));
        want(c == slow::enc(&d, sg, &ek, &mu, ad) && <Gauss as Dk>::core(&d, &dg(sg), &ek, &mu, &dg(ad)) == c[..LC], "Enc")?;
        let edge = vec![[0, 255][n as usize % 2]; EK];
        want(Gauss::enc(&d, &dg(sg), &edge, &mu, &dg(ad)) == slow::enc(&d, sg, &edge, &mu, ad), "Enc to an extreme key")?;
        want(Gauss::lab(&mu, &c, &dg(ad)) == d && Gauss::dec(&k, &|_| dg(sg), &c, &dg(ad)) == (true, d, mu), "Dec")?;
        let mut odd = mu;
        odd[30 + n as usize % 2] |= 128;
        want(Gauss::enc(&d, &dg(sg), &ek, &odd, &dg(ad)).is_empty(), "Enc refuses")?;
        let filler = Gauss::fill(&dg(ad));
        let mut h = tiny_keccak::CShake::v256(b"", b"pq shielded zsol/F/fill.bytes");
        let mut bytes = vec![0; CT];
        h.update(ad);
        h.finalize(&mut bytes);
        want(filler == bytes, "Fill")?;
        for bad in [filler, vec![0; CT], vec![255; CT]] {
            want(wide(&Gauss::phase(&k, &bad)) == slow::phase(sd, &bad), "phase")?;
            want(Gauss::inner(&k, &|_| dg(sg), &bad, &dg(ad)) == slow::dec(sd, sg, &bad, ad), "Dec's inner values")?;
            want(Gauss::dec(&k, &|_| dg(sg), &bad, &dg(ad)) == (false, [0; 16], [0; 32]), "Dec zeroes")?
        }
        for p in [0, 1, 32 * BU - 1, 32 * BU, LU - 1, LU, LU + 1, LC - 2, LC - 1, LC, CT - 1] { for bit in [1, 128] {
            let mut bad = c.clone();
            bad[p] ^= bit;
            want(!Gauss::dec(&k, &|_| dg(sg), &bad, &dg(ad)).0, "Dec on a flipped bit")?
        } }
        want(!Gauss::dec(&k, &|_| dg(ad), &c, &dg(ad)).0 && !Gauss::dec(&k, &|_| dg(sg), &c, &dg(sg)).0, "Dec under another tag or label")?
    }
    let (sd, k) = ([1; 32], Gauss::key(&dg(&[1; 32])));
    let (mut seen, mut c) = ([false; 4], [0; CT]);
    for n in 0u64..4000 { // ciphertexts whose phase reaches h, -h and their neighbours
        c[..8].copy_from_slice(&n.to_le_bytes());
        let z = Gauss::phase(&k, &c);
        want(z.iter().all(|v| v.abs() <= H), "range of the phase")?;
        want(Gauss::raw(&k, &c, &Z) == decode(&z.map(|v| 65537 - 4 * v.abs())), "soft values")?;
        for (i, v) in [H, -H, H - 1, 1 - H].iter().enumerate() { if !seen[i] && z.contains(v) { seen[i] = true; want(wide(&z) == slow::phase(&sd, &c), "phase at its ends")? } }
    }
    want(seen == [true; 4], "phase at its ends")
}
fn known_bulk() -> Res {
    let (mut h, mut out) = (tiny_keccak::Sha3::v256(), [0; 32]);
    for n in 0..256 { // an error on v changes about one ciphertext in ten
        let x = [n, 0, 0, 0];
        let (d, mu): (D, Mu) = (by(&x)[..16].try_into().unwrap(), by(&x));
        let ek = Gauss::addr(&Gauss::key(&x), &d, &x);
        h.update(&ek);
        h.update(&Gauss::enc(&d, &x, &ek, &mu, &x))
    }
    h.finalize(&mut out);
    want(out[..] == unhex(KNOWN[1]), "bulk.256")
}

// ---- the slower forms
fn every_rd() -> Res {
    fn at<const B: usize>() -> bool {
        // numerator 2^B y + s: all s below 2^B for each y, and at the last y every s up to 2^B + q - 2
        let low = in_parallel(Q as usize, |y| { let mut ok = true; for j in 0..1 << B { ok &= rd(B, y as i32, j, bb(0)) as u32 == (((y as u32) << B) + j as u32) / Q as u32 } ok });
        low && (0..(1 << B) + Q - 1).all(|s| { let t = s.min(Q - 1); rd(B, Q - 1, s - t, t) as i64 == slow::rd(B, QL - 1, s as i64, 0) })
    }
    want(at::<BK>() && at::<BU>() && at::<BV>(), "every numerator of Rd")
}
fn every_lf() -> Res {
    fn at<const B: usize>() -> bool {
        in_parallel(1 << B, |v| { let mut ok = true; for t in 0..Q { ok &= lf(B, bb(v as i32), t) as i64 == (QL * v as i64 - t as i64 + 32768).div_euclid(1 << B) } ok })
    }
    want(at::<BK>() && at::<BU>() && at::<BV>(), "every input of Lf")
}
fn every_product() -> Res { want(in_parallel(257, |g| products(&ff(|i| (256 * g as i32 + i as i32 - H - 1).min(H)))), "every product") }
fn every_flip() -> Res {
    let (k, d, mu) = (Gauss::key(&[1; 4]), [2; 16], Gauss::seed([3; 32]));
    let c = Gauss::enc(&d, &Z, &Gauss::addr(&k, &d, &Z), &mu, &Z);
    want(in_parallel(8 * CT, |i| { let mut bad = c.clone(); bad[i / 8] ^= 1 << (i % 8); Gauss::dec(&k, &|_| Z, &bad, &Z) == (false, [0; 16], [0; 32]) }), "every flipped bit")
}
fn every_sampler_word() -> Res {
    const M: usize = 1024;
    let pool = stream(3, 384);
    want(in_parallel(1 << 12, |part| {
        let mut w = [vec![0; 4 * M], pool.clone()].concat();
        (0..1u32 << 10).all(|run| {
            let first = (part as u32) << 20 | run << 10;
            for i in 0..M { w[4 * i..4 * i + 4].copy_from_slice(&(first + i as u32).to_le_bytes()) }
            let got = chi::<4>(&w);
            let count = |x: u32| C1.partition_point(|c| *c as u32 <= x >> 1) as i32;
            let m = count(first);
            if m == count(first + M as u32 - 1) { got.as_flattened().chunks(2).all(|p| p == [m, -m]) } else { wide(got.as_flattened()) == slow::chi(M, &w) }
        })
    }), "every word of the sampler")
}
