//! The prover.
use crate::block::*; use crate::circuit::*; use crate::fast::{F8, W8}; use crate::field::*; use crate::hash::*; use crate::pcs::*; use crate::verify::*;
use crate::product::{balanced, dummy, gate_fold, gate_fold_msg, gate_msg, gatew, top_msg, wpad, RowTable, NPAD};
use crate::tuned::{lanes as lanes_on, rows::Rows, vector};
use rayon::prelude::*;
use crate::arch::*; use std::sync::OnceLock; use std::time::Instant;
pub struct Ch<'a> { pub c: Cx, pub tr: Tr, pub p: Vec<u64>, pub replay: &'a [u64], pub cheat: (u8, F), pub mark: F, /** nonces are counted from here */ pub nonce0: u64 }
/// values on 0..2^m of the polynomial vanishing on n points spread evenly over the strata (tests)
fn vanish(sh: &Shape, m: usize, n: usize) -> Vec<u64> { let v = sh.lv.last().unwrap(); (0..1 << m).map(|x| (0..n).fold(1, |s, i| kmul(s, omega_fast(x ^ ((i % v.t << v.d) + (i / v.t * 11 + 5) % (1 << v.d)) as u64)))).collect() }
#[doc(hidden)]
/// Test hooks: explicit masks, challenges replayed from another proof, and internals.
#[derive(Default)] pub struct Dbg { pub nonce0: u64, pub flip: Option<u64>, /** 1: false g; 2: final vector meeting the given claim; 3: and g2 meeting the check at zeta */ pub cheat: (u8, F), pub mark: F, pub tape: Vec<u64>, pub rnd: Option<(Vec<u64>, Vec<F>)>, pub replay: Vec<u64>, pub pads: Vec<(usize, usize, F)>, pub s_off: usize, pub mw: Vec<F>, pub comb: Vec<F>, pub astar: F, pub inner: F, pub l3: F,
    pub f: Vec<F>, pub xs: Vec<u64>, pub cols: Vec<Vec<u64>>, pub open0: (usize, usize),
    /** (offset in the proof, W-pad, weight) */ pub wpads: Vec<(usize, usize, F)>, /** prove even if a product row fails */ pub force: bool,
    /** send a gate value that meets the claim of X1 */ pub fit_gates: bool, /** see Cx::dropped */ pub dropped: u8, /** take tape and rnd as they are */ pub plain: bool,
    /** further weights on the first positions, from the slot coefficients and the tables of the glue rows and of the code's rows; the witness must be zero there */ pub weights: Option<fn(&[F], &[F], &[F]) -> Vec<F>> }
impl Ch<'_> { pub fn words(&mut self, w: &[u64]) { let o = self.p.len(); self.p.extend(w); self.tr.fresh(&mut self.c, self.replay.get(o..o + w.len()).unwrap_or(w)); }
    pub fn send(&mut self, e: &[F]) -> F { self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>()); self.tr.chal().v } }
pub struct Skip { ix: Vec<[u8; 16]>, gp: [u64; 8], lag: [u64; 64], co: [u8; 64], inv: Vec<[u64; 64]>, pub fb: Vec<[F; 64]> }
pub fn skip() -> &'static Skip { static S: OnceLock<Skip> = OnceLock::new(); S.get_or_init(|| {
    let pw = |g: u64| { let mut p = [1u64; 9]; for i in 1..9 { p[i] = kmul(p[i - 1], g); } p };
    let gp = (2..256).map(|x| pw(omega(x))).find(|p| p[8] ^ p[4] ^ p[3] ^ p[1] ^ 1 == 0).unwrap();
    let co: std::collections::HashMap<u64, u8> = (0..256usize).map(|v| ((0..8).fold(0, |s, p| if v >> p & 1 == 1 { s ^ gp[p] } else { s }), v as u8)).collect();
    let lag: [u64; 64] = std::array::from_fn(|i| kinv(omega(64 + i as u64)));
    let ix = (0..512).map(|o| std::array::from_fn(|g| (16 * g + (0..4).fold(0, |s, u| s | ((co[&lag[(o / 8) ^ (4 * g + u)]] >> (o % 8) & 1) as usize) << u)) as u8)).collect();
    let inv = (0..64).map(|z| { let w = omega(64 + z); let mut q = [0u64; 64]; q[63] = 1; for k in (1..64).rev() { q[k - 1] = kmul(w, q[k]) ^ [1, 4, 16].contains(&k) as u64; } q }).collect();
    let fb = (0..192).map(|i| { let mut e = F::ZERO; e.0[i / 64] = 1 << (i % 64); let mut o = [e; 64]; for j in 1..64 { o[j] = o[j - 1].sq(); } o }).collect();
    Skip { ix, gp: gp[..8].try_into().unwrap(), lag, co: lag.map(|x| co[&x]), inv, fb } }) }
unsafe fn extend(t: &[V; 64], out: &mut [V]) { let mut tb = [_mm512_setzero_si512(); 256];
    for g in 0..16 { for v in 1..16usize { tb[16 * g + v] = _mm512_xor_si512(tb[16 * g + (v & (v - 1))], t[4 * g + v.trailing_zeros() as usize]); } }
    for (o, ix) in out.iter_mut().zip(&skip().ix) { let l = |i: usize| tb[ix[i] as usize]; let x = |a, b, c| _mm512_ternarylogic_epi64::<0x96>(a, b, c);
        *o = _mm512_xor_si512(x(x(l(0), l(1), l(2)), x(l(3), l(4), l(5)), x(l(6), l(7), l(8))), x(x(l(9), l(10), l(11)), x(l(12), l(13), l(14)), l(15))); } }
#[inline(always)] unsafe fn lanes(v: V, e: &[F; 8], acc: &mut Wide) { let w: [u64; 8] = std::mem::transmute(v); let mut s = *acc; for l in 0..8 { s.acc(e[l].widek(w[l])); } *acc = s; }
fn wsum(mut a: Vec<Wide>, b: Vec<Wide>) -> Vec<Wide> { for (x, y) in a.iter_mut().zip(b) { x.acc(y); } a }
fn fsum(mut a: Vec<F>, b: Vec<F>) -> Vec<F> { for (x, y) in a.iter_mut().zip(b) { *x += y; } a }
pub fn fold1(v: &[F], x: F) -> Vec<F> { if v.len() >= 32 && v.len() % 16 == 0 && lanes_on() { return vector::fold(v, x); } v.par_chunks(2).with_min_len(2048).map(|p| if p.len() == 2 { p[0] + x * (p[0] + p[1]) } else { p[0] + x * p[0] }).collect() }
/// (sum a0 b0, sum da db) over pairs
pub fn sc_msg(a: &[F], b: &[F]) -> [F; 2] { if a.len() >= 32 && a.len() % 16 == 0 && a.len() == b.len() && lanes_on() { return vector::message(a, b); } if a.len() == 1 || b.len() == 1 { let d = |v: &[F]| v[0] + *v.get(1).unwrap_or(&F::ZERO); return [a[0] * b[0], d(a) * d(b)]; }
    let r = a.par_chunks(4096).zip(b.par_chunks(4096)).map(|(a, b)| { let (mut s, mut t) = (Wide::zero(), Wide::zero());
    for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) { s.acc(p[0].wide(&q[0])); t.acc((p[0] + p[1]).wide(&(q[0] + q[1]))); } vec![s, t] }).reduce(|| vec![Wide::zero(); 2], wsum); [r[0].red(), r[1].red()] }
pub type T3 = [F; 3];
#[inline(always)] pub fn pair(p: &[T3]) -> (F, F) { let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] }; (p[0][0] * p[0][1] + p[0][2], (p[0][0] + q[0]) * (p[0][1] + q[1])) }
pub fn fold3(v: &[T3], x: F) -> Vec<T3> { v.par_chunks(2).with_min_len(1024).map(|p| { let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] }; std::array::from_fn(|i| p[0][i] + x * (p[0][i] + q[i])) }).collect() }
/// sum_blk wt[blk] * bit(blk, j, i), index i*256+j
fn bit_sum(w: &[u64], st: usize, wt: &[F], n: usize) -> Vec<F> {
    #[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))] if crate::tuned::on() { return crate::tuned::linear::bit_sum(w, st, wt, n); }
    (0..(n + 63) / 64).into_par_iter().fold(|| vec![F::ZERO; 1 << 14], |mut o, g| unsafe { let lm = LinMap::new(&wt[64 * g..64 * g + 64]);
        for j in (0..st).step_by(8) { let mut t: [V; 64] = std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((64 * g + u) * st + j) as *const _)); transpose64(&mut t);
            for i in 0..64 { let x: [u64; 8] = std::mem::transmute(t[i]); for l in 0..8 { o[i * 256 + j + l] += lm.word(0, x[l]); } } } o }).reduce_with(fsum).unwrap() }

pub fn prove(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool) -> Option<Vec<u64>> { checked(ci, key, wit, seed, log, Dbg::default()) }
/// Words of true randomness one proof consumes.
pub fn tape_len(sh: &Shape) -> usize { (8 * sh.lv[0].t << sh.lv[0].d) + 128 + sh.zb() * sh.stride() + (3 << sh.m(0)) }
/// Prover whose coins all come from a one-time tape XORed with the seeded stream:
/// statistical hiding if the tape is uniform and used once, hiding as in prove otherwise.
pub fn prove_tape(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, mut tape: Vec<u64>) -> Option<Vec<u64>> { let sh = &ci.sh; assert!(sh.zk && sh.ns > 0 && tape.len() == tape_len(sh));
    let g = tape.split_off(tape.len() - (3 << sh.m(0))); let z = tape.split_off(tape.len() - sh.zb() * sh.stride());
    checked(ci, key, wit, seed, false, Dbg { tape, rnd: Some((z, g.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect())), ..Default::default() }) }
fn checked(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool, mut dbg: Dbg) -> Option<Vec<u64>> {
    // a proof of an invalid witness leaks the violated constraint: refuse it, and check a hiding proof before release
    if !wit.ok { return None; } let mut os = [0u8; 32]; if ci.sh.zk && !crate::os::random(&mut os) { return None; }
    let seed = &h3(tweak(ci.sh.coin_tag(), 3, 0, ci.sh.sid()), seed, &std::array::from_fn(|i| u64::from_le_bytes(os[8 * i..8 * i + 8].try_into().unwrap())), &ci.vk); let x = wit.x; let p = prove_dbg(ci, key, wit, seed, log, &mut dbg)?;
    if ci.sh.zk { let mut c = Cx::native(); let (k, x) = (c.cd(key), std::array::from_fn(|i| c.ck(x[i + 1]))); verify_in(&mut c, ci, k, &x, &p); if !c.ok { return None; } } Some(p) }
/// Digest of the prover's source: two builds that could pick different nonces never share masks under a repeated seed.
pub fn src_id() -> &'static Dg { static S: OnceLock<Dg> = OnceLock::new(); S.get_or_init(|| khb(&khb(cls(1023), crate::tuned::SOURCES.as_bytes()), concat!(include_str!("prove.rs"), include_str!("pcs.rs"), include_str!("hash.rs"), include_str!("verify.rs"), include_str!("circuit.rs"), include_str!("block.rs"), include_str!("../../../blake3-proof/prover/src/field.rs"), include_str!("fast.rs"), include_str!("wide.rs"), include_str!("keyed.rs"), include_str!("sponge.rs"), include_str!("../c/wide.c"), include_str!("../../../blake3-proof/prover/src/region.rs"), include_str!("../../../blake3-proof/prover/src/lane.rs"), include_str!("../../../blake3-proof/prover/src/product.rs"), include_str!("../../../blake3-proof/prover/src/product_rows.rs")).as_bytes())) }
/// The transcript of a proof; public word 6 is its recursion level or rank.
pub fn oracle(ci: &Circuit, key: &Dg, rank: u64) -> (Cx, Tr) { assert!(rank < ci.kdf.ranks()); let mut c = Cx::native(); let (k, r) = (c.cd(key), c.ck(rank)); let tr = Tr::of(&mut c, ci, k, &r); (c, tr) }
/// Prover with test hooks. It reads no fresh randomness and checks neither the witness nor the proof: a caller that releases the proof does all three.
pub fn prove_dbg(ci: &Circuit, key: &Dg, mut wit: Witness, seed: &Dg, log: bool, dbg: &mut Dbg) -> Option<Vec<u64>> { crate::tuned::on(); if ci.sh.wide() { return crate::wide::prove_wide(ci, key, wit, std::env::var("WLOG").is_ok(), dbg); }
    let sh = &ci.sh; let (nb, ng, ln, k0, lo, zk, st, zb) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk, sh.stride(), sh.zb());
    let mut t0 = Instant::now(); let mut lap = |s: &str| { crate::tuned::lap(s, t0.elapsed().as_secs_f64() * 1e3); if log { eprint!("{} {:.1} | ", s, t0.elapsed().as_secs_f64() * 1e3); } t0 = Instant::now(); };
    let rg = ci.reg.as_ref().map_or(0..0, |r| r.base..r.base + r.nblk); let (rab, mut per) = (std::mem::take(&mut wit.rab), vec![]);
    let sk = skip(); let n8 = (wit.used + 7) / 8; let m0 = sh.m(0); assert!(!zk || sh.lv[0].t <= 64);
    // bind the coins to key, statement and witness, so that a repeated seed cannot reuse masks on different data
    let tag = sh.coin_tag(); let mut sd = h3(tweak(tag, 2, 0, 0), seed, key, &[0x243f6a8885a308d3, 0, 0, 0]); if zk && !dbg.plain { sd = h3(tweak(tag, 2, 3, 0), &sd, src_id(), &[0; 4]); for (i, c) in sh.encode().chunks(8).enumerate() { sd = h(tweak(tag, 2, 2, i as u64), &sd, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))); } let mut h = blake3::Hasher::new_keyed(by(&sd).try_into().unwrap()); let mut buf = Vec::with_capacity(wit.used * (st - 160)); for (i, b) in wit.w.chunks(st).take(wit.used).enumerate() { buf.extend_from_slice(&b[if rg.contains(&i) { 0 } else { sh.io() & !7 }..]); } sd = if sh.keyed() { crate::keyed::cascade(&sd, &buf) } else { unsafe { std::mem::transmute(*h.update(by(&buf)).finalize().as_bytes()) } }; } let seed = &sd;
    if !dbg.tape.is_empty() && !dbg.plain { let (z, g) = dbg.rnd.as_mut().unwrap(); let n = tape_len(sh); for (a, b) in dbg.tape.iter_mut().chain(z).chain(g.iter_mut().flat_map(|e| &mut e.0)).zip(sh.coins(seed, 3, n)) { *a ^= b; } }
    let mut zc = if crate::tuned::on() { crate::tuned::Zero::trace(sh.block, &mut wit.w, st, wit.used, zb, &rg, &rab) } else { None };
    let mut ab = vec![0u64; if zc.is_some() { 0 } else { n8 * 2 * RW * 8 }];
    wit.w.par_chunks_mut(8 * st).zip(ab.par_chunks_mut(2 * RW * 8)).enumerate().for_each(|(g, (w, o))| { let (mut a, mut b) = ([0; RW], [0; RW]);
        for l in 0..8 { if rg.contains(&(8 * g + l)) { for j in 0..RW { (o[8 * j + l], o[8 * (RW + j) + l]) = rab[(8 * g + l - rg.start) * RW + j]; } } else if 8 * g + l >= zb { (sh.block.trace)(&mut w[l * st..(l + 1) * st], &mut a, &mut b); for j in 0..RW { o[8 * j + l] = a[j]; o[8 * (RW + j) + l] = b[j]; } } } });
    if let Some(f) = dbg.flip { wit.w[f as usize / 64] ^= 1 << (f % 64); }
    let mut g: Vec<F> = vec![];
    if zk { let r; (r, g) = (if dbg.plain { dbg.rnd.take() } else { dbg.rnd.clone() }).unwrap_or_else(|| (sh.coins(seed, 0, zb * st), sh.coins(seed, 1, 3 << m0).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()));
        for e in g[sh.dim(0)..].iter_mut() { *e = F::ZERO; }
        for b in 0..zb { for j in 0..sh.words() { wit.w[b * st + j] = r[b * st + j]; } } }
    let (c, tr) = oracle(ci, key, wit.x[6]); let mut f0 = fmt(sh, 0); f0.mk = Some(tr.keys()[0]); let np = (sh.dim(0) + 63 & !63).max(256).min(1 << m0); let mut msg = zeroed::<u64>(f0.w * np + 8); msg[f0.w * np..].fill(0);
    msg[..f0.w * np].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| { let s = (p >> lo) * st + (p & ((1 << lo) - 1));
        for r in 0..sh.rows { o[r] = wit.w[s + (r << lo)]; } if zk { o[sh.rows..].copy_from_slice(&g[p].0); } });
    let tape = &dbg.tape[..]; let mut ha = if tape.is_empty() { sh.coins(seed, 2, sh.nkey()) } else { tape[tape.len() - 128..][..sh.nkey()].to_vec() }; ha.resize(f0.w + 8, 0); lap("trace");
    let cm = commit(&msg[..f0.w * sh.dim(0) + 8], f0, m0, sh.lv[0].d, sh.lv[0].t, &ha, seed, tape); lap("commit0");
    let mut ch = Ch { tr, c, p: vec![], replay: &dbg.replay, cheat: dbg.cheat, mark: F::ZERO, nonce0: dbg.nonce0 };
    ch.tr.fresh(&mut ch.c, &wit.x); ch.words(&[&cm.root[..], &ha[..sh.nkey()]].concat());
    macro_rules! mark { ($p:expr, $c:expr) => { let o = ch.p.len(); dbg.pads.extend($p.iter().enumerate().map(|(i, &p)| (o + 3 * i, p, $c))); } }
    let mut pp = PadPos(P_STAR); let mut bw = vec![F::ZERO; 256]; let pad = |p: usize| if zk { g[p] } else { F::ZERO };
    let mut nx = || if zk { pp.next() } else { 0 };
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect(); let mut p = ch.tr.chal().v;
    // product lane, rounds X1 to X3; ww holds the weights of the W-pads
    let xl = ci.reg.as_ref().and_then(|g| g.x.as_ref()); let wp = |i: usize| if zk { let (q, p) = wpad(i); F([0, 1, 2].map(|k| msg[p * f0.w + q + k])) } else { F::ZERO };
    let (mut ww, mut gt, mut xq, mut xe, mut x1) = (vec![F::ZERO; NPAD], None, vec![], 0, vec![]);
    let gates = |t: &RowTable<9>, k: F, x: &[F]| t.msg(x, |t, e| gate_msg(t, 2, 1, &[k], e), |t, e| gate_msg(t, 2, 1, &[k], e));
    macro_rules! wsend { ($h:expr, $r:expr) => {{ let (h, n, o) = ($h, ww.len(), ch.p.len()); dbg.wpads.extend((0..h.len()).map(|i| (o + 3 * i, n + i, F::ONE)));
        let x = ch.send(&h.iter().enumerate().map(|(i, h)| *h + wp(n + i)).collect::<Vec<_>>()); let mut y = x; for _ in 0..h.len() { ww.push($r + y); y = y * x; } x }} }
    if let Some(xl) = xl { let rg = ci.reg.as_ref().unwrap(); xe = xl.e();
        let (mut g8, values) = xl.fill_gates(|i| { let p = rg.pos[i as usize] as usize; wit.w[(p >> 8) * st + (p & 255)] }, &(0..NPAD).map(wp).collect::<Vec<_>>()); lap("xfill");
        if !dbg.force && !balanced(&values) { return None; } let (mut t, rho): (_, Vec<F>) = (RowTable::new(xe, values.len(), |i| &values[i]), (0..xe).map(|b| p.frob(b)).collect()); drop(values);
        let mut c1 = F::ZERO; for b in 0..xe { let h = t.msg(&rho[b + 1..], top_msg, top_msg); let x = wsend!(h.clone(), rho[b]); c1 += dot(&h, &ww[ww.len() - 5..]); t.fold(x); x1.push(x); }
        let mut v = t.first(); if dbg.fit_gates { v[0] = (c1 + v[1] * v[3] * v[5] * v[7] * v[9]) * (v[2] * v[4] * v[6] * v[8]).inv(); }
        let (o, er) = (ch.p.len(), eq_table(&x1, F::ONE)); dbg.wpads.extend((0..10).map(|i| (o + 3 * i, i, er[dummy(i).0]))); if er[0].is_zero() || er[1].is_zero() { return None; }
        let ga = ch.send(&v); let gr: Vec<F> = (0..5).map(|b| ga.frob(b)).collect(); for u in ww.iter_mut() { *u = if dbg.dropped == 1 { F::ZERO } else { *u * gr[4] }; } lap("x1");
        let e8 = crate::product::F8::pack(&er);
        for b in 0..4 { let mut w = if b < 3 { eq_table(&gr[b + 1..3], F::ONE + gr[3]) } else { vec![F::ONE] }; if b == 0 { w.push(gr[3]); }
            let x = wsend!(if b == 0 { gate_msg(&g8, 10, 1, &w, &e8) } else { gate_fold_msg(&mut g8, 1 << (b - 1), xq[b - 1], &w, &e8) }, gr[b]); xq.push(x); }
        gate_fold(&mut g8, 8, xq[3]); let mut t = RowTable::new(xe, g8.len() / 10, |i| &g8[10 * i]);
        for b in 0..xe.saturating_sub(ng) { let x = wsend!(gates(&t, F::ONE, &x1[b + 1..]), x1[b]); t.fold(x); xq.push(x); } gt = Some(t);
        p = *xq.last().unwrap(); r.extend(&x1[xq.len() - 4..]); lap("x3"); }
    while r.len() < ng + 6 { r.push(p); p = p.sq(); }
    let mut mu = vec![F::ONE, p]; for l in 1..=ln + 1 { mu.push(mu[l] * p); } let mx = mu.pop().filter(|_| dbg.dropped != 2).unwrap_or(F::ZERO); for u in ww.iter_mut() { *u = *u * mx; }
    let mut eh = vector::eq(&r[6..], F::ONE);
    // univariate skip
    let acc = ab.par_chunks(2 * RW * 8).enumerate().fold(|| (vec![Wide::zero(); 576], vec![unsafe { _mm512_setzero_si512() }; 1024]), |(mut acc, mut ex), (gi, o)| unsafe {
        if 8 * gi + 7 >= zb { for q in 0..3 { let e: [F; 8] = std::array::from_fn(|l| eh[q + 4 * (8 * gi + l)]);
            let ld = |s: usize| { let mut t: [V; 64] = std::array::from_fn(|j| _mm512_loadu_si512(o.as_ptr().add(8 * (s + 64 * q + j)) as *const _)); transpose64(&mut t); t };
            let (ta, tb) = (ld(0), ld(RW)); for i in 0..64 { lanes(_mm512_and_si512(ta[i], tb[i]), &e, &mut acc[512 + i]); }
            let (ea, eb) = ex.split_at_mut(512); extend(&ta, ea); extend(&tb, eb);
            for z in 0..64 { let mut pl = [_mm512_setzero_si512(); 15];
                for i in 0..8 { for j in 0..8 { pl[i + j] = _mm512_ternarylogic_epi64::<0x78>(pl[i + j], ea[8 * z + i], eb[8 * z + j]); } }
                for k in (8..15).rev() { for d in [4, 5, 7, 8] { pl[k - d] = _mm512_xor_si512(pl[k - d], pl[k]); } }
                for i in 0..8 { lanes(pl[i], &e, &mut acc[8 * z + i]); } } } } (acc, ex) }).map(|x| x.0).reduce_with(wsum).unwrap_or_default();
    let kap = |b: usize| (b..6).fold(1, |s, i| kmul(s, 1 ^ fixed_r(i)));
    let av: Vec<F> = acc.iter().map(|w| w.red()).collect();
    let rv: Vec<F> = if let Some(zc) = &mut zc { let (p, c) = zc.skip(&eh, &sk.gp, |i| sk.co[i]); (0..64).map(|z| { let mut s = Wide::zero(); for i in 0..64 { s.acc(c[i].widek(sk.lag[z ^ i])); } (s.red() + p[z]).mulk(kap(0)) }).collect() } else { (0..64).map(|z| { let mut s = Wide::zero(); for p in 0..8 { s.acc(av[8 * z + p].widek(sk.gp[p])); } for i in 0..64 { s.acc(av[512 + i].widek(sk.lag[z ^ i])); } s.red().mulk(kap(0)) }).collect() };
    let rc: Vec<F> = (0..63).map(|k| { let mut s = Wide::zero(); for z in 0..64 { s.acc(rv[z].widek(sk.inv[z][k])); } s.red() }).collect();
    mark!((P_SKIP..P_SKIP + 63).collect::<Vec<_>>(), F::ONE); let z = ch.send(&(0..63).map(|k| rc[k] + pad(P_SKIP + k)).collect::<Vec<_>>()); let s6 = z + z.frob(2) + z.frob(4) + z.frob(6);
    if s6.is_zero() { return None; } let mut claim = F::ZERO; let mut p = s6; for k in 0..63 { claim += p * rc[k]; bw[P_SKIP + k] = p; p = p * z; }
    lap("skip");
    let lz = lagrange(z); let lm = LinMap::new(&lz);
    // in the first six rounds each fold is fused with the next message
    let gmsg = |c: &[T3], b: usize, e: &F, s: &mut Vec<Wide>| { let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
        for (i, p) in c.chunks_exact(2).enumerate() { let (u, w) = pair(p); let k = 1u64 << (i << (b + 1)); s0.acc(u.widek(k)); s2.acc(w.widek(k)); } s[0].acc(s0.red().wide(e)); s[1].acc(s2.red().wide(e)); };
    if let Some(zc) = &mut zc { zc.start(&lz, &eh, &wit.ab[ln]); }
    let mut v: Vec<T3> = zeroed(ab.len() / 2);
    let mut nxt = v.par_chunks_mut(64).with_min_len(24).enumerate().fold(|| vec![Wide::zero(); 2], |mut s, (gi, c)| { let o = (gi / 24) * 2 * RW * 8 + 512 * (gi % 3) + gi / 3 % 8;
        for (j, e) in c.iter_mut().enumerate() { let (a, b) = (ab[o + 8 * j], ab[o + 8 * (j + RW)]); *e = [lm.word(0, a), lm.word(0, b), lm.word(0, a & b)]; } gmsg(c, 0, &eh[gi % 3 + 4 * (gi / 3)], &mut s); s }).reduce_with(wsum).unwrap_or_default();
    drop(ab); lap("fold");
    let dw: Vec<u64> = (0..8).map(dot_w).collect(); let mut dl: Vec<T3> = wit.ab[ln][..if zc.is_some() { 0 } else { wit.ab[ln].len() }].par_chunks(8).flat_map_iter(|g| { let s = g.iter().fold(F::ZERO, |s, x| s + x.0 * x.1).mulk(dw[0]); let dw = &dw;
        g.iter().enumerate().map(move |(i, x)| [x.0.mulk(dw[i]), x.1, if i == 0 { s } else { F::ZERO }]) }).collect();
    let mut xz = vec![]; let mut cols: Vec<Vec<T3>> = vec![];
    for b in 0..nb + 8 { let hh;
        if let (Some(zc), true) = (&zc, b < 6) { let [m, d] = zc.message(b); hh = [0, 1].map(|i| (m[i] + mu[ln + 1] * d[i]).mulk(kap(b + 1))); }
        else if b < 6 { let g = if b < 3 { vec![Wide::zero(); 2] } else { dl.par_chunks(64 >> b).with_min_len(256).zip(&eh).fold(|| vec![Wide::zero(); 2], |mut s, (c, e)| { gmsg(c, b, e, &mut s); s }).reduce(|| vec![Wide::zero(); 2], wsum) };
            hh = [0, 1].map(|i| (nxt[i].red() + mu[ln + 1] * g[i].red()).mulk(kap(b + 1))); }
        else { if b == 6 { if let Some(zc) = zc.take() { (v, dl) = zc.finish(8 * n8); } cols.push(v.chunks(3).flat_map(|c| [c[0], c[1], c[2], [F::ZERO; 3]]).collect());
                for l in 0..=ln { let mut u: Vec<T3> = if l == ln { std::mem::take(&mut dl) } else { wit.ab[l].par_iter().map(|&(a, b)| [a, b, a * b]).collect() }; if u.is_empty() { u.push([F::ZERO; 3]); } cols.push(u); } }
            if b == 8 && !rg.is_empty() { per = cols[0].clone(); } eh = eh.chunks(2).map(|p| p[0] + p[1]).collect(); let mut h = [F::ZERO; 2];
            for (c, m) in cols.iter().zip(&mu) { let s = c.par_chunks(2).with_min_len(1024).zip(&eh).fold(|| vec![Wide::zero(); 2], |mut s, (p, e)| { let (u, w) = pair(p); s[0].acc(u.wide(e)); s[1].acc(w.wide(e)); s }).reduce(|| vec![Wide::zero(); 2], wsum);
                h[0] += *m * s[0].red(); h[1] += *m * s[1].red(); } hh = h; }
        if r[b].is_zero() { return None; }
        let h1 = (claim + hh[0]) * r[b].inv() + hh[1]; let (p1, p2) = (nx(), nx()); mark!([p1, p2], F::ONE);
        let (mut ms, merged) = (vec![h1 + pad(p1), hh[1] + pad(p2)], b >= 6 && xe > 0 && xq.len() < xe + 4);
        if merged { let h = gates(gt.as_ref().unwrap(), mx, &x1[xq.len() - 3..]); ms[0] += h[0]; ms[1] += h[1];
            let (n, o) = (ww.len(), ch.p.len()); for k in 2..8 { dbg.wpads.push((o + 3 * k, n + k - 2, F::ONE)); ms.push(h[k] + wp(n + k - 2)); } }
        let x = ch.send(&ms); if merged { let mut y = x * x; for _ in 2..8 { y = y * x; ww.push(r[b] + y); } gt.as_mut().unwrap().fold(x); xq.push(x); }
        bw[p1] = r[b] + x; bw[p2] = r[b] + x * x; claim = hh[0] + x * (h1 + x * hh[1]); xz.push(x);
        if let Some(zc) = &mut zc { zc.fold(b, x); } else if b < 6 { let mut u: Vec<T3> = zeroed(v.len() / 2);
            nxt = u.par_chunks_mut(32 >> b).zip(v.par_chunks(64 >> b)).with_min_len(64).enumerate().fold(|| vec![Wide::zero(); 2], |mut s, (gi, (o, c))| {
                for (e, p) in o.iter_mut().zip(c.chunks_exact(2)) { *e = std::array::from_fn(|i| p[0][i] + x * (p[0][i] + p[1][i])); } if b < 5 { gmsg(o, b + 1, &eh[gi % 3 + 4 * (gi / 3)], &mut s); } s }).reduce_with(wsum).unwrap();
            v = u; if b >= 3 { dl = fold3(&dl, x); } } else { for c in cols.iter_mut() { *c = fold3(c, x); } } }
    lap("zero");
    let mut ev: Vec<F> = cols.iter().flat_map(|c| [c[0][0], c[0][1]]).collect(); let mut l1 = F::ZERO; let pm: Vec<usize> = (0..6 + 2 * ln).map(|_| nx()).collect();
    if zk { let (mut m1, mut m2) = (g[pm[0]], g[pm[1]]); for q in 0..ln + 2 { let (a, b) = (g[pm[2 + 2 * q]], g[pm[3 + 2 * q]]); m1 += mu[q] * (ev[2 * q] * b + ev[2 * q + 1] * a); m2 += mu[q] * a * b; }
        mark!(pm[..2], F::ONE); l1 = ch.send(&[m1, m2]); bw[pm[0]] = l1; bw[pm[1]] = l1 * l1; for i in 0..ev.len() { ev[i] += l1 * g[pm[2 + i]]; } }
    mark!(pm[2..], l1); let o = ch.p.len() + 3 * ev.len(); if let Some(t) = &gt { ev.extend(t.first()); } let al = ch.send(&ev); let mut ap = vec![F::ONE]; for i in 0..14 + 3 * ln { ap.push(ap[i] * al); }
    if xe > 0 { if al == F::ONE { return None; } let (gw, h) = (gatew(&xq), xq[5..].iter().fold(F::ONE, |s, x| s + s * *x));
        for i in 0..NPAD { let (q, g, s) = dummy(i); let e = h * gw[g] * if q == 1 { xq[4] } else { xq[4] + F::ONE }; if e.is_zero() { return None; } ww[i] = e * ap[6 + 3 * ln + s]; if i >= 10 { dbg.wpads.push((o + 3 * s, i, e)); } } }
    for q in 0..ln + 2 { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) }; bw[pm[2 + 2 * q]] = l1 * ap[ca]; bw[pm[3 + 2 * q]] = l1 * ap[cb]; }
    let coef = { let w = |v: &[F]| -> Vec<Fv> { v.iter().map(|x| ch.c.cf(*x)).collect() }; let (a, m, x) = (w(&ap), w(&mu), w(&xz[3..6])); vals(&slot_coef(&mut ch.c, ln, &a, &m, &x)) };
    macro_rules! padded { ($h:expr) => {{ let h = $h; let (p0, p2) = (nx(), nx()); mark!([p0, p2], F::ONE); let r = ch.send(&[h[0] + pad(p0), h[1] + pad(p2)]);
        if zk { for e in bw.iter_mut() { *e = *e * r; } bw[p0] = F::ONE; bw[p2] = r + r * r; } r }} }
    // lincheck
    let mut mm = (sh.block.left)([ap[1], ap[2], F::ONE], &lz, &eq_table(&xz[..8], F::ONE));
    let (mut rs, mut zz) = (vec![], vec![]);
    if let Some(q) = &ci.reg { let per = per.iter().map(|t: &T3| ap[1] * t[0] + ap[2] * t[1] + t[2]).collect(); let left = xl.map(|x| (x, x.left(&ap[6 + 3 * ln..], &xq[..4], &xq[4..])));
        (rs, mm, zz) = q.pl.rounds([ap[1], ap[2], F::ONE], &xz, &lz, &mm, per, &wit.w, st, sh.words(), zb, wit.used, left, |h| padded!(h)); lap("region"); }
    let xb = if rs.is_empty() { &xz[8..] } else { &rs[..] }; let mut eb = vector::eq(xb, F::ONE); for b in 0..zb { eb[b] = F::ZERO; }
    if rs.is_empty() { zz = bit_sum(&wit.w, st, &eb, wit.used); } let mut zlo = vec![]; let mut rl = vec![];
    for b in 0..8 { if b == lo { zlo = zz.clone(); } let r = padded!(sc_msg(&mm, &zz)); mm = fold1(&mm, r); zz = fold1(&zz, r); rl.push(r); }
    let mut wst = F::ZERO;
    if zk { let (mb, em) = (64 >> lo, eq_table(&xb[..k0 - 3], F::ONE)); let mut wt = vec![F::ZERO; 64]; wt[mb..mb + em.len()].copy_from_slice(&em);
        let mut zm = bit_sum(&wit.w, st, &wt, 64); for b in 0..lo { zm = fold1(&zm, rl[b]); }
        let p = nx(); assert!(xe == 0 || p < 64 || p > wpad(ww.len() - 1).1, "a late G-pad among the W-pads"); mark!([p], F::ONE); let l2 = ch.send(&[dot(&rl[lo..].iter().fold(zm.clone(), |v, r| fold1(&v, *r)), &mm) + g[p] + F::k(msg[P_STAR * f0.w + star_row(sh)])]);
        wst = l2; bw[p] = wst; for (a, b) in zlo.iter_mut().zip(&zm) { *a += l2 * *b; } for (i, e) in em.iter().enumerate() { eb[mb + i] = l2 * *e; }
        let ej = eq_table(&rl[..8], F::ONE); let all: Vec<F> = em.iter().flat_map(|e| ej[..sh.words()].iter().map(move |j| *e * *j)).collect();
        if l1.is_zero() || wst.is_zero() || rank_f2(&all) < 192 { return None; } dbg.mw = all.iter().map(|e| *e * l2).collect(); }
    dbg.s_off = ch.p.len();
    let er = eq_table(&rl[lo..8], F::ONE); let nr = 1 << k0;
    let s0 = ch.send(&zlo.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>()); let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v;
    lap("lin");
    // row rounds on the Gram matrix
    let io = sh.io(); let cw = sh.words() - io; let cix = |cw: usize, v: u32| (v as usize >> 8) * cw + (v as usize & 255) - io; let mut ag = vec![F::ZERO; cw * sh.cap()]; let sc = rl.iter().chain(&rs).fold(F::ONE, |s, x| s * *x); let eg = vector::eq(&xz[6..], F::ONE);
    { let (rh, rl) = if ci.tb > 0 { marg(&eg, ci.kb) } else { (vec![], vec![F::ONE]) }; let (kb, mut al) = (ci.kb, vec![F::ZERO; if ci.tb > 0 { cw * sh.cap() >> ci.kb } else { 0 }]);
        for s in 0..NS { left(ci, s, coef[s] * sc, &eg, &rh, |v, loc, u| if loc { al[cix(cw, v >> 8 >> kb << 8 | v & 255)] += u } else { ag[cix(cw, v)] += u }); }
        ag.par_chunks_mut(cw << kb).zip(al.par_chunks(cw)).for_each(|(o, a)| for (o, e) in o.chunks_mut(cw).zip(&rl) { for (x, y) in o.iter_mut().zip(a) { *x += *y * *e; } }); }
    for (i, e) in eq_table(&xz[..3], sc * ap[5 + 3 * ln]).iter().enumerate() { ag[cix(cw, sh.one() + i as u32)] += *e; }
    if zk { ag[cix(cw, ((P_STAR >> lo) * 256 + (star_row(sh) << lo)) as u32)] += wst; }
    if zk && xe > 0 { for (i, u) in ww.iter().enumerate() { let (q, p) = wpad(i); for k in 0..3 { ag[cix(cw, ((p >> 2) * 256 + ((q + k) << 2) + (p & 3)) as u32)] += *u * sc * [F::ONE, F::Y, F::Y2][k]; } } }
    // glue part: per position, the row groups [ga, gb) on which the weights live, as (weight, witness) pairs
    let (mut ga, mut gb) = ((io >> lo) & !1, sh.rows); let d0 = sh.dim(0); let mut rr = vec![];
    let (aw, kj): (Vec<[F; 2]>, Vec<F>) = if lanes_on() && d0 % 8 == 0 { let mut t = Rows::new(&msg, f0.w, sh.rows, d0, lo, io, &ag, &zlo, &er, [s0, s1]); for _ in 0..k0 { let r = padded!(t.message()); rr.push(r); t.fold(r); } (t.finish(), t.e) } else {
    let mut aw: Vec<[F; 2]> = (0..d0 * (gb - ga)).into_par_iter().with_min_len(4096).map(|i| { let (p, q) = (i / (gb - ga), ga + i % (gb - ga)); let j = (q << lo) + (p & ((1 << lo) - 1));
        [if j >= io { ag[(p >> lo) * cw + j - io] } else { F::ZERO }, F::k(msg[p * f0.w + q])] }).collect();
    let ee: Vec<Vec<F>> = (0..nr).map(|q| { let (mut a, mut b) = (s0 * er[q], s1 * er[q]); (0..64).map(|j| { let o = if j < 32 { a } else { b }; a = a.sq(); b = b.sq(); o }).collect() }).collect();
    let uu: Vec<Vec<F>> = (0..sh.rows).into_par_iter().map(|q| (0..64).map(|j| { let mut s = Wide::zero(); for i in 0..64 { s.acc(zlo[i * nr + q].widek(moore()[j][i])); } s.red().frob(j) }).collect()).collect();
    let mut gm: Vec<F> = (0..nr * nr).map(|i| if i % nr < sh.rows { dot(&ee[i / nr], &uu[i % nr]) } else { F::ZERO }).collect();
    for b in 0..k0 { let n = nr >> b; let mut h = [F::ZERO; 2]; for p in (0..n).step_by(2) { h[0] += gm[p * n + p]; h[1] += gm[p * n + p] + gm[p * n + p + 1] + gm[(p + 1) * n + p] + gm[(p + 1) * n + p + 1]; }
        let s = aw.par_chunks(gb - ga).with_min_len(512).fold(|| vec![Wide::zero(); 2], |mut s, c| { for p in c.chunks(2) { let q = *p.get(1).unwrap_or(&[F::ZERO; 2]);
            s[0].acc(p[0][0].wide(&p[0][1])); s[1].acc((p[0][0] + q[0]).wide(&(p[0][1] + q[1]))); } s }).reduce_with(wsum).unwrap();
        let r = padded!([h[0] + s[0].red(), h[1] + s[1].red()]); rr.push(r); let (w0, odd, e) = (gb - ga, ga / 2 % 2, eq_table(&rr, F::ONE)); (ga, gb) = (ga / 2 - odd, (gb + 1) / 2);
        let mut nw: Vec<[F; 2]> = zeroed(d0 * (gb - ga));
        nw.par_chunks_mut(gb - ga).zip(aw.par_chunks(w0)).with_min_len(512).enumerate().for_each(|(p, (o, c))| {
            if odd == 1 { let mut s = Wide::zero(); for (x, k) in e.iter().zip(&msg[p * f0.w + (ga << (b + 1))..]) { s.acc(x.widek(*k)); } o[0] = [F::ZERO, s.red()]; }
            for (o, p) in o[odd..].iter_mut().zip(c.chunks(2)) { let q = *p.get(1).unwrap_or(&[F::ZERO; 2]); *o = [p[0][0] + r * (p[0][0] + q[0]), p[0][1] + r * (p[0][1] + q[1])]; } });
        aw = nw; let u = fold1(&gm, r); let m = n / 2; gm = (0..m * m).map(|i| { let (a, c) = (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]); a + r * (a + c) }).collect(); }
    let comb = eq_table(&rr, F::ONE); let kj = (0..64).map(|j| (0..nr).fold(F::ZERO, |s, q| s + comb[q] * ee[q][j])).collect(); (aw, kj) };
    let comb = eq_table(&rr, F::ONE); drop(ag);
    let mut f: Vec<F> = aw.iter().map(|x| x[1]).collect(); f.resize(1 << m0, F::ZERO);
    let phi = LinMap::new(&sk.fb.iter().map(|e| dot(e, &kj)).collect::<Vec<_>>()); let el = eq_table(&rl[..lo], F::ONE);
    let mut a: Vec<F> = (0..1usize << m0).into_par_iter().with_min_len(256).map(|p| { let (b, l) = (p >> lo, p & ((1 << lo) - 1)); let u = el[l] * eb[b];
        aw.get(p).map_or(F::ZERO, |x| x[0]) + phi.word(0, u.0[0]) + phi.word(1, u.0[1]) + phi.word(2, u.0[2]) }).collect();
    if let Some(w) = dbg.weights { for (x, y) in a.iter_mut().zip(w(&coef, &eg, &comb)) { *x += y * sc; } }
    if zk { let sp: Vec<F> = comb[..16].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
        let l3 = ch.send(&[dot(&f, &bw), dot(&g[..d0], &a)]); if l3.is_zero() || a[P_STAR].is_zero() || rank_f2(&sp) < 192 { return None; }
        (dbg.comb, dbg.astar, dbg.inner, dbg.l3) = (comb.clone(), a[P_STAR], if dbg.rnd.is_some() && !dbg.plain { dot(&f, &a) } else { F::ZERO }, l3);
        if lanes_on() { vector::scale(&mut f[..d0], l3, Some(&g)); vector::scale(&mut a, l3, None); } else { for p in 0..f.len() { f[p] += l3 * g[p]; a[p] = a[p] * l3; } } for p in 0..256 { a[p] += bw[p]; } }
    drop(aw); drop(wit); if dbg.rnd.is_some() { dbg.f = f.clone(); } lap("rows");
    let mut cols = vec![]; let (xs, o0) = tail(&mut ch, sh, f, a, cm, &mut |xs, cm| { cols = open_columns(cm, &msg, f0.w, m0, xs, sh.dim(0)); cols.iter().zip(xs).map(|(col, &x)| { let mut o = vec![0; f0.total()];
        let s = if tape.is_empty() { if f0.keyed() { crate::keyed::salts(seed, x) } else { salts(seed, x) } } else { tape[8 * x as usize..][..8].try_into().unwrap() }; if f0.keyed() { return [&col[..], &s[..f0.ns]].concat(); } unsafe { dress(f0, &ha, &s, col.as_ptr(), o.as_mut_ptr()); } o }).collect() }, &mut lap)?;
    let (p, m) = (ch.p, ch.mark); (dbg.xs, dbg.cols, dbg.open0, dbg.mark) = (xs, cols, o0, m); if log { eprintln!(); } Some(p) }
/// (seeds, multiplier coefficients y_j a_j^i at j*w+i, g)
#[derive(Default)] pub struct Pinned(Vec<u64>, Vec<u64>, pub Vec<u64>);
pub fn pin_msg(sh: &Shape, ch: &mut Ch, msg: &[u64], fw: usize) -> Pinned { let (rho, w, mp) = (sh.pin.unwrap().rho, sh.pw(), lg(sh.k1())); let sd: Vec<u64> = ch.tr.squeeze(&mut ch.c, 2 * rho).iter().map(|x| x.v()).collect();
    let tb = |w: usize| { let mut z = vec![0; (w << lg(rho)) + 8]; for (o, s) in z.chunks_mut(w).zip(sd.chunks(2)).take(rho) { o[0] = s[0]; for i in 1..w { o[i] = kmul(o[i - 1], s[1]); } } z }; let z = tb(w);
    let (ez, ef) = rayon::join(|| evals(&z, w, mp), || evals(msg, fw, mp));
    let mut g: Vec<u64> = ez.chunks(w).zip(ef.chunks(fw)).map(|(a, b)| unsafe { kred(a.iter().zip(b).fold(_mm_setzero_si128(), |s, (x, y)| _mm_xor_si128(s, kwide(*x, *y)))) } ^ if fw > w { b[w] } else { 0 }).collect();
    if ch.cheat.0 == 1 { for (a, b) in g.iter_mut().zip(vanish(sh, mp, sh.k1() - 1)) { *a ^= b; } }
    intt(&mut g, 0); g.truncate(sh.k1()); let z = tb(1 << lg(w)); Pinned(sd, z, g) }
/// Opening phase; open0 gives the hashed strings of the level-0 leaves.
pub fn tail(ch: &mut Ch, sh: &Shape, mut f: Vec<F>, mut a: Vec<F>, mut cm: Commit, open0: &mut dyn FnMut(&[u64], &Commit) -> Vec<Vec<u64>>, lap: &mut dyn FnMut(&str)) -> Option<(Vec<u64>, (usize, usize))> { let mut pin = Pinned::default();
    fn rounds(ch: &mut Ch, a: &mut Vec<F>, f: &mut Vec<F>, n: usize) -> Option<Vec<F>> { (0..n).map(|_| { let r = ch.send(&sc_msg(a, f)); *a = fold1(a, r); *f = fold1(f, r); (!r.is_zero() && r != F::ONE).then_some(r) }).collect() }
    let nl = sh.lv.len(); let mk = ch.tr.keys()[0]; let fmt = |s: &Shape, l: usize| { let mut f = fmt(s, l); f.mk = Some(mk); f }; let (mut msg, seed, mut o0) = (vec![], &[0; 4], (vec![], (0, 0)));
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let fw: Vec<u64> = f.iter().flat_map(|x| x.0).take(3 * sh.dim(l)).chain([0; 12296]).collect(); let mut next = None; let (pn, o) = (sh.pinned(l), sh.pinned(l + 1).is_none() as usize); let (mut tz, mut sm, mut t8) = (vec![], (vec![], vec![]), vec![]);
        let w = if l + 1 < nl { let n = sh.lv[l + 1]; let c = commit(&fw[..3 * sh.dim(l) + 8], fmt(sh, l + 1), sh.m(l + 1), n.d, n.t, &[], seed, &[]); ch.words(&c.root); next = Some(c);
            // rows of 2^k entries, 8 rows per vector; rank-one weights are summed over the rows first
            let (mut s, nf) = (ch.tr.chal().v, sh.dim(l + 1)); let mut tn = |n: usize| { let mut t = vec![F::ONE; 1 << n]; for b in 0..n { for i in 0..1 << b { t[i + (1 << b)] = t[i] * s; } s = s * s + s; } t };
            t8 = (0..nf.div_ceil(8) << n.k).into_par_iter().with_min_len(256).map(|i| [rows8(&a, n.k, i, nf), rows8(&f, n.k, i, nf)]).collect();
            if o == 0 { pin = pin_msg(sh, ch, &fw, sh.pw()); pin.2.clone() } else { sm.0 = tn(n.k); tz = tn(m - n.k); let z8 = F8::pack(&tz);
            sm.1 = t8.par_chunks(1 << n.k).zip(&z8).with_min_len(64).fold(|| vec![W8::zero(); 1 << n.k], |mut w, (c, z)| { for (w, c) in w.iter_mut().zip(c) { w.fma(c[1], *z); } w }).map(|w| w.iter().map(|x| x.sum()).collect()).reduce_with(fsum).unwrap(); dot(&sm.0, &sm.1).0.to_vec() } }
        else if let Some(p) = pn { f.resize(1 << m, F::ZERO); let io: Vec<F> = rounds(ch, &mut a, &mut f, p.mm)?.iter().map(|r| (F::ONE + *r).inv()).collect(); ch.mark = dot(&a, &f); let dl = if ch.cheat.0 > 1 { (ch.mark + ch.cheat.1) * a[(sh.nfin >> p.mm) - 1].inv() } else { F::ZERO }; f[(sh.nfin >> p.mm) - 1] += dl; let ze = ch.send(&f[..sh.nfin >> p.mm]); if ze.0[2] == 0 { return None; } let cz = coords(ze);
            let mut g: Vec<u64> = evals(&fw, 3, sh.mp()).chunks(3).enumerate().map(|(x, v)| { let e = coord(&cz, io.iter().enumerate().fold(F([v[0], v[1], v[2]]), |s, (b, i)| s * (*i + F::k(omega_fast(x as u64 >> b))))); let y = omega_fast(x as u64 >> p.mm); e[0] ^ kmul(y, e[1] ^ kmul(y, e[2])) }).collect();
            intt(&mut g, 0); g.truncate(sh.k2());
            if ch.cheat.0 == 3 { let (z, mut s, mut tz) = (vanish(sh, sh.mp(), sh.k2() - 3), ze, vec![F::ONE]); for _ in p.mm..sh.mp() { for i in 0..tz.len() { tz.push(tz[i] * s); } s = s * s + s; }
                let b = [0, 1, 2].map(|e| { let mut v: Vec<u64> = z.iter().enumerate().map(|(x, y)| kmul(*y, [1, omega(x as u64), omega(x as u64 >> 1)][e])).collect(); intt(&mut v, 0); v }); let m = b.each_ref().map(|v| v.chunks(1 << p.mm).zip(&tz).fold(F::ZERO, |s, (c, t)| s + t.mulk(*c.last().unwrap())).0);
                let det = |m: [[u64; 3]; 3]| [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [1, 0, 2], [2, 1, 0]].iter().fold(0, |s, q| s ^ kmul(m[0][q[0]], kmul(m[1][q[1]], m[2][q[2]])));
                for e in 0..3 { let mut u = m; u[e] = io.iter().fold(dl * tz[(sh.nfin >> p.mm) - 1], |s, x| s * *x).0; let k = kmul(det(u), kinv(det(m))); for (x, y) in g.iter_mut().zip(&b[e]) { *x ^= kmul(k, *y); } } } g }
        else { fw[..3 * sh.nfin].to_vec() };
        lap("commit");
        let nonce = ch.tr.grind_from(&w, lv.g, ch.nonce0)?; ch.words(&[&w[..], &[nonce]].concat());
        lap("grind");
        let (bits, gam) = query_bits(&mut ch.c, &mut ch.tr, &lv); let ff = fmt(sh, l);
        let xs: Vec<u64> = (0..lv.t).map(|j| (0..lv.d).fold((j as u64) << lv.d, |s, i| s | bits[j * lv.d + i].v() << i)).collect();
        let (p0, cs) = (ch.p.len(), if l == 0 { open0(&xs, &cm) } else { open_columns(&cm, &msg, ff.w, m, &xs, sh.dim(l)) });
        for (j, col) in cs.iter().enumerate() { ch.p.extend(col); cm.path(j, xs[j] as usize & ((1 << lv.d) - 1), &mut ch.p); }
        if l == 0 { o0 = (xs.clone(), (p0, ch.p.len())); }
        let mut gp = vec![gam.v]; for i in 0..lv.t { gp.push(gp[i] * gam.v); }
        if let Some(p) = pn { let (pw, mp) = (sh.pw(), sh.mp()); let (lw, na) = (lg(pw), mp - p.mm); let tn: Vec<Vec<u64>> = xs.iter().map(|&x| tensor(x, lg(p.rho))).collect(); let zc = columns(&[&pin.1[..], &[0; 8200]].concat(), 1 << lw, &tn.iter().map(|t| &t[..]).collect::<Vec<_>>(), p.rho);
            let (mut u, mut z): (Vec<F>, Vec<F>) = (0..lv.t << lw).map(|i| { let (s, i) = (i >> lw, i & ((1 << lw) - 1)); (gp[s].mulk(if i < pw { cs[s][i] } else { 0 }), F::k(zc[s][i])) }).unzip();
            let ri = rounds(ch, &mut u, &mut z, lw)?; let sc = ri.iter().fold(F::ONE, |s, x| s * *x); let (t1, t2) = (weights(&xs, &gp[..lv.t], mp, lv.d), weights(&xs, &u, mp, lv.d));
            let cj: Vec<F> = pin.0.chunks(2).take(p.rho).map(|s| { let mut a = s[1]; ri.iter().fold(F::k(s[0]), |v, r| { let e = F::ONE + *r + r.mulk(a); a = kmul(a, a); v * e }) }).collect();
            a.resize(1 << na, F::ZERO); f.resize(1 << na, F::ZERO); for e in f.iter_mut() { *e = *e * sc; } let at = |i: usize| (i >> na) + ((i & ((1 << na) - 1)) << p.mm);
            for i in (0..1 << mp).map(at) { a.push(t1[i]); f.push(sc * F([*pin.2.get(i).unwrap_or(&0), *w.get(i).unwrap_or(&0), 0])); } for i in (0..1 << mp).map(at) { a.push(t2[i]); f.push(*cj.get(i).unwrap_or(&F::ZERO)); }
            rounds(ch, &mut a, &mut f, na)?; }
        else if let Some(c) = &next { let (n, nf) = (sh.lv[l + 1], sh.dim(l + 1)); let k = n.k; let x1: Vec<u64> = xs.iter().map(|x| x >> k).collect(); for e in &mut sm.0 { *e = *e * gp[0]; }
            let cs = if x1[lv.t - 1] < (n.t << n.d) as u64 { open_columns(c, &fw, 3 << k, m - k, &x1, nf) } else { columns(&fw, 3 << k, &x1.iter().map(|&x| tensor(x, m - k)).collect::<Vec<_>>().iter().map(|t| &t[..]).collect::<Vec<_>>(), nf) };
            for ((x, c), g) in xs.iter().zip(cs).zip(&gp[o..]) { sm.0.extend(tensor(*x, k).iter().map(|t| g.mulk(*t))); sm.1.extend(c.chunks(3).map(|e| F([e[0], e[1], e[2]]))); } let mut rs = vec![];
            for b in 0..k { let h = t8.par_chunks(2 << b).with_min_len(256).fold(|| [W8::zero(); 2], |mut w, p| { let (p, q) = (p[0], p[1 << b]); w[0].fma(p[0], p[1]); w[1].fma(p[0].add(q[0]), p[1].add(q[1])); w }).map(|w| vec![w[0].sum(), w[1].sum()]).reduce_with(fsum).unwrap();
                let r = ch.send(&fsum(h, sc_msg(&sm.0, &sm.1).to_vec())); if r.is_zero() || r == F::ONE { return None; } rs.push(r); sm = (fold1(&sm.0, r), fold1(&sm.1, r)); let r = F8::all(&r);
                t8.par_chunks_mut(2 << b).with_min_len(256).for_each(|p| { let q = p[1 << b]; for i in 0..2 { p[0][i] = p[0][i].add(p[0][i].add(q[i]).mul(r)); } }); }
            let (e, rest) = (eq_table(&rs, F::ONE), &a[nf << k..]); let nt = rest.len() >> k; f = t8.chunks(1 << k).flat_map(|c| c[0][1].un()).take(nf).collect();
            a = t8.chunks(1 << k).flat_map(|c| c[0][0].un()).take(nf).chain((0..nt.div_ceil(8)).flat_map(|g| { let mut w = W8::zero(); for (i, e) in e.iter().enumerate() { w.fma(rows8(rest, k, g << k | i, nt), F8::all(e)); } w.red().un() }).take(nt)).collect();
            if lv.d >= k { for (e, u) in a.iter_mut().zip(weights(&x1, &sm.0[o..], m - k, lv.d - k)) { *e += u; } } else { for (x, g) in x1.iter().zip(&sm.0[o..]) { for (e, t) in a.iter_mut().zip(tensor(*x, m - k)) { *e += g.mulk(t); } } }
            for (e, t) in a.iter_mut().zip(&tz) { *e += sm.0[0] * *t; } }
        else { f.resize(1 << m, F::ZERO); for (e, u) in a.iter_mut().zip(weights(&xs, &gp, m, lv.d)) { *e += u; } for _ in 0..m { let r = ch.send(&sc_msg(&a, &f)); if r.is_zero() { return None; } a = fold1(&a, r); f = fold1(&f, r); } }
        if let Some(c) = next { cm = c; msg = fw; } lap("open"); }
    Some(o0)
}
/// entry i mod 2^k of the rows 8 (i >> k).. of v (n rows of 2^k)
#[inline(always)] fn rows8(v: &[F], k: usize, i: usize, n: usize) -> F8 { let g = i >> k << 3; assert!(v.len() >= n << k); unsafe { F8::gather(v.as_ptr().add((g << k) + (i & ((1 << k) - 1))) as _, _mm512_sllv_epi64(_mm512_setr_epi64(0, 3, 6, 9, 12, 15, 18, 21), _mm512_set1_epi64(k as i64)), ((1u32 << (n - g).min(8)) - 1) as u8) } }
