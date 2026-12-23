//! Wide shapes: embedded-skip front end over 2,048-block tiles (kernels in c/wide.c), then the lincheck, ring switch and commitment scheme of prove.rs.
//! Block index bits: 0 instance; 1: d & 1; 2,3: i; 4..10: d >> 1; 11.. tile. Gate index: group << 10 | j << 7 | column << 5 | bit.
use crate::block::*; use crate::circuit::*; use crate::fast::*; use crate::field::*; use crate::arch::*; use crate::hash::*; use crate::pcs::*; use crate::prove::*; use crate::verify::*;
use rayon::prelude::*; use std::sync::{Mutex, OnceLock}; use std::time::Instant;
pub const RV: [u64; 4] = [0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da];
pub const THETA: [u64; 4] = [0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11];
pub const W_AUX: usize = 194; /** second half of the output block */ pub const J_HI: usize = 190;
/// column of bit k of the carry word of addition j in column c of half-round h
fn carry(h: usize, j: usize, c: usize, k: usize) -> usize { let s = 6 * h + j; ix(2 * (if s == 83 { 94 } else { s }) + c / 2, 32 * (c & 1) + k) }
fn w32(q: usize, k: usize) -> usize { ix(q / 2, 32 * (q & 1) + k) }
pub fn carry_half(h: usize, j: usize, c: usize) -> usize { 2 * (carry(h, j, c, 0) & 255) + (c & 1) }
pub const STEP: [(usize, usize, usize); 6] = [(0, 1, 0), (0, 4, 16), (2, 3, 12), (0, 1, 0), (0, 5, 8), (2, 3, 7)]; pub const SEL: [usize; 6] = [J_K, J_K + 2, J_M, J_M + 2, J_M + 4, J_M + 6];
/// (A v, B v, C v) of the carry block: x + y = x ^ y ^ (o << 1) with (x ^ o << 1)(y ^ o << 1) = o ^ o << 1.
pub fn apply2<T: Copy + Default>(col: impl Fn(usize) -> T, bx: impl Fn(T, T) -> T) -> [Vec<T>; 3] { let z = T::default(); let mut r: [Vec<T>; 3] = std::array::from_fn(|_| vec![z; 1 << 14]);
    let one = col(ix(J_LF, CTL)); let m: [[T; 32]; 16] = std::array::from_fn(|i| std::array::from_fn(|k| col(w32(2 * J_M + i, k))));
    let mut v: [[T; 32]; 16] = std::array::from_fn(|i| std::array::from_fn(|k| if i < 8 { col(w32(2 * J_K + i, k)) } else if i < 12 { if IV[i - 8] >> k & 1 == 1 { one } else { z } } else if i < 14 || k < 8 { col(w32(2 * J_T + i - 12, k)) } else { z }));
    for h in 0..14 { for c in 0..4 { let g = GI[(h & 1) * 4 + c]; for (j, &(x, y, n)) in STEP.iter().enumerate() { let y = if y < 4 { v[g[y]] } else { m[SCHED[h / 2][(h & 1) * 8 + 2 * c + y - 4]] }; let mut ci = z;
        for k in 0..32 { let (o, i) = (col(carry(h, j, c, k)), h << 10 | j << 7 | c << 5 | k); r[0][i] = bx(v[g[x]][k], ci); r[1][i] = bx(y[k], ci); r[2][i] = bx(o, ci); v[g[x]][k] = bx(r[0][i], y[k]); ci = o; }
        if n > 0 { let (p, q) = (v[g[3 - x]], v[g[x]]); v[g[3 - x]] = std::array::from_fn(|k| bx(p[(k + n) & 31], q[(k + n) & 31])); } } } }
    for j in 0..6 { for i in 0..128 { r[0][14 << 10 | j << 7 | i] = col(ix(J_LF, CTL + 1 + j)); r[1][14 << 10 | j << 7 | i] = bx(col(ix(J_CUR + 2 * (j & 1) + i / 64, i & 63)), col(ix(SEL[j] + i / 64, i & 63))); } }
    for w in 0..8 { for k in 0..32 { r[2][15 << 10 | w << 5 | k] = bx(col(w32(2 * J_OUT + w, k)), bx(v[w][k], v[w + 8][k])); r[2][15 << 10 | w + 8 << 5 | k] = bx(col(w32(2 * J_HI + w, k)), bx(col(w32(2 * J_K + w, k)), v[w + 8][k])); } } r }
/// digest of the three matrices written out bit by bit, 64 columns at a time
pub fn digest() -> &'static [u64] { static D: OnceLock<Vec<u64>> = OnceLock::new(); D.get_or_init(|| (0..200usize).map(|w| apply2(|y| ((y & 255 == w) as u64) << (y >> 8), |a, b| a ^ b).concat()).flat_map(|v| plain(&v)).chain(RV.iter().chain(&THETA).map(|x| *x as u64)).collect()) }
/// (c0 A + c1 B + c2 C)(ej x eb) in gate order
pub fn right2(ej: &[F], eb: &[F], cf: &[F]) -> Vec<F8> { type W = [F8; 4]; let z = F8::zero(); let mut r = vec![z; 248 * 8]; let e8 = F8::pack(&eb[..64]); let c3: [F8; 3] = std::array::from_fn(|i| F8::all(&cf[i]));
    let w = |q: usize| -> W { let e = F8::all(&ej[q / 2]); std::array::from_fn(|i| e.mul(e8[4 * (q & 1) + i])) }; let one = F8::all(&(ej[J_LF] * eb[CTL])); let m: [W; 16] = std::array::from_fn(|i| w(2 * J_M + i));
    let mut v: [W; 16] = std::array::from_fn(|i| if i < 8 { w(2 * J_K + i) } else if i < 12 { std::array::from_fn(|b| one.mask((IV[i - 8] >> (8 * b)) as u8)) } else { let mut u = w(2 * J_T + i - 12); if i >= 14 { u[1..].fill(z); } u });
    for h in 0..14 { for c in 0..4 { let g = GI[(h & 1) * 4 + c]; for (j, &(x, y, n)) in STEP.iter().enumerate() { let y = if y < 4 { v[g[y]] } else { m[SCHED[h / 2][(h & 1) * 8 + 2 * c + y - 4]] }; let o = w(2 * carry(h, j, c, 0) % 512 + (c & 1));
        for i in 0..4 { let ci = F8::al::<7>(&o[i], if i > 0 { &o[i - 1] } else { &z }); let a = v[g[x]][i].add(ci); let mut s = W8::zero(); s.fma(a, c3[0]); s.fma(y[i].add(ci), c3[1]); s.fma(o[i].add(ci), c3[2]); r[h << 7 | j << 4 | c << 2 | i] = s.red(); v[g[x]][i] = a.add(y[i]); }
        if n > 0 { let t: W = std::array::from_fn(|i| v[g[3 - x]][i].add(v[g[x]][i])); v[g[3 - x]] = std::array::from_fn(|i| { let (a, b) = (&t[(i + n / 8 + 1) & 3], &t[(i + n / 8) & 3]); match n & 7 { 0 => *b, 4 => F8::al::<4>(a, b), _ => F8::al::<7>(a, b) } }); } } } }
    for j in 0..6 { for i in 0..16 { r[14 << 7 | j << 4 | i] = F8::all(&(ej[J_LF] * eb[CTL + 1 + j] * cf[0])).add(F8::all(&((ej[J_CUR + 2 * (j & 1) + i / 8] + ej[SEL[j] + i / 8]) * cf[1])).mul(e8[i & 7])); } }
    for k in 0..8 { let o = w(2 * J_OUT + k); for i in 0..4 { r[15 << 7 | k << 2 | i] = o[i].add(v[k][i]).add(v[k + 8][i]).mul(c3[2]); r[15 << 7 | k + 8 << 2 | i] = F8::all(&(ej[J_HI + k / 2] + ej[J_K + k / 2])).mul(e8[4 * (k & 1) + i]).add(v[k + 8][i]).mul(c3[2]); } } r }
/// u^T (c0 A + c1 B + c2 C), u(gate) = lo(gate & 63) ew(gate >> 6): the transposed program
pub fn left2(cf: [F; 3], lo: &[F], ew: &[F]) -> Vec<F> { let e: Vec<F> = (0..248 * 64).map(|i| lo[i & 63] * ew[i >> 6]).collect(); let mut o = vec![F::ZERO; 1 << 14]; let mut v = [[F::ZERO; 32]; 16]; let f = |s: usize, i: usize| if cf[s].is_zero() { F::ZERO } else { cmul(&cf[s], &e[i]) };
    for w in 0..8 { for k in 0..32 { let x = f(2, 15 << 10 | w << 5 | k); v[w][k] = x; let y = f(2, 15 << 10 | w + 8 << 5 | k); v[w + 8][k] = x + y; o[w32(2 * J_OUT + w, k)] = x; o[w32(2 * J_HI + w, k)] = y; o[w32(2 * J_K + w, k)] = y; } }
    for h in (0..14).rev() { for c in 0..4 { let g = GI[(h & 1) * 4 + c]; for (j, &(x, y, n)) in STEP.iter().enumerate().rev() {
        if n > 0 { let p = v[g[3 - x]]; for k in 0..32 { v[g[3 - x]][(k + n) & 31] = p[k]; v[g[x]][(k + n) & 31] += p[k]; } }
        for k in 0..32 { let i = h << 10 | j << 7 | c << 5 | k; let (a, b, w, s) = (f(0, i), f(1, i), f(2, i), v[g[x]][k]); o[carry(h, j, c, k)] += w; if k > 0 { o[carry(h, j, c, k - 1)] += s + w + a + b; }
            v[g[x]][k] = s + a; if y < 4 { v[g[y]][k] += s + b; } else { o[w32(2 * J_M + SCHED[h / 2][(h & 1) * 8 + 2 * c + y - 4], k)] += s + b; } } } } }
    for i in 0..16 { for k in 0..32 { if i < 8 { o[w32(2 * J_K + i, k)] += v[i][k]; } else if i < 12 { if IV[i - 8] >> k & 1 == 1 { o[ix(J_LF, CTL)] += v[i][k]; } } else if i < 14 || k < 8 { o[w32(2 * J_T + i - 12, k)] += v[i][k]; } } }
    for j in 0..6 { for i in 0..128 { let r = 14 << 10 | j << 7 | i; o[ix(J_LF, CTL + 1 + j)] += f(0, r); let b = f(1, r); o[ix(J_CUR + 2 * (j & 1) + i / 64, i & 63)] += b; o[ix(SEL[j] + i / 64, i & 63)] += b; } } o }

pub struct Front { pub t: Fv, pub ap: Vec<Fv>, pub mu: Vec<Fv>, pub xz: Vec<Fv>, pub gp: Vec<Fv>, pub ub: Vec<Fv>, pub lag: Vec<Fv> }
/// Front end of the verifier: from the first challenge to the batched linear claim.
pub fn front(c: &mut Cx, sh: &Shape, tr: &mut Tr, rd: &mut Rd) -> Front { let (ng, ln, lt, z0) = (sh.ng(), sh.lanes, sh.nb - 11, Fv::default());
    let mut th = vec![tr.chal()]; for i in 0..19 { let t = c.mul(&th[i], &th[i]); th.push(t); }
    let mut p = Fv::pack(&tr.more(c)); let ks = [tr.more(c), tr.more(c)].concat();
    let mut r: Vec<Fv> = (3..6).map(|b| c.cf(F::k(fixed_r(b)))).collect(); for _ in 0..ng { r.push(p.clone()); p = c.mul(&p, &p); } let mu = powers(c, &p, ln + 1);
    let (mut tg, mut xz) = (z0.clone(), vec![]);
    for rb in &r { let m = tr.elems(c, rd, 2); let x = tr.chal(); let w1 = rb.add(&x); let w2 = c.mul_add(&x, &x, rb); tg = c.dot([(&w1, &m[0]), (&w2, &m[1])], &tg); xz.push(x); }
    let mut y = tr.elems(c, rd, 7); let mut s = z0.clone(); for e in &y { s.acc(e); s = c.mul(&s, &s); } y.push(s);
    let g = powers(c, &tr.chal(), 7); let h255 = c.dot(y[1..].iter().zip(&g[1..]), &y[0]); let mut h = tr.elems(c, rd, 765); h.insert(255, h255);
    let mut s = vec![tr.chal()]; for b in 0..9 { let u = c.mul_add(&s[b], &s[b], &s[b]); s.push(u); } c.div(&mu[0], &s[8]);
    for x in s.chunks(3) { let mut e = vec![mu[0].clone(), x[0].clone()]; for v in &x[1..] { for i in 0..e.len() { let u = if i == 0 { v.clone() } else { c.mul(&e[i], v) }; e.push(u); } } h = h.chunks(e.len()).map(|q| c.dot(q[1..].iter().zip(&e[1..]), &q[0])).collect(); }
    let den: Vec<Fv> = (0..256).map(|d| s[0].add(&c.cf(F::k(omega(d))))).collect(); let lag: Vec<Fv> = den.iter().zip(batch_inv(&vals(&den))).map(|(d, i)| { let q = c.elem(s[8].v * i); c.enforce(&q, d, &s[8]); q }).collect();
    let mut t = h.pop().unwrap(); let mut xs = vec![];
    for _ in 0..lt + 15 { let m = tr.elems(c, rd, 3); let x = tr.chal(); let u = c.mul_add(&x, &m[2], &m[1]); let u = c.mul_add(&x, &u, &t.add(&m[1]).add(&m[2])); t = c.mul_add(&x, &u, &m[0]); xs.push(x); }
    let gp: Vec<Fv> = xs[lt + 1..].iter().rev().cloned().collect(); let ub: Vec<Fv> = [&xs[lt]].into_iter().chain(&xs[..lt]).cloned().collect();
    let pt: Vec<Fv> = [&gp[6]].into_iter().chain(&ub[..1]).chain(&gp[10..]).chain(&ub[1..]).map(|x| c.not(x)).collect();
    let kp: Vec<Vec<Kv>> = ks.iter().map(|k| { let mut v = vec![k.clone()]; for i in 0..pt.len() + 6 { let u = c.mulk(&v[i], &v[i]); v.push(u); } v }).collect();
    let ej = eq_tab(c, &gp[7..10], 6); let mut om = z0.clone(); let xp = |s: u32, j: usize| (0..j).fold(1u64 << s, |a, _| kmul(a, a));
    for j in (0..8).rev() { let (u, tau) = (eq_tab(c, &th[j..j + 3], 8), eq_tab(c, &th[j + 3..j + 5], 4));
        let f: Vec<Fv> = (0..8).map(|b| { let v: Vec<Fv> = pt.iter().zip(&kp[b][j..]).map(|(x, k)| x.add(k.f())).chain([u[b].clone()]).collect(); prod(c, &v) }).collect();
        let q: Vec<Fv> = (0..6).map(|b| f[b].add(&f[6]).add(&f[7].scalek(xp(5 - b as u32, j)))).collect();
        let mut v = vec![c.dot(ej.iter().zip(&q), &z0), mle(c, &lag, &th[j + 5..j + 13])]; v.extend((0..6).map(|i| c.not(&gp[i].scalek(1 ^ xp(1 << i, j))))); let v = prod(c, &v);
        let cj = (0..4).fold(z0.clone(), |a, i| a.add(&tau[i].scalek(THETA[i]))); om = c.dot([(&v, &cj), (&om, &g[1])], &z0); }
    let ev = tr.elems(c, rd, 5 + 2 * ln); let u = c.mul_add(&ev[0], &ev[1], &ev[2]); c.enforce(&om, &u, &t);
    let ap = powers(c, &tr.chal(), 6 + 3 * ln); let mu: Vec<Fv> = mu.iter().enumerate().map(|(i, m)| if i == 0 { ap[6 + 3 * ln].clone() } else { c.mul(m, &ap[6 + 3 * ln]) }).collect();
    let mut t = c.dot([(&ev[0], &ap[1]), (&ev[1], &ap[2]), (&tg, &mu[0])], &ev[2]);
    for q in 1..ln + 2 { let u = c.mul_add(&mu[q], &ev[2 * q + 2], &ap[3 * q]); t = c.dot([(&ev[2 * q + 1], &u), (&ev[2 * q + 2], &ap[3 * q + 1])], &t); }
    Front { t, ap, mu, xz: [&xz[..3], &xz].concat(), gp: [&gp[6..], &gp[..6]].concat(), ub, lag } }
/// sum_j (sg_j * weight)^(2^j) extended to rw, by conjugating rw downwards
pub fn ring(c: &mut Cx, fr: &Front, uw: &[Fv], sg: &[Fv; 2], rw: &[Fv]) -> Fv { let z0 = Fv::default(); let mut r: Vec<Fv> = rw.iter().map(|x| c.elem(x.v.frob(129))).collect(); let mut a = z0.clone();
    let u: Vec<Fv> = uw.iter().chain(&fr.ub).map(|x| c.not(x)).collect();
    for j in (0..64).rev() { if j < 63 { for (x, y) in r.iter_mut().zip(rw) { if j > 0 { *x = c.mul(x, x); } else { c.enforce(x, x, y); *x = y.clone(); } } }
        let mut f: Vec<Fv> = u.iter().zip(r[..9].iter().chain(&r[19..])).map(|(x, y)| x.add(y)).collect(); let k = |i: usize| c.cf(F::k(RV[i])).add(&r[10].scalek(RV[i] ^ RV[i + 1])); let (v0, v1) = (k(0), k(2));
        f.push(c.mul_add(&r[11], &v0.add(&v1), &v0)); f.push(mle(c, &fr.lag, &[&r[9..10], &r[12..19]].concat())); let f = prod(c, &f); a = c.dot([(&f, &sg[j / 32]), (&a, &a)], &z0); } a }

#[derive(Clone, Copy)] #[repr(transparent)] struct J(usize);
#[cfg(not(target_arch = "wasm32"))] extern "C" { fn wk_init(c: *const u64, k: *mut u64) -> i32; fn wk_new(tn: i32, d: i32, t: i32) -> J; fn wk_trace(j: J, t: i32, w: *const u64, kb: i32, tb: i32, flip: i64); fn wk_top(j: J, r: i32); fn wk_low(j: J, s: i32, key: *const u64, tw: u64, o: *mut Dg);
    fn wk_col(j: J, x: i64, o: *mut u64); fn wk_get(j: J, p: i64, o: *mut u64); fn wk_copies(j: J, t: i32, kb: i32, rl: *const F, o: *mut F); fn wk_rows(j: J, t: i32, co: *const F, kb: i32, rl: *const F, o: *mut F); fn wk_p(j: J) -> *const [F8; 2];
    fn wk_draw(j: J, lt: i32, k: *const u64, s: *const F); fn wk_skip(j: J, t0: i32, t1: i32, o: *mut u128); fn wk_y(j: J, a: *const u128, i: i32, y: *mut F); fn wk_h(j: J, g: *const F, h: *mut F); fn wk_z(j: J, g: *const F, z: *const F, co: *mut F);
    fn wk_tower(o: *mut u64, s: *const u64, n: i64); fn wk_ntt(d: usize, s: usize, w: usize, m: i32, x0: u64, lim: u64, nz: usize, rec: i32) -> i32; fn wk_used(j: J, n: i32); fn wk_pre(j: J, k: i32, x: *const F); fn wk_round(j: J, k: i32, t: i32, x: *const F, o: *mut F); }
#[cfg(target_arch = "wasm32")] mod stubs { use super::*; pub unsafe fn wk_init(_c: *const u64, _k: *mut u64) -> i32 { unreachable!() } pub unsafe fn wk_new(_tn: i32, _d: i32, _t: i32) -> J { unreachable!() } pub unsafe fn wk_trace(_j: J, _t: i32, _w: *const u64, _kb: i32, _tb: i32, _flip: i64) { unreachable!() } pub unsafe fn wk_top(_j: J, _r: i32) { unreachable!() } pub unsafe fn wk_low(_j: J, _s: i32, _key: *const u64, _tw: u64, _o: *mut Dg) { unreachable!() } pub unsafe fn wk_col(_j: J, _x: i64, _o: *mut u64) { unreachable!() } pub unsafe fn wk_get(_j: J, _p: i64, _o: *mut u64) { unreachable!() } pub unsafe fn wk_copies(_j: J, _t: i32, _kb: i32, _rl: *const F, _o: *mut F) { unreachable!() } pub unsafe fn wk_rows(_j: J, _t: i32, _co: *const F, _kb: i32, _rl: *const F, _o: *mut F) { unreachable!() } pub unsafe fn wk_p(_j: J) -> *const [F8; 2] { unreachable!() } pub unsafe fn wk_draw(_j: J, _lt: i32, _k: *const u64, _s: *const F) { unreachable!() } pub unsafe fn wk_skip(_j: J, _t0: i32, _t1: i32, _o: *mut u128) { unreachable!() } pub unsafe fn wk_y(_j: J, _a: *const u128, _i: i32, _y: *mut F) { unreachable!() } pub unsafe fn wk_h(_j: J, _g: *const F, _h: *mut F) { unreachable!() } pub unsafe fn wk_z(_j: J, _g: *const F, _z: *const F, _co: *mut F) { unreachable!() } pub unsafe fn wk_tower(_o: *mut u64, _s: *const u64, _n: i64) { unreachable!() } pub unsafe fn wk_ntt(_d: usize, _s: usize, _w: usize, _m: i32, _x0: u64, _lim: u64, _nz: usize, _rec: i32) -> i32 { unreachable!() } pub unsafe fn wk_used(_j: J, _n: i32) { unreachable!() } pub unsafe fn wk_pre(_j: J, _k: i32, _x: *const F) { unreachable!() } pub unsafe fn wk_round(_j: J, _k: i32, _t: i32, _x: *const F, _o: *mut F) { unreachable!() } }
#[cfg(target_arch = "wasm32")] use stubs::*;
static POOL: Mutex<Vec<([usize; 3], usize)>> = Mutex::new(vec![]);
struct Job(J, [usize; 3]); impl Drop for Job { fn drop(&mut self) { POOL.lock().unwrap().push((self.1, self.0 .0)); } }
fn init() -> usize { static I: OnceLock<i32> = OnceLock::new(); *I.get_or_init(|| { let mut k = [0; 8]; let n = unsafe { wk_init(cantor().as_ptr(), k.as_mut_ptr()) }; assert!(k[..4] == RV && k[4..] == THETA); n }) as usize }
/// wide.c is only entered on CPUs that have its instructions; elsewhere wallets and validators use pcs::ntt
#[cfg(target_arch = "wasm32")] pub fn have() -> bool { false }
#[cfg(not(target_arch = "wasm32"))] pub fn have() -> bool { !cfg!(windows) && crate::tuned::GFNI && is_x86_feature_detected!("gfni") && is_x86_feature_detected!("vpclmulqdq") && is_x86_feature_detected!("avx512vbmi2") }
/// the message in the basis that ntt reads
pub fn tower(s: &[u64]) -> Vec<u64> { init(); let mut o = zeroed(s.len()); let n = s.len() & !7; o[..n].par_chunks_mut(4096).zip(s.par_chunks(4096)).for_each(|(o, s)| unsafe { wk_tower(o.as_mut_ptr(), s.as_ptr(), o.len() as _) }); o }
pub unsafe fn ntt(d: usize, s: usize, w: usize, m: usize, x0: u64, lim: u64, nz: usize) { let big = w << m >= 1 << 20; let l = wk_ntt(d, s, w, m as _, x0, lim, nz, !big as _) as usize;
    if big { (0..1u64 << l).into_par_iter().filter(|k| x0 + (k << (m - l)) < lim).for_each(|k| { let p = d + (8 * w * (k as usize) << (m - l)); ntt(p, p, w, m - l, x0 + (k << (m - l)), lim, nz.min(w << (m - l))) }); } }
fn job(sh: &Shape) -> Job { assert_eq!(init(), sh.rows);
    let k = [sh.cap() / 2048, sh.lv[0].d, sh.lv[0].t]; let mut p = POOL.lock().unwrap(); Job(match p.iter().position(|x| x.0 == k) { Some(i) => J(p.swap_remove(i).1), None => unsafe { wk_new(k[0] as _, k[1] as _, k[2] as _) } }, k) }
/// sum over groups of n entries, group i weighted by eq(r, i)
fn wsum2<T: Sync>(v: &[T], n: usize, r: &[F], f: impl Fn(&[T]) -> (F, F) + Sync) -> [F; 2] { let k = r.len().min(7); let (lo, hi) = (eq_table(&r[..k], F::ONE), eq_table(&r[k..], F::ONE));
    v.par_chunks(n << k).with_min_len(16).zip(&hi).map(|(c, e)| { let (mut a, mut b) = (Wide::zero(), Wide::zero()); for (p, l) in c.chunks(n).zip(&lo) { let (u, w) = f(p); a.acc(u.wide(l)); b.acc(w.wide(l)); } [a.red() * *e, b.red() * *e] }).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]) }
pub fn prove_wide(ci: &Circuit, key: &Dg, mut wit: Witness, log: bool, dbg: &mut Dbg) -> Option<Vec<u64>> { if !have() { return None; } unsafe {
    let sh = &ci.sh; let (ng, ln, lt, kb, nr, m0, lv) = (sh.ng(), sh.lanes, sh.nb - 11, ci.kb, sh.rows, sh.m(0), sh.lv[0]); let tn = (wit.used + 2047) / 2048; let flat = ci.tb == 0; let (kb, tb) = if flat { wit.ab.splice(0..0, vec![vec![]; (ln + 1) << 3]); (3, 2048 * tn) } else { (kb, ci.tb) }; assert!((2..=8).contains(&kb)); // a circuit without copies is all global
    let mut t0 = Instant::now(); let mut lap = |s: &str| { crate::tuned::lap(s, t0.elapsed().as_secs_f64() * 1e3); if log { eprint!("{} {:.1} | ", s, t0.elapsed().as_secs_f64() * 1e3); } t0 = Instant::now(); };
    let jb = job(sh); let j = jb.0; wk_used(j, tn as _); let (c, tr) = oracle(ci, key, wit.x[6]); let mut f0 = fmt(sh, 0); f0.mk = Some(tr.keys()[0]); let flip = dbg.flip.map_or(-1, |x| x as i64);
    (0..tn).into_par_iter().for_each(|t| wk_trace(j, t as _, wit.w.as_ptr(), kb as _, tb as _, flip)); ci.cache.1.lock().unwrap().push(std::mem::take(&mut wit.w)); lap("trace");
    (0..nr).into_par_iter().for_each(|r| wk_top(j, r as _)); lap("top");
    let cm = finish((0..lv.t).into_par_iter().map(|s| { let mut l: Vec<Dg> = zeroed(1 << lv.d); wk_low(j, s as _, kx(&f0.key(), 0).as_ptr(), if f0.keyed() { f0.tw(crate::keyed::T_LEAF, 0, 0) } else { 0 }, l.as_mut_ptr()); tree_at(l, f0, lv.d, s as u64) }).collect(), f0, lv.d, vec![]); lap("low");
    let mut ch = Ch { tr, c, p: vec![], replay: &[], cheat: dbg.cheat, mark: F::ZERO, nonce0: dbg.nonce0 }; ch.tr.fresh(&mut ch.c, &wit.x); ch.words(&cm.root);
    let th = ch.tr.chal().v; let mut p = Fv::pack(&ch.tr.more(&mut ch.c)).v; let ks: Vec<u64> = [ch.tr.more(&mut ch.c), ch.tr.more(&mut ch.c)].concat().iter().map(|k| k.v()).collect();
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect(); for _ in 0..ng { r.push(p); p = p.sq(); } let mut mu = vec![F::ONE, p]; for l in 1..=ln { mu.push(mu[l] * p); }
    // glue zerocheck: the dot index and the copy bits on 8 rows at a time, then row by row
    let top = wit.ab.split_off((ln + 1) << kb); for (l, t) in top.iter().enumerate() { for (n, x) in t.chunks(if l == ln { 8 } else { 1 }).enumerate() { wit.ab[(n & ((1 << kb) - 1)) * (ln + 1) + l].extend(x); } }
    let gl: Vec<usize> = (0..=ln).map(|l| (wit.ab[l].len() / if l == ln { 8 } else { 1 }).div_ceil(8).max(1)).collect(); let e8 = F8::pack(&eq_pre(&r[6 + kb..], F::ONE, 8 * gl.iter().max().unwrap())); let ab = &wit.ab;
    let ld = |l: usize, c: usize, i: usize, u: usize, g: usize| { let v = &ab[c * (ln + 1) + l]; let (p, m) = ((v.as_ptr() as *const u64).wrapping_add(6 * (8 * u * g + i)), ((1u32 << (v.len() / u).saturating_sub(8 * g).min(8)) - 1) as u8);
        let ix = _mm512_mullo_epi64(_mm512_setr_epi64(0, 6, 12, 18, 24, 30, 36, 42), _mm512_set1_epi64(u as i64)); (F8::gather(p, ix, m), F8::gather(p.add(3), ix, m)) };
    // dot lane: its sum on the grid {0, 1, inf}^3 gives three rounds
    let ed: Vec<F8> = e8[..gl[ln]].iter().flat_map(|e| (0..8).map(|i| e.mulk(_mm512_set1_epi64(dot_w(i) as i64)))).collect(); let t3 = |i: usize| (i & 1) + 3 * (i >> 1 & 1) + 9 * (i >> 2);
    let mut gr = eq_table(&r[6..6 + kb], mu[ln + 1]).par_iter().enumerate().map(|(c, w)| { let (mut s, mut v) = ([W8::zero(); 27], [[F8::zero(); 2]; 27]);
        for g in 0..gl[ln] { for i in 0..8 { let (a, b) = ld(ln, c, i, 8, g); v[t3(i)] = [a.mul(ed[8 * g + i]), b]; } for i in 0..27 { let u = if i >= 18 { 9 } else if i % 9 >= 6 { 3 } else { (i % 3 == 2) as usize }; if u > 0 { v[i] = [v[i - u][0].add(v[i - 2 * u][0]), v[i - u][1].add(v[i - 2 * u][1])]; } s[i].fma(v[i][0], v[i][1]); } }
        s.iter().map(|x| x.sum() * *w).collect::<Vec<F>>() }).reduce_with(|a, b| a.iter().zip(b).map(|(x, y)| *x + y).collect()).unwrap(); gr[0] = (1..8).fold(F::ZERO, |s, i| s + gr[t3(i)].mulk(kmul(dot_w(0), kinv(dot_w(i)))));
    let mut c8: Vec<Vec<Vec<[F8; 3]>>> = vec![];
    let (mut xz, mut claim, mut cols) = (vec![], F::ZERO, Vec::<Vec<T3>>::new()); let ad = |a: [F; 2], b: [F; 2]| [a[0] + b[0], a[1] + b[1]];
    for b in 3..ng + 6 { let mut h = [F::ZERO; 2];
        if b < 6 { for (i, e) in eq_table(&r[b + 1..6], F::ONE).iter().enumerate() { h[0] += *e * gr[t3(2 * i)]; h[1] += *e * gr[t3(2 * i) + 2]; } }
        else if b < 6 + kb { let w = eq_table(&r[b + 1..6 + kb], F::ONE);
            for (c, m) in c8.iter().rev().zip(mu.iter().rev()) { h = ad(h, c.par_chunks(2).zip(&w).map(|(p, w)| { let (mut s, mut t) = (W8::zero(), W8::zero());
                for ((x, y), e) in p[0].iter().zip(&p[1]).zip(&e8) { s.fma(x[0].mul(x[1]).add(x[2]), *e); t.fma(x[0].add(y[0]).mul(x[1].add(y[1])), *e); } [s.sum() * *w * *m, t.sum() * *w * *m] }).reduce(|| [F::ZERO; 2], ad)); }
            if b == 6 { for l in 0..ln { h[1] += mu[l + 1] * w.par_iter().enumerate().map(|(c, w)| { let mut t = W8::zero(); for g in 0..gl[l] { let (x, y) = (ld(l, 2 * c, 0, 1, g), ld(l, 2 * c + 1, 0, 1, g)); t.fma(x.0.add(y.0).mul(x.1.add(y.1)), e8[g]); } t.sum() * *w }).reduce(|| F::ZERO, |a, b| a + b); } } }
        else { if b == 6 + kb { cols = c8.drain(..).map(|c| c[0].iter().flat_map(|x| { let u = x.map(|y| y.un()); (0..8).map(move |i| [u[0][i], u[1][i], u[2][i]]) }).take(1 << (ng - kb)).collect()).collect(); }
            for (c, m) in cols.iter().zip(&mu[1..]) { let s = wsum2(c, 2, &r[b + 1..], pair); h[0] += *m * s[0]; h[1] += *m * s[1]; } }
        if r[b].is_zero() { return None; } let h1 = (claim + h[0]) * r[b].inv() + h[1]; let x = ch.send(&[h1, h[1]]); claim = h[0] + x * (h1 + x * h[1]); xz.push(x); for c in cols.iter_mut() { *c = fold3(c, x); } let (x8, y8) = (F8::all(&x), F8::all(&(x * x + x)));
        for c in c8.iter_mut() { *c = c.par_chunks_mut(2).map(|p| { let mut o = std::mem::take(&mut p[0]); for (u, v) in o.iter_mut().zip(&p[1]) { for i in 0..3 { u[i] = u[i].add(u[i].add(v[i]).mul(x8)); } } o }).collect(); }
        if b < 6 { gr = gr.chunks(3).map(|p| p[0] + x * (p[0] + p[1] + p[2] + x * p[2])).collect(); }
        if b == 5 { let e: Vec<[F8; 2]> = eq_table(&xz, F::ONE).iter().enumerate().map(|(i, e)| [F8::all(&e.mulk(dot_w(i))), F8::all(e)]).collect(); c8.push((0..1 << kb).into_par_iter().map(|c| (0..gl[ln]).map(|g| { let mut s = [W8::zero(); 3];
            for i in 0..8 { let (a, b) = ld(ln, c, i, 8, g); s[0].fma(a, e[i][0]); s[1].fma(b, e[i][1]); s[2].fma(a, b); } [s[0].red(), s[1].red(), s[2].red().mul(e[0][0])] }).collect()).collect()); }
        if b == 6 { for l in 0..ln { c8.insert(l, (0..1 << (kb - 1)).into_par_iter().map(|c| (0..gl[l]).map(|g| { let (u, v) = (ld(l, 2 * c, 0, 1, g), ld(l, 2 * c + 1, 0, 1, g)); let (p, q) = (u.0.add(v.0), u.1.add(v.1));
            let (a, b, mut s) = (u.0.add(p.mul(x8)), u.1.add(q.mul(x8)), W8::zero()); s.fma(a, b); s.fma(p.mul(q), y8); [a, b, s.red()] }).collect()).collect()); } } }
    drop(wit); lap("glue");
    wk_draw(j, lt as _, ks.as_ptr(), &th); let nt = rayon::current_num_threads().min(tn);
    let acc = (0..nt).into_par_iter().map(|i| { let mut a: Vec<u128> = zeroed(96 * 256); wk_skip(j, (tn * i / nt) as _, (tn * (i + 1) / nt) as _, a.as_mut_ptr()); a }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x ^= y; } a }).unwrap(); lap("skip");
    let (mut y, mut h, mut co) = ([F::ZERO; 8], vec![F::ZERO; 768], vec![F::ZERO; 1024]); for i in -1..8 { wk_y(j, acc.as_ptr(), i, y.as_mut_ptr()); }
    let g = ch.send(&y[..7]); wk_h(j, &g, h.as_mut_ptr()); let z = ch.send(&[&h[..255], &h[256..766]].concat());
    let mut s = z; for b in 0..10 { if b == 8 && s.is_zero() { return None; } h = h.chunks(2).map(|p| p[0] + s * *p.get(1).unwrap_or(&F::ZERO)).collect(); s = s * s + s; } let mut t = h[0]; wk_z(j, &g, &z, co.as_mut_ptr()); lap("H");
    let iy = (F::Y + F::Y2).inv(); let mut cubic = |ch: &mut Ch, s: [F; 3]| { let m = iy * (s[2] + s[0] + F::Y * (t + s[1]) + F::Y * F::Y2 * s[1]); let x = ch.send(&[s[0], m, s[1]]); t = s[0] + x * (t + m + s[1] + x * (m + x * s[1])); x };
    let (mut xs, mut x) = (vec![], F::ZERO);
    for k in 0..lt + 1 { wk_pre(j, k as _, &x);
        let s = (0..(tn + (2 << k) - 1) >> (k + 1)).into_par_iter().map(|i| { let mut o = [F::ZERO; 3]; wk_round(j, k as _, i as _, &x, o.as_mut_ptr()); o }).reduce(|| [F::ZERO; 3], |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]]);
        x = cubic(&mut ch, s); xs.push(x); if k == 0 { lap("fold"); } }
    let mut o = vec![F::ZERO; 5 << 14]; wk_pre(j, lt as i32 + 1, &x); wk_round(j, lt as i32 + 1, 0, &x, o.as_mut_ptr()); let mut zz = o.split_off(4 << 14); let mut gp = vec![F::ZERO; 14]; lap("tiles");
    for b in (0..14).rev() { let m = 1 << b; let mut s = [Wide::zero(); 3]; let my = |a: F| cmul(&F::Y, &a);
        for i in 0..m { let l: [F; 4] = std::array::from_fn(|k| o[i + (k << 14)]); let d: [F; 4] = std::array::from_fn(|k| l[k] + o[i + m + (k << 14)]); if l[3].is_zero() && d[3].is_zero() { continue; }
            s[0].acc((l[0] * l[1] + l[2]).wide(&l[3])); s[1].acc((d[0] * d[1]).wide(&d[3])); s[2].acc(((l[0] + my(d[0])) * (l[1] + my(d[1])) + l[2] + my(d[2])).wide(&(l[3] + my(d[3])))); }
        let x = cubic(&mut ch, s.map(|w| w.red())); gp[b] = x; for k in 0..4 { for i in k << 14..(k << 14) + m { o[i] = o[i] + x * (o[i] + o[i + m]); } } }
    let ev: Vec<F> = [o[0], o[1 << 14], o[2 << 14]].into_iter().chain(cols.iter().flat_map(|c| [c[0][0], c[0][1]])).collect(); let al = ch.send(&ev); let mut ap = vec![F::ONE]; for i in 0..6 + 3 * ln { ap.push(ap[i] * al); }
    let coef = { let w = |v: &[F], s: F| -> Vec<Fv> { v.iter().map(|x| ch.c.cf(*x * s)).collect() }; let (a, m, x) = (w(&ap, F::ONE), w(&mu, ap[6 + 3 * ln]), w(&xz[..3], F::ONE)); vals(&slot_coef(&mut ch.c, ln, &a, &m, &x)) }; lap("gates");
    let mut mm = left2([ap[1], ap[2], F::ONE], &eq_table(&gp[..6], F::ONE), &eq_table(&gp[6..], F::ONE)); let (mut zlo, mut rl) = (vec![], vec![]);
    for b in 0..8 { if b == 1 { zlo = zz.clone(); } let r = ch.send(&sc_msg(&mm, &zz)); mm = fold1(&mm, r); zz = fold1(&zz, r); rl.push(r); }
    let er = eq_table(&rl[1..8], F::ONE); let s0 = ch.send(&zlo.chunks(128).map(|c| dot(c, &er)).collect::<Vec<_>>()); let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v; lap("lin");
    // row rounds on columns (weight, witness): local slots folded over the copies, global positions, 64 conjugates
    let (sc, xg, nl) = (rl.iter().fold(F::ONE, |s, x| s * *x), &xz[3..], if flat { 0 } else { 4096 * tn >> kb }); let (rc, rh) = (eq_table(&xg[..kb], F::ONE), eq_table(&xg[kb..], F::ONE));
    let mut at: std::collections::HashMap<usize, usize> = Default::default(); let mut pos: Vec<usize> = (0..2 * tb).collect(); const G0: usize = 80; let aw = nr - G0; let mut av = vec![F::ZERO; (nl + pos.len()) * aw];
    let mut put = |v: u32, loc: bool, u: F| { let (b, w) = (v as usize >> 8, v as usize & 255); let p = 2 * b + (w & 1);
        let c = if loc { 2 * (b >> kb) + (w & 1) } else if b < tb { nl + p } else { *at.entry(p).or_insert_with(|| { pos.push(p); av.resize(av.len() + aw, F::ZERO); nl + pos.len() - 1 }) }; av[c * aw + w / 2 - G0] += u; };
    for s in 0..NS { let cf = coef[s] * sc; for n in 0..ci.rep[s].ptr.len() { let u = cf * rh[n]; for e in ci.rep[s].row(n) { put(e.0, e.0 as usize >> 8 >= ci.tb, cmul(&e.1, &u)); } }
        for n in 0..ci.top[s].ptr.len() { let u = cf * rh[ci.rep[s].ptr.len() + (n >> kb)] * rc[n & ((1 << kb) - 1)]; for e in ci.top[s].row(n) { put(e.0, false, cmul(&e.1, &u)); } } }
    for (i, e) in eq_table(&xz[..3], sc * ap[5 + 3 * ln]).iter().enumerate() { put(sh.one() + i as u32, false, *e); }
    lap("put"); let nh = nr - 64; let mut wv: Vec<F> = zeroed((nl + pos.len()) * nh); let (wl, wg) = wv.split_at_mut(nl * nh); wl.par_chunks_mut(nh * 4096 >> kb).enumerate().for_each(|(t, o)| wk_copies(j, t as _, kb as _, rc.as_ptr(), o.as_mut_ptr()));
    for (o, p) in wg.chunks_mut(nh).zip(&pos) { let mut w = [0; 128]; wk_get(j, *p as _, w.as_mut_ptr()); for (a, b) in o.iter_mut().zip(w) { *a = F::k(b); } }
    let mut ee = vec![F::ZERO; 64 * 128]; for q in 0..128 { let (mut a, mut b) = (s0 * er[q], (s1 * er[q]).frob(32)); for i in 0..32 { ee[128 * i + q] = a; ee[128 * (i + 32) + q] = b; a = a.sq(); b = b.sq(); } }
    let mut uu = conj_rows(&zlo, nr); let (mut rr, g0, n) = (vec![], G0 - 64, nh); lap("copies");
    let nc = nl + pos.len(); let g8 = |v: &[F], n: usize, g: usize, i: usize| F8::gather(v.as_ptr().add(8 * g * n + i) as _, _mm512_mullo_epi64(_mm512_setr_epi64(0, 3, 6, 9, 12, 15, 18, 21), _mm512_set1_epi64(n as i64)), ((1u32 << (nc - 8 * g).min(8)) - 1) as u8);
    let mut t8: Vec<[F8; 2]> = (0..nc.div_ceil(8) * n).into_par_iter().with_min_len(256).map(|i| [if i % n >= g0 { g8(&av, aw, i / n, i % n - g0) } else { F8::zero() }, g8(&wv, n, i / n, i % n)]).collect();
    for b in 0..6 { let (h, lo, z) = (sc_msg(&ee, &uu), g0 >> (b + 1), [F8::zero(); 2]);
        let s = t8.par_chunks(n).with_min_len(32).fold(|| [W8::zero(); 2], |mut w, c| { for p in c.chunks(2 << b).skip(lo) { let (p, q) = (p[0], *p.get(1 << b).unwrap_or(&z)); w[0].fma(p[0], p[1]); w[1].fma(p[0].add(q[0]), p[1].add(q[1])); } w }).map(|w| w.map(|x| x.sum())).reduce(|| [F::ZERO; 2], ad); let s = ad(s, h);
        let r = ch.send(&s); rr.push(r); ee = fold1(&ee, r); uu = fold1(&uu, r); let r = F8::all(&r);
        t8.par_chunks_mut(n).with_min_len(32).for_each(|c| for (k, p) in c.chunks_mut(2 << b).enumerate() { let q = *p.get(1 << b).unwrap_or(&z); for i in (k < lo) as usize..2 { p[0][i] = p[0][i].add(p[0][i].add(q[i]).mul(r)); } }); }
    let [mut av, wv]: [Vec<F>; 2] = [0, 1].map(|i| t8.chunks(n).flat_map(|c| c[0][i].un()).take(nc).collect());
    lap("rows"); let (comb, mut w0) = (eq_table(&rr, F::ONE), zeroed::<F>(4096 * tn >> kb)); w0.par_chunks_mut(4096 >> kb).enumerate().for_each(|(t, o)| wk_rows(j, t as _, comb.as_ptr(), kb as _, rc.as_ptr(), o.as_mut_ptr()));
    let pp = std::slice::from_raw_parts(wk_p(j), 512 * tn); w0.truncate(nl); w0.extend(pos.iter().map(|p| pp[p / 8][0].un()[p % 8])); let mut h = sc_msg(&ee, &uu); h[1] += dot(&av, &w0) + dot(&av, &wv); let r = ch.send(&h); ee = fold1(&ee, r); for e in &mut av { *e = *e * r; }
    let (r8, mut f) = (F8::all(&r), zeroed::<F>(sh.dim(0))); f[4096 * tn..].fill(F::ZERO); f.par_chunks_mut(8).zip(pp).with_min_len(512).for_each(|(o, p)| o.copy_from_slice(&p[0].add(p[0].add(p[1]).mul(r8)).un())); lap("f");
    let phi = LinMap::new(&skip().fb.iter().map(|e| dot(e, &ee)).collect::<Vec<_>>()); let (el, et) = (eq_table(&[rl[0], xs[lt]], F::ONE), eq_table(&xs[..lt], F::ONE)); let base = F8::pack(&(0..4096).map(|p| el[p & 3] * co[p >> 2]).collect::<Vec<_>>());
    let c8 = F8::pack(&rc.iter().flat_map(|x| [*x, *x]).collect::<Vec<_>>()); let mut a: Vec<F> = zeroed(1 << m0);
    a.par_chunks_mut(4096).enumerate().for_each(|(t, o)| { let e = F8::all(&et[t]); for (g, o) in o.chunks_mut(8).enumerate() { let q = 2 * (512 * t + g >> (kb - 2));
        let v = if q < nl { F8::all(&av[q]).mask(0x55).add(F8::all(&av[q + 1]).mask(0xaa)).mul(c8[g % c8.len()]) } else { F8::zero() }.un();
        for ((o, u), v) in o.iter_mut().zip(base[g].mul(e).un()).zip(v) { *o = v + phi.word(0, u.0[0]) + phi.word(1, u.0[1]) + phi.word(2, u.0[2]); } } });
    for (p, e) in pos.iter().zip(&av[nl..]) { a[*p] += *e; } lap("A");
    tail(&mut ch, sh, f, a, cm, &mut |xs, _| xs.iter().map(|&x| { let mut o = vec![0; f0.total()]; wk_col(j, x as _, o.as_mut_ptr()); o }).collect(), &mut lap).map(|_| { if log { eprintln!(); } ch.p }) } }
/// u[128 j + q] = (sum_i (X^i)^(2^-j) z[128 i + q])^(2^j) = sum_i X^i z^(2^j)
fn conj_rows(z: &[F], nr: usize) -> Vec<F> { let mut o = vec![F::ZERO; 64 * 128]; let fm: &Vec<LinMap> = { static M: OnceLock<Vec<LinMap>> = OnceLock::new(); M.get_or_init(|| (0..8).map(|j| LinMap::new(&skip().fb.iter().map(|e| e[8 * j]).collect::<Vec<_>>())).collect()) };
    let y: Vec<Vec<F>> = (0..nr).map(|q| moore_mul(&(0..64).map(|i| z[i * 128 + q]).collect::<Vec<_>>())).collect();
    o.par_chunks_mut(128).enumerate().for_each(|(j, o)| for q in 0..nr { let (u, m) = (y[q][j].frob(j % 8), &fm[j / 8]); o[q] = m.word(0, u.0[0]) + m.word(1, u.0[1]) + m.word(2, u.0[2]); }); o }
