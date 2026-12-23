//! The 2^14-bit block: one BLAKE3 compression, a 1-of-3 child selector, a 64-bit adder and a 64-bit AND.
use crate::field::*; use crate::hash::*;
use std::sync::OnceLock;
pub const J_M: usize = 168; pub const J_K: usize = 176; pub const J_CUR: usize = 180; pub const J_OUT: usize = 184;
pub const J_T: usize = 166; /// length in bits 0..8, flags in bits 32..40, control in bits 56..63 (one, then a select bit per 128-bit half of the 12 input words)
pub const J_LF: usize = 167; pub const CTL: usize = 56; const LFM: u64 = 0xff_0000_00ff;
/// J_CO: bit 0 = carry out, bit 1 = carry in
pub const J_X: usize = 188; pub const J_Y: usize = 189; pub const J_C: usize = 190; pub const J_CO: usize = 191; pub const J_AND: usize = 192;
pub const J_AUX: usize = 193; pub const J_IO: usize = 166; pub const RW: usize = 192;
/// The last four c-sums are not stored (the output words determine them); storage index of the other 32-bit values.
pub const fn gone(q: usize) -> bool { q >= 312 && q % 6 == 5 }
pub const fn zq(q: usize) -> usize { if q < 312 { q } else { q - (q - 312) / 6 } }
pub const fn child(j: usize) -> usize { [J_K, J_M, J_M + 4][j] }

/// Fill the derived words of z from its inputs and write the columns Az, Bz (192 words each).
pub fn trace(z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
    let m: [u32; 16] = std::array::from_fn(|i| (z[J_M + i / 2] >> (32 * (i & 1))) as u32);
    let one = 0u32.wrapping_sub((z[J_LF] >> CTL & 1) as u32);
    let mut v: [u32; 16] = std::array::from_fn(|i| if i < 8 { (z[J_K + i / 2] >> (32 * (i & 1))) as u32 } else if i < 12 { IV[i - 8] & one } else { ([z[J_T], z[J_LF] & LFM][(i - 12) / 2] >> (32 * (i & 1))) as u32 });
    let mut zz = [0u32; 336]; let mut aa = [0u32; 336]; let mut bb = [0u32; 336]; let mut q = 0;
    const L: u32 = 0x7fffffff;
    for r in 0..7 { for g in 0..8 { let [ia, ib, ic, id] = GI[g];
        for hf in 0..2 { let mm = m[SCHED[r][2 * g + hf]];
            aa[q] = v[ia] ^ mm; bb[q] = v[ib] ^ mm; let mj = (aa[q] & bb[q]) ^ mm; zz[q] = mj;
            let s = v[ia] ^ v[ib] ^ mm; let y = mj << 1; let o = s.wrapping_add(y);
            zz[q + 1] = o; aa[q + 1] = (o ^ y) & L; bb[q + 1] = (o ^ s) & L; v[ia] = o;
            v[id] = (v[id] ^ o).rotate_right([16, 8][hf]);
            let o = v[ic].wrapping_add(v[id]); zz[q + 2] = o; aa[q + 2] = (o ^ v[id]) & L; bb[q + 2] = (o ^ v[ic]) & L; v[ic] = o;
            v[ib] = (v[ib] ^ o).rotate_right([12, 7][hf]); q += 3; } } }
    let p = |x: &[u32], j: usize| x[2 * j] as u64 | (x[2 * j + 1] as u64) << 32;
    for q in 312..336 { if !gone(q) { zz[zq(q)] = zz[q]; } } for j in 0..166 { z[j] = p(&zz, j); }
    for j in 0..168 { a[j] = p(&aa, j); b[j] = p(&bb, j); }
    let o: [u32; 8] = std::array::from_fn(|i| v[i] ^ v[i + 8]);
    for w in 0..4 { z[J_OUT + w] = p(&o, w); }
    for j in 168..RW { a[j] = 0; b[j] = 0; }
    for j in 0..3 { for w in 0..4 { a[168 + 4 * j + w] = 0u64.wrapping_sub(z[J_LF] >> (CTL + 1 + 2 * j + w / 2) & 1); b[168 + 4 * j + w] = z[J_CUR + w] ^ z[child(j) + w]; } }
    for w in 0..4 { a[187 + w] = 0u64.wrapping_sub(z[J_LF] >> 63); b[187 + w] = z[J_CUR + w] ^ z[J_K + w] ^ p(&v[8..], w); }
    let (x, y) = (z[J_X], z[J_Y]); let s = x as u128 + y as u128 + (z[J_CO] >> 1 & 1) as u128;
    let c = s as u64 ^ x ^ y; z[J_C] = c; z[J_CO] = z[J_CO] & 2 | (s >> 64) as u64; z[J_AND] = x & y;
    a[184] = x ^ c; b[184] = y ^ c; a[186] = x; b[186] = y;
}

type S<T> = Vec<T>;
/// column / row index of bit i of word j
pub fn ix(j: usize, i: usize) -> usize { i * 256 + j }
/// (A v, B v, C v) over any characteristic-2 module, by running the linear part of the block on v = col.
pub fn apply<T: Clone + Default>(col: impl Fn(usize) -> T, bx: impl Fn(&T, &T) -> T) -> [Vec<T>; 3] {
        let mut rows: [Vec<T>; 3] = std::array::from_fn(|_| vec![T::default(); 1 << 14]); let z = T::default;
        let xor = |a: &S<T>, b: &S<T>| -> S<T> { a.iter().zip(b).map(|(x, y)| bx(x, y)).collect() }; let ror = |mut a: S<T>, n: usize| { a.rotate_left(n); a };
        let w32 = |q: usize| -> S<T> { (0..32).map(|i| col(ix(q / 2, 32 * (q & 1) + i))).collect() }; let w64 = |j: usize| -> S<T> { (0..64).map(|i| col(ix(j, i))).collect() };
        let mut put = |w: usize, off: usize, t: [&S<T>; 3]| for k in 0..3 { for (i, e) in t[k].iter().enumerate() { rows[k][ix(w, off + i)] = e.clone(); } };
        let one = col(ix(J_LF, CTL));
        let mut v: Vec<S<T>> = (0..16).map(|i| if i < 8 { w32(2 * J_K + i) } else if i < 12 { (0..32).map(|b| if IV[i - 8] >> b & 1 == 1 { one.clone() } else { z() }).collect() } else { let mut w = w32(2 * J_T + i - 12); if i >= 14 { for b in 8..32 { w[b] = z(); } } w }).collect();
        let mut q = 0;
        let add = |s: &S<T>, y: &S<T>, o: &S<T>| -> [S<T>; 3] { let c = xor(&xor(s, y), o); let mut a = xor(o, y); let mut b = xor(o, s); a[31] = z(); b[31] = z();
            let cc: S<T> = (0..32).map(|i| if i < 31 { bx(&c[i], &c[i + 1]) } else { c[0].clone() }).collect(); [a, b, cc] };
        for r in 0..7 { for g in 0..8 { let [ia, ib, ic, id] = GI[g]; for hf in 0..2 {
            let mm = w32(2 * J_M + SCHED[r][2 * g + hf]); let mj = w32(zq(q));
            put(q / 2, 32 * (q & 1), [&xor(&v[ia], &mm), &xor(&v[ib], &mm), &xor(&mj, &mm)]);
            let s = xor(&xor(&v[ia], &v[ib]), &mm); let y: S<T> = (0..32).map(|i| if i == 0 { z() } else { mj[i - 1].clone() }).collect();
            let o = w32(zq(q + 1)); let t = add(&s, &y, &o); put((q + 1) / 2, 32 * ((q + 1) & 1), [&t[0], &t[1], &t[2]]);
            v[id] = ror(xor(&v[id], &o), [16, 8][hf]); v[ia] = o;
            let o = if gone(q + 2) { xor(&w32(2 * J_OUT + ic - 8), &w32(zq(312 + 6 * (ic - 8) + 4))) } else { w32(zq(q + 2)) }; let t = add(&v[ic], &v[id], &o); put((q + 2) / 2, 32 * (q & 1), [&t[0], &t[1], &t[2]]);
            v[ib] = ror(xor(&v[ib], &o), [12, 7][hf]); v[ic] = o; q += 3; } } }
        let z64: S<T> = vec![z(); 64]; let z32: S<T> = vec![z(); 32];
        for j in 0..3 { for w in 0..4 { put(168 + 4 * j + w, 0, [&vec![col(ix(J_LF, CTL + 1 + 2 * j + w / 2)); 64], &xor(&w64(J_CUR + w), &w64(child(j) + w)), &z64]); } }
        for i in 0..8 { put(180 + i / 2, 32 * (i & 1), [&z32, &z32, &xor(&w32(2 * J_OUT + i), &xor(&v[i], &v[i + 8]))]); }
        for i in 0..8 { put(187 + i / 2, 32 * (i & 1), [&vec![col(ix(J_LF, 63)); 32], &xor(&xor(&w32(2 * J_CUR + i), &w32(2 * J_K + i)), &v[8 + i]), &z32]); }
        let (x, y, c, co) = (w64(J_X), w64(J_Y), w64(J_C), w64(J_CO));
        let cc: S<T> = (0..64).map(|i| bx(&c[i], if i < 63 { &c[i + 1] } else { &co[0] })).collect();
        put(184, 0, [&xor(&x, &c), &xor(&y, &c), &cc]);
        let l: S<T> = (0..64).map(|i| if i == 0 { z() } else if i == 1 { bx(&c[0], &co[1]) } else { co[i].clone() }).collect();
        put(185, 0, [&z64, &z64, &l]); put(186, 0, [&x, &y, &w64(J_AND)]);
        rows
}
/// The matrices A, B, C over F2 in CSR form; row and column index = bit*256 + word.
pub struct Mats { pub ptr: [Vec<u32>; 3], pub col: [Vec<u16>; 3] }
pub fn mats() -> &'static Mats { static M: OnceLock<Mats> = OnceLock::new();
    M.get_or_init(|| { let rows = apply(|y| vec![y as u16], |a, b| { let mut v = [&a[..], b].concat(); v.sort(); let mut o = vec![]; for e in v { if o.last() == Some(&e) { o.pop(); } else { o.push(e); } } o });
        let mut m = Mats { ptr: Default::default(), col: Default::default() };
        for k in 0..3 { m.ptr[k].push(0); for r in &rows[k] { m.col[k].extend(r); m.ptr[k].push(m.col[k].len() as u32); } } m }) }
/// A kind of narrow block. The glue reaches the words from io on: eight aligned words at public hold the statement in the public block,
/// five words at adder are laid out as J_X to J_AND, and the words from aux on are free. left and right multiply by the matrices, as in fast::KINDS.
pub struct Kind { pub name: &'static str, pub io: usize, pub public: usize, pub adder: usize, pub aux: usize, pub trace: fn(&mut [u64], &mut [u64; RW], &mut [u64; RW]), pub mats: fn() -> &'static Mats,
    pub left: fn([F; 3], &[F], &[F]) -> Vec<F>, pub right: fn(&[F], &[F], &[F]) -> Vec<crate::fast::F8> }
impl PartialEq for Kind { fn eq(&self, o: &Kind) -> bool { self.name == o.name } }
impl std::fmt::Debug for Kind { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(self.name) } }
pub static BLAKE3: Kind = Kind { name: "blake3", io: J_IO, public: J_M, adder: J_X, aux: J_AUX, trace, mats, left: left_mul, right: crate::fast::block_right };
/// Lagrange basis of D = span(b_0..b_5) at z: s_6(z)/(z + d_i).
pub fn lagrange(z: F) -> Vec<F> {
    let d: Vec<F> = (0..64).map(|i| z + F::k(omega(i))).collect();
    let mut pre = vec![F::ONE; 65]; for i in 0..64 { pre[i + 1] = pre[i] * d[i]; }
    let mut o = vec![F::ZERO; 64]; let mut suf = F::ONE; for i in (0..64).rev() { o[i] = pre[i] * suf; suf = suf * d[i]; } o
}
/// u^T (c0 A + c1 B + c2 C) with u = lo(bit) x ew(word).
pub fn left_mul(c: [F; 3], lo: &[F], ew: &[F]) -> Vec<F> {
    let m = mats(); let mut o = vec![F::ZERO; 1 << 14];
    for k in 0..3 { if c[k].is_zero() { continue; } for i in 0..64 { let ci = c[k] * lo[i]; for j in 0..RW { let r = ix(j, i); let (s, e) = (m.ptr[k][r] as usize, m.ptr[k][r + 1] as usize);
        if s < e { let u = ci * ew[j]; for &y in &m.col[k][s..e] { unsafe { *o.get_unchecked_mut(y as usize) += u; } } } } } }
    o
}
/// Does z satisfy Az o Bz = Cz (slow reference check)?
pub fn check(z: &[u64]) -> bool { let m = mats();
    let ev = |k: usize, r: usize| m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize].iter().fold(0, |s, &y| s ^ (z[y as usize & 255] >> (y >> 8) & 1));
    (0..1 << 14).all(|r| ev(0, r) & ev(1, r) == ev(2, r)) }
