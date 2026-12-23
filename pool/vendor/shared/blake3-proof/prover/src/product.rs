//! Product lane: rows prod_L = prod_R, 5 gates a side, gate = prod_{j<4}(u_j v_j + s); u, v, s fixed F-linear forms in committed bits.
use crate::field::*; use crate::verify::dot; use rayon::prelude::*; use crate::arch::*; use std::{collections::HashMap, ops::{Add, Mul}};
#[derive(Clone)] pub struct Tab { pub v: [F; 8], pub a: [F; 8] }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Class { pub n: u8, pub l: Vec<(u8, u8, u32)> }
/// 64 rows at once. D: digit lookup (w[g] = first bit word, first product word); Fr: word w+row to the power 2^b, plus a bit; Fw: three words
#[derive(Clone, Copy, PartialEq)] pub enum Leaf { Z, D(u32, [[u32; 2]; 4]), Fr(u32, u8, bool), Fw(u32) }
pub type Gate = [Leaf; 9];
#[derive(Clone, Default)] pub struct Xl { pub tab: Vec<Tab>, pub cls: Vec<Class>, pub rows: Vec<[Gate; 10]>, cid: HashMap<Class, u32>, uses: Vec<Vec<(u32, u32, u8, u8)>>, fro: Vec<[u64; 64]>, fb: Vec<u64>, kinds: Vec<(usize, [F8; 8])>, maps: Vec<[u8; 64]>, k0: Vec<Result<F, Box<[F8; 8]>>>, cf: Vec<(u32, F)>, pub nw: usize, pub placed: usize, pos: Vec<u32>, cols: Vec<Vec<(u32, u8, u32)>>, by: Digits }
/// Eight places: one column of eight consecutive blocks, or a list (word, block); absent lanes are masked.
#[derive(Clone)] enum Places { Run(u32, u32), List(u8, [i32; 8], [i32; 8]) }
/// Digits that the same classes read, eight at a time. A group has nm monomials, its uses, and its chunks; chunk c has places at p + nm c and, for use u, leaves at l + (uses) c + u.
#[derive(Clone, Default)] struct Group { nm: usize, uses: Vec<u32>, chunks: usize, p: usize, l: usize }
#[derive(Clone, Default)] struct Digits { groups: Vec<Group>, places: Vec<Places>, leaves: Vec<[i32; 8]>, /** per use: (kind, coefficient) of each monomial */ kind: Vec<Vec<(u32, F)>>,
    /** places of whole words, 8 or 24 per entry of fb */ whole: Vec<Vec<Places>>, /** (leaf, entry of fb, power, plus one) */ fr: Vec<(i32, u32, u8, bool)>, /** (leaf, class) with a constant term */ kon: Vec<(i32, u32)> }
impl Places {
    fn of(p: &[u32]) -> Places { if p.len() == 8 && p[0] >> 8 & 7 == 0 && (0..8).all(|i| p[i] == p[0] + 256 * i as u32) { return Places::Run(p[0] & 255, p[0] >> 11); }
        let f = |g: fn(u32) -> u32| std::array::from_fn(|i| p.get(i).map_or(0, |x| 3 * g(*x) as i32)); Places::List(((1u16 << p.len()) - 1) as u8, f(|x| x & 255), f(|x| x >> 8)) }
    #[inline(always)] fn weights(&self, ej: &[F], eb: &[F], e8: &[F8]) -> F8 { match self { Places::Run(j, b) => F8::sp(ej[*j as usize]) * e8[*b as usize], Places::List(m, j, b) => gather(ej, j, *m) * gather(eb, b, *m) } } }
#[inline(always)] fn gather(a: &[F], i: &[i32; 8], m: u8) -> F8 { unsafe { let i = _mm256_loadu_si256(i.as_ptr() as _); F8([0, 1, 2].map(|k| _mm512_mask_i32gather_epi64::<8>(_mm512_setzero_si512(), m, i, (a.as_ptr() as *const i64).add(k) as _))) } }
/// One value per leaf, twelve vectors per group of rows, and a last vector for absent leaves.
pub struct ByLeaf(pub Vec<F8>);
impl ByLeaf { fn at(leaf: usize) -> i32 { let (g, s) = (leaf / 90, leaf % 90); (24 * (12 * g + s / 8) + s % 8) as i32 }
    #[inline(always)] fn get(&self, i: i32) -> F { unsafe { let p = (self.0.as_ptr() as *const u64).add(i as usize); F([*p, *p.add(8), *p.add(16)]) } }
    #[inline(always)] fn add(&mut self, i: i32, v: F) { unsafe { let p = (self.0.as_mut_ptr() as *mut u64).add(i as usize); *p ^= v.0[0]; *p.add(8) ^= v.0[1]; *p.add(16) ^= v.0[2]; } }
    #[inline(always)] fn gather(&self, i: &[i32; 8]) -> F8 { unsafe { let i = _mm256_loadu_si256(i.as_ptr() as _); F8([0, 8, 16].map(|k| _mm512_i32gather_epi64::<8>(i, (self.0.as_ptr() as *const i64).add(k) as _))) } }
    /// sums over the groups, with weights e: entry 9 gate + slot
    pub fn over_groups(&self, e: &[F]) -> Vec<F> { let (e, mut s): (Vec<_>, _) = (e.iter().map(k6).collect(), [F8::sp(F::ZERO); 12]);
        for (v, e) in self.0[..self.0.len() - 1].chunks(12 * 32).zip(e.chunks(32)) { for k in 0..12 { let mut a = Acc::new(); for (v, e) in v.chunks_exact(12).zip(e) { a.mac(&K6::of(v[k]), &K6::all(e)); } s[k] = s[k] + a.red(); } } (0..90).map(|i| s[i / 8].get(i % 8)).collect() }
    /// sums within each group, with weights e[9 gate + slot]
    pub fn in_groups(&self, e: &[F]) -> Vec<F> { let e = F8::pack(e); self.0.chunks_exact(12).map(|v| dot8(v, &e)).collect() } }
/// An operand with its sums of limbs, and the six products of such operands, unreduced.
#[derive(Clone, Copy)] struct K6([__m512i; 6]);
struct Acc([__m512i; 12]);
fn k6(a: &F) -> [u64; 6] { let [x, y, z] = a.0; [x, y, z, x ^ y, x ^ z, y ^ z] }
impl K6 { #[inline(always)] fn of(a: F8) -> K6 { unsafe { let [x, y, z] = a.0; K6([x, y, z, _mm512_xor_si512(x, y), _mm512_xor_si512(x, z), _mm512_xor_si512(y, z)]) } }
    #[inline(always)] fn all(a: &[u64; 6]) -> K6 { unsafe { K6(a.map(|x| _mm512_set1_epi64(x as i64))) } } }
impl Acc { #[inline(always)] fn new() -> Acc { unsafe { Acc([_mm512_setzero_si512(); 12]) } }
    #[inline(always)] fn mac(&mut self, a: &K6, b: &K6) { unsafe { for i in 0..6 { self.0[i] = _mm512_xor_si512(self.0[i], crate::lane::clm::<0>(a.0[i], b.0[i])); self.0[6 + i] = _mm512_xor_si512(self.0[6 + i], crate::lane::clm::<0x11>(a.0[i], b.0[i])); } } }
    #[inline(always)] fn red(&self) -> F8 { unsafe { let t = |p, q, r| _mm512_ternarylogic_epi64::<0x96>(p, q, r); let h = |p: &[__m512i]| { let u = _mm512_xor_si512(p[0], p[5]); [t(u, p[1], p[2]), _mm512_xor_si512(u, p[3]), t(p[4], p[0], p[1])] };
        let (u, v) = (h(&self.0[..6]), h(&self.0[6..])); F8::rd([u[0], v[0], u[1], v[1], u[2], v[2]]) } } }
fn dot8(a: &[F8], b: &[F8]) -> F { let mut s = Acc::new(); for (x, y) in a.iter().zip(b) { s.mac(&K6::of(*x), &K6::of(*y)); } s.red().sum() }
fn mono(w: [u32; 2], m: u8) -> usize { (if m & (m - 1) == 0 { w[0] + m.trailing_zeros() } else { w[1] + m.max(4) as u32 - 4 }) as usize }
pub const NPAD: usize = 18;
/// (row, gate, slot) of dummy pad i; gate index = side + 2 * number
pub fn dummy(i: usize) -> (usize, usize, usize) { if i < 2 { (1, i, 0) } else if i < 10 { (0, i, 0) } else if i == 10 { (0, 1, 0) } else { (0, 0, i - 10) } }
pub fn wpad(i: usize) -> (usize, usize) { (42 + 3 * (i & 1), 97 + i / 2) }
pub fn gatew(x: &[F]) -> Vec<F> { let mut e = eq_table(&x[..3], F::ONE + x[3]); e.extend(eq_table(&x[..1], x[3])); e }
pub trait Fl: Copy + Send + Sync + Add<Output = Self> + Mul<Output = Self> { type W: Copy + Send; fn w(self, o: Self) -> Self::W; fn z() -> Self::W; fn ac(a: &mut Self::W, b: Self::W); fn rd(a: Self::W) -> Self; fn sp(a: F) -> Self; fn sum(self) -> F; }
impl Fl for F { type W = Wide; #[inline(always)] fn w(self, o: F) -> Wide { self.wide(&o) } fn z() -> Wide { Wide::zero() } #[inline(always)] fn ac(a: &mut Wide, b: Wide) { a.acc(b) } #[inline(always)] fn rd(a: Wide) -> F { a.red() } fn sp(a: F) -> F { a } fn sum(self) -> F { self } }
/// eight elements, one plane per limb
#[derive(Clone, Copy)] pub struct F8(pub [__m512i; 3]); unsafe impl Zeroable for F8 {}
impl F8 { pub fn get(&self, l: usize) -> F { let u: &[u64; 24] = unsafe { std::mem::transmute(self) }; F([u[l], u[8 + l], u[16 + l]]) } #[inline(always)] pub fn set(&mut self, l: usize, v: F) { let u: &mut [u64; 24] = unsafe { std::mem::transmute(self) }; (u[l], u[8 + l], u[16 + l]) = (v.0[0], v.0[1], v.0[2]); }
    pub fn pack(v: &[F]) -> Vec<F8> { v.chunks(8).map(|c| { let mut o = F8::sp(F::ZERO); for (l, x) in c.iter().enumerate() { o.set(l, *x); } o }).collect() } }
impl Add for F8 { type Output = F8; #[inline(always)] fn add(self, o: F8) -> F8 { unsafe { F8([_mm512_xor_si512(self.0[0], o.0[0]), _mm512_xor_si512(self.0[1], o.0[1]), _mm512_xor_si512(self.0[2], o.0[2])]) } } }
impl Mul for F8 { type Output = F8; #[inline(always)] fn mul(self, o: F8) -> F8 { F8::rd(self.w(o)) } }
impl Fl for F8 { type W = [__m512i; 6];
    #[inline(always)] fn w(self, o: F8) -> Self::W { unsafe { let ([a, b, c], [d, e, f]) = (self.0, o.0); let x = |p, q| _mm512_xor_si512(p, q); let t = |p, q, r| _mm512_ternarylogic_epi64::<0x96>(p, q, r); let (ab, ac, bc, de, df, ef) = (x(a, b), x(a, c), x(b, c), x(d, e), x(d, f), x(e, f));
        macro_rules! h { ($i:expr) => {{ let m = |p, q| crate::lane::clm::<$i>(p, q); let (p0, p1, q12) = (m(a, d), m(b, e), m(bc, ef)); let u = x(p0, q12); [t(u, p1, m(c, f)), x(u, m(ab, de)), t(m(ac, df), p0, p1)] }} }
        let (u, v) = (h!(0x00), h!(0x11)); [u[0], v[0], u[1], v[1], u[2], v[2]] } }
    #[inline(always)] fn z() -> Self::W { unsafe { [_mm512_setzero_si512(); 6] } } #[inline(always)] fn ac(a: &mut Self::W, b: Self::W) { for i in 0..6 { a[i] = unsafe { _mm512_xor_si512(a[i], b[i]) }; } }
    #[inline(always)] fn rd(a: Self::W) -> F8 { unsafe { let r = |e, o| { let (lo, hi) = (_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o)); let h = _mm512_ternarylogic_epi64::<0x96>(hi, _mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi));
        _mm512_ternarylogic_epi64::<0x96>(lo, h, _mm512_ternarylogic_epi64::<0x96>(_mm512_slli_epi64::<1>(h), _mm512_slli_epi64::<3>(h), _mm512_slli_epi64::<4>(h))) }; F8([r(a[0], a[1]), r(a[2], a[3]), r(a[4], a[5])]) } }
    #[inline(always)] fn sp(a: F) -> F8 { unsafe { F8([_mm512_set1_epi64(a.0[0] as i64), _mm512_set1_epi64(a.0[1] as i64), _mm512_set1_epi64(a.0[2] as i64)]) } } #[inline(always)] fn sum(self) -> F { unsafe { F(self.0.map(|v| { let t = _mm256_xor_si256(_mm512_castsi512_si256(v), _mm512_extracti64x4_epi64::<1>(v)); let t = _mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256::<1>(t)); (_mm_cvtsi128_si64(t) ^ _mm_extract_epi64::<1>(t)) as u64 })) } } }
#[inline(always)] pub fn gval<T: Fl>(g: &[T; 9]) -> T { ((g[0] * g[1] + g[8]) * (g[2] * g[3] + g[8])) * ((g[4] * g[5] + g[8]) * (g[6] * g[7] + g[8])) }
#[inline(always)] fn q<T: Fl>(a0: T, a1: T, b0: T, b1: T, s0: T, s1: T) -> [T; 3] { let (p, t, u) = (a0 * b0 + s0, a1 * b1 + s1, (a0 + a1) * (b0 + b1)); [p, p + t + u, u] }
#[inline(always)] fn m3<T: Fl>(a: &[T; 3], b: &[T; 3]) -> [T; 5] { let (p0, p1, p2) = (a[0] * b[0], a[1] * b[1], a[2] * b[2]); [p0, (a[0] + a[1]) * (b[0] + b[1]) + p0 + p1, (a[0] + a[2]) * (b[0] + b[2]) + p0 + p1 + p2, (a[1] + a[2]) * (b[1] + b[2]) + p1 + p2, p2] }
#[inline(always)] fn pair8<T: Fl>(x: &[T; 9], y: &[T; 9], e: T, s: &mut [T::W; 15]) { macro_rules! f { ($j:expr) => { q(x[$j], y[$j], x[$j + 1], y[$j + 1], x[8], y[8]) } } let u = f!(0); let (a, b) = (m3(&[u[0] * e, u[1] * e, u[2] * e], &f!(2)), m3(&f!(4), &f!(6)));
    let mut k = 5; for i in 0..5 { T::ac(&mut s[i], a[i].w(b[i])); for j in i + 1..5 { T::ac(&mut s[k], (a[i] + a[j]).w(b[i] + b[j])); k += 1; } } }
#[inline(always)] fn lerp<T: Fl, const N: usize>(x: &[T; N], y: &[T; N], r: T) -> [T; N] { let mut o = *x; for i in 0..N { o[i] = x[i] + r * (x[i] + y[i]); } o }
/// gate round: rows have stride n; entries j*2d and j*2d + d are paired
pub fn gate_msg<T: Fl>(t: &[[T; 9]], n: usize, d: usize, w: &[F], er: &[T]) -> Vec<F> { let mut o = vec![F::ZERO; 9];
    let s = t.par_chunks(n).zip(er).with_min_len(32).fold(|| vec![[T::z(); 15]; w.len()], |mut s, (p, e)| { for (j, s) in s.iter_mut().enumerate() { pair8(&p[2 * j * d], &p[2 * j * d + d], *e, s); } s }).reduce_with(|mut a, b| { for (x, y) in a.iter_mut().flatten().zip(b.iter().flatten()) { T::ac(x, *y); } a }).unwrap();
    for (s, w) in s.iter().zip(w) { let s = s.map(|x| T::rd(x).sum() * *w); let mut k = 5; for i in 0..5 { o[2 * i] += s[i]; for j in i + 1..5 { o[i + j] += s[k] + s[i] + s[j]; k += 1; } } } o.remove(0); o }
pub fn gate_fold(t: &mut [[F8; 9]], d: usize, r: F) { let r = F8::sp(r); t.par_chunks_mut(10).with_min_len(32).for_each(|p| for j in (0..10 - d).step_by(2 * d) { p[j] = lerp(&p[j], &p[j + d], r); }); }
/// gate_fold at distance d, then gate_msg at distance 2d, in one pass
pub fn gate_fold_msg(t: &mut [[F8; 9]], d: usize, r: F, w: &[F], er: &[F8]) -> Vec<F> { let r = F8::sp(r);
    t.par_chunks_mut(640).zip(er.par_chunks(64)).map(|(t, e)| { for p in t.chunks_mut(10) { for j in (0..10 - d).step_by(2 * d) { p[j] = lerp(&p[j], &p[j + d], r); } } gate_msg(t, 10, 2 * d, w, e) })
        .reduce(|| vec![F::ZERO; 8], |a, b| a.iter().zip(&b).map(|(x, y)| *x + *y).collect()) }
pub fn mids(t: &[[F8; 9]]) -> Vec<[F; 10]> { t.par_chunks(10).with_min_len(32).flat_map_iter(|g| { let v: Vec<F8> = g.iter().map(gval).collect(); (0..8).map(move |l| std::array::from_fn(|i| v[i].get(l))) }).collect() }
pub fn balanced(v: &[[F8; 10]]) -> bool { v.par_iter().with_min_len(64).all(|v| { let d = v[0] * v[2] * v[4] * v[6] * v[8] + v[1] * v[3] * v[5] * v[7] * v[9]; (0..8).all(|l| d.get(l).is_zero()) }) }
pub fn even<const N: usize>(t: &mut Vec<[F; N]>) { if t.len() % 2 == 1 { t.push([F::ZERO; N]); } }
pub fn top_msg<T: Fl>(t: &[[T; 10]], er: &[T]) -> Vec<F> { let z = T::sp(F::ZERO); t.par_chunks(2).zip(er).with_min_len(128).fold(|| [T::z(); 6], |mut c, (p, e)| {
    for s in 0..2 { let f = |j: usize| q(p[0][j], p[1][j], p[0][j + 2], p[1][j + 2], z, z); let a = m3(&f(s), &f(s + 4)); let (u, d) = (p[0][8 + s] * *e, (p[0][8 + s] + p[1][8 + s]) * *e);
        for k in 0..5 { if k > 0 { T::ac(&mut c[k], a[k].w(u)); } T::ac(&mut c[k + 1], a[k].w(d)); } } c })
    .map(|c| c.map(|x| T::rd(x).sum())).reduce(|| [F::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]))[1..].to_vec() }
pub fn row_fold<T: Fl, const N: usize>(t: &[[T; N]], r: F) -> Vec<[T; N]> { let r = T::sp(r); t.par_chunks(2).with_min_len(128).map(|p| lerp(&p[0], &p[1], r)).collect() }
/// A table on 2^e rows for rounds that bind the low bit. The vector lanes hold the top three bits of the row, until only those are left.
pub struct RowTable<const N: usize> { wide: Vec<[F8; N]>, last: Vec<[F; N]> }
impl<const N: usize> RowTable<N> {
    /// row(i)[k].get(l) is entry k of row 8 i + l, for i < n; later rows are zero
    pub fn new<'a>(e: usize, n: usize, row: impl Fn(usize) -> &'a [F8; N] + Sync) -> Self { let m = 1 << (e - 6); let mut wide: Vec<[F8; N]> = zeroed(8 * m);
        wide.par_chunks_mut(8).enumerate().with_min_len(16).for_each(|(i, o)| { o.fill([F8::sp(F::ZERO); N]); for h in (0..8).filter(|h| h * m + i < n) { let v = row(h * m + i); for l in 0..8 { for k in 0..N { o[l][k].set(h, v[k].get(l)); } } } });
        RowTable { wide, last: vec![] } }
    /// the round's message, with weights eq(x, .) on the rows that remain
    pub fn msg(&self, x: &[F], f8: impl Fn(&[[F8; N]], &[F8]) -> Vec<F>, f: impl Fn(&[[F; N]], &[F]) -> Vec<F>) -> Vec<F> { if self.wide.is_empty() { return f(&self.last, &eq_table(x, F::ONE)); }
        let (lo, hi) = x.split_at(x.len() - 3); let top = F8::pack(&eq_table(hi, F::ONE))[0]; f8(&self.wide, &eq_table(lo, F::ONE).iter().map(|e| F8::sp(*e) * top).collect::<Vec<_>>()) }
    pub fn fold(&mut self, r: F) { if self.wide.is_empty() { self.last = row_fold(&self.last, r); } else { self.wide = row_fold(&self.wide, r);
        if self.wide.len() == 1 { let v = self.wide.pop().unwrap(); self.last = (0..8).map(|l| v.map(|x| x.get(l))).collect(); } } }
    pub fn first(&self) -> [F; N] { self.last[0] } }
impl Xl {
    pub fn new() -> Xl { let mut x = Xl::default(); x.table(&[F::ZERO]); x.table(&[F::ONE]); x.table(&[F::ZERO, F::ONE]); let mut r = [[Leaf::Z; 9]; 10];
        for g in 0..10 { let c = x.class(0, (0..64).map(|l| (0, 0, (l == (g < 2) as usize) as u32)).collect()); r[g][1] = Leaf::D(c, [[0; 2]; 4]); r[g][8] = r[g][1]; } x.rows.push(r);
        x.fro = (0..64).map(|b| std::array::from_fn(|l| (0..b).fold(1u64 << l, |s, _| kmul(s, s)))).collect(); x }
    pub fn table(&mut self, v: &[F]) -> u32 { let mut t = Tab { v: [F::ZERO; 8], a: [F::ZERO; 8] }; t.v[..v.len()].copy_from_slice(v); t.a = t.v; for b in [1, 2, 4] { for m in 0..v.len() { if m & b != 0 { let u = t.a[m ^ b]; t.a[m] += u; } } } self.tab.push(t); self.tab.len() as u32 - 1 }
    pub fn class(&mut self, n: u8, l: Vec<(u8, u8, u32)>) -> u32 { let c = Class { n, l }; let k = self.cls.len() as u32; *self.cid.entry(c.clone()).or_insert_with(|| { self.cls.push(c); k }) }
    pub fn one(&mut self) -> Leaf { Leaf::D(self.class(0, vec![(0, 0, 1); 64]), [[0; 2]; 4]) }
    pub fn e(&self) -> usize { 6 + self.rows.len().next_power_of_two().trailing_zeros() as usize }
    fn leaves(&self) -> impl Iterator<Item = &Leaf> { self.rows.iter().flatten().flatten() }
    pub fn finish(&mut self, nw: usize) { // s is sent unpadded, so it must not depend on the witness
        assert!(self.rows.iter().flatten().all(|g| match g[8] { Leaf::Z => true, Leaf::D(c, _) => self.cls[c as usize].n == 0, _ => false }) && wpad(NPAD + 13 * self.e() + 32).1 < 256); self.cid = HashMap::new(); let mut u = vec![vec![]; nw]; for (i, l) in self.leaves().enumerate() { if let Leaf::D(c, w) = *l { let k = &self.cls[c as usize];
        for g in 0..4 { if k.l.iter().any(|x| x.0 == g) { for m in 1..1u8 << k.n { u[mono(w[g as usize], m)].push((i as u32, c, g, m)); } } } } } self.uses = u;
        let mut f: Vec<u64> = self.leaves().filter_map(|l| match *l { Leaf::Fr(w, ..) => Some(w as u64), Leaf::Fw(w) => Some(w as u64 | 1 << 32), _ => None }).collect(); f.sort(); f.dedup(); self.fb = f; }
    /// leaf values, index 10 * row + gate
    pub fn fill(&self, w: impl Fn(u32) -> u64 + Sync, pad: &[F]) -> Vec<[F8; 9]> { self.fill_gates(w, pad).0 }
    /// and the gate values, eight rows to an entry
    pub fn fill_gates(&self, w: impl Fn(u32) -> u64 + Sync, pad: &[F]) -> (Vec<[F8; 9]>, Vec<[F8; 10]>) { let (mut t, mut v): (Vec<[F8; 9]>, Vec<[F8; 10]>) = (zeroed(80 * self.rows.len()), zeroed(8 * self.rows.len()));
        let values = |t: &[[F8; 9]], v: &mut [[F8; 10]]| for (g, v) in t.chunks(10).zip(v) { for i in 0..10 { v[i] = gval(&g[i]); } };
        t.par_chunks_mut(80).zip(v.par_chunks_mut(8)).zip(&self.rows).for_each(|((t, v), r)| { let mut last = (u32::MAX, 0, [0u64; 64]); for g in [0, 2, 4, 6, 8, 1, 3, 5, 7, 9] { for s in 0..9 { match r[g][s] { Leaf::Z => for l in 0..8 { t[10 * l + g][s] = F8::sp(F::ZERO); },
            Leaf::D(c, x) => { let c = &self.cls[c as usize]; let b = x.map(|x| [0, 1, 2].map(|i| if i < c.n { w(x[0] + i as u32) } else { 0 }));
                for (l, &(k, p, tb)) in c.l.iter().enumerate() { let b = &b[k as usize]; t[l / 8 * 10 + g][s].set(l % 8, self.tab[tb as usize].v[(b[0] >> p & 1 | (b[1] >> p & 1) << 1 | (b[2] >> p & 1) << 2) as usize]); } }
            Leaf::Fr(x, b, o) => { if last.0 != x || last.1 > b { last = (x, 0, std::array::from_fn(|l| w(x + l as u32))); } for _ in last.1..b { for y in last.2.iter_mut() { *y = kmul(*y, *y); } } last.1 = b; for l in 0..64 { t[l / 8 * 10 + g][s].set(l % 8, F::k(last.2[l] ^ o as u64)); } }
            Leaf::Fw(x) => for l in 0..64 { t[l / 8 * 10 + g][s].set(l % 8, F([0, 1, 2].map(|i| w(x + 64 * i + l as u32)))); } } } } values(t, v); });
        for (i, p) in pad.iter().enumerate() { let (r, g, s) = dummy(i); t[g][s].set(r, *p); } values(&t[..10], &mut v[..1]); (t, v) }
    pub fn ok(&self, w: &[u64]) -> bool { balanced(&self.fill_gates(|i| w[i as usize], &[]).1) }
    fn gates(c: &[F], xg: &[F]) -> Vec<F> { gatew(xg).iter().flat_map(|g| c[..9].iter().map(move |c| *g * *c)).collect() }
    /// weights of the leaves: slots c, gates at xg, groups at xv
    fn wts(&self, c: &[F], xg: &[F], xv: &[F]) -> ByLeaf { let gs = F8::pack(&Xl::gates(c, xg));
        ByLeaf(eq_table(xv, F::ONE)[..self.rows.len()].iter().flat_map(|h| { let h = F8::sp(*h); gs.iter().map(move |g| *g * h) }).chain([F8::sp(F::ZERO)]).collect()) }
    fn konst(&self, wt: &ByLeaf, e8: &[F8]) -> F { let (s, a) = self.kon(wt); (0..8).fold(s, |s, g| s + (a[g] * e8[g]).sum()) }
    fn kon(&self, wt: &ByLeaf) -> (F, [F8; 8]) { let mut cw = vec![F::ZERO; self.cls.len()]; let mut s = F::ZERO; for (i, c) in &self.by.kon { cw[*c as usize] += wt.get(*i); } for x in &self.by.fr { if x.3 { s += wt.get(x.0); } }
        let mut a = [F8::z(); 8]; for (k, u) in self.k0.iter().zip(&cw) { match k { Ok(k) => s += *u * *k, Err(k) => for g in 0..8 { F8::ac(&mut a[g], F8::sp(*u).w(k[g])); } } } (s, a.map(F8::rd)) }
    fn fw(&self, wt: &ByLeaf) -> Vec<[F; 24]> { let mut o = vec![[F::ZERO; 24]; self.fb.len()]; for x in &self.by.fr { o[x.1 as usize][x.2 as usize] += wt.get(x.0); } o }
    /// the uses of word w, as (class, group, monomial)
    pub fn sig(&self, w: usize) -> Vec<(u32, u8, u8)> { self.uses[w].iter().map(|u| (u.1, u.2, u.3)).collect() }
    pub fn index(&mut self, pos: &[u32], nblk: usize, nw: usize) { let (mut id, mut mid, mut used) = (HashMap::new(), HashMap::new(), HashMap::new()); self.by = Digits::default(); let mut c = vec![vec![]; nblk.div_ceil(8) * nw]; let mut put = |w: usize, k: usize, i: usize, y: F| c[(pos[w] as usize >> 11) * nw + (pos[w] as usize & 255)].push((k as u32, (pos[w] >> 8 & 7) as u8, i as u32, y));
        self.nw = nw; self.placed = self.rows.len(); self.pos = pos.to_vec(); let flat = |c: &Class| c.l.iter().all(|x| x.2 == c.l[0].2); let z = [F8::sp(F::ZERO); 8];
        self.k0 = self.cls.iter().map(|c| if flat(c) { Ok(self.tab[c.l[0].2 as usize].a[0]) } else { let mut o = z; for (l, x) in c.l.iter().enumerate() { o[l / 8].set(l % 8, self.tab[x.2 as usize].a[0]); } Err(Box::new(o)) }).collect();
        for (w, u) in self.uses.iter().enumerate() { for &(i, c, g, m) in u { let k = &self.cls[c as usize]; let mut src = [64u8; 64]; for (l, x) in k.l.iter().enumerate() { if x.0 == g { assert!(src[x.1 as usize] == 64); src[x.1 as usize] = l as u8; } }
            let mp = *mid.entry(src).or_insert_with(|| { self.maps.push(src); self.maps.len() - 1 }); let fl = flat(k);
            let kd = *id.entry(if fl { (mp, u32::MAX, 0) } else { (mp, c, m) }).or_insert_with(|| { let mut o = z; for x in &k.l { if x.0 == g { o[x.1 as usize / 8].set(x.1 as usize % 8, if fl { F::ONE } else { self.tab[x.2 as usize].a[m as usize] }); } } self.kinds.push((mp, o)); self.kinds.len() - 1 });
            let u = *used.entry((c, g)).or_insert_with(|| { self.by.kind.push(vec![(0, F::ZERO); (1 << k.n) - 1]); self.by.kind.len() as u32 - 1 }); self.by.kind[u as usize][m as usize - 1] = (kd as u32, if fl { self.tab[k.l[0].2 as usize].a[m as usize] } else { F::ONE });
            put(w, kd, i as usize, if fl { self.tab[k.l[0].2 as usize].a[m as usize] } else { F::ONE }); } }
        let (nk, n) = (self.kinds.len(), 90 * self.rows.len()); for (j, k) in self.fb.iter().enumerate() { for i in 0..64 + 128 * (k >> 32) as usize { put(*k as u32 as usize + i, nk + j, n + i, F::ONE); } } put(0, nk + self.fb.len(), n + 192, F::ONE);
        self.cols = c.into_iter().map(|mut x| { x.sort_by_key(|x| x.0); x.iter().map(|x| { self.cf.push((x.2, x.3)); (x.0, x.1, self.cf.len() as u32 - 1) }).collect() }).collect(); self.group(&used); }
    fn group(&mut self, used: &HashMap<(u32, u8), u32>) { let (mut dig, mut by, none) = (std::collections::BTreeMap::new(), std::mem::take(&mut self.by), 90 * self.rows.len());
        for (i, l) in self.leaves().enumerate() { let i = ByLeaf::at(i); match *l { Leaf::Z => (),
            Leaf::D(c, w) => { if !matches!(self.k0[c as usize], Ok(k) if k.is_zero()) { by.kon.push((i, c)); } for g in 0..4 { if let Some(u) = used.get(&(c, g)) { dig.entry((self.cls[c as usize].n, w[g as usize])).or_insert(vec![]).push((*u, i)); } } }
            Leaf::Fr(w, b, o) => by.fr.push((i, self.fb.binary_search(&(w as u64)).unwrap() as u32, b, o)), Leaf::Fw(w) => by.fr.push((i, self.fb.binary_search(&(w as u64 | 1 << 32)).unwrap() as u32, 0, false)) } }
        let mut same = std::collections::BTreeMap::new(); for ((n, w), mut u) in dig { u.sort(); same.entry((n, u.iter().map(|x| x.0).collect::<Vec<_>>())).or_insert(vec![]).push((w, u)); }
        for ((n, uses), mut d) in same { d.sort_by_key(|x| { let p = self.pos[mono(x.0, (1 << n) - 1)]; (p >> 11, p & 255, p) }); let nm = (1usize << n) - 1;
            // runs of eight that lie in one column come first
            let col = |x: &([u32; 2], Vec<(u32, i32)>)| { let p = self.pos[mono(x.0, nm as u8)]; (p >> 11, p & 255) }; let (full, rest): (Vec<_>, Vec<_>) = d.chunk_by(|a, b| col(a) == col(b)).partition(|c| c.len() == 8); let d = [full.concat(), rest.concat()].concat();
            by.groups.push(Group { nm, chunks: d.len().div_ceil(8), p: by.places.len(), l: by.leaves.len(), uses: uses.clone() });
            for c in d.chunks(8) { for m in 1..=nm { by.places.push(Places::of(&c.iter().map(|x| self.pos[mono(x.0, m as u8)]).collect::<Vec<_>>())); }
                for u in 0..uses.len() { by.leaves.push(std::array::from_fn(|i| c.get(i).map_or(ByLeaf::at(none), |x| x.1[u].1))); } } }
        by.whole = self.fb.iter().map(|k| self.pos[*k as u32 as usize..][..64 + 128 * (k >> 32) as usize].chunks(8).map(Places::of).collect()).collect(); self.by = by; }
    /// column weights of the 64 rows of a whole-word form
    fn whole(&self, k: usize, ej: &[F], eb: &[F], e8: &[F8]) -> [F8; 8] { let p = &self.by.whole[k]; std::array::from_fn(|i| { let a = p[i].weights(ej, eb, e8); if p.len() == 8 { a } else { a + p[8 + i].weights(ej, eb, e8) * F8::sp(F::Y) + p[16 + i].weights(ej, eb, e8) * F8::sp(F::Y2) } }) }
    fn perm(&self, er: &[F]) -> Vec<Vec<F8>> { self.maps.iter().map(|m| F8::pack(&m.map(|l| *er.get(l as usize).unwrap_or(&F::ZERO)))).collect() }
    fn uw(&self, by: &ByLeaf, er: &[F]) -> Vec<F> { let k = self.konst(by, &F8::pack(er)); let mut wt: Vec<F> = (0..90 * self.rows.len()).map(|i| by.get(ByLeaf::at(i))).collect(); for y in [F::ONE, F::Y, F::Y2] { wt.extend(er.iter().map(|e| *e * y)); } wt.push(k); self.cf.iter().map(|x| if x.1 == F::ONE { wt[x.0 as usize] } else { wt[x.0 as usize] * x.1 }).collect() }
    pub fn size(&self) -> (usize, usize) { (self.kinds.len(), self.cf.len()) }
    pub fn left(&self, c: &[F], xg: &[F], xr: &[F]) -> (Vec<F>, Vec<[F8; 8]>) { let (wt, er) = (self.wts(c, xg, &xr[6..]), eq_table(&xr[..6], F::ONE)); let z = [F8::sp(F::ZERO); 8]; let pe = self.perm(&er);
        let mut psi: Vec<[F8; 8]> = self.kinds.par_iter().with_min_len(64).map(|(m, a)| { let mut o = *a; for i in 0..8 { o[i] = o[i] * pe[*m][i]; } o }).collect();
        for u in self.fw(&wt) { let mut o = z; for l in 0..64 { let mut s = Wide::zero(); for b in 0..24 { if !u[b].is_zero() { s.acc(u[b].widek(self.fro[b][l])); } } o[l / 8].set(l % 8, s.red()); } psi.push(o); }
        let mut o = z; o[0].set(0, F::ONE); psi.push(o); (self.uw(&wt, &er), psi) }
    /// entry 8a + b: sum over groups of 8 blocks of <weights of block a, bits of block b>
    pub fn gram(&self, l: &(Vec<F>, Vec<[F8; 8]>), nw: usize, w: impl Fn(usize, usize) -> u64 + Sync) -> Vec<F> { let s = self.cols.par_iter().enumerate().with_min_len(64).fold(|| [F8::z(); 8], |mut s, (i, c)| unsafe { let x: [u64; 8] = std::array::from_fn(|b| w(i / nw * 8 + b, i % nw));
            for r in c.chunk_by(|a, b| a.0 == b.0) { let p = &l.1[r[0].0 as usize]; let mut sg = p[0]; for k in 0..3 { let mut t = [_mm512_setzero_si512(); 8]; for b in 0..8 { for g in 0..8 { t[b] = _mm512_mask_xor_epi64(t[b], (x[b] >> (8 * g)) as u8, t[b], p[g].0[k]); } }
                    let u = |a, b| _mm512_xor_si512(_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b)); let v = |a, b| _mm512_xor_si512(_mm512_shuffle_i64x2::<0x88>(a, b), _mm512_shuffle_i64x2::<0xdd>(a, b)); sg.0[k] = v(v(u(t[0], t[1]), u(t[2], t[3])), v(u(t[4], t[5]), u(t[6], t[7]))); }
                for e in r { F8::ac(&mut s[e.1 as usize & 7], F8::sp(l.0[e.2 as usize]).w(sg)); } } s }).reduce_with(|mut a, b| { for i in 0..8 { F8::ac(&mut a[i], b[i]); } a }).unwrap(); (0..64).map(|i| F8::rd(s[i / 8]).get(i % 8)).collect() }
    /// weights folded over 8 blocks: (group * 256 + column, lanes)
    pub fn folded(&self, l: &(Vec<F>, Vec<[F8; 8]>), rs: &[F]) -> Vec<(u32, [F8; 8])> { let e = eq_table(rs, F::ONE);
        self.cols.par_iter().enumerate().with_min_len(64).filter(|c| !c.1.is_empty()).map(|(i, c)| { let mut a = [F8::z(); 8]; for r in c.chunk_by(|a, b| a.0 == b.0) { let mut u = Wide::zero(); for x in r { u.acc(e[x.1 as usize].wide(&l.0[x.2 as usize])); } let u = F8::sp(u.red()); for g in 0..8 { F8::ac(&mut a[g], u.w(l.1[r[0].0 as usize][g])); } }
            ((i / self.nw * 256 + i % self.nw) as u32, a.map(F8::rd)) }).collect() }
    /// n more copies of the rows, words shifted by span
    pub fn repeat(&mut self, n: usize, span: u32) { let k = self.rows.len(); for j in 1..=n as u32 { for i in 1..k { let r = self.rows[i].map(|g| g.map(|l| match l { Leaf::D(c, w) => Leaf::D(c, w.map(|w| w.map(|w| if w == 0 { 0 } else { w + j * span }))), Leaf::Fr(w, b, o) => Leaf::Fr(w + j * span, b, o), Leaf::Fw(w) => Leaf::Fw(w + j * span), z => z })); self.rows.push(r); } } }
    pub fn used(&self) -> Vec<u32> { let mut o: Vec<u32> = (0..self.uses.len() as u32).filter(|w| !self.uses[*w as usize].is_empty()).collect(); o.sort_by_cached_key(|w| self.sig(*w as usize)); o.extend(self.fb.iter().flat_map(|k| *k as u32..*k as u32 + 64 + 128 * (k >> 32) as u32)); o }
    // As a matrix for accumulation: rows (lane 6; slot 4, gate 4, vector e - 6), columns (lane 6; word 8, block).
    fn wrow(&self, h: F, x: &[F]) -> ByLeaf { self.wts(&eq_table(&x[..4], h), &x[4..8], &x[8..self.e() + 2]) }
    pub fn lanes(&self, h: F, x: &[F], ej: &[F], eb: &[F]) -> Vec<F> { let (wt, e8, mut w, mut g) = (self.wrow(h, x), F8::pack(eb), vec![Wide::zero(); self.kinds.len()], vec![F::ZERO; 4096]); let (mut cw, mut t) = (vec![], vec![]);
        for q in &self.by.groups { cw.clear(); cw.extend(self.by.places[q.p..q.p + q.nm * q.chunks].iter().map(|p| K6::of(p.weights(ej, eb, &e8))));
            for (u, k) in q.uses.iter().enumerate() { t.clear(); t.extend((0..q.chunks).map(|c| K6::of(wt.gather(&self.by.leaves[q.l + q.uses.len() * c + u]))));
                for (m, k) in self.by.kind[*k as usize].iter().enumerate() { let mut s = Acc::new(); for (c, t) in t.iter().enumerate() { s.mac(t, &cw[q.nm * c + m]); } w[k.0 as usize].acc(s.red().sum().wide(&k.1)); } } }
        let mut a = vec![[F8::z(); 8]; self.maps.len()];
        for ((m, t), w) in self.kinds.iter().zip(w) { let u = F8::sp(w.red()); for i in 0..8 { F8::ac(&mut a[*m][i], u.w(t[i])); } }
        for (m, a) in self.maps.iter().zip(a) { let a = a.map(F8::rd); for l in 0..64 { if m[l] < 64 { g[m[l] as usize + 64 * l] += a[l / 8].get(l % 8); } } }
        let mut t = vec![[F8::z(); 8]; 24]; for (k, u) in self.fw(&wt).iter().enumerate() { let c = self.whole(k, ej, eb, &e8); for b in 0..24 { if !u[b].is_zero() { for i in 0..8 { F8::ac(&mut t[b][i], F8::sp(u[b]).w(c[i])); } } } }
        let t: Vec<_> = t.iter().map(|t| t.map(F8::rd)).collect(); for l in 0..64 { for i in 0..8 { let mut s = F8::z(); for b in 0..24 { F8::ac(&mut s, F8::sp(F::k(self.fro[b][l])).w(t[b][i])); } let s = F8::rd(s); for r in 0..8 { g[8 * i + r + 64 * l] += s.get(r); } } }
        let ((s, a), c0) = (self.kon(&wt), ej[self.pos[0] as usize & 255] * eb[self.pos[0] as usize >> 8]); for r in 0..64 { g[r] += (s + a[r / 8].get(r % 8)) * c0; } g }
    pub fn phi(&self, er: &[F], el: &[F]) -> [Vec<F>; 4] { let (l8, e8) = (F8::pack(el), F8::pack(er)); let pe: Vec<Vec<F8>> = self.perm(er).iter().map(|p| p.iter().zip(&l8).map(|(a, b)| *a * *b).collect()).collect(); let d = |a: &[F8; 8], b: &[F8]| { let mut s = F8::z(); for i in 0..8 { F8::ac(&mut s, a[i].w(b[i])); } F8::rd(s).sum() };
        [self.kinds.iter().map(|(m, a)| d(a, &pe[*m])).collect(), (0..24).map(|b| { let mut s = Wide::zero(); for l in 0..64 { s.acc(el[l].widek(self.fro[b][l])); } s.red() }).collect(), self.k0.iter().map(|k| match k { Ok(k) => *k, Err(k) => d(k, &e8) }).chain([F::ONE]).map(|x| x * el[0]).collect(), er.to_vec()] }
    pub fn right_by_leaf(&self, ph: &[Vec<F>; 4], ej: &[F], eb: &[F]) -> ByLeaf { let (e8, mut n) = (F8::pack(eb), ByLeaf(vec![F8::sp(F::ZERO); 12 * self.rows.len() + 1]));
        let phi: Vec<Vec<[u64; 6]>> = self.by.kind.iter().map(|k| k.iter().map(|k| k6(&(ph[0][k.0 as usize] * k.1))).collect()).collect(); let mut cw = [K6::all(&[0; 6]); 7];
        for q in &self.by.groups { for c in 0..q.chunks { for m in 0..q.nm { cw[m] = K6::of(self.by.places[q.p + q.nm * c + m].weights(ej, eb, &e8)); }
            for (u, k) in q.uses.iter().enumerate() { let mut s = Acc::new(); for (a, b) in phi[*k as usize].iter().zip(&cw) { s.mac(&K6::all(a), b); } let s = s.red();
                for (l, i) in self.by.leaves[q.l + q.uses.len() * c + u].iter().enumerate() { n.add(*i, s.get(l)); } } } }
        let (c0, r8) = (ej[self.pos[0] as usize & 255] * eb[self.pos[0] as usize >> 8], F8::pack(&ph[3])); let kc: Vec<F> = ph[2].iter().map(|k| *k * c0).collect(); for (i, c) in &self.by.kon { n.add(*i, kc[*c as usize]); }
        let d: Vec<F> = (0..self.fb.len()).map(|k| dot8(&self.whole(k, ej, eb, &e8), &r8)).collect(); let mut seen = vec![None; 24 * d.len()];
        for &(i, k, b, o) in &self.by.fr { let v = *seen[24 * k as usize + b as usize].get_or_insert_with(|| ph[1][b as usize] * d[k as usize]); n.add(i, if o { v + kc[kc.len() - 1] } else { v }); } n }
    pub fn right(&self, ph: &[Vec<F>; 4], ej: &[F], eb: &[F]) -> Vec<F> { let n = self.right_by_leaf(ph, ej, eb); (0..4usize << self.e()).map(|i| { let g = i >> 4 & 15; if i & 15 > 8 || i >> 8 >= self.rows.len() { F::ZERO } else { n.get(ByLeaf::at(90 * (i >> 8) + 9 * if g < 8 { g } else { 8 + g % 2 } + (i & 15))) } }).collect() }
    /// the row of weights over places, dense
    pub fn left_dense(&self, h: F, x: &[F], ph: &[Vec<F>; 4]) -> Vec<F> { let (wt, mut o) = (self.wrow(h, x), vec![F::ZERO; self.cols.len() / self.nw * 2048]);
        let phi: Vec<Vec<F8>> = self.by.kind.iter().map(|k| k.iter().map(|k| F8::sp(ph[0][k.0 as usize] * k.1)).collect()).collect();
        for q in &self.by.groups { for c in 0..q.chunks { let mut s = [F8::z(); 7];
            for (u, k) in q.uses.iter().enumerate() { let t = wt.gather(&self.by.leaves[q.l + q.uses.len() * c + u]); for (s, p) in s.iter_mut().zip(&phi[*k as usize]) { F8::ac(s, t.w(*p)); } }
            for m in 0..q.nm { let v = F8::rd(s[m]); match &self.by.places[q.p + q.nm * c + m] { Places::Run(j, b) => for l in 0..8 { o[(8 * *b as usize + l) * 256 + *j as usize] += v.get(l); },
                Places::List(k, j, b) => for l in 0..k.count_ones() as usize { o[(b[l] / 3 * 256 + j[l] / 3) as usize] += v.get(l); } } } } }
        for (k, u) in self.fb.iter().zip(self.fw(&wt)) { let y = dot(&u, &ph[1]); for i in 0..64 + 128 * (k >> 32) as usize { o[self.pos[*k as u32 as usize + i] as usize] += y * ph[3][i % 64] * [F::ONE, F::Y, F::Y2][i / 64]; } }
        o[self.pos[0] as usize] += self.konst(&wt, &F8::pack(&ph[3])) * *ph[2].last().unwrap(); o }
    pub fn leftw(&self, h: F, x: &[F], ph: &[Vec<F>; 4]) -> Vec<(u32, F)> { self.left_dense(h, x, ph).iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect() }
    pub fn eval(&self, c: &[F], xg: &[F], xr: &[F], ej: &[F], eb: &[F], el: &[F]) -> F { dot(&self.right_by_leaf(&self.phi(&eq_table(&xr[..6], F::ONE), el), ej, eb).over_groups(&eq_table(&xr[6..], F::ONE)), &Xl::gates(c, xg)) }
    /// The forms entry by entry: f(group, gate, slot, row lane, place, bit, coefficient); slow, for tests.
    pub fn entries(&self, pos: &[u32], mut f: impl FnMut(usize, usize, usize, usize, usize, usize, F)) { let at = |w: usize| pos[w] as usize;
        for (n, leaf) in self.leaves().enumerate() { let (r, g, s) = (n / 90, n / 9 % 10, n % 9); for l in 0..64 { match *leaf { Leaf::Z => (),
            Leaf::D(c, w) => { let c = &self.cls[c as usize]; let (k, i, t) = c.l[l]; let a = &self.tab[t as usize].a; f(r, g, s, l, at(0), 0, a[0]); for m in 1..1u8 << c.n { f(r, g, s, l, at(mono(w[k as usize], m)), i as usize, a[m as usize]); } }
            Leaf::Fr(w, b, o) => { for i in 0..64 { f(r, g, s, l, at(w as usize + l), i, F::k((0..b).fold(1u64 << i, |x, _| kmul(x, x)))); } if o { f(r, g, s, l, at(0), 0, F::ONE); } }
            Leaf::Fw(w) => for k in 0..3 { for i in 0..64 { f(r, g, s, l, at(w as usize + 64 * k + l), i, [F::ONE, F::Y, F::Y2][k].mulk(1 << i)); } } } } } }
    pub fn encode(&self, pos: &[u32]) -> Vec<u64> { let mut v = vec![self.tab.len() as u64, self.cls.len() as u64, self.rows.len() as u64, pos.len() as u64]; v.extend(pos.iter().map(|x| *x as u64)); for t in &self.tab { v.extend(t.a.iter().flat_map(|x| x.0)); }
        for c in &self.cls { v.extend(c.l.iter().map(|x| (c.n as u64) << 48 | (x.0 as u64) << 40 | (x.1 as u64) << 32 | x.2 as u64)); }
        for l in self.leaves() { v.extend(match *l { Leaf::Z => [0; 5], Leaf::D(c, w) => { let p = w.map(|w| w[0] as u64 | (w[1] as u64) << 32); [1 << 32 | c as u64, p[0], p[1], p[2], p[3]] } Leaf::Fr(w, b, o) => [2 << 32 | w as u64, b as u64, o as u64, 0, 0], Leaf::Fw(w) => [3 << 32 | w as u64, 0, 0, 0, 0] }); } v }
}
