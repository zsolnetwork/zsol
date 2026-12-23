//! The sponge mode: every call of the oracle is SHAKE256 on a whole input, which ends in a 7-byte tag for its place.
//! An input is padded with zeros so that the tag closes a block. Trees are 4-ary. Only the native verifier runs it.
use crate::circuit::*;
use crate::field::zeroed;
use crate::hash::*;
use crate::pcs::*;
use crate::verify::Rd;
use crate::arch::*;

/// Flag in Fmt::sid.
pub const SPONGE: u64 = 1 << 60;
const RATE: usize = 17;
const NET: u64 = 0x74;
const STEP: u64 = 0;
const LEAF: u64 = 1;
const NODE: u64 = 2;
const ROOT: u64 = 3;

impl Shape {
    /// bin = 3
    pub fn sponge(&self) -> bool { self.bin == 3 }
}
impl Fmt {
    pub fn sponge(&self) -> bool { self.sid & SPONGE != 0 }
    fn tag(&self, kind: u64, height: usize, index: u64) -> u64 { tag(self.sid >> 32 & 255, kind, self.level, height as u64, index) }
}
/// network (8 bits), format (8), kind (2), tree (4), height (5), index (29), then the byte that ends the block
fn tag(format: u64, kind: u64, tree: u64, height: u64, index: u64) -> u64 {
    assert!(tree < 16 && height < 32 && index < 1 << 29);
    NET | format << 8 | kind << 16 | tree << 18 | height << 22 | index << 27 | 0x9f << 56
}
const INDEX: u32 = 27;
fn blocks(n: usize) -> usize { n / RATE + 1 }

const RHO: [i64; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
const fn constants() -> [u64; 24] {
    let (mut rc, mut r, mut i) = ([0; 24], 1u8, 0);
    while i < 24 * 7 {
        rc[i / 7] |= (r as u64 & 1) << ((1 << (i % 7)) - 1);
        r = r << 1 ^ (r >> 7) * 0x71;
        i += 1;
    }
    rc
}
const RC: [u64; 24] = constants();

/// Keccak-f[1600] on eight states
unsafe fn permute8(a: &mut [V; 25]) {
    macro_rules! each { ($f:ident, $($i:literal)*) => { [$($f!($i)),*] } }
    for rc in RC {
        macro_rules! parity { ($x:literal) => { _mm512_ternarylogic_epi64::<0x96>(_mm512_ternarylogic_epi64::<0x96>(a[$x], a[$x + 5], a[$x + 10]), a[$x + 15], a[$x + 20]) } }
        let p = each!(parity, 0 1 2 3 4);
        macro_rules! turned { ($x:literal) => { _mm512_rol_epi64::<1>(p[$x]) } }
        let q = each!(turned, 0 1 2 3 4);
        macro_rules! linear { ($l:literal) => {{
            const S: usize = ($l % 5 + 3 * ($l / 5)) % 5 + 5 * ($l % 5);
            _mm512_rol_epi64::<{ RHO[S] as i32 }>(_mm512_ternarylogic_epi64::<0x96>(a[S], p[(S + 4) % 5], q[(S + 1) % 5]))
        }} }
        let b = each!(linear, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24);
        macro_rules! chi { ($l:literal) => { _mm512_ternarylogic_epi64::<0xd2>(b[$l], b[$l - $l % 5 + ($l + 1) % 5], b[$l - $l % 5 + ($l + 2) % 5]) } }
        *a = each!(chi, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24);
        a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(rc as i64));
    }
}
pub fn permute(a: &mut [u64; 25]) { unsafe {
    let mut v = a.map(|x| _mm512_set1_epi64(x as i64));
    permute8(&mut v);
    *a = v.map(|x| _mm_cvtsi128_si64(_mm512_castsi512_si128(x)) as u64);
} }
/// The state before the last permutation.
fn absorb(x: &[u64], tag: u64) -> [u64; 25] {
    let mut a = [0; 25];
    for b in 0..blocks(x.len()) {
        if b > 0 { permute(&mut a); }
        for (s, w) in a.iter_mut().zip(x[RATE * b..].iter().take(RATE)) { *s ^= w; }
    }
    a[RATE - 1] ^= tag;
    a
}
fn hash(x: &[u64], tag: u64) -> Dg {
    let mut a = absorb(x, tag);
    permute(&mut a);
    a[..4].try_into().unwrap()
}
fn counted(c: &mut Cx, x: &[u64], tag: u64) -> Dg {
    c.n.hash += blocks(x.len());
    hash(x, tag)
}
/// out[i] hashes the n words at src + n i, under the tag with index raised by i; a multiple of eight inputs
unsafe fn hash8(src: *const u64, n: usize, tag: u64, out: &mut [Dg]) {
    let lane = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
    let (from, to) = (_mm512_mullo_epi64(lane, _mm512_set1_epi64(n as i64)), _mm512_slli_epi64::<2>(lane));
    for p in (0..out.len()).step_by(8) {
        let mut a = [_mm512_setzero_si512(); 25];
        for b in 0..blocks(n) {
            for i in 0..RATE.min(n - RATE * b) {
                a[i] = _mm512_xor_si512(a[i], _mm512_i64gather_epi64::<8>(from, src.add(p * n + RATE * b + i) as _));
            }
            if b + 1 == blocks(n) {
                let t = _mm512_add_epi64(_mm512_set1_epi64((tag + ((p as u64) << INDEX)) as i64), _mm512_slli_epi64::<INDEX>(lane));
                a[RATE - 1] = _mm512_xor_si512(a[RATE - 1], t);
            }
            permute8(&mut a);
        }
        for i in 0..4 { _mm512_i64scatter_epi64::<8>((out.as_mut_ptr().add(p) as *mut u64).add(i) as _, to, a[i]); }
    }
}
/// Digests of the leaves x.., whose hashed strings lie at src.
pub unsafe fn leaves(src: *const u64, f: Fmt, x: u64, out: &mut [Dg]) { hash8(src, f.total(), f.tag(LEAF, 0, x), out) }

/// The tree of stratum j, up to its top four nodes, or two if the depth is odd.
pub fn tree(l0: Vec<Dg>, f: Fmt, d: usize, j: u64) -> Vec<Vec<Dg>> {
    let (mut lv, mut r) = (vec![l0], d);
    while r > 2 {
        r -= 2;
        let (c, mut up, t) = (lv.last().unwrap(), zeroed::<Dg>(1 << r), f.tag(NODE, d - r, j << r));
        if r >= 3 { unsafe { hash8(c.as_ptr() as _, 16, t, &mut up) } } else {
            for (i, o) in up.iter_mut().enumerate() { *o = hash(&c[4 * i..4 * i + 4].concat(), t + ((i as u64) << INDEX)); }
        }
        lv.push(up);
    }
    lv
}
/// One input holds the top nodes of all strata.
pub fn root(tr: &[Vec<Vec<Dg>>], f: Fmt) -> Dg {
    hash(&tr.iter().flat_map(|x| x.last().unwrap().concat()).collect::<Vec<_>>(), f.tag(ROOT, 0, 0))
}
pub fn path(lv: &[Vec<Dg>], mut x: usize, out: &mut Vec<u64>) {
    for l in lv {
        let k = l.len().min(4);
        for i in 0..k { if i != x % k { out.extend(l[x - x % k + i]); } }
        x /= k;
    }
}
/// One opening. Returns the leaf's string, and appends the stratum's top nodes to tops.
pub fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, b: &[Kv], tops: &mut Vec<u64>) -> Vec<Kv> {
    let mut x = (0..d).fold((j as u64) << d, |s, i| s | (b[i].v() & 1) << i);
    let data = rd.n(f.total());
    let (mut cur, mut r) = (counted(c, &data, f.tag(LEAF, 0, x)), d);
    loop {
        let k = r.min(2);
        let m: Vec<u64> = (0..1 << k).flat_map(|i| if i == x & ((1 << k) - 1) { cur } else { rd.d() }).collect();
        if r <= 2 { tops.extend(m); return data.iter().map(|w| c.ck(*w)).collect(); }
        (x, r) = (x >> 2, r - 2);
        cur = counted(c, &m, f.tag(NODE, d - r, x));
    }
}
pub fn close(c: &mut Cx, f: Fmt, tops: &[u64]) -> Dv {
    let r = counted(c, tops, f.tag(ROOT, 0, 0));
    c.cd(&r)
}

/// The transcript: each step hashes the last digest and the message, and further words are read from the same output.
#[derive(Clone)]
pub struct Sponge { format: u64, steps: u64, state: [u64; 25], read: usize }
impl Sponge {
    pub fn new(c: &Cx, format: u64) -> Sponge {
        assert!(c.mode == Mode::Native);
        Sponge { format, steps: 0, state: [0; 25], read: 0 }
    }
    fn next(&self) -> u64 { tag(self.format, STEP, 0, 0, self.steps + 1) }
    pub fn step(&mut self, c: &mut Cx, input: &[u64]) -> Dv {
        self.state = absorb(input, self.next());
        permute(&mut self.state);
        c.n.hash += blocks(input.len());
        (self.steps, self.read) = (self.steps + 1, 0);
        std::array::from_fn(|_| self.word(c))
    }
    pub fn word(&mut self, c: &mut Cx) -> Kv {
        if self.read == RATE { permute(&mut self.state); c.n.hash += 1; self.read = 0; }
        self.read += 1;
        c.ck(self.state[self.read - 1])
    }
    /// The least nonce from n0 on, as the word after input, for which the step's output has g low zero bits.
    pub fn grind(&self, input: &[u64], g: u32, n0: u64) -> Option<u64> {
        use rayon::prelude::*;
        let full = [input, &[0]].concat();
        // a nonce that fills a block is followed by one more block, which holds the tag alone
        let two = full.len() % RATE == 0;
        let a = if two { absorb(input, 0) } else { absorb(&full, self.next()) };
        let (at, chunk, mask) = (input.len() % RATE, 1u64 << 12, (1u64 << g) - 1);
        let threads = rayon::current_num_threads() as u64;
        (0..(1u64 << (g + 8)).div_ceil(chunk * threads)).find_map(|round| (0..threads).into_par_iter().filter_map(|w| unsafe {
            let s = n0 + (round * threads + w) * chunk;
            (s..s + chunk).step_by(8).find_map(|n| {
                let mut v = a.map(|x| _mm512_set1_epi64(x as i64));
                v[at] = _mm512_xor_si512(v[at], _mm512_add_epi64(_mm512_set1_epi64(n as i64), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)));
                permute8(&mut v);
                if two { v[RATE - 1] = _mm512_xor_si512(v[RATE - 1], _mm512_set1_epi64(self.next() as i64)); permute8(&mut v); }
                let z = _mm512_testn_epi64_mask(v[0], _mm512_set1_epi64(mask as i64));
                (z != 0).then(|| n + z.trailing_zeros() as u64)
            })
        }).min())
    }
}
