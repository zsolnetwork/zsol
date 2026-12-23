//! The keyed-data mode: data fill the key slot of the compression, and a tweak names the place of every call.
//! Trees are ternary or binary, a two-child top node carries the chain to the root, and hiding leaves are sealed
//! (changes D2 and D4 of notes/recursion/pinned-folding-level.md).
use crate::circuit::*;
use crate::field::*;
use crate::hash::*;
use crate::pcs::*;
use crate::verify::Rd;
use crate::arch::*;

/// Families of tweaks, and the layouts of notes/recursion/tower-theorem.md, Section 1.
pub const PROOFS: u64 = 5;
pub const FOLDS: u64 = 6;
pub const COINS: u64 = 9;
/// Kinds of call in a proof; the transcript is kind 0.
pub const T_LEAF: u64 = 1;
pub const T_NODE: u64 = 2;
pub const T_ROOT: u64 = 3;
/// Lowest bit of the step field.
pub const STEP: u32 = 30;
/// Step of the call that seals a leaf.
pub const SEAL: u64 = 127;
/// family 5 | registry (4) | level (4) | geometry (4) | kind (2) | code level (3) | step (7) | index (30), without the three fields of `base`
pub const fn place(kind: u64, code_level: u64, step: u64, idx: u64) -> u64 {
    assert!(code_level < 8 && step < 128 && idx < 1 << STEP);
    PROOFS << 54 | kind << 40 | code_level << 37 | step << STEP | idx
}
/// The registry and the geometry of a proof or the circuit id of a fold; a proof's level goes in at LEVEL.
pub const fn base(name: u64) -> u64 { GEN << 50 | name << 42 }
pub const LEVEL: u32 = 46;
/// 16 outputs of 32 bytes under a seed, on the zero block
#[inline(always)]
pub unsafe fn coins16(seed: &[V; 8], lo: V, t: u64) -> [V; 16] { compress16(seed, &[_mm512_setzero_si512(); 16], lo, _mm512_set1_epi32((t >> 32) as i32)) }
/// The salts of 16 leaves with indices x, two calls each; word i of the salt is in lanes 2i and 2i + 1.
#[inline(always)]
pub unsafe fn salts16(seed: &[V; 8], x: V) -> [V; 16] {
    let (a, b) = (coins16(seed, x, tweak(COINS, 0, 0, 0)), coins16(seed, x, tweak(COINS, 0, 1, 0)));
    std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] })
}
pub fn salts(seed: &Dg, x: u64) -> [u64; 8] {
    let [a, b] = [0, 1].map(|s| h(tweak(COINS, 0, s, x), seed, &[0; 8]));
    std::array::from_fn(|i| if i < 4 { a[i] } else { b[i - 4] })
}
/// n words of a stream of the prover's randomness
pub fn coins(seed: &Dg, stream: u64, n: usize) -> Vec<u64> {
    assert!(stream < 1024 && (n as u64) < 1 << 34);
    let mut o = vec![0u64; n.div_ceil(64) * 64];
    for (c, ch) in o.chunks_mut(64).enumerate() { unsafe {
        let t = tweak(COINS, 1, stream, 16 * c as u64);
        let r = coins16(&bcast(seed), tw16(t).0, t);
        for i in 0..8 { _mm512_storeu_si512(ch.as_mut_ptr().add(8 * i) as *mut _, r[i]); }
    } }
    o.truncate(n);
    o
}
/// The seed after the words w, 64 bytes a call, each call under its own tweak; the circuit fixes the length.
pub fn cascade(seed: &Dg, w: &[u64]) -> Dg {
    w.chunks(8).enumerate().fold(*seed, |s, (i, c)| h(tweak(COINS, 2, 4, i as u64), &s, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))))
}
/// Words of the sealing key: a Hankel matrix (11) and a shift (4).
pub const SEAL_KEY: usize = 15;
/// Flags in Fmt::sid.
pub const TERNARY: u64 = 1 << 62;
pub const BINARY: u64 = 1 << 61;
/// The eight children of two ternary layers, by upper position; the ninth place is zero.
pub const GROUP: [[usize; 3]; 3] = [[0, 1, 4], [2, 3, 5], [6, 7, 8]];

impl Shape {
    /// bin = 0: keyed data, ternary trees; 1: the standard mode; 2: keyed data, binary trees
    pub fn keyed(&self) -> bool { self.bin % 2 == 0 }
    /// Family of the calls that expand the prover's seed.
    pub fn coin_tag(&self) -> u64 { if self.keyed() { COINS } else { T_PRG } }
    pub fn coins(&self, seed: &Dg, stream: u64, n: usize) -> Vec<u64> { if self.keyed() { coins(seed, stream, n) } else { prg(seed, stream, n) } }
    pub fn flags(&self) -> u64 { [TERNARY, 0, BINARY, crate::sponge::SPONGE][self.bin] }
    /// Words by which a proof may exceed the least length: each ternary pair of layers sends three or four siblings.
    pub fn slack(&self) -> usize { if self.bin == 0 { self.lv.iter().map(|l| 4 * l.t * (l.d / 3)).sum() } else { 0 } }
}

impl Fmt {
    /// The tweak of a call in this tree; the tree key holds the registry, the recursion level and the geometry.
    pub fn tw(&self, tag: u64, step: u64, idx: u64) -> u64 { place(tag, self.level, step, idx) | self.mk.unwrap()[0] }
    pub fn keyed(&self) -> bool { self.sid & (TERNARY | BINARY) != 0 }
    pub fn ternary(&self) -> bool { self.sid & TERNARY != 0 }
    /// Calls in the chain over a leaf's data.
    pub fn chain(&self) -> usize { self.w.saturating_sub(4).div_ceil(8).max(1) }
}

/// (upper, lower) position of three index bits
pub fn digits(x: usize) -> (usize, usize) { [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (1, 2), (2, 0), (2, 1)][x & 7] }

unsafe fn load16(src: *const u64, stride: usize, n: usize) -> [V; 16] {
    let mask = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
    let mut m: [V; 16] = std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mask, src.add(l * stride) as *const i64));
    transpose16(&mut m);
    m
}
unsafe fn get16(src: *const Dg, step: i32) -> [V; 8] {
    let ix = _mm512_mullo_epi32(_mm512_setr_epi32(0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120), _mm512_set1_epi32(step));
    std::array::from_fn(|i| _mm512_i32gather_epi32::<4>(ix, (src as *const i32).add(i) as *const _))
}

/// Digests of the leaves x0.., 16 at a time; key is the sealing key.
pub unsafe fn leaves(buf: *const u64, f: Fmt, key: &[u64], seed: &Dg, tape: &[u64], x0: u64, out: &mut [Dg]) {
    let (sk, mut tmp) = (bcast(seed), [0u64; 16 * 12 + 8]);
    for p in (0..out.len()).step_by(16) {
        let (x, src) = (x0 + p as u64, buf.add(p * f.w));
        let mut st = load16(src, f.w, f.w.min(4));
        for c in 0..f.chain() {
            let m = load16(src.add(4 + 8 * c), f.w, f.w.saturating_sub(4 + 8 * c));
            let (a, b) = tw16(f.tw(T_LEAF, c as u64, x));
            st = compress16(&std::array::from_fn(|i| st[i]), &m, a, b);
        }
        if f.ns > 0 {
            let salts: [V; 16] = if tape.is_empty() {
                let mut s = salts16(&sk, tw16(x).0);
                transpose16(&mut s);
                s
            } else {
                std::array::from_fn(|l| _mm512_loadu_si512(tape[8 * (x as usize + l)..][..8].as_ptr() as *const _))
            };
            // tmp holds salt | shift + T salt for each leaf
            for l in 0..16 { dress(Fmt { w: 4, ..f }, key, &std::mem::transmute(salts[l]), key[11..].as_ptr(), tmp.as_mut_ptr().add(12 * l)); }
            let (m, y) = (load16(tmp.as_ptr(), 12, 8), load16(tmp.as_ptr().add(8), 12, 4));
            let (a, b) = tw16(f.tw(T_LEAF, SEAL, x));
            st = compress16(&std::array::from_fn(|i| _mm512_xor_si512(st[i], y[i])), &m, a, b);
        }
        put16(&st, out.as_mut_ptr().add(p));
    }
}

/// out[i] = h under tweak t0 + i of src[k][i * step] for k = 0, 1, 2, with zero for an absent source
fn nodes(src: [Option<&[Dg]>; 3], step: usize, t0: u64, out: &mut [Dg]) {
    if out.len() < 16 {
        for i in 0..out.len() {
            let g = |k: usize| src[k].map_or([0; 4], |s| s[i * step]);
            out[i] = h3(t0 + i as u64, &g(0), &g(1), &g(2));
        }
        return;
    }
    for p in (0..out.len()).step_by(16) { unsafe {
        let g = |k: usize| src[k].map_or([_mm512_setzero_si512(); 8], |s| get16(s.as_ptr().add(p * step), step as i32));
        let (k, a, b) = (g(0), g(1), g(2));
        let (tl, th) = tw16(t0 + p as u64);
        put16(&compress16(&k, &std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] }), tl, th), out.as_mut_ptr().add(p));
    } }
}

/// The tree of stratum j, above the nodes over 2^h leaves: three index bits in two calls while they last, then binary nodes up to the top pair.
pub fn tree(l0: Vec<Dg>, f: Fmt, d: usize, j: u64, h: usize) -> Vec<Vec<Dg>> {
    let (mut lv, mut r, mut s) = (vec![l0], d - h, if f.ternary() { h / 3 } else { h } as u64);
    while r >= 3 && f.ternary() {
        r -= 3;
        let (n, c) = (1 << r, lv.last().unwrap());
        let (mut mid, mut up) = (zeroed::<Dg>(3 * n), zeroed::<Dg>(n));
        for (hi, g) in GROUP.iter().enumerate() {
            nodes([Some(&c[g[0]..]), Some(&c[g[1]..]), (hi < 2).then(|| &c[g[2]..])], 8, f.tw(T_NODE, 4 * s + hi as u64, j << r), &mut mid[hi * n..(hi + 1) * n]);
        }
        nodes([Some(&mid[..]), Some(&mid[n..]), Some(&mid[2 * n..])], 1, f.tw(T_NODE, 4 * s + 3, j << r), &mut up);
        lv.extend([mid, up]);
        s += 1;
    }
    while r > 1 {
        r -= 1;
        let (c, mut up) = (lv.last().unwrap(), zeroed::<Dg>(1 << r));
        nodes([None, Some(&c[..]), Some(&c[1..])], 2, f.tw(T_NODE, 4 * s, j << r), &mut up);
        lv.push(up);
        s += 1;
    }
    lv
}

/// Calls in the t trees of one level.
pub fn tweaks(f: Fmt, d: usize, t: usize) -> usize {
    let g = if f.ternary() { d / 3 } else { 0 };
    let nodes = (1..=g).map(|i| 4 << (d - 3 * i)).sum::<usize>() + (1 << (d - 3 * g)) - 1;
    t * (((f.chain() + f.ns / 8) << d) + nodes) + if d == 3 * g { t / 2 } else { 0 }
}

/// The root over all strata: a chain that takes a top pair, or two roots, in each call.
pub fn root(tr: &[Vec<Vec<Dg>>], f: Fmt) -> Dg {
    let top: Vec<&Vec<Dg>> = tr.iter().map(|x| x.last().unwrap()).collect();
    if top[0].len() == 2 { return top.iter().enumerate().fold([0; 4], |s, (j, p)| h3(f.tw(T_ROOT, 0, j as u64), &s, &p[0], &p[1])); }
    top[1..].chunks(2).enumerate().fold(top[0][0], |s, (i, c)| h3(f.tw(T_ROOT, 0, i as u64), &s, &c[0][0], &c.get(1).map_or([0; 4], |x| x[0])))
}

/// Siblings of leaf x in a ternary tree; the zero in the ninth place is not sent.
pub fn path(lv: &[Vec<Dg>], d: usize, mut x: usize, out: &mut Vec<u64>) {
    let (mut r, mut i) = (d, 0);
    while r >= 3 {
        r -= 3;
        let (hi, lo) = digits(x);
        x >>= 3;
        for k in 0..3 { if k != lo && GROUP[hi][k] < 8 { out.extend(lv[i][8 * x + GROUP[hi][k]]); } }
        for k in 0..3 { if k != hi { out.extend(lv[i + 1][(k << r) + x]); } }
        i += 2;
    }
    while r > 0 { r -= 1; out.extend(lv[i][x ^ 1]); x >>= 1; i += 1; }
}

/// The hash calls of t openings, computed 16 at a time and left in c.pre for open.
pub fn ahead(c: &mut Cx, rd: &Rd, f: Fmt, d: usize, t: usize, b: &[Kv], base: u64, seal: &[u64]) {
    let f = Fmt { mk: Some([base, 0, 0, 0]), ..f };
    let groups = if f.ternary() { d / 3 } else { 0 };
    let n = f.chain() + f.ns / 8 + d - groups;
    let mut pre = std::mem::take(&mut c.pre);
    pre.clear();
    pre.resize(t.div_ceil(16) * 16 * n, Pre::default());
    // slot[k] takes the output of the call before
    let (mut slot, mut rd) = (vec![0; pre.len()], Rd { p: rd.p, i: rd.i });
    for j in 0..t {
        let x = (0..d).fold((j as u64) << d, |s, i| s | (b[j * d + i].v() & 1) << i);
        let mut k = j * n;
        let mut call = |t: u64, at: usize, w: [u64; 12]| { (pre[k].t, pre[k].lf, pre[k].x, slot[k]) = (t, LF, w, at); k += 1; };
        for s in 0..f.chain() { call(f.tw(T_LEAF, s as u64, x), 0, std::array::from_fn(|i| if (i >= 4 || s == 0) && 8 * s + i < f.w { rd.w() } else { 0 })); }
        if f.ns > 0 {
            let s = rd.n(8);
            call(f.tw(T_LEAF, SEAL, x), 0, std::array::from_fn(|q| if q < 4 { (0..8).fold(seal[11 + q], |a, k| a ^ kmul(seal[q + k], s[k])) } else { s[q - 4] }));
        }
        for s in 0..groups {
            let ((hi, lo), up) = (digits((x >> (3 * s)) as usize), x >> (3 * s + 3));
            call(f.tw(T_NODE, (4 * s + hi) as u64, up), lo, std::array::from_fn(|i| if i / 4 == lo || GROUP[hi][i / 4] == 8 { 0 } else { rd.w() }));
            call(f.tw(T_NODE, 4 * s as u64 + 3, up), hi, std::array::from_fn(|i| if i / 4 == hi { 0 } else { rd.w() }));
        }
        for o in 3 * groups + 1..=d {
            let at = 1 + (x >> (o - 1) & 1) as usize;
            let t = if o == d { f.tw(T_ROOT, 0, j as u64) } else { f.tw(T_NODE, 4 * (o - 1 - 2 * groups) as u64, x >> o) };
            call(t, at, std::array::from_fn(|i| if i < 4 || i / 4 == at { 0 } else { rd.w() }));
        }
    }
    // a binary top node waits for the chain, so it is left to open
    let run = n - (d > 3 * groups) as usize;
    for g in (0..t).step_by(16) { for s in 0..run { unsafe {
        let p = pre.as_mut_ptr().add(g * n + s);
        let mut key: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512((*p.add(l * n)).x.as_ptr() as *const _));
        let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512((*p.add(l * n)).x.as_ptr().add(4) as *const _));
        transpose16(&mut key);
        transpose16(&mut m);
        let half = |h: u32| -> V { std::mem::transmute::<[u32; 16], V>(std::array::from_fn(|l| ((*p.add(l * n)).t >> h) as u32)) };
        let mut r = compress16(&std::array::from_fn(|i| key[i]), &m, half(0), half(32));
        transpose16(&mut r);
        for l in 0..16 {
            let o: Dg = std::mem::transmute(_mm512_castsi512_si256(r[l]));
            (*p.add(l * n)).o = o;
            if s + 1 < n { for i in 0..4 { (*p.add(l * n + 1)).x[4 * slot[(g + l) * n + s + 1] + i] ^= o[i]; } }
        }
    } } }
    c.pre = pre.chunks(n).take(t).flat_map(|q| &q[..run]).cloned().collect();
    c.pi = 0;
}

/// One opening. base holds the shape and the level, seal the sealing key. Returns the column and the stratum's root,
/// or the next value of the chain if the top node is binary.
pub fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, b: &[Kv], base: &Kv, seal: &[Kv], chain: &Dv) -> (Vec<Kv>, Dv) {
    let f = Fmt { mk: Some([0; 4]), ..f };
    let at = |c: &Cx, t: u64, s: usize| { let mut t = c.ck(t | (j as u64) << (d - s)).xor(base); for i in s..d { t.acc_bit(&b[i], 1 << (i - s)); } t };
    let (mut data, mut cur, leaf, zero) = (Vec::with_capacity(f.w + 8), Dv::default(), at(c, 0, 0), Fv::default());
    for s in 0..f.chain() {
        let inp = std::array::from_fn(|i| if i < 4 && s > 0 { In::Wire(&cur[i]) } else if 8 * s + i < f.w { In::New(rd.w()) } else { In::Zero });
        let (iv, o) = c.h(&leaf.xor(&c.ck(f.tw(T_LEAF, s as u64, 0))), &inp);
        data.extend_from_slice(&iv[if s == 0 { 0 } else { 4 }..]);
        cur = o;
    }
    data.truncate(f.w);
    if f.ns > 0 {
        let salt = rd.n(8);
        let y: Dg = std::array::from_fn(|q| (0..8).fold(cur[q].v() ^ seal[11 + q].v(), |s, k| s ^ kmul(seal[q + k].v(), salt[k])));
        let (iv, o) = c.h(&leaf.xor(&c.ck(f.tw(T_LEAF, SEAL, 0))), &std::array::from_fn(|i| In::New(if i < 4 { y[i] } else { salt[i - 4] })));
        let ts: Vec<Kv> = (0..4).map(|q| iv[q].xor(&cur[q]).xor(&seal[11 + q])).collect();
        let rows: Vec<Fv> = (0..8).map(|k| Fv::pack(&seal[k..k + 3])).collect();
        c.dot_is(&(0..8).map(|k| (&rows[k], iv[4 + k].f())).collect::<Vec<_>>(), &Fv::pack(&ts));
        c.dot_is(&(0..8).map(|k| (seal[3 + k].f(), iv[4 + k].f())).collect::<Vec<_>>(), ts[3].f());
        cur = o;
    }
    let (mut o, mut s, none) = (0, 0, Dv::default());
    while d - o >= 3 && f.ternary() {
        // lower position e1 + 2 e2, upper position f1 + 2 p
        let p = c.mulk(&b[o + 2], &b[o + 1]);
        let e2 = b[o + 2].xor(&p);
        let q = c.mulk(&b[o], &e2);
        let (e1, f1) = (b[o].xor(&q), b[o + 1].xor(&p).xor(&q));
        o += 3;
        let t = at(c, f.tw(T_NODE, 4 * s, 0), o);
        let mut low = t.clone();
        low.acc_bit(&f1, 1 << STEP);
        low.acc_bit(&p, 2 << STEP);
        let s0 = rd.d();
        let s1 = if p.v() == 1 { [0; 4] } else { rd.d() };
        let (iv, u) = c.node_iv(&low, &cur, &e1, &e2, [&s0, &s1]);
        c.enforce(p.f(), &Fv::pack(&iv[8..]), &zero);
        c.enforce(p.f(), iv[11].f(), &zero);
        let (s0, s1) = (rd.d(), rd.d());
        cur = c.node(&t.xor(&c.ck(3 << STEP)), &u, &f1, &p, [&s0, &s1]);
        s += 1;
    }
    while o < d {
        o += 1;
        let (s0, top) = (rd.d(), o == d);
        let t = if top { c.ck(f.tw(T_ROOT, 0, j as u64)).xor(base) } else { at(c, f.tw(T_NODE, 4 * s, 0), o) };
        cur = c.node2k(&t, if top { chain } else { &none }, &cur, &b[o - 1], &s0);
        s += 1;
    }
    (data, cur)
}

/// The root from the values that the openings returned.
pub fn close(c: &mut Cx, f: Fmt, d: usize, base: &Kv, tops: &[Dv]) -> Dv {
    if !f.ternary() || d % 3 != 0 { return tops[tops.len() - 1].clone(); }
    let f = Fmt { mk: Some([0; 4]), ..f };
    let mut cur = tops[0].clone();
    for (i, p) in tops[1..].chunks(2).enumerate() {
        let (t, w) = (c.ck(f.tw(T_ROOT, 0, i as u64)).xor(base), [&cur[..], &p.concat()].concat());
        cur = c.h(&t, &std::array::from_fn(|i| w.get(i).map_or(In::Zero, In::Wire))).1;
    }
    cur
}
