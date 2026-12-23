//! Left products with the matrices of one hash call.
//!
//! The rows of A, B and C are sums of rotated 32-bit halves of the block's words. We write them as a short linear
//! program on such halves and run it backwards, which takes additions and rotations only.
use crate::block::*;
use crate::fast::F8;
use crate::field::*;
use crate::hash::*;
use crate::wide::{carry_half, J_HI, SEL, STEP};
use crate::arch::*;
use std::sync::OnceLock;

type Half = [F8; 4];
#[derive(Clone, Copy)]
enum Op {
    /// register = 0
    Clear(usize),
    /// register += half q of the block
    Column(usize, usize),
    /// register += register
    Add(usize, usize),
    Rotate(usize, usize),
    Mask(usize, u32),
    /// the bits of a mask += bit b of the length word
    Flag(usize, u32, usize),
    /// rows 32 q.. of a matrix are this register
    Rows(usize, usize, usize),
}
use Op::*;
const LOW: u32 = 0x7fff_ffff;
/// registers: 0..16 the state, then temporaries
const T: usize = 16;
#[derive(Default)]
struct Program(Vec<Op>);
impl Program {
    fn sum(&mut self, d: usize, regs: &[usize], cols: &[usize]) {
        self.0.push(Clear(d));
        self.0.extend(regs.iter().map(|r| Add(d, *r)).chain(cols.iter().map(|q| Column(d, *q))));
    }
    fn rows(&mut self, m: usize, q: usize, regs: &[usize], cols: &[usize], mask: u32) {
        self.sum(T + 7, regs, cols);
        self.0.extend([Mask(T + 7, mask), Rows(m, q, T + 7)]);
    }
    fn flag_rows(&mut self, q: usize, bit: usize) {
        self.0.extend([Clear(T + 7), Flag(T + 7, !0, bit), Rows(0, q, T + 7)]);
    }
    fn start(&mut self) {
        for i in 0..16 {
            match i {
                0..=7 => self.sum(i, &[], &[2 * J_K + i]),
                8..=11 => self.0.extend([Clear(i), Flag(i, IV[i - 8], CTL)]),
                _ => self.sum(i, &[], &[2 * J_T + i - 12]),
            }
        }
        self.0.extend([Mask(14, 255), Mask(15, 255)]);
    }
    /// d = (d + s) rotated right
    fn mix(&mut self, d: usize, s: usize, n: usize) {
        self.0.extend([Add(d, s), Rotate(d, n)]);
    }
    /// o = s + y over the integers, with the carries s + y + o
    fn addition(&mut self, q: usize, s: usize, y: usize, o: usize) {
        self.rows(0, q, &[o, y], &[], LOW);
        self.rows(1, q, &[o, s], &[], LOW);
        self.rows(2, q, &[s, y, o], &[], LOW);
        self.sum(T + 6, &[s, y, o], &[]);
        self.0.extend([Rotate(T + 6, 1), Rows(2, q, T + 6)]);
    }
}
/// As `block::mats`.
fn sums() -> Program {
    let (mut p, mut q) = (Program::default(), 0);
    p.start();
    for r in 0..7 {
        for g in 0..8 {
            let [a, b, c, d] = GI[g];
            for h in 0..2 {
                let m = 2 * J_M + SCHED[r][2 * g + h];
                p.rows(0, q, &[a], &[m], !0);
                p.rows(1, q, &[b], &[m], !0);
                p.rows(2, q, &[], &[zq(q), m], !0);
                p.sum(T, &[a, b], &[m]);
                p.sum(T + 1, &[], &[zq(q)]);
                p.0.extend([Mask(T + 1, LOW), Rotate(T + 1, 31)]);
                p.sum(a, &[], &[zq(q + 1)]);
                p.addition(q + 1, T, T + 1, a);
                p.mix(d, a, [16, 8][h]);
                p.sum(T, &[c], &[]);
                p.sum(c, &[], &if gone(q + 2) { vec![zq(312 + 6 * (c - 8) + 4), 2 * J_OUT + c - 8] } else { vec![zq(q + 2)] });
                p.addition(q + 2, T, d, c);
                p.mix(b, c, [12, 7][h]);
                q += 3;
            }
        }
    }
    for i in 0..8 {
        p.rows(2, 360 + i, &[i, i + 8], &[2 * J_OUT + i], !0);
        p.flag_rows(374 + i, 63);
        p.rows(1, 374 + i, &[8 + i], &[2 * J_CUR + i, 2 * J_K + i], !0);
    }
    for i in 0..24 {
        p.flag_rows(336 + i, CTL + 1 + i / 4);
        p.rows(1, 336 + i, &[], &[2 * J_CUR + i % 8, 2 * child(i / 8) + i % 8], !0);
    }
    for h in 0..2 {
        p.rows(0, 368 + h, &[], &[2 * J_X + h, 2 * J_C + h], !0);
        p.rows(1, 368 + h, &[], &[2 * J_Y + h, 2 * J_C + h], !0);
        p.rows(2, 368 + h, &[], &[2 * J_C + h], !0);
        for (col, mask) in [(2 * J_C + h, !1), ([2 * J_C + 1, 2 * J_CO][h], 1)] {
            p.sum(T, &[], &[col]);
            p.0.extend([Mask(T, mask), Rotate(T, 1), Rows(2, 368 + h, T)]);
        }
        p.rows(2, 370 + h, &[], &[2 * J_CO + h], [!1, !0][h]);
        for (m, j) in [J_X, J_Y, J_AND].into_iter().enumerate() {
            p.rows(m, 372 + h, &[], &[2 * j + h], !0);
        }
    }
    p.sum(T, &[], &[2 * J_C]);
    p.0.extend([Mask(T, 1), Rotate(T, 31), Rows(2, 370, T)]);
    p
}
/// As `wide::apply2`.
fn carries() -> Program {
    let mut p = Program::default();
    p.start();
    for h in 0..14 {
        for c in 0..4 {
            let g = GI[(h & 1) * 4 + c];
            for (j, &(x, y, n)) in STEP.iter().enumerate() {
                let (q, o) = (h << 5 | j << 2 | c, carry_half(h, j, c));
                let (yr, yc) = if y < 4 { (vec![g[y]], vec![]) } else { (vec![], vec![2 * J_M + SCHED[h / 2][(h & 1) * 8 + 2 * c + y - 4]]) };
                p.sum(T, &[], &[o]);
                p.0.extend([Mask(T, LOW), Rotate(T, 31), Add(g[x], T), Rows(0, q, g[x])]);
                p.rows(1, q, &[&yr[..], &[T]].concat(), &yc, !0);
                p.rows(2, q, &[T], &[o], !0);
                p.0.extend(yr.iter().map(|r| Add(g[x], *r)).chain(yc.iter().map(|q| Column(g[x], *q))));
                if n > 0 {
                    p.mix(g[3 - x], g[x], n);
                }
            }
        }
    }
    for i in 0..24 {
        let j = i / 4;
        p.flag_rows(14 << 5 | i, CTL + 1 + j);
        p.rows(1, 14 << 5 | i, &[], &[2 * J_CUR + 4 * (j & 1) + i % 4, 2 * SEL[j] + i % 4], !0);
    }
    for w in 0..8 {
        p.rows(2, 15 << 5 | w, &[w, w + 8], &[2 * J_OUT + w], !0);
        p.rows(2, 15 << 5 | w + 8, &[w + 8], &[2 * J_HI + w, 2 * J_K + w], !0);
    }
    p
}

#[inline(always)]
fn add(d: &mut [F8], s: &[F8]) {
    for i in 0..4 {
        d[i] = d[i].add(s[i]);
    }
}
/// The left products of the vector e with A, B and C of the given kind. Item 8 j + i holds bits 8 i.. of word j.
pub fn left(kind: usize, e: &[F8]) -> [Vec<F8>; 3] {
    static P: OnceLock<[Program; 2]> = OnceLock::new();
    let p = &P.get_or_init(|| [sums(), carries()])[kind];
    [0, 1, 2].map(|m| {
        let (mut o, mut r, mut live) = (vec![F8::zero(); 8 * 208], [[F8::zero(); 4]; T + 8], [false; T + 8]);
        let mut flags = [F8::zero(); 64];
        for op in p.0.iter().rev() {
            match *op {
                Rows(k, q, s) if k == m => {
                    add(&mut r[s], &e[4 * q..4 * q + 4]);
                    live[s] = true;
                }
                Clear(d) if live[d] => (r[d], live[d]) = ([F8::zero(); 4], false),
                Column(d, q) if live[d] => add(&mut o[4 * q..4 * q + 4], &r[d]),
                Add(d, s) if live[d] => {
                    let x = r[d];
                    add(&mut r[s], &x);
                    live[s] = true;
                }
                Mask(d, k) if live[d] && k != !0 => (0..4).for_each(|i| r[d][i] = r[d][i].mask((k >> (8 * i)) as u8)),
                Flag(d, k, b) if live[d] => (0..4).for_each(|i| flags[b] = flags[b].add(r[d][i].mask((k >> (8 * i)) as u8))),
                Rotate(d, n) if live[d] => unsafe {
                    let (x, n): (Half, _) = (r[d], 32 - n);
                    let ix = _mm512_add_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(n as i64 & 7));
                    r[d] = std::array::from_fn(|i| F8(std::array::from_fn(|l| _mm512_permutex2var_epi64(x[(i + n / 8) & 3].0[l], ix, x[(i + n / 8 + 1) & 3].0[l]))));
                },
                _ => (),
            }
        }
        for (b, f) in flags.iter().enumerate().skip(CTL) {
            let s = f.un().iter().fold(F::ZERO, |s, x| s + *x);
            o[8 * J_LF + b / 8] = o[8 * J_LF + b / 8].add(F8::all(&s).mask(1 << (b % 8)));
        }
        o
    })
}
/// The vector with entry bit[i] word[j], in the same order.
pub fn outer(bit: &[F], word: &[F]) -> Vec<F8> {
    let b = F8::pack(&bit[..64]);
    word.iter().flat_map(|w| { let w = F8::all(w); b.iter().map(move |x| x.mul(w)) }).collect()
}

#[test]
fn agrees_with_the_matrices() {
    let v: Vec<F> = prg(&[2; 4], 0, 960).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
    for kind in 0..2 {
        for (m, o) in left(kind, &outer(&v, &v[64..])).iter().enumerate() {
            let mut c = [F::ZERO; 3];
            c[m] = F::ONE;
            let want = crate::fast::KINDS[kind].1(c, &v[..64], &v[64..]);
            assert!((0..208 * 64).all(|i| o[i / 8].un()[i % 8] == want[ix(i / 64, i % 64)]), "{kind} {m}");
        }
    }
}
