//! The linear check: weighted sums of the witness bits.
use super::tower::*;
use crate::fast::F8;
use crate::field::*;
use crate::hash::V;
use rayon::prelude::*;
use std::arch::x86_64::*;

/// The 24 matrices that send a byte, whose bit k stands for the element im[k], to the bytes of the sum.
#[inline(always)]
pub unsafe fn matrices(im: F8) -> [V; 3] {
    let reverse = _mm512_set4_epi32(0x08090a0b, 0x0c0d0e0f, 0x00010203, 0x04050607);
    im.0.map(|l| _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x0102040810204080), _mm512_shuffle_epi8(bytes8(l), reverse)))
}

/// As `prove::bit_sum`: the sum over blocks of wt[block] times bit i of word j, at index 256 i + j.
pub fn bit_sum(w: &[u64], st: usize, wt: &[F], n: usize) -> Vec<F> {
    const RUN: usize = 32;
    assert!(st % 8 == 0 && st <= 256 && w.len() >= n.next_multiple_of(8) * st);
    let live: Vec<usize> = (0..n.div_ceil(8)).filter(|g| wt[8 * g..8 * g + 8].iter().any(|x| !x.is_zero())).collect();
    let zero = || unsafe { vec![byte(0); 24 * st] };
    let acc = live.par_chunks(RUN).fold(|| (zero(), zeroed::<V>(8 * RUN)), |(mut acc, mut t), run| unsafe {
        // bit k of a byte below is block 7 - k of the eight
        let mut m: Vec<[V; 3]> = run.iter().map(|g| matrices(F8::pack(&(0..8).map(|k| wt[8 * g + 7 - k]).collect::<Vec<_>>())[0])).collect();
        m.resize(run.len().next_multiple_of(2), [byte(0); 3]);
        let m = m.as_ptr() as *const u64;
        for j in (0..st).step_by(8) {
            for (i, g) in run.iter().enumerate() {
                let mut a: [V; 8] = std::array::from_fn(|l| _mm512_loadu_si512(w.as_ptr().add((8 * g + l) * st + j) as _));
                transpose8(&mut a);
                for k in 0..8 {
                    t[RUN * k + i] = _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x8040201008040201u64 as i64), bytes8(a[k]));
                }
            }
            for k in 0..8 {
                let o = &mut *(acc.as_mut_ptr().add(24 * (j + k)) as *mut [V; 24]);
                let mut s = *o;
                for i in (0..run.len()).step_by(2) {
                    let (x, y) = (t[RUN * k + i], t[RUN * k + i + 1]);
                    let f = |x: V, e: usize| _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_set1_epi64(*m.add(e) as i64));
                    for b in 0..24 {
                        s[b] = x3(s[b], f(x, 24 * i + b), f(y, 24 * i + 24 + b));
                    }
                }
                *o = s;
            }
        }
        (acc, t)
    });
    let acc = acc.map(|x| x.0).reduce(zero, |a, b| a.iter().zip(b).map(|(x, y)| unsafe { x2(*x, y) }).collect());
    let mut o = vec![F::ZERO; 1 << 14];
    for (j, p) in acc.chunks(24).enumerate() {
        for l in 0..3 {
            let mut a: [V; 8] = p[8 * l..8 * l + 8].try_into().unwrap();
            unsafe { transpose8(&mut a) };
            for k in 0..8 {
                let x: [u64; 8] = unsafe { std::mem::transmute(bytes8(a[k])) };
                for i in 0..8 {
                    o[256 * (8 * k + i) + j].0[l] = x[i];
                }
            }
        }
    }
    o
}
