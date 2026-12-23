//! The tower basis of GF(2^64) and byte planes.
//!
//! A word is written as sum of c_j b8^j0 b16^j1 b32^j2, where j = j0 + 2 j1 + 4 j2, the c_j lie in the AES field and
//! b8, b16, b32 are elements 8, 16, 32 of the Cantor basis. A register of plane j holds c_j for 64 words. A product with
//! an element of GF(2^8), GF(2^16) or GF(2^32) then takes 1, 2 or 4 byte products for each plane.
use crate::field::*;
use crate::hash::V;
use std::arch::x86_64::*;
use std::sync::OnceLock;

/// Multiplication by t in GF(2^32): byte j of the product is the sum over r of e[4r + j % 4] times byte j ^ r.
pub type Ent = [u8; 16];

pub struct Tower {
    /// entries by the bytes of an element
    ent: Vec<[u128; 256]>,
    /// affine matrices [output plane][input plane]
    pub into: [[u64; 8]; 8],
    pub from: [[u64; 8]; 8],
    omega: [[u128; 256]; 3],
}

fn pow(a: u64, e: u32) -> u64 {
    (0..e).fold(1, |s, _| kmul(s, a))
}
fn apply(m: &[u64; 64], x: u64) -> u64 {
    (0..64).fold(0, |s, i| s ^ (m[i] & 0u64.wrapping_sub(x >> i & 1)))
}
fn planes(m: &[u64; 64]) -> [[u64; 8]; 8] {
    std::array::from_fn(|i| {
        std::array::from_fn(|j| (0..64).fold(0, |s, n| s | (m[8 * j + n % 8] >> (8 * i + n / 8) & 1) << (8 * (7 - n / 8) + n % 8)))
    })
}

pub fn tower() -> &'static Tower {
    static T: OnceLock<Tower> = OnceLock::new();
    T.get_or_init(|| {
        let g = (2..256).map(omega).find(|&a| pow(a, 8) ^ pow(a, 4) ^ pow(a, 3) ^ a ^ 1 == 0).unwrap();
        let c = cantor();
        let basis: [u64; 64] = std::array::from_fn(|i| (3..6).fold(pow(g, i as u32 & 7), |s, b| if i >> b & 1 == 1 { kmul(s, c[1 << b]) } else { s }));
        let (mut q, mut inverse): ([u64; 64], [u64; 64]) = (basis, std::array::from_fn(|i| 1 << i));
        for b in 0..64 {
            let p = (b..64).find(|&p| q[p] >> b & 1 == 1).unwrap();
            q.swap(p, b);
            inverse.swap(p, b);
            for i in 0..64 {
                if i != b && q[i] >> b & 1 == 1 {
                    q[i] ^= q[b];
                    inverse[i] ^= inverse[b];
                }
            }
        }
        let ent = |t: u64| -> u128 {
            let y: [u64; 4] = std::array::from_fn(|i| apply(&inverse, kmul(t, basis[8 * i])));
            u128::from_le_bytes(std::array::from_fn(|e| (y[(e % 4) ^ (e / 4)] >> (8 * (e % 4))) as u8))
        };
        let table = |e: [u128; 8]| -> [u128; 256] { std::array::from_fn(|v| (0..8).fold(0, |s, k| s ^ if v >> k & 1 == 1 { e[k] } else { 0 })) };
        Tower {
            ent: (0..8).map(|g| table(std::array::from_fn(|k| ent(1 << (8 * g + k))))).collect(),
            into: planes(&inverse),
            from: planes(&basis),
            omega: std::array::from_fn(|g| table(std::array::from_fn(|k| ent(c[8 * g + k])))),
        }
    })
}

impl Tower {
    /// The entries for an element of GF(2^32).
    pub fn ent(&self, t: u64) -> Ent {
        (0..8).fold(0, |s, g| s ^ self.ent[g][(t >> (8 * g)) as usize & 255]).to_le_bytes()
    }
    /// The entries for omega(x), x < 2^24.
    #[inline(always)]
    pub fn omega(&self, x: u64) -> Ent {
        (self.omega[0][x as usize & 255] ^ self.omega[1][x as usize >> 8 & 255] ^ self.omega[2][x as usize >> 16 & 255]).to_le_bytes()
    }
}

#[inline(always)]
pub unsafe fn gm(a: V, b: V) -> V {
    _mm512_gf2p8mul_epi8(a, b)
}
#[inline(always)]
pub unsafe fn x2(a: V, b: V) -> V {
    _mm512_xor_si512(a, b)
}
#[inline(always)]
pub unsafe fn x3(a: V, b: V, c: V) -> V {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}
#[inline(always)]
pub unsafe fn byte(b: u8) -> V {
    _mm512_set1_epi8(b as i8)
}
/// One output plane of a change of basis.
#[inline(always)]
pub unsafe fn change(m: &[u64; 8], p: &[V; 8]) -> V {
    let f = |j: usize| _mm512_gf2p8affine_epi64_epi8::<0>(p[j], _mm512_set1_epi64(m[j] as i64));
    x3(x3(f(0), f(1), f(2)), x3(f(3), f(4), f(5)), x2(f(6), f(7)))
}
/// Transpose 8 x 8 words.
#[inline(always)]
pub unsafe fn transpose8(a: &mut [V; 8]) {
    let mut b = *a;
    for i in 0..4 {
        b[2 * i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]);
        b[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
    }
    for i in 0..2 {
        let (p, q) = (_mm512_shuffle_i64x2::<0x88>(b[i], b[i + 2]), _mm512_shuffle_i64x2::<0xdd>(b[i], b[i + 2]));
        let (r, s) = (_mm512_shuffle_i64x2::<0x88>(b[i + 4], b[i + 6]), _mm512_shuffle_i64x2::<0xdd>(b[i + 4], b[i + 6]));
        a[i] = _mm512_shuffle_i64x2::<0x88>(p, r);
        a[i + 4] = _mm512_shuffle_i64x2::<0xdd>(p, r);
        a[i + 2] = _mm512_shuffle_i64x2::<0x88>(q, s);
        a[i + 6] = _mm512_shuffle_i64x2::<0xdd>(q, s);
    }
}
/// Transpose the 8 x 8 bytes of a register.
#[inline(always)]
pub unsafe fn bytes8(a: V) -> V {
    const IX: [u8; 64] = {
        let mut o = [0; 64];
        let mut i = 0;
        while i < 64 {
            o[i] = (i % 8 * 8 + i / 8) as u8;
            i += 1;
        }
        o
    };
    _mm512_permutexvar_epi8(_mm512_loadu_si512(IX.as_ptr() as _), a)
}
