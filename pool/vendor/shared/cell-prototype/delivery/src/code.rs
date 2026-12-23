//! The code C and its decoder (247 bits in 256 positions).
use crate::slot::Mu;
const N: usize = 256;
pub fn encode(m: &Mu) -> [u8; N] { let mut w = [m[0] & 1; N]; let (mut p, mut l) = (1, 4); while l < N { let mut par = 0; for i in 0..l - 1 { let b = m[p >> 3] >> (p & 7) & 1; w[l + i] = b; par ^= b; p += 1 } w[2 * l - 1] = par; for i in 0..l { w[i] ^= w[l + i] } l *= 2 } w }
pub fn decode(lam: &[i32; N]) -> Mu { let mut l = [0i32; 2 * N]; l[N..].copy_from_slice(lam); let mut n = N / 2; while n >= 4 { for i in 0..n { let (y, z) = (l[2 * n + i], l[3 * n + i]); let s = (y ^ z) >> 31; l[n + i] = (y.abs().min(z.abs()) ^ s) - s } n /= 2 }
    let (mut w, mut m) = ([0i32; N], [0i32; N]); let b = -((l[4] + l[5] + l[6] + l[7]) >> 31); w[..4].fill(b); m[0] = b; let (mut n, mut p) = (4, 1);
    while n < N { let (mut par, mut mn) = (0, 1 << 30); for i in 0..n { let y = l[3 * n + i] + ((l[2 * n + i] ^ -w[i]) + w[i]); let s = y >> 31; m[p + i] = -s; par ^= s; mn = mn.min(y.abs() << 8 | i as i32) }
        for i in 0..n { let b = m[p + i] ^ (par & (i as i32 == mn & 255) as i32); m[p + i] = b; w[n + i] = b; w[i] ^= b } p += n - 1; n *= 2 } m[247] = 0; std::array::from_fn(|i| (0..8).fold(0, |t, j| t | (m[8 * i + j] as u8) << j)) }
