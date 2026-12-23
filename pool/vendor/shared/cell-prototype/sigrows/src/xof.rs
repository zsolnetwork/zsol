//! One primitive: output block t of keyed BLAKE3 on a 64-byte message = one compression.
use base::Dg;
pub type Blk = [u64; 8];
const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const fn sched() -> [[usize; 16]; 7] { let mut s = [[0; 16]; 7]; let mut i = 0; while i < 16 { s[0][i] = i; i += 1; }
    let mut r = 1; while r < 7 { let mut i = 0; while i < 16 { s[r][i] = s[r - 1][PERM[i]]; i += 1; } r += 1; } s }
const S: [[usize; 16]; 7] = sched();
#[inline] pub fn xof(t: u64, k: &Dg, m: &Blk) -> Blk {
    debug_assert!(t >> 58 == 0);
    let k: [u32; 8] = core::array::from_fn(|i| (k[i / 2] >> (32 * (i % 2))) as u32);
    let m: [u32; 16] = core::array::from_fn(|i| (m[i / 2] >> (32 * (i % 2))) as u32);
    let mut v = [k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],IV[0],IV[1],IV[2],IV[3],t as u32,(t >> 32) as u32,64,27];
    macro_rules! g { ($r:expr,$g:expr,$a:expr,$b:expr,$c:expr,$d:expr) => {
        v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add(m[S[$r][2 * $g]]); v[$d] = (v[$d] ^ v[$a]).rotate_right(16);
        v[$c] = v[$c].wrapping_add(v[$d]); v[$b] = (v[$b] ^ v[$c]).rotate_right(12);
        v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add(m[S[$r][2 * $g + 1]]); v[$d] = (v[$d] ^ v[$a]).rotate_right(8);
        v[$c] = v[$c].wrapping_add(v[$d]); v[$b] = (v[$b] ^ v[$c]).rotate_right(7); } }
    macro_rules! r { ($r:expr) => { g!($r,0,0,4,8,12); g!($r,1,1,5,9,13); g!($r,2,2,6,10,14); g!($r,3,3,7,11,15);
        g!($r,4,0,5,10,15); g!($r,5,1,6,11,12); g!($r,6,2,7,8,13); g!($r,7,3,4,9,14); } }
    r!(0); r!(1); r!(2); r!(3); r!(4); r!(5); r!(6);
    let o: [u32; 16] = core::array::from_fn(|i| if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ k[i - 8] });
    core::array::from_fn(|i| o[2 * i] as u64 | (o[2 * i + 1] as u64) << 32)
}
