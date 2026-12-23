//! Tuned kernels for the prover (Section E.1 of notes/systems/hash-node-design.md).
//!
//! They compute the same values as the plain routines in `pcs`, `prove` and `fast`, so a proof has the same
//! bytes either way. Setting the environment variable `UNTUNED`, or calling `set(false)`, selects the plain routines.
//! Check uses `tables` to evaluate the matrices. While the kernels are on, the process keeps the memory that it frees.
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub mod commit;
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub mod linear;
pub mod rows;
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub mod packed;
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub mod tables;
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub use tables::{Glue, Rows, Union};
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub mod tower;
pub mod vector;
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub mod zerocheck;
#[cfg(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"))]
pub use {commit::Kept, zerocheck::Zero};
#[cfg(not(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2")))]
mod absent;
#[cfg(not(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2")))]
pub use absent::*;

pub mod blocks;

use std::cell::RefCell;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// The text of these kernels, for the build digest.
pub const SOURCES: &str = concat!(include_str!("mod.rs"), include_str!("tower.rs"), include_str!("commit.rs"), include_str!("linear.rs"), include_str!("blocks.rs"), include_str!("packed.rs"), include_str!("rows.rs"), include_str!("tables.rs"), include_str!("vector.rs"), include_str!("zerocheck.rs"));

static STATE: AtomicU8 = AtomicU8::new(0);

/// Are the tuned kernels in use?
#[inline]
pub fn on() -> bool {
    match STATE.load(Relaxed) {
        0 => {
            let v = std::env::var_os("UNTUNED").is_none();
            set(v);
            v
        }
        s => s == 1,
    }
}

/// Switch the tuned kernels on or off for the whole process.
pub fn set(v: bool) {
    keep_heap(v);
    STATE.store(if v { 1 } else { 2 }, Relaxed);
}

/// Keep freed memory in the process, so that the large buffers of one proof serve the next without page faults.
fn keep_heap(v: bool) {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        extern "C" {
            fn mallopt(param: i32, value: i32) -> i32;
        }
        const TRIM_THRESHOLD: i32 = -1;
        const MMAP_MAX: i32 = -4;
        mallopt(TRIM_THRESHOLD, if v { i32::MAX } else { 128 << 10 });
        mallopt(MMAP_MAX, if v { 0 } else { 65536 });
    }
}

/// True in builds for processors with GFNI, VBMI2 and 512-bit carry-less multiplication.
pub const GFNI: bool = cfg!(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi2"));

thread_local!(static LAPS: RefCell<Vec<(String, f64)>> = const { RefCell::new(vec![]) });

/// Record the time of one phase of a proof, in milliseconds.
pub fn lap(name: &str, ms: f64) {
    LAPS.with_borrow_mut(|l| if l.len() < 4096 { l.push((name.into(), ms)) });
}

/// The phases recorded on this thread since the last call.
pub fn laps() -> Vec<(String, f64)> {
    LAPS.take()
}

/// Are eight-lane products faster than single ones, and in use?
#[inline]
pub fn lanes() -> bool {
    cfg!(target_feature = "vpclmulqdq") && on()
}
