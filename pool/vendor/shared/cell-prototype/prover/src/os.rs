//! The two things the prover asks of the operating system. On Unix as in the research code; on Windows the same through its own calls.
/// Fill with bytes of the system's generator. False if it fails.
#[cfg(unix)] pub fn random(b: &mut [u8]) -> bool { std::fs::File::open("/dev/urandom").and_then(|mut f| std::io::Read::read_exact(&mut f, b)).is_ok() }
#[cfg(windows)] pub fn random(b: &mut [u8]) -> bool {
    #[link(name = "bcrypt")] extern "system" { fn BCryptGenRandom(alg: *mut u8, out: *mut u8, len: u32, flags: u32) -> i32; }
    const SYSTEM_PREFERRED: u32 = 2; b.chunks_mut(1 << 30).all(|c| unsafe { BCryptGenRandom(std::ptr::null_mut(), c.as_mut_ptr(), c.len() as u32, SYSTEM_PREFERRED) } == 0) }
/// The file of the running program, for the build digest.
#[cfg(unix)] pub fn program() -> Vec<u8> { std::fs::read("/proc/self/exe").unwrap() }
#[cfg(windows)] pub fn program() -> Vec<u8> { std::fs::read(std::env::current_exe().unwrap()).unwrap() }
#[cfg(target_arch = "wasm32")] pub fn random(b: &mut [u8]) -> bool {
    #[link(wasm_import_module = "wasi_snapshot_preview1")] extern "C" { fn random_get(p: *mut u8, n: usize) -> i32; }
    b.chunks_mut(1 << 16).all(|c| unsafe { random_get(c.as_mut_ptr(), c.len()) } == 0) }
/// A browser has no program file. The text of the prover names the build.
#[cfg(target_arch = "wasm32")] pub fn program() -> Vec<u8> { [crate::tuned::SOURCES, include_str!("prove.rs"), include_str!("pcs.rs"), include_str!("../../../blake3-proof/prover/src/arch_wasm.rs")].concat().into_bytes() }
