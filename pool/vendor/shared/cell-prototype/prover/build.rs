use std::{env::var, process::Command as C};
// wide.c is entered only in builds with GFNI (wide::have). Other builds still link it, so they compile it for a processor that has its instructions.
fn main() { if var("CARGO_CFG_TARGET_ARCH").unwrap() == "wasm32" { return; } // wide::have is false there
    let o = var("OUT_DIR").unwrap(); println!("cargo:rerun-if-changed=c/wide.c\ncargo:rustc-link-search={o}\ncargo:rustc-link-lib=static=wide");
    let (features, flags) = (var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default(), var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default());
    let has = |f: &str| features.split(',').any(|x| x == f); let cpu = flags.rsplit_once("target-cpu=").map(|x| x.1.split('\x1f').next().unwrap());
    let cpu = cpu.filter(|_| has("gfni") && has("vpclmulqdq") && has("avx512vbmi2")).unwrap_or("icelake-server");
    // Windows: long has 32 bits there and there is no mmap. These kernels serve block proofs, which only a block maker makes, and are a faster
    // path for two steps of the others. So wide::have is false, Rust routines do the work, and the names are only there for the linker.
    if var("CARGO_CFG_WINDOWS").is_ok() { let names = ["init", "new", "trace", "top", "low", "col", "get", "copies", "rows", "p", "draw", "skip", "y", "h", "z", "tower", "ntt", "used", "pre", "round"];
        std::fs::write(format!("{o}/none.c"), format!("#include <stdlib.h>\n{}", names.map(|n| format!("void wk_{n}(void){{abort();}}\n")).concat())).unwrap();
        assert!(C::new("sh").arg("-c").arg(format!("x86_64-w64-mingw32-gcc -O2 -c {o}/none.c -o {o}/w.o && x86_64-w64-mingw32-ar rcs {o}/libwide.a {o}/w.o")).status().unwrap().success()); return; }
    assert!(C::new("sh").arg("-c").arg(format!("clang -fno-integrated-as -O2 -march={cpu} -mprefer-vector-width=512 -fno-strict-aliasing -w -fPIE -c c/wide.c -o {o}/w.o && ar rcs {o}/libwide.a {o}/w.o")).status().unwrap().success()); }
