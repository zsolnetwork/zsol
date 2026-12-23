// A library for WASI needs the start-up object that sets up memory and the first thread; rustc links it only into programs.
fn main() { let t = std::env::var("TARGET").unwrap(); if !t.starts_with("wasm32") { return; }
    let o = std::process::Command::new(std::env::var("RUSTC").unwrap()).args(["--print", "sysroot"]).output().unwrap(); let root = String::from_utf8(o.stdout).unwrap();
    println!("cargo:rustc-cdylib-link-arg={}/lib/rustlib/{t}/lib/self-contained/crt1-reactor.o\ncargo:rustc-cdylib-link-arg=--export=_initialize", root.trim()); }
