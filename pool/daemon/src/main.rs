//! shieldd: the wallet service and block maker of the shielded pool, over HTTP on 127.0.0.1.
//!
//!     shieldd --mode local [--port 8900] [--data DIR]
//!     shieldd --mode node --rpc http://127.0.0.1:8899 --program shared/program.json [--keypair DIR/maker.json] [--port 8900] [--data DIR]
//!     add --archive DIR to keep a second copy of every block on another disk
//!
//! In local mode it applies its own blocks and takes deposits at POST /v1/local/shield; it is for tests and holds no real money.
//! In node mode every block goes through the native program, and only what the chain executed counts.
//! Seeds are read from requests, kept in memory for the wallet cache, and never written or logged.
mod api; mod chain; mod gate; mod node; mod rpc; mod store;
use std::{path::PathBuf, sync::Arc, time::Duration};

fn usage() -> ! { eprintln!("usage: shieldd --mode local|node [--port 8900] [--data DIR] [--archive DIR] [--rpc URL --program FILE --keypair FILE]"); std::process::exit(2) }
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect(); let get = |k: &str| a.iter().position(|x| x == k).and_then(|i| a.get(i + 1)).cloned();
    if a.len() % 2 == 1 || a.iter().step_by(2).any(|k| !["--mode", "--port", "--data", "--rpc", "--program", "--keypair", "--archive"].contains(&&k[..])) { usage() }
    let name = std::env::var("PROJECT_NAME").unwrap_or("ZSOL".into()); let data = PathBuf::from(get("--data").unwrap_or("data".into())); let port: u16 = get("--port").map_or(8900, |p| p.parse().unwrap_or_else(|_| usage()));
    let t = std::time::Instant::now(); let id = shielded_core::warm(); println!("{name} shieldd: circuits {} ready in {:.1} s", shielded_wallet::user::hex(&id), t.elapsed().as_secs_f64());
    let backend = match get("--mode").as_deref() {
        Some("local") => chain::Backend::Local,
        Some("node") => { let key = get("--keypair").map(PathBuf::from).unwrap_or(data.join("maker.json")); let n = node::Node::new(&get("--rpc").unwrap_or("http://127.0.0.1:8899".into()), &get("--program").unwrap_or_else(|| usage()), &key).unwrap_or_else(|e| { eprintln!("node mode: {e}"); std::process::exit(1) }); println!("block maker account {}", n.address()); chain::Backend::Node(n) }
        _ => usage() };
    let s = Arc::new(chain::Service::open(name, backend, &data, get("--archive").map(PathBuf::from).as_deref()).unwrap_or_else(|e| { eprintln!("cannot open {}: {e}", data.display()); std::process::exit(1) }));
    if s.store.copies() < 2 { println!("WARNING: one copy of the blocks. Old coins cannot be spent without every old block. Give --archive DIR on another disk."); }
    println!("height {}, mode {}", s.height(), s.mode());
    { let s = s.clone(); std::thread::Builder::new().name("maker".into()).stack_size(16 << 20).spawn(move || { let mut last = String::new(); loop {
        match s.turn() { Ok(true) => last.clear(), Ok(false) => std::thread::sleep(Duration::from_millis(300)), Err(e) => { if e != last { eprintln!("maker: {e}"); last = e; } std::thread::sleep(Duration::from_secs(2)); } } } }).unwrap(); }
    api::serve(s, port);
}
