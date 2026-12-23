//! Accepted blocks on disk, one file per height: the block, the deposits it took, when, and the transaction that carried it.
use serde_json::{json, Value};
use shielded_core::Mint;
use shielded_wallet::user::hex;
use std::{fs, io::{self, Write}, path::{Path, PathBuf}};

#[derive(Clone, Debug, Default)] pub struct Extra { pub mints: Vec<Mint>, pub time: u64, pub signature: Option<String> }
/// The data directory and, if given, a second archive. Old coins can only be found and spent with every old block, so keep two copies on
/// different disks. Reading falls back to the archive, and each copy is completed from the other.
pub struct Store { dirs: Vec<PathBuf> }
impl Store {
    pub fn open(data: &Path, archive: Option<&Path>) -> io::Result<Store> { let dirs: Vec<PathBuf> = [Some(data.join("blocks")), archive.map(Into::into)].into_iter().flatten().collect(); for d in &dirs { fs::create_dir_all(d)?; } Ok(Store { dirs }) }
    fn path(d: &Path, h: u64, ext: &str) -> PathBuf { d.join(format!("{h:010}.{ext}")) }
    pub fn copies(&self) -> usize { self.dirs.len() }
    pub fn read(&self, h: u64) -> Option<(Vec<u8>, Extra)> { let r = self.dirs.iter().find_map(|d| Self::read_in(d, h))?; for d in &self.dirs { if Self::read_in(d, h).is_none() { if let Err(e) = Self::write_in(d, h, &r.0, &r.1) { eprintln!("block {h} could not be copied to {}: {e}", d.display()); } } } Some(r) }
    fn read_in(d: &Path, h: u64) -> Option<(Vec<u8>, Extra)> { let b = fs::read(Self::path(d, h, "block")).ok()?; let v: Value = serde_json::from_slice(&fs::read(Self::path(d, h, "json")).ok()?).ok()?;
        let mints = v["mints"].as_array()?.iter().map(|m| Some(Mint { addr: unhex(m["addr"].as_str()?)?, lamports: m["lamports"].as_str()?.parse().ok()? })).collect::<Option<_>>()?;
        Some((b, Extra { mints, time: v["time"].as_u64()?, signature: v["signature"].as_str().map(Into::into) })) }
    /// Done only when every copy is on its disk.
    pub fn write(&self, h: u64, b: &[u8], x: &Extra) -> io::Result<()> { for d in &self.dirs { Self::write_in(d, h, b, x)?; } Ok(()) }
    /// The side file first, so that a block file always has one. Leftovers of an interrupted write are replaced.
    pub fn write_in(d: &Path, h: u64, b: &[u8], x: &Extra) -> io::Result<()> { let v = json!({ "time": x.time, "signature": x.signature, "mints": x.mints.iter().map(|m| json!({ "addr": hex(&m.addr), "lamports": m.lamports.to_string() })).collect::<Vec<_>>() });
        for (ext, bytes) in [("json", v.to_string().into_bytes()), ("block", b.to_vec())] { let tmp = Self::path(d, h, "tmp"); let mut f = fs::File::create(&tmp)?; f.write_all(&bytes)?; f.sync_all()?; fs::rename(tmp, Self::path(d, h, ext))?; } Ok(()) }
}
pub fn unhex(s: &str) -> Option<Vec<u8>> { if s.len() % 2 != 0 || !s.is_ascii() { return None; } (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()).collect() }
