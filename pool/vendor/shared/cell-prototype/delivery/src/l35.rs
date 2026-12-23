//! Set L35: the constants of gauss.rs; TEXT fixes the byte layout.
pub use crate::table::{C1, C2}; use crate::table::tk;
pub const ID: u8 = 0x10 + L as u8; pub const L: usize = 5; pub const ETA: usize = 3; pub const BK: usize = 11; pub const BU: usize = 14; pub const BV: usize = 4;
pub const TEXT: &str = include_str!("l35.txt"); // the id hashes it
/// Known answers of the self-test: id and bulk.256, as c/reference.py computes them
const KNOWN: [&str; 2] = ["cddb5a45ca0a4053e3cc16345a75a3aa4ec8c2654ae83e085fc0d03acd69ae2e", "55d7b51b91507216d76ab78c16aeffc849b38bd4f5cfae162adce2dee6017b5a"];
include!("gauss.rs"); pub type L35 = Gauss;
