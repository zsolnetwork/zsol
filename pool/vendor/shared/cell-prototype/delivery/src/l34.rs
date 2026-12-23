//! Set L34: the constants of gauss.rs; TEXT fixes the byte layout.
pub use crate::table::{C1, C2}; use crate::table::tk;
pub const ID: u8 = 0x10 + L as u8; pub const L: usize = 4; pub const ETA: usize = 2; pub const BK: usize = 11; pub const BU: usize = 14; pub const BV: usize = 4;
pub const TEXT: &str = include_str!("l34.txt"); // the id hashes it
/// Known answers of the self-test: id and bulk.256, as c/reference.py computes them
const KNOWN: [&str; 2] = ["e8098c68514d11849a2e356233be499bc5c6235b7a59fdf149942daeeb7ba6d7", "a3f896dc414296b556f0ab0001150f4b4e3271607fb870ec4dd90914850ac0a5"];
include!("gauss.rs"); pub type L34 = Gauss;
