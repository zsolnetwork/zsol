// Modified for ZSOL in 2026. See node/CHANGES.md.
#![cfg(feature = "agave-unstable-api")]

pub mod buffered_reader;
pub mod buffered_writer;
pub mod dirs;
mod file_info;
pub mod file_io;
pub mod io_setup;
mod io_uring;
#[cfg(target_os = "linux")]
pub use agave_io_uring::io_uring_supported;
pub mod metadata;

pub use file_info::FileInfo;
#[cfg(unix)]
pub use std::os::unix::fs::symlink;
#[cfg(windows)]
pub use std::os::windows::fs::symlink_file as symlink;

/// Alias for file offsets and sizes - since files can exceed 4GB, use 64-bits
pub type FileSize = u64;

/// Single IO performed on a filesystem can never exceed 32-bits,
/// this also constrains possible buffer sizes that are used for IO operations.
pub type IoSize = u32;
