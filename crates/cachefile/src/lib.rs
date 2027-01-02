//! Opens, creates, locks and removes the files and directories a warpspec cache owns, without
//! ever following a symlink out of the cache
//!
//! Start at [`CacheDir`]: every operation is one of its methods. Eviction, `cache prune` and
//! `cache clean` own only regular files and real directories, and leave a symlink alone as a
//! foreign entry. Every cache hit and write holds to the same rule, anchored at the cache root:
//! each path component below the root is traversed without following symlinks or reparse points,
//! and a warm hit reads and refreshes the modification time through the one regular-file handle
//! it opened, so a symlink planted anywhere under the cache root (at the leaf, at its parent, or
//! at an intermediate area directory such as `models/`) never lets warpspec read, touch, write
//! or remove a file outside the cache
//!
//! - `dir` is the directory handle and its operations
//! - `staged` writes a file under a partial name and renames it into place
//! - `replace` decides which existing file a rename may replace
//! - `lock` holds advisory locks until dropped
//! - `platform` has one module per operating system, with the same functions in each

mod dir;
mod lock;
mod platform;
mod replace;
mod staged;
#[cfg(test)]
mod tests;

pub use dir::{CacheDir, ExistingDir};
pub use lock::{ExclusiveLock, ExistingHold, SharedLock};
pub use replace::Replace;
pub use staged::{StagedFile, partial_of};

use std::{
    fs::File,
    time::{Duration, SystemTime},
};

/// How old a cache file's modification time may grow before a warm hit refreshes it
pub const TOUCH_AFTER: Duration = Duration::from_secs(3600);

/// Refreshes the modification time of the open `file` when it is older than [`TOUCH_AFTER`],
/// keeping the least recently used order without a write on every warm hit. Ordering only, so
/// a file that cannot be touched fails nothing
pub fn touch_if_stale(file: &File) {
    let stale = file
        .metadata()
        .and_then(|m| m.modified())
        .ok()
        .and_then(|m| SystemTime::now().duration_since(m).ok())
        .is_some_and(|age| age > TOUCH_AFTER);
    if stale {
        let _ = file.set_modified(SystemTime::now());
    }
}
