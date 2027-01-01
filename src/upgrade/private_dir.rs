//! Directories only this user can enter, so nobody else can swap a release's files between
//! their checksum and their install

use super::platform;
use crate::download::TempDir;
use std::path::{Path, PathBuf};

/// Where one upgrade downloads and unpacks a release, removed when dropped
pub(super) type ScratchDir = TempDir;

/// A new scratch directory in the system's temporary directory
pub(super) fn scratch_dir() -> Result<ScratchDir, String> {
    create(&std::env::temp_dir(), "warpspec-upgrade-").map(TempDir)
}

/// Creates a directory named `<prefix><pid>-<time>-<attempt>` in `parent` that only this user
/// can enter (mode 0700 on Unix, whatever the umask), never one that already exists
pub(super) fn create(parent: &Path, prefix: &str) -> Result<PathBuf, String> {
    let builder = platform::private_dir_builder();
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let mut last = None;
    for attempt in 0..100u32 {
        let dir = parent.join(format!("{prefix}{}-{stamp}-{attempt}", std::process::id()));
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => last = Some(e),
            Err(e) => return Err(format!("create {}: {e}", dir.display())),
        }
    }
    Err(format!(
        "create a directory in {}: {}",
        parent.display(),
        last.map_or_else(String::new, |e| e.to_string())
    ))
}
