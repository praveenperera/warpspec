//! File operations of an upgrade on Unix

use crate::upgrade::replace::{SwapError, dest_exists};
use std::{
    ffi::OsStr,
    fs::{self, DirBuilder, File, Metadata, OpenOptions, Permissions},
    io,
    os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
};

/// Creates directories only this user can enter, whatever the umask
pub(in crate::upgrade) fn private_dir_builder() -> DirBuilder {
    let mut builder = DirBuilder::new();
    builder.mode(0o700);
    builder
}

/// Creates a file only this user can read, failing when anything is at `path` already
pub(in crate::upgrade) fn create_private_file(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
}

pub(in crate::upgrade) fn make_executable(path: &Path) -> io::Result<()> {
    fs::set_permissions(path, Permissions::from_mode(0o755))
}

pub(in crate::upgrade) fn is_executable(meta: &Metadata) -> bool {
    meta.is_file() && meta.permissions().mode() & 0o111 != 0
}

/// The files the bare command `name` may run in one PATH directory
pub(in crate::upgrade) fn command_files(
    dir: &Path,
    name: &Path,
    _pathext: Option<&OsStr>,
) -> Vec<PathBuf> {
    vec![dir.join(name)]
}

/// Renames the new binary over the old one atomically, which needs no backup
pub(in crate::upgrade) fn swap(
    staged: &Path,
    dest: &Path,
    _backup: &Path,
) -> Result<(), SwapError> {
    dest_exists(dest)?;
    fs::rename(staged, dest).map_err(|e| SwapError {
        message: format!("replace {}: {e}", dest.display()),
        intact: true,
    })
}
