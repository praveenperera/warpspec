//! File operations of an upgrade on Windows

use crate::upgrade::{backup_swap, replace::SwapError};
use std::{
    ffi::OsStr,
    fs::{self, DirBuilder, File, Metadata, OpenOptions},
    io,
    path::{Path, PathBuf},
};

/// Directories take the access of the one they are made in
pub(in crate::upgrade) fn private_dir_builder() -> DirBuilder {
    DirBuilder::new()
}

/// Creates a file, failing when anything is at `path` already. Windows syncs a file only
/// through a writable handle, as this is
pub(in crate::upgrade) fn create_private_file(path: &Path) -> io::Result<File> {
    OpenOptions::new().write(true).create_new(true).open(path)
}

/// The name makes a file executable
pub(in crate::upgrade) fn make_executable(_path: &Path) -> io::Result<()> {
    Ok(())
}

pub(in crate::upgrade) fn is_executable(meta: &Metadata) -> bool {
    meta.is_file()
}

/// The files the bare command `name` may run in one PATH directory
pub(in crate::upgrade) fn command_files(
    dir: &Path,
    name: &Path,
    pathext: Option<&OsStr>,
) -> Vec<PathBuf> {
    let extensions = pathext
        .filter(|v| !v.is_empty())
        .unwrap_or(OsStr::new(".COM;.EXE;.BAT;.CMD"))
        .to_string_lossy();
    let with_extension = extensions.split(';').filter(|e| !e.is_empty()).map(|ext| {
        let mut file = name.as_os_str().to_os_string();
        file.push(ext);
        dir.join(file)
    });
    std::iter::once(dir.join(name))
        .chain(with_extension)
        .collect()
}

/// Windows cannot rename over a running executable but can rename it away, so the old file
/// moves to `backup` in this upgrade's staging directory and the new one takes its name. An old
/// binary that still runs stays there for a later upgrade to clear
pub(in crate::upgrade) fn swap(staged: &Path, dest: &Path, backup: &Path) -> Result<(), SwapError> {
    let moved = backup_swap::swap_with(staged, dest, backup.to_path_buf(), |from, to| {
        fs::rename(from, to)
    })?;
    if let Some(old) = moved {
        let _ = fs::remove_file(old);
    }
    Ok(())
}
