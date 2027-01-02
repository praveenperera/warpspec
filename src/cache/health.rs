//! What would keep a check from using the cache directory. A check then answers without one and
//! warns once, and `warpspec doctor` fails

use super::{
    NoDirectory,
    eviction::written_places,
    lease::{CHECK_LOCKS, LAYOUT},
};
use std::{
    io,
    path::{Path, PathBuf},
};
use warpspec_cachefile::CacheDir;

/// Whether a check could use the layout of the cache directory `root`, which need not exist.
/// Leaves nothing behind
pub(crate) fn usable(root: &Path) -> Result<(), String> {
    let layout = root.join(LAYOUT);
    if !is_there(&layout)? {
        return probe_write(nearest_directory(root)?);
    }
    real_dir(&layout)?;
    for name in CHECK_LOCKS {
        usable_lock(&layout, name)?;
    }
    for place in written_places() {
        let dir = root.join(place);
        if is_there(&dir)? {
            real_dir(&dir)?;
            probe_write(&dir)?;
        }
    }
    probe_write(&layout)
}

/// The cache a run may keep its model and code in
#[derive(Debug, Default)]
pub(crate) enum Keeping {
    /// The run asked for none: `--no-cache` or a limit of 0
    #[default]
    Nothing,
    /// The cache at this root
    In(PathBuf),
    /// The run asked for the default directory, and the system has none for this user
    Nowhere,
}

impl Keeping {
    /// Why this cache keeps nothing although the run asked for one
    pub(crate) fn problem(&self) -> Option<String> {
        match self {
            Self::Nothing => None,
            Self::In(root) => usable(root).err(),
            Self::Nowhere => Some(NoDirectory.to_string()),
        }
    }
}

/// Whether anything is at `path`, a symlink to nothing included
fn is_there(path: &Path) -> Result<bool, String> {
    match path.symlink_metadata() {
        Ok(_) => Ok(true),
        // a file above it, where nothing can be made either
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            Ok(false)
        }
        Err(e) => Err(format!("read {}: {e}", path.display())),
    }
}

/// `root`, or where a check would make it
fn nearest_directory(root: &Path) -> Result<&Path, String> {
    for above in root.ancestors() {
        // what a relative path starts from
        let above = if above.as_os_str().is_empty() {
            Path::new(".")
        } else {
            above
        };
        if is_there(above)? {
            return if above.is_dir() {
                Ok(above)
            } else {
                Err(format!("{} is not a directory", above.display()))
            };
        }
    }
    Err(format!("no directory above {} exists", root.display()))
}

/// The cache opens its directories without following a symlink
fn real_dir(path: &Path) -> Result<(), String> {
    match path.symlink_metadata() {
        Ok(found) if found.is_dir() => Ok(()),
        Ok(_) => Err(format!("{} is not a real directory", path.display())),
        Err(e) => Err(format!("read {}: {e}", path.display())),
    }
}

fn usable_lock(layout: &Path, name: &str) -> Result<(), String> {
    let path = layout.join(name);
    if !is_there(&path)? {
        return Ok(());
    }
    if !path.symlink_metadata().is_ok_and(|found| found.is_file()) {
        return Err(format!("{} is not a regular file", path.display()));
    }
    match CacheDir::root(layout).is_locked(name) {
        Ok(_) => Ok(()),
        Err(e) => Err(format!("open {}: {e}", path.display())),
    }
}

/// Makes a file in `dir` that is gone once closed, since permission bits alone miss ACLs,
/// read-only mounts and a superuser's override. It has no name where the system allows, so a
/// check beside it never meets one
fn probe_write(dir: &Path) -> Result<(), String> {
    match tempfile::tempfile_in(dir) {
        Ok(_) => Ok(()),
        // the error the system gave, without the name the probe had
        Err(e) => {
            let e = e.raw_os_error().map_or(e, io::Error::from_raw_os_error);
            Err(format!("create a file in {}: {e}", dir.display()))
        }
    }
}
