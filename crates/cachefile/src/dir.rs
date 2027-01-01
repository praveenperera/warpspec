//! A directory beneath a cache root and the operations on it

use crate::{
    Replace, StagedFile,
    platform::{self, Destination},
};
use std::{
    ffi::OsStr,
    fs::{File, Metadata},
    io::{self, ErrorKind},
    path::{Component, Path, PathBuf},
};

/// A directory anchored beneath a cache root (`root` + relative path `rel`)
///
/// Operations on a `CacheDir` traverse every component of `rel` beneath `root` without following
/// symlinks or reparse points, so a symlink standing in for any intermediate directory (such as
/// `<cache>/models` or `<cache>/ptx`) is refused rather than followed. Names and `rel` hold plain
/// components only: an absolute path, `.` or `..` is refused, so nothing escapes `root`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheDir {
    root: PathBuf,
    rel: PathBuf,
}

/// What stands at a directory path beneath a cache root
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExistingDir {
    /// The cache root or some component of the path does not exist
    Absent,
    /// Every component from the cache root down exists as a real, readable directory
    Real,
    /// A symlink, reparse point, regular file or special file stands at some component, so the
    /// path is not a real directory warpspec manages
    Foreign,
}

impl CacheDir {
    /// Anchors operations directly at `root` (empty relative path)
    pub fn root(root: impl Into<PathBuf>) -> Self {
        Self {
            root: root.into(),
            rel: PathBuf::new(),
        }
    }

    /// Anchors operations at `rel` beneath the cache `root`. A `/` in `rel` becomes the
    /// platform's separator, so a reported path reads as the filesystem lists it
    pub fn under(root: impl Into<PathBuf>, rel: impl AsRef<Path>) -> Self {
        Self {
            root: root.into(),
            rel: rel.as_ref().components().collect(),
        }
    }

    /// The joined filesystem path for reporting or passing to OS APIs after verification
    pub fn path(&self) -> PathBuf {
        if self.rel.as_os_str().is_empty() {
            self.root.clone()
        } else {
            self.root.join(&self.rel)
        }
    }

    /// Opens the regular file `name` for reading, refusing a symlink, reparse point, directory
    /// or special file. The handle may set the file's times, where the platform asks for that
    /// right, so [`crate::touch_if_stale`] can refresh it
    pub fn open_regular(&self, name: impl AsRef<Path>) -> io::Result<File> {
        self.at_leaf(name.as_ref(), platform::open_regular)
    }

    /// Writes `bytes` beside `name` without making it visible there, creating this directory if
    /// missing. The file appears once [`StagedFile::publish`] renames it
    pub fn stage(&self, name: impl AsRef<Path>, bytes: &[u8]) -> io::Result<StagedFile> {
        StagedFile::write(self.destination(name.as_ref())?, bytes, None)
    }

    /// As [`Self::stage`], with the permissions `like` has where the platform keeps them
    pub fn stage_like(
        &self,
        name: impl AsRef<Path>,
        bytes: &[u8],
        like: &Metadata,
    ) -> io::Result<StagedFile> {
        StagedFile::write(self.destination(name.as_ref())?, bytes, Some(like))
    }

    /// Stages `bytes` and publishes them at `name` in one step, refusing any symlink or
    /// non-regular destination and any regular one `replace` does not admit before writing
    pub fn write_atomic(
        &self,
        name: impl AsRef<Path>,
        bytes: &[u8],
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let dest = self.destination(name.as_ref())?;
        dest.admits(replace)?;
        StagedFile::write(dest, bytes, None)?.publish(replace)
    }

    /// Removes the regular file `name`, refusing directories, symlinks and special files
    pub fn remove_regular(&self, name: impl AsRef<Path>) -> io::Result<()> {
        self.at_leaf(name.as_ref(), platform::remove_regular)
    }

    /// Verifies that every component from the cache root to this directory exists as a real
    /// directory
    pub fn verify_dir(&self) -> io::Result<()> {
        platform::verify_dir(&self.root, &normal_components(&self.rel)?)
    }

    /// What stands here, telling absent and foreign paths apart from real I/O errors such as
    /// `PermissionDenied`
    pub fn probe(&self) -> io::Result<ExistingDir> {
        platform::probe_dir(&self.root, &normal_components(&self.rel)?)
    }

    /// Creates the cache root and each missing component down to this directory as real
    /// directories, refusing any symlink or non-directory component beneath the root
    pub fn ensure_dir(&self) -> io::Result<()> {
        platform::ensure_dir(&self.root, &normal_components(&self.rel)?)
    }

    /// As [`Self::ensure_dir`], reporting whether this call created the directory itself
    /// (`true`) or found it there (`false`)
    pub fn create_dir(&self) -> io::Result<bool> {
        platform::create_dir(&self.root, &leaf_components(&self.rel)?)
    }

    fn destination(&self, name: &Path) -> io::Result<Destination> {
        self.at_leaf(name, Destination::open)
    }

    /// Calls `op` with the cache root and the checked components of the file `name` here
    pub(crate) fn at_leaf<T>(
        &self,
        name: &Path,
        op: impl FnOnce(&Path, &[&OsStr]) -> io::Result<T>,
    ) -> io::Result<T> {
        op(&self.root, &leaf_components(&self.rel.join(name))?)
    }
}

/// The plain components of `rel`, refusing absolute paths, `.`, `..` and prefixes
fn normal_components(rel: &Path) -> io::Result<Vec<&OsStr>> {
    rel.components()
        .map(|comp| match comp {
            Component::Normal(name) => Ok(name),
            _ => Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!(
                    "{} must be a relative path with plain components only",
                    rel.display()
                ),
            )),
        })
        .collect()
}

/// As [`normal_components`], refusing an empty path, which names no entry
fn leaf_components(rel: &Path) -> io::Result<Vec<&OsStr>> {
    let comps = normal_components(rel)?;
    if comps.is_empty() {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "cache file relative path must not be empty",
        ));
    }
    Ok(comps)
}
