//! Opens, creates and removes files and directories a warpspec cache owns, and refreshes their
//! least recently used order, without ever following a symlink out of the cache
//!
//! Eviction, `cache prune` and `cache clean` own only regular files and real directories, and
//! leave a symlink alone as a foreign entry. Every cache hit and write holds to the same rule,
//! anchored at the cache root: each path component below the root is traversed without following
//! symlinks or reparse points, and a warm hit reads and refreshes the modification time through
//! the one regular-file handle it opened, so a symlink planted anywhere under the cache root
//! (at the leaf, at its parent, or at an intermediate area directory such as `models/`) never
//! lets warpspec read, touch, write or remove a file outside the cache

use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io::{self, ErrorKind};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

/// How old a cache file's modification time may grow before a warm hit refreshes it
pub const TOUCH_AFTER: Duration = Duration::from_secs(3600);

/// Which regular file an atomic write may replace at its destination
///
/// Every writer names the rule that proves an existing file there is warpspec's own, the same
/// rule maintenance uses to count and remove it, so a write never destroys a file maintenance
/// would keep as foreign. The rule is checked through a handle opened without following a
/// symlink, once before the write and again just before the rename
#[derive(Clone, Copy)]
pub enum Replace<'a> {
    /// Any regular file: the destination sits in a directory warpspec's ownership stamp proves
    /// it owns (such as `models/<key>/`), or one this write created, where a file of this name is
    /// warpspec's by its name
    Any,
    /// Only a regular file `owns` accepts from its first bytes; any other is foreign, and the
    /// write fails with [`ErrorKind::AlreadyExists`] and leaves it intact
    Owned(&'a dyn Fn(&mut File) -> bool),
}

impl std::fmt::Debug for Replace<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Any => f.write_str("Any"),
            Self::Owned(_) => f.write_str("Owned"),
        }
    }
}

impl Replace<'_> {
    /// Whether the regular file `open` opens may be replaced, opening it only for
    /// [`Self::Owned`]
    fn admits(self, leaf: &OsStr, open: impl FnOnce() -> io::Result<File>) -> io::Result<()> {
        let Self::Owned(owns) = self else {
            return Ok(());
        };
        let mut file = match open() {
            Ok(file) => file,
            // a file removed since it was seen leaves nothing to keep
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e),
        };
        if owns(&mut file) {
            Ok(())
        } else {
            Err(io::Error::new(
                ErrorKind::AlreadyExists,
                format!(
                    "refusing to replace foreign cache file {}",
                    leaf.to_string_lossy()
                ),
            ))
        }
    }
}

/// A directory anchored beneath a cache root (`root` + relative path `rel`)
///
/// Operations on a `CacheDir` traverse every component of `rel` beneath `root` without following
/// symlinks or reparse points, so a symlink standing in for any intermediate directory (such as
/// `<cache>/models` or `<cache>/ptx`) is refused rather than followed
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheDir {
    root: PathBuf,
    rel: PathBuf,
}

impl CacheDir {
    /// Anchors operations directly at `root` (empty relative path)
    pub fn root(root: impl Into<PathBuf>) -> Self {
        Self {
            root: root.into(),
            rel: PathBuf::new(),
        }
    }

    /// Anchors operations at `rel` beneath the cache `root`
    pub fn under(root: impl Into<PathBuf>, rel: impl Into<PathBuf>) -> Self {
        Self {
            root: root.into(),
            rel: rel.into(),
        }
    }

    /// The cache root this directory is anchored under
    pub fn cache_root(&self) -> &Path {
        &self.root
    }

    /// The relative path beneath [`Self::cache_root`]
    pub fn rel(&self) -> &Path {
        &self.rel
    }

    /// The joined filesystem path for reporting or passing to OS APIs after verification
    pub fn path(&self) -> PathBuf {
        if self.rel.as_os_str().is_empty() {
            self.root.clone()
        } else {
            self.root.join(&self.rel)
        }
    }

    /// Opens the regular file `name` inside this directory without following any symlink below
    /// [`Self::cache_root`]
    pub fn open_regular(&self, name: impl AsRef<Path>) -> io::Result<File> {
        let joined = self.join_rel(name.as_ref());
        open_regular_under(&self.root, &joined)
    }

    /// Opens (creating if missing) the regular lock file `name` inside this directory without
    /// following any symlink below [`Self::cache_root`]
    pub fn open_or_create_lock(&self, name: impl AsRef<Path>) -> io::Result<File> {
        let joined = self.join_rel(name.as_ref());
        open_or_create_lock_under(&self.root, &joined)
    }

    /// Writes `bytes` to the regular file `name` inside this directory through a freshly created
    /// temporary file and an atomic rename, refusing any symlink or non-regular destination and
    /// any regular one `replace` does not admit
    pub fn write_atomic(
        &self,
        name: impl AsRef<Path>,
        bytes: &[u8],
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let joined = self.join_rel(name.as_ref());
        write_atomic_under(&self.root, &joined, bytes, replace)
    }

    /// Copies the regular file `src` to `name` inside this directory through a freshly created
    /// temporary file and an atomic rename, keeping its permissions and refusing any symlink or
    /// non-regular destination and any regular one `replace` does not admit
    pub fn copy_atomic(
        &self,
        src: &Path,
        name: impl AsRef<Path>,
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let joined = self.join_rel(name.as_ref());
        copy_atomic_under(&self.root, src, &joined, replace)
    }

    /// Removes the regular file `name` inside this directory without following any symlink below
    /// [`Self::cache_root`]
    pub fn remove_regular(&self, name: impl AsRef<Path>) -> io::Result<()> {
        let joined = self.join_rel(name.as_ref());
        remove_regular_under(&self.root, &joined)
    }

    /// Verifies that every component from [`Self::cache_root`] to this directory exists as a real
    /// directory (never a symlink or reparse point)
    pub fn verify_dir(&self) -> io::Result<()> {
        verify_real_dir_under(&self.root, &self.rel)
    }

    /// Creates [`Self::cache_root`] and each missing component of [`Self::rel`] as real
    /// directories, refusing any symlink or non-directory component beneath the root
    pub fn ensure_dir(&self) -> io::Result<()> {
        ensure_real_dir_under(&self.root, &self.rel)
    }

    /// Creates this directory under [`Self::cache_root`] if missing and reports whether this call
    /// created it (`true`) or found an existing real directory (`false`), refusing any symlink or
    /// non-directory component
    pub fn create_dir(&self) -> io::Result<bool> {
        create_real_dir_under(&self.root, &self.rel)
    }

    fn join_rel(&self, name: &Path) -> PathBuf {
        if self.rel.as_os_str().is_empty() {
            name.to_path_buf()
        } else {
            self.rel.join(name)
        }
    }
}

/// Opens the regular file at `rel` beneath `root` for reading, refusing any symlink, reparse
/// point, parent-traversal component (`..`), or non-regular file (FIFO, socket, device or
/// directory) at any component beneath `root`
///
/// The file is opened with the right to set its times, where the platform asks for one, so
/// [`touch_if_stale`] can refresh it through the returned handle
pub fn open_regular_under(root: &Path, rel: &Path) -> io::Result<File> {
    let comps = normal_components(rel, false)?;
    platform::open_regular_under(root, &comps)
}

/// What stands at a lock path beneath a cache root
#[derive(Debug)]
pub enum ExistingLock {
    /// `root` or some component of the path does not exist, so there is no lock to honor
    Absent,
    /// The lock, a regular file opened for reading and writing
    Opened(File),
    /// A symlink, reparse point, non-directory or special file stands at the lock or at one
    /// of its parent directories, so the path is not one warpspec manages and holds no lock;
    /// nothing at or behind it was opened
    Foreign,
}

/// Opens an existing lock file at `rel` beneath `root` with read/write access for non-blocking
/// lock probing, without creating it and without following any symlink or reparse point
/// beneath `root`. A foreign path is told apart from an I/O failure ([`ExistingLock::Foreign`]),
/// the same way on every platform, so a caller can skip it and still fail on a real error
pub fn open_existing_lock_under(root: &Path, rel: &Path) -> io::Result<ExistingLock> {
    let comps = normal_components(rel, false)?;
    platform::open_existing_lock_under(root, &comps)
}

/// Opens (creating if missing) a lock file at `rel` beneath `root` with read/write access,
/// ensuring every parent component beneath `root` is a real directory and refusing any symlink,
/// reparse point, directory or special file
pub fn open_or_create_lock_under(root: &Path, rel: &Path) -> io::Result<File> {
    let comps = normal_components(rel, false)?;
    platform::open_or_create_lock_under(root, &comps)
}

/// Writes `bytes` to `rel` beneath `root` through a freshly created unique temporary file and an
/// atomic rename in the verified parent directory, refusing any symlink, reparse point, directory
/// or special file at any component beneath `root` or at the destination leaf, and any regular
/// file at the leaf that `replace` does not admit
pub fn write_atomic_under(
    root: &Path,
    rel: &Path,
    bytes: &[u8],
    replace: Replace<'_>,
) -> io::Result<()> {
    let comps = normal_components(rel, false)?;
    platform::write_atomic_under(root, &comps, bytes, replace)
}

/// Copies the file `src` to `rel` beneath `root` through a freshly created unique temporary file
/// and an atomic rename in the verified parent directory, keeping permissions where supported and
/// refusing any symlink, reparse point, directory or special file beneath `root` or at the leaf,
/// and any regular file at the leaf that `replace` does not admit
pub fn copy_atomic_under(
    root: &Path,
    src: &Path,
    rel: &Path,
    replace: Replace<'_>,
) -> io::Result<()> {
    let comps = normal_components(rel, false)?;
    platform::copy_atomic_under(root, src, &comps, replace)
}

/// Creates missing parent components of `rel` beneath `root` as real directories, then creates
/// the leaf directory if absent: returns `Ok(true)` when this call created the leaf fresh, or
/// `Ok(false)` when a real directory already stood there, refusing any symlink, reparse point or
/// non-directory at any component beneath `root`
pub fn create_real_dir_under(root: &Path, rel: &Path) -> io::Result<bool> {
    let comps = normal_components(rel, false)?;
    platform::create_real_dir_under(root, &comps)
}

/// Removes the regular file at `rel` beneath `root` without following any symlink or reparse
/// point at any component beneath `root`, refusing directories, symlinks and special files
pub fn remove_regular_under(root: &Path, rel: &Path) -> io::Result<()> {
    let comps = normal_components(rel, false)?;
    platform::remove_regular_under(root, &comps)
}

/// What stands at a directory path beneath a cache root
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExistingDir {
    /// `root` or some component of the path does not exist
    Absent,
    /// Every component from `root` to `rel` exists as a real, readable directory
    Real,
    /// A symlink, reparse point, regular file or special file stands at `root` or at some
    /// component of `rel`, so the path is not a real directory warpspec manages
    Foreign,
}

/// Probes whether `rel` beneath `root` exists as a real directory without following symlinks or
/// reparse points, telling absent (`ExistingDir::Absent`) and foreign (`ExistingDir::Foreign`)
/// paths apart from real I/O errors such as `PermissionDenied`
pub fn probe_real_dir_under(root: &Path, rel: &Path) -> io::Result<ExistingDir> {
    let comps = normal_components(rel, true)?;
    platform::probe_real_dir_under(root, &comps)
}

/// Verifies that `root` exists as a directory and every component of `rel` beneath it exists as
/// a real directory (not a symlink or reparse point)
pub fn verify_real_dir_under(root: &Path, rel: &Path) -> io::Result<()> {
    let comps = normal_components(rel, true)?;
    platform::verify_real_dir_under(root, &comps)
}

/// Creates `root` if missing and creates each missing component of `rel` beneath it as a real
/// directory, refusing any existing symlink, reparse point or non-directory beneath `root`
pub fn ensure_real_dir_under(root: &Path, rel: &Path) -> io::Result<()> {
    let comps = normal_components(rel, true)?;
    platform::ensure_real_dir_under(root, &comps)
}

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

/// Extracts only plain `Component::Normal` segments from `rel`, rejecting absolute paths, `.`,
/// `..` and prefixes so traversal can never escape `root`
fn normal_components(rel: &Path, allow_empty: bool) -> io::Result<Vec<&OsStr>> {
    let mut out = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(name) => out.push(name),
            _ => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!(
                        "{} must be a relative path with plain components only",
                        rel.display()
                    ),
                ));
            }
        }
    }
    if !allow_empty && out.is_empty() {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "cache file relative path must not be empty",
        ));
    }
    Ok(out)
}

/// Unique partial filename beside `leaf` in the same directory: `<leaf>.partial-<pid>-<seq>`
fn next_partial_name(leaf: &OsStr) -> OsString {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let mut name = leaf.to_os_string();
    name.push(format!(
        ".partial-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    name
}

#[cfg(unix)]
mod platform {
    use std::ffi::{CString, OsStr};

    use super::{ExistingDir, ExistingLock, Replace, next_partial_name};
    use std::fs::File;
    use std::io::{self, ErrorKind, Write};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;

    fn to_cstring(s: &OsStr) -> io::Result<CString> {
        CString::new(s.as_encoded_bytes()).map_err(|_| {
            io::Error::new(
                ErrorKind::InvalidInput,
                "cache path component contains a NUL byte",
            )
        })
    }

    fn open_root_dir(root: &Path) -> io::Result<OwnedFd> {
        let c = to_cstring(root.as_os_str())?;
        let fd = unsafe {
            libc::open(
                c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { OwnedFd::from_raw_fd(fd) })
    }

    fn open_dir_component(parent: &OwnedFd, name: &OsStr) -> io::Result<OwnedFd> {
        let c = to_cstring(name)?;
        let fd = unsafe {
            libc::openat(
                parent.as_raw_fd(),
                c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { OwnedFd::from_raw_fd(fd) })
    }

    fn walk_parents(root: &Path, parents: &[&OsStr]) -> io::Result<OwnedFd> {
        let mut dir = open_root_dir(root)?;
        for comp in parents {
            dir = open_dir_component(&dir, comp)?;
        }
        Ok(dir)
    }

    pub(super) fn open_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = walk_parents(root, parents)?;
        open_regular_at(&dir, leaf)
    }

    /// Opens the regular file `leaf` in `dir` for reading, never following a symlink
    fn open_regular_at(dir: &OwnedFd, leaf: &OsStr) -> io::Result<File> {
        let c = to_cstring(leaf)?;
        let fd = unsafe {
            libc::openat(
                dir.as_raw_fd(),
                c.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let file = File::from(unsafe { OwnedFd::from_raw_fd(fd) });
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "cache entry is not a regular file",
            ));
        }
        Ok(file)
    }

    /// What stands at `name` in `dir`, not following a symlink
    enum Found {
        Missing,
        Dir,
        File,
        /// A symlink, FIFO, socket or device
        Other,
    }

    fn found_at(dir: &OwnedFd, name: &OsStr) -> io::Result<Found> {
        let c = to_cstring(name)?;
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::fstatat(
                dir.as_raw_fd(),
                c.as_ptr(),
                &mut st,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        };
        if rc < 0 {
            let err = io::Error::last_os_error();
            return match err.kind() {
                ErrorKind::NotFound => Ok(Found::Missing),
                _ => Err(err),
            };
        }
        Ok(match st.st_mode & libc::S_IFMT {
            libc::S_IFDIR => Found::Dir,
            libc::S_IFREG => Found::File,
            _ => Found::Other,
        })
    }

    pub(super) fn open_existing_lock_under(
        root: &Path,
        comps: &[&OsStr],
    ) -> io::Result<ExistingLock> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let mut dir = match open_root_dir(root) {
            Ok(d) => d,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingLock::Absent),
            Err(e) => return Err(e),
        };
        // each component is looked at before it is opened, so a symlink or a file in the
        // chain is foreign whichever errno this platform's `O_NOFOLLOW | O_DIRECTORY` gives
        for comp in parents {
            match found_at(&dir, comp)? {
                Found::Missing => return Ok(ExistingLock::Absent),
                Found::File | Found::Other => return Ok(ExistingLock::Foreign),
                Found::Dir => {}
            }
            dir = match open_dir_component(&dir, comp) {
                Ok(next) => next,
                Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingLock::Absent),
                // replaced by a symlink or a file since it was looked at
                Err(_) if !matches!(found_at(&dir, comp)?, Found::Dir) => {
                    return Ok(ExistingLock::Foreign);
                }
                Err(e) => return Err(e),
            };
        }
        match found_at(&dir, leaf)? {
            Found::Missing => return Ok(ExistingLock::Absent),
            Found::Dir | Found::Other => return Ok(ExistingLock::Foreign),
            Found::File => {}
        }
        let c = to_cstring(leaf)?;
        let fd = unsafe {
            libc::openat(
                dir.as_raw_fd(),
                c.as_ptr(),
                libc::O_RDWR | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            let err = io::Error::last_os_error();
            return match found_at(&dir, leaf)? {
                Found::Missing => Ok(ExistingLock::Absent),
                Found::Dir | Found::Other => Ok(ExistingLock::Foreign),
                Found::File => Err(err),
            };
        }
        let file = File::from(unsafe { OwnedFd::from_raw_fd(fd) });
        if !file.metadata()?.is_file() {
            return Ok(ExistingLock::Foreign);
        }
        Ok(ExistingLock::Opened(file))
    }

    pub(super) fn remove_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = walk_parents(root, parents)?;
        let c = to_cstring(leaf)?;
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::fstatat(
                dir.as_raw_fd(),
                c.as_ptr(),
                &mut st,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }
        if (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "refusing to remove non-regular cache entry",
            ));
        }
        let rc = unsafe { libc::unlinkat(dir.as_raw_fd(), c.as_ptr(), 0) };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn verify_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let _dir = walk_parents(root, comps)?;
        Ok(())
    }

    pub(super) fn probe_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<ExistingDir> {
        let mut dir = match open_root_dir(root) {
            Ok(d) => d,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingDir::Absent),
            Err(e) if e.kind() == ErrorKind::NotADirectory => return Ok(ExistingDir::Foreign),
            Err(e) => return Err(e),
        };
        for comp in comps {
            match found_at(&dir, comp)? {
                Found::Missing => return Ok(ExistingDir::Absent),
                Found::File | Found::Other => return Ok(ExistingDir::Foreign),
                Found::Dir => {}
            }
            dir = match open_dir_component(&dir, comp) {
                Ok(next) => next,
                Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingDir::Absent),
                Err(_) if !matches!(found_at(&dir, comp)?, Found::Dir) => {
                    return Ok(ExistingDir::Foreign);
                }
                Err(e) => return Err(e),
            };
        }
        Ok(ExistingDir::Real)
    }

    fn ensure_parents(root: &Path, comps: &[&OsStr]) -> io::Result<OwnedFd> {
        std::fs::create_dir_all(root)?;
        let mut dir = open_root_dir(root)?;
        for comp in comps {
            dir = match open_dir_component(&dir, comp) {
                Ok(next) => next,
                Err(e) if e.kind() == ErrorKind::NotFound => {
                    let c = to_cstring(comp)?;
                    let rc = unsafe { libc::mkdirat(dir.as_raw_fd(), c.as_ptr(), 0o777) };
                    if rc < 0 {
                        let err = io::Error::last_os_error();
                        if err.kind() != ErrorKind::AlreadyExists {
                            return Err(err);
                        }
                    }
                    open_dir_component(&dir, comp)?
                }
                Err(e) => return Err(e),
            };
        }
        Ok(dir)
    }

    /// How many times an `O_CREAT` open that fails with ENOENT is tried
    const CREATE_ATTEMPTS: u32 = 16;

    pub(super) fn open_or_create_lock_under(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = ensure_parents(root, parents)?;
        match found_at(&dir, leaf)? {
            Found::Missing | Found::File => {}
            Found::Dir | Found::Other => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!("{} is not a regular file", leaf.to_string_lossy()),
                ));
            }
        }
        let c = to_cstring(leaf)?;
        // APFS can fail an `O_CREAT` open with ENOENT while other threads create the same name
        // at once, as every thread of a check opening one lock does, though the directory this
        // handle holds is still there; the open is tried again a few times, and only a directory
        // that really went away keeps failing
        let mut attempts = 0;
        let fd = loop {
            let fd = unsafe {
                libc::openat(
                    dir.as_raw_fd(),
                    c.as_ptr(),
                    libc::O_RDWR
                        | libc::O_CREAT
                        | libc::O_NOFOLLOW
                        | libc::O_NONBLOCK
                        | libc::O_CLOEXEC,
                    0o666,
                )
            };
            if fd >= 0 {
                break fd;
            }
            let err = io::Error::last_os_error();
            attempts += 1;
            if err.kind() != ErrorKind::NotFound || attempts >= CREATE_ATTEMPTS {
                return Err(err);
            }
            std::thread::yield_now();
        };
        let file = File::from(unsafe { OwnedFd::from_raw_fd(fd) });
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a regular file", leaf.to_string_lossy()),
            ));
        }
        Ok(file)
    }

    pub(super) fn create_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<bool> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = ensure_parents(root, parents)?;
        let c = to_cstring(leaf)?;
        let rc = unsafe { libc::mkdirat(dir.as_raw_fd(), c.as_ptr(), 0o777) };
        if rc == 0 {
            return Ok(true);
        }
        let err = io::Error::last_os_error();
        if err.kind() == ErrorKind::AlreadyExists {
            let _existing = open_dir_component(&dir, leaf)?;
            return Ok(false);
        }
        Err(err)
    }

    fn write_atomic_with_mode(
        root: &Path,
        comps: &[&OsStr],
        bytes: &[u8],
        mode: Option<u32>,
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = ensure_parents(root, parents)?;
        match found_at(&dir, leaf)? {
            Found::Missing => {}
            Found::File => replace.admits(leaf, || open_regular_at(&dir, leaf))?,
            Found::Dir | Found::Other => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!(
                        "refusing to overwrite non-regular cache entry {}",
                        leaf.to_string_lossy()
                    ),
                ));
            }
        }
        let (tmp_c, mut file) = {
            let mut created = None;
            for _ in 0..64 {
                let candidate = next_partial_name(leaf);
                let c = to_cstring(&candidate)?;
                let fd = unsafe {
                    libc::openat(
                        dir.as_raw_fd(),
                        c.as_ptr(),
                        libc::O_WRONLY
                            | libc::O_CREAT
                            | libc::O_EXCL
                            | libc::O_NOFOLLOW
                            | libc::O_CLOEXEC,
                        0o666,
                    )
                };
                if fd >= 0 {
                    created = Some((c, File::from(unsafe { OwnedFd::from_raw_fd(fd) })));
                    break;
                }
                let err = io::Error::last_os_error();
                if err.kind() != ErrorKind::AlreadyExists {
                    return Err(err);
                }
            }
            created.ok_or_else(|| {
                io::Error::new(
                    ErrorKind::AlreadyExists,
                    format!(
                        "could not create temporary file beside {}",
                        leaf.to_string_lossy()
                    ),
                )
            })?
        };
        let cleanup = |dir: &OwnedFd, tmp_c: &CString| {
            let _ = unsafe { libc::unlinkat(dir.as_raw_fd(), tmp_c.as_ptr(), 0) };
        };
        if let Err(e) = file.write_all(bytes) {
            drop(file);
            cleanup(&dir, &tmp_c);
            return Err(e);
        }
        if let Some(m) = mode {
            let rc = unsafe { libc::fchmod(file.as_raw_fd(), (m & 0o7777) as libc::mode_t) };
            if rc < 0 {
                let err = io::Error::last_os_error();
                drop(file);
                cleanup(&dir, &tmp_c);
                return Err(err);
            }
        }
        drop(file);
        let admitted = match found_at(&dir, leaf) {
            Ok(Found::Missing) => Ok(()),
            Ok(Found::File) => replace.admits(leaf, || open_regular_at(&dir, leaf)),
            Ok(Found::Dir | Found::Other) => Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!(
                    "refusing to overwrite non-regular cache entry {}",
                    leaf.to_string_lossy()
                ),
            )),
            Err(e) => Err(e),
        };
        if let Err(e) = admitted {
            cleanup(&dir, &tmp_c);
            return Err(e);
        }
        let leaf_c = to_cstring(leaf)?;
        let rc = unsafe {
            libc::renameat(
                dir.as_raw_fd(),
                tmp_c.as_ptr(),
                dir.as_raw_fd(),
                leaf_c.as_ptr(),
            )
        };
        if rc < 0 {
            let err = io::Error::last_os_error();
            cleanup(&dir, &tmp_c);
            return Err(err);
        }
        Ok(())
    }

    pub(super) fn write_atomic_under(
        root: &Path,
        comps: &[&OsStr],
        bytes: &[u8],
        replace: Replace<'_>,
    ) -> io::Result<()> {
        write_atomic_with_mode(root, comps, bytes, None, replace)
    }

    pub(super) fn copy_atomic_under(
        root: &Path,
        src: &Path,
        comps: &[&OsStr],
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let meta = std::fs::metadata(src)?;
        let mode = meta.permissions().mode();
        let bytes = std::fs::read(src)?;
        write_atomic_with_mode(root, comps, &bytes, Some(mode), replace)
    }

    pub(super) fn ensure_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let _dir = ensure_parents(root, comps)?;
        Ok(())
    }
}

#[cfg(windows)]
mod platform {
    use std::ffi::OsStr;

    use super::{ExistingDir, ExistingLock, Replace, next_partial_name};
    use std::fs::File;
    use std::io::{self, ErrorKind, Write};
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};

    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
    const GENERIC_READ: u32 = 0x8000_0000;
    const GENERIC_WRITE: u32 = 0x4000_0000;
    const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

    fn is_reparse(meta: &std::fs::Metadata) -> bool {
        meta.is_symlink() || (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
    }

    fn check_real_dir(path: &Path) -> io::Result<()> {
        let meta = std::fs::symlink_metadata(path)?;
        if is_reparse(&meta) || !meta.is_dir() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a real directory", path.display()),
            ));
        }
        Ok(())
    }

    fn verify_chain(root: &Path, dirs: &[&OsStr]) -> io::Result<PathBuf> {
        let root_meta = std::fs::metadata(root)?;
        if !root_meta.is_dir() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a directory", root.display()),
            ));
        }
        let mut cur = root.to_path_buf();
        for comp in dirs {
            cur.push(comp);
            check_real_dir(&cur)?;
        }
        Ok(cur)
    }

    fn confirm_contained(root: &Path, target: &Path) -> io::Result<()> {
        let canon_root = std::fs::canonicalize(root)?;
        let canon_target = std::fs::canonicalize(target)?;
        if !canon_target.starts_with(&canon_root) {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} resolves outside {}", target.display(), root.display()),
            ));
        }
        Ok(())
    }

    pub(super) fn open_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = verify_chain(root, parents)?;
        let full = dir.join(leaf);
        let mut options = std::fs::OpenOptions::new();
        options
            .access_mode(GENERIC_READ | FILE_WRITE_ATTRIBUTES)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        let file = options.open(&full)?;
        let meta = file.metadata()?;
        if is_reparse(&meta) || !meta.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a regular file", full.display()),
            ));
        }
        // re-check the ancestor chain and canonical containment after opening so a concurrent
        // directory-to-junction swap cannot redirect the open outside the cache
        verify_chain(root, parents)?;
        confirm_contained(root, &full)?;
        Ok(file)
    }

    /// What stands at `path`, not following a symlink or reparse point
    enum Found {
        Missing,
        Dir,
        File,
        /// A symlink, junction or other reparse point, or a special file
        Other,
    }

    fn found_at(path: &Path) -> io::Result<Found> {
        match std::fs::symlink_metadata(path) {
            Ok(m) if is_reparse(&m) => Ok(Found::Other),
            Ok(m) if m.is_dir() => Ok(Found::Dir),
            Ok(m) if m.is_file() => Ok(Found::File),
            Ok(_) => Ok(Found::Other),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(Found::Missing),
            Err(e) => Err(e),
        }
    }

    pub(super) fn open_existing_lock_under(
        root: &Path,
        comps: &[&OsStr],
    ) -> io::Result<ExistingLock> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        match std::fs::metadata(root) {
            Ok(m) if m.is_dir() => {}
            Ok(_) => return Ok(ExistingLock::Foreign),
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingLock::Absent),
            Err(e) => return Err(e),
        }
        let mut cur = root.to_path_buf();
        for comp in parents {
            cur.push(comp);
            match found_at(&cur)? {
                Found::Missing => return Ok(ExistingLock::Absent),
                Found::File | Found::Other => return Ok(ExistingLock::Foreign),
                Found::Dir => {}
            }
        }
        let full = cur.join(leaf);
        match found_at(&full)? {
            Found::Missing => return Ok(ExistingLock::Absent),
            Found::Dir | Found::Other => return Ok(ExistingLock::Foreign),
            Found::File => {}
        }
        let mut options = std::fs::OpenOptions::new();
        options
            .access_mode(GENERIC_READ | GENERIC_WRITE)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        let file = match options.open(&full) {
            Ok(f) => f,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingLock::Absent),
            Err(e) => return Err(e),
        };
        let meta = file.metadata()?;
        if is_reparse(&meta) || !meta.is_file() {
            return Ok(ExistingLock::Foreign);
        }
        // re-check the chain and canonical containment after opening, so a directory swapped
        // for a junction meanwhile is foreign rather than followed
        let mut cur = root.to_path_buf();
        for comp in parents {
            cur.push(comp);
            if !matches!(found_at(&cur)?, Found::Dir) {
                return Ok(ExistingLock::Foreign);
            }
        }
        let canon_root = std::fs::canonicalize(root)?;
        if !std::fs::canonicalize(&full)?.starts_with(&canon_root) {
            return Ok(ExistingLock::Foreign);
        }
        Ok(ExistingLock::Opened(file))
    }

    pub(super) fn remove_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = verify_chain(root, parents)?;
        let full = dir.join(leaf);
        let meta = std::fs::symlink_metadata(&full)?;
        if is_reparse(&meta) || !meta.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("refusing to remove non-regular {}", full.display()),
            ));
        }
        confirm_contained(root, &full)?;
        std::fs::remove_file(&full)
    }

    pub(super) fn verify_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let _dir = verify_chain(root, comps)?;
        Ok(())
    }

    pub(super) fn probe_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<ExistingDir> {
        match std::fs::metadata(root) {
            Ok(m) if m.is_dir() => {}
            Ok(_) => return Ok(ExistingDir::Foreign),
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingDir::Absent),
            Err(e) => return Err(e),
        }
        let mut cur = root.to_path_buf();
        for comp in comps {
            cur.push(comp);
            match found_at(&cur)? {
                Found::Missing => return Ok(ExistingDir::Absent),
                Found::File | Found::Other => return Ok(ExistingDir::Foreign),
                Found::Dir => {
                    // verify the directory can be opened/read so access errors surface as Err
                    match std::fs::read_dir(&cur) {
                        Ok(_) => {}
                        Err(e) if e.kind() == ErrorKind::NotFound => {
                            return Ok(ExistingDir::Absent);
                        }
                        Err(_) if !matches!(found_at(&cur)?, Found::Dir) => {
                            return Ok(ExistingDir::Foreign);
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
        }
        Ok(ExistingDir::Real)
    }

    fn ensure_chain(root: &Path, comps: &[&OsStr]) -> io::Result<PathBuf> {
        std::fs::create_dir_all(root)?;
        let root_meta = std::fs::metadata(root)?;
        if !root_meta.is_dir() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a directory", root.display()),
            ));
        }
        let mut cur = root.to_path_buf();
        for comp in comps {
            cur.push(comp);
            match std::fs::symlink_metadata(&cur) {
                Ok(meta) => {
                    if is_reparse(&meta) || !meta.is_dir() {
                        return Err(io::Error::new(
                            ErrorKind::InvalidInput,
                            format!("{} is not a real directory", cur.display()),
                        ));
                    }
                }
                Err(e) if e.kind() == ErrorKind::NotFound => {
                    match std::fs::create_dir(&cur) {
                        Ok(()) => {}
                        Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                        Err(err) => return Err(err),
                    }
                    check_real_dir(&cur)?;
                }
                Err(e) => return Err(e),
            }
        }
        Ok(cur)
    }

    pub(super) fn open_or_create_lock_under(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = ensure_chain(root, parents)?;
        let full = dir.join(leaf);
        match found_at(&full)? {
            Found::Missing | Found::File => {}
            Found::Dir | Found::Other => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!("{} is not a regular file", full.display()),
                ));
            }
        }
        let mut options = std::fs::OpenOptions::new();
        options
            .create(true)
            .truncate(false)
            .access_mode(GENERIC_READ | GENERIC_WRITE)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        let file = options.open(&full)?;
        let meta = file.metadata()?;
        if is_reparse(&meta) || !meta.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a regular file", full.display()),
            ));
        }
        verify_chain(root, parents)?;
        confirm_contained(root, &full)?;
        Ok(file)
    }

    pub(super) fn create_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<bool> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = ensure_chain(root, parents)?;
        let full = dir.join(leaf);
        match std::fs::create_dir(&full) {
            Ok(()) => {
                check_real_dir(&full)?;
                confirm_contained(root, &full)?;
                Ok(true)
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {
                check_real_dir(&full)?;
                confirm_contained(root, &full)?;
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }

    pub(super) fn write_atomic_under(
        root: &Path,
        comps: &[&OsStr],
        bytes: &[u8],
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = ensure_chain(root, parents)?;
        let full = dir.join(leaf);
        match found_at(&full)? {
            Found::Missing => {}
            Found::File => replace.admits(leaf, || open_regular_under(root, comps))?,
            Found::Dir | Found::Other => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!("refusing to overwrite non-regular {}", full.display()),
                ));
            }
        }
        let (tmp, mut file) = {
            let mut created = None;
            for _ in 0..64 {
                let candidate = dir.join(next_partial_name(leaf));
                let mut options = std::fs::OpenOptions::new();
                options
                    .write(true)
                    .create_new(true)
                    .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
                match options.open(&candidate) {
                    Ok(f) => {
                        created = Some((candidate, f));
                        break;
                    }
                    Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                    Err(e) => return Err(e),
                }
            }
            created.ok_or_else(|| {
                io::Error::new(
                    ErrorKind::AlreadyExists,
                    format!("could not create temporary file beside {}", full.display()),
                )
            })?
        };
        if let Err(e) = file.write_all(bytes) {
            drop(file);
            let _ = std::fs::remove_file(&tmp);
            return Err(e);
        }
        drop(file);
        if let Err(e) = verify_chain(root, parents).and_then(|_| confirm_contained(root, &tmp)) {
            let _ = std::fs::remove_file(&tmp);
            return Err(e);
        }
        let admitted = match found_at(&full) {
            Ok(Found::Missing) => Ok(()),
            Ok(Found::File) => replace.admits(leaf, || open_regular_under(root, comps)),
            Ok(Found::Dir | Found::Other) => Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("refusing to overwrite non-regular {}", full.display()),
            )),
            Err(e) => Err(e),
        };
        if let Err(e) = admitted {
            let _ = std::fs::remove_file(&tmp);
            return Err(e);
        }
        if let Err(e) = std::fs::rename(&tmp, &full) {
            let _ = std::fs::remove_file(&tmp);
            return Err(e);
        }
        Ok(())
    }

    pub(super) fn copy_atomic_under(
        root: &Path,
        src: &Path,
        comps: &[&OsStr],
        replace: Replace<'_>,
    ) -> io::Result<()> {
        let bytes = std::fs::read(src)?;
        write_atomic_under(root, comps, &bytes, replace)
    }

    pub(super) fn ensure_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let _dir = ensure_chain(root, comps)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::io::Read;
    use std::path::Path;
    use std::time::{Duration, SystemTime};

    use super::{
        CacheDir, ExistingLock, Replace, ensure_real_dir_under, open_existing_lock_under,
        open_or_create_lock_under, open_regular_under, touch_if_stale, write_atomic_under,
    };
    #[cfg(unix)]
    use super::{
        copy_atomic_under, create_real_dir_under, remove_regular_under, verify_real_dir_under,
    };

    fn age(path: &Path, ago: Duration) -> SystemTime {
        let when = SystemTime::now() - ago;
        std::fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(when)
            .unwrap();
        std::fs::metadata(path).unwrap().modified().unwrap()
    }

    #[test]
    fn a_stale_regular_file_is_read_and_refreshed_through_its_handle() {
        let t = tempfile::tempdir().unwrap();
        let sub = CacheDir::under(t.path(), Path::new("models").join("0123456789abcdef0123"));
        sub.ensure_dir().unwrap();
        let path = sub.path().join("entry");
        std::fs::write(&path, "cached").unwrap();
        let old = age(&path, Duration::from_secs(2 * 86_400));
        let mut file = sub.open_regular("entry").unwrap();
        let mut text = String::new();
        file.read_to_string(&mut text).unwrap();
        assert_eq!(text, "cached");
        touch_if_stale(&file);
        assert!(std::fs::metadata(&path).unwrap().modified().unwrap() > old);

        // a recent file keeps its time
        let recent = age(&path, Duration::from_secs(60));
        touch_if_stale(&sub.open_regular("entry").unwrap());
        assert_eq!(
            std::fs::metadata(&path).unwrap().modified().unwrap(),
            recent
        );
    }

    #[test]
    fn traversal_escapes_and_empty_relative_paths_are_refused() {
        let t = tempfile::tempdir().unwrap();
        let outside = t.path().join("outside");
        std::fs::write(&outside, "secret").unwrap();
        let cache = t.path().join("cache");
        std::fs::create_dir_all(&cache).unwrap();

        assert!(open_regular_under(&cache, Path::new("")).is_err());
        assert!(open_regular_under(&cache, Path::new("../outside")).is_err());
        assert!(open_regular_under(&cache, Path::new("a/../outside")).is_err());
        assert!(open_regular_under(&cache, Path::new("./entry")).is_err());
        assert!(open_regular_under(&cache, &outside).is_err());
        assert!(ensure_real_dir_under(&cache, Path::new("../escape")).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn symlinks_at_the_leaf_parent_or_intermediate_ancestor_are_refused_and_left_untouched() {
        use std::os::unix::fs::symlink;
        let t = tempfile::tempdir().unwrap();
        let external = t.path().join("external");
        let key = "0123456789abcdefabcd";
        let filename = "0123456789abcdef-0123456789abcdef01234567.metalarchive";
        std::fs::create_dir_all(external.join(key)).unwrap();
        let actual = external.join(key).join(filename);
        std::fs::write(&actual, "outside the cache").unwrap();
        let old = age(&actual, Duration::from_secs(2 * 86_400));

        let cache = t.path().join("cache");
        std::fs::create_dir_all(&cache).unwrap();

        // intermediate directory symlink: cache/models -> external
        symlink(&external, cache.join("models")).unwrap();
        let rel = Path::new("models").join(key).join(filename);
        assert!(open_regular_under(&cache, &rel).is_err());
        assert!(remove_regular_under(&cache, &rel).is_err());
        assert!(verify_real_dir_under(&cache, &Path::new("models").join(key)).is_err());
        assert!(ensure_real_dir_under(&cache, &Path::new("models").join(key)).is_err());
        let dir = CacheDir::under(&cache, Path::new("models").join(key));
        assert!(dir.open_regular(filename).is_err());
        assert!(dir.remove_regular(filename).is_err());
        assert!(dir.ensure_dir().is_err());

        // leaf symlink inside a real directory
        std::fs::create_dir_all(cache.join("inputs")).unwrap();
        symlink(&actual, cache.join("inputs").join("leaf.json")).unwrap();
        assert!(open_regular_under(&cache, Path::new("inputs/leaf.json")).is_err());
        assert!(remove_regular_under(&cache, Path::new("inputs/leaf.json")).is_err());
        assert!(matches!(
            open_existing_lock_under(&cache, Path::new("inputs/leaf.json")),
            Ok(ExistingLock::Foreign)
        ));

        // direct parent symlink: cache/ptx -> external/key
        symlink(external.join(key), cache.join("ptx")).unwrap();
        assert!(open_regular_under(&cache, &Path::new("ptx").join(filename)).is_err());
        assert!(ensure_real_dir_under(&cache, Path::new("ptx")).is_err());

        // FIFO planted inside a real directory
        let fifo = cache.join("inputs").join("fifo");
        let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
        assert!(open_regular_under(&cache, Path::new("inputs/fifo")).is_err());

        // external file must still exist with its original mtime
        assert_eq!(
            std::fs::read_to_string(&actual).unwrap(),
            "outside the cache"
        );
        assert_eq!(std::fs::metadata(&actual).unwrap().modified().unwrap(), old);
    }

    #[test]
    fn an_existing_lock_is_absent_opened_or_foreign() {
        let t = tempfile::tempdir().unwrap();
        let probe = |rel: &str| open_existing_lock_under(t.path(), Path::new(rel)).unwrap();
        assert!(matches!(probe("build.lock"), ExistingLock::Absent));
        assert!(matches!(probe("code/write.lock"), ExistingLock::Absent));
        std::fs::write(t.path().join("build.lock"), b"").unwrap();
        assert!(matches!(probe("build.lock"), ExistingLock::Opened(_)));
        std::fs::create_dir(t.path().join("code")).unwrap();
        assert!(matches!(probe("code/write.lock"), ExistingLock::Absent));

        // a directory where the lock should be, or a file where its parent should be
        std::fs::create_dir(t.path().join("code/write.lock")).unwrap();
        assert!(matches!(probe("code/write.lock"), ExistingLock::Foreign));
        std::fs::write(t.path().join("models"), b"not a directory").unwrap();
        assert!(matches!(probe("models/write.lock"), ExistingLock::Foreign));

        // a missing root has no lock
        let missing = t.path().join("missing");
        assert!(matches!(
            open_existing_lock_under(&missing, Path::new("build.lock")).unwrap(),
            ExistingLock::Absent
        ));
    }

    /// A symlinked area directory, a symlinked lock and a FIFO lock are foreign, never an I/O
    /// error, and nothing behind them is opened or changed
    #[cfg(unix)]
    #[test]
    fn a_symlinked_or_special_lock_path_is_foreign_and_untouched() {
        use std::os::unix::fs::symlink;
        let t = tempfile::tempdir().unwrap();
        let external = t.path().join("external");
        std::fs::create_dir(&external).unwrap();
        std::fs::write(external.join("write.lock"), b"theirs").unwrap();
        let old = age(&external.join("write.lock"), Duration::from_secs(86_400));
        let cache = t.path().join("cache");
        std::fs::create_dir(&cache).unwrap();
        let probe = |rel: &str| open_existing_lock_under(&cache, Path::new(rel)).unwrap();

        // `code/` itself a symlink to a directory, with or without a lock behind it
        symlink(&external, cache.join("code")).unwrap();
        assert!(matches!(probe("code/write.lock"), ExistingLock::Foreign));
        assert!(matches!(probe("code/missing.lock"), ExistingLock::Foreign));
        // a dangling symlinked area
        symlink(t.path().join("nowhere"), cache.join("ptx")).unwrap();
        assert!(matches!(probe("ptx/write.lock"), ExistingLock::Foreign));
        // the lock a symlink to a regular file
        symlink(external.join("write.lock"), cache.join("build.lock")).unwrap();
        assert!(matches!(probe("build.lock"), ExistingLock::Foreign));
        // the lock a FIFO
        let fifo = cache.join("runtime-0123456789abcdef.lock");
        let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
        assert!(matches!(
            probe("runtime-0123456789abcdef.lock"),
            ExistingLock::Foreign
        ));

        assert_eq!(
            std::fs::read(external.join("write.lock")).unwrap(),
            b"theirs"
        );
        assert_eq!(
            std::fs::metadata(external.join("write.lock"))
                .unwrap()
                .modified()
                .unwrap(),
            old
        );
    }

    /// Threads that all open one new lock at once each get it, as the threads of a check
    /// repairing a cache do, under a cache root reached through a symlinked parent as macOS's
    /// `/var -> /private/var` is, and every handle is to the one regular file
    #[test]
    fn threads_creating_one_lock_at_once_all_open_it() {
        let t = tempfile::tempdir().unwrap();
        #[cfg(unix)]
        let base = {
            std::fs::create_dir(t.path().join("private")).unwrap();
            std::os::unix::fs::symlink(t.path().join("private"), t.path().join("var")).unwrap();
            t.path().join("var")
        };
        #[cfg(not(unix))]
        let base = t.path().to_path_buf();
        for round in 0..64 {
            let root = base.join(format!("cache-{round}"));
            let barrier = std::sync::Barrier::new(8);
            let files: Vec<std::fs::File> = std::thread::scope(|s| {
                let handles: Vec<_> = (0..8)
                    .map(|_| {
                        s.spawn(|| {
                            barrier.wait();
                            open_or_create_lock_under(&root, Path::new("runtime-0.lock"))
                                .expect("every thread opens the lock")
                        })
                    })
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });
            assert_eq!(files.len(), 8);
            assert!(files.iter().all(|f| f.metadata().unwrap().is_file()));
            assert!(root.join("runtime-0.lock").is_file());
        }
    }

    #[test]
    fn write_copy_lock_and_create_dir_work_for_real_paths() {
        let t = tempfile::tempdir().unwrap();
        let cache = t.path().join("cache");
        let dir = CacheDir::under(&cache, Path::new("models").join("0123456789abcdef0123"));
        assert!(dir.create_dir().unwrap());
        assert!(!dir.create_dir().unwrap());

        dir.write_atomic("source.txt", b"first\n", Replace::Any)
            .unwrap();
        assert_eq!(
            std::fs::read_to_string(dir.path().join("source.txt")).unwrap(),
            "first\n"
        );
        dir.write_atomic("source.txt", b"second\n", Replace::Any)
            .unwrap();
        assert_eq!(
            std::fs::read_to_string(dir.path().join("source.txt")).unwrap(),
            "second\n"
        );

        let src = t.path().join("src.bin");
        std::fs::write(&src, b"payload").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&src, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        dir.copy_atomic(&src, "runner", Replace::Any).unwrap();
        assert_eq!(
            std::fs::read(dir.path().join("runner")).unwrap(),
            b"payload"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(dir.path().join("runner"))
                .unwrap()
                .permissions()
                .mode();
            assert_eq!(mode & 0o111, 0o111);
        }

        let lock = open_or_create_lock_under(&cache, Path::new("cache.lock")).unwrap();
        assert!(lock.metadata().unwrap().is_file());
    }

    #[cfg(unix)]
    #[test]
    fn write_copy_lock_and_create_dir_refuse_symlinks_without_touching_targets() {
        use std::os::unix::fs::symlink;
        let t = tempfile::tempdir().unwrap();
        let outside = t.path().join("outside");
        std::fs::create_dir(&outside).unwrap();
        let secret = outside.join("secret.txt");
        std::fs::write(&secret, "keep me\n").unwrap();
        let old = age(&secret, Duration::from_secs(86_400));

        let cache = t.path().join("cache");
        let dir = CacheDir::under(&cache, Path::new("models").join("0123456789abcdef0123"));
        dir.ensure_dir().unwrap();

        // leaf symlink at destination
        symlink(&secret, dir.path().join("source.txt")).unwrap();
        assert!(
            dir.write_atomic("source.txt", b"clobbered\n", Replace::Any)
                .is_err()
        );
        let src = t.path().join("src");
        std::fs::write(&src, b"clobbered\n").unwrap();
        assert!(dir.copy_atomic(&src, "source.txt", Replace::Any).is_err());
        assert!(dir.path().join("source.txt").is_symlink());

        // leaf symlink at lock
        symlink(&secret, cache.join("cache.lock")).unwrap();
        assert!(open_or_create_lock_under(&cache, Path::new("cache.lock")).is_err());
        assert!(cache.join("cache.lock").is_symlink());

        // intermediate directory symlink
        symlink(&outside, cache.join("inputs")).unwrap();
        assert!(
            write_atomic_under(&cache, Path::new("inputs/a.json"), b"{}", Replace::Any).is_err()
        );
        assert!(copy_atomic_under(&cache, &src, Path::new("inputs/b.json"), Replace::Any).is_err());
        assert!(open_or_create_lock_under(&cache, Path::new("inputs/w.lock")).is_err());
        assert!(create_real_dir_under(&cache, Path::new("inputs/sub")).is_err());
        assert!(create_real_dir_under(&cache, Path::new("inputs")).is_err());

        // external file untouched
        assert_eq!(std::fs::read_to_string(&secret).unwrap(), "keep me\n");
        assert_eq!(std::fs::metadata(&secret).unwrap().modified().unwrap(), old);
        assert!(!outside.join("a.json").exists());
        assert!(!outside.join("b.json").exists());
        assert!(!outside.join("w.lock").exists());
        assert!(!outside.join("sub").exists());
    }

    /// Starts with `{`, as a JSON record a writer of these tests owns does
    fn owns_json(file: &mut std::fs::File) -> bool {
        let mut head = [0u8; 1];
        file.read_exact(&mut head).is_ok() && head == *b"{"
    }

    #[test]
    fn an_owned_write_replaces_only_a_file_its_rule_admits() {
        let t = tempfile::tempdir().unwrap();
        let cache = t.path().join("cache");
        let rel = Path::new("inputs").join("k.json");
        let owned = Replace::Owned(&owns_json);

        // a missing destination is written
        write_atomic_under(&cache, &rel, b"{\"a\":1}", owned).unwrap();
        assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"{\"a\":1}");
        // a destination the rule owns is replaced
        write_atomic_under(&cache, &rel, b"{\"a\":2}", owned).unwrap();
        assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"{\"a\":2}");

        // a foreign file at the exact destination is refused and kept byte for byte, and the
        // refused write leaves no partial file beside it
        std::fs::write(cache.join(&rel), b"My own notes\n").unwrap();
        let err = write_atomic_under(&cache, &rel, b"{\"a\":3}", owned).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
        let dir = CacheDir::under(&cache, "inputs");
        let src = t.path().join("src.json");
        std::fs::write(&src, b"{\"a\":4}").unwrap();
        let err = dir.copy_atomic(&src, "k.json", owned).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"My own notes\n");
        let names: Vec<_> = std::fs::read_dir(cache.join("inputs"))
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        assert_eq!(names, ["k.json"]);

        // a file whose ownership the destination's directory proves is replaced by name
        dir.write_atomic("k.json", b"{\"a\":5}", Replace::Any)
            .unwrap();
        assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"{\"a\":5}");
    }

    #[test]
    fn probe_real_dir_distinguishes_absent_real_foreign_and_permission_denied() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path().join("cache");
        assert_eq!(
            super::probe_real_dir_under(&root, Path::new("v1")).unwrap(),
            super::ExistingDir::Absent
        );
        std::fs::create_dir(&root).unwrap();
        assert_eq!(
            super::probe_real_dir_under(&root, Path::new("v1")).unwrap(),
            super::ExistingDir::Absent
        );
        let v1 = root.join("v1");
        std::fs::write(&v1, b"not a dir").unwrap();
        assert_eq!(
            super::probe_real_dir_under(&root, Path::new("v1")).unwrap(),
            super::ExistingDir::Foreign
        );
        std::fs::remove_file(&v1).unwrap();
        std::fs::create_dir(&v1).unwrap();
        assert_eq!(
            super::probe_real_dir_under(&root, Path::new("v1")).unwrap(),
            super::ExistingDir::Real
        );

        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt, symlink};
            let outside = t.path().join("outside");
            std::fs::create_dir(&outside).unwrap();
            let linked = root.join("linked");
            symlink(&outside, &linked).unwrap();
            assert_eq!(
                super::probe_real_dir_under(&root, Path::new("linked")).unwrap(),
                super::ExistingDir::Foreign
            );

            // unreadable real directory must surface PermissionDenied instead of Absent/Foreign
            std::fs::set_permissions(&v1, std::fs::Permissions::from_mode(0o000)).unwrap();
            let res = super::probe_real_dir_under(&root, Path::new("v1"));
            let can_read = std::fs::read_dir(&v1).is_ok();
            std::fs::set_permissions(&v1, std::fs::Permissions::from_mode(0o700)).unwrap();
            if !can_read {
                assert_eq!(
                    res.unwrap_err().kind(),
                    std::io::ErrorKind::PermissionDenied
                );
            }
        }
    }

    /// A junction, which any Windows user can make, at an area directory or the destination's
    /// parent is never followed by a write, a copy, a lock or a read
    #[cfg(windows)]
    #[test]
    fn junctions_are_refused_without_touching_their_targets() {
        let t = tempfile::tempdir().unwrap();
        let outside = t.path().join("outside");
        std::fs::create_dir(&outside).unwrap();
        std::fs::write(outside.join("a.json"), b"keep me\n").unwrap();
        let cache = t.path().join("cache");
        std::fs::create_dir(&cache).unwrap();
        let junction = cache.join("inputs");
        let made = std::process::Command::new("cmd")
            .args(["/C", "mklink", "/J"])
            .arg(&junction)
            .arg(&outside)
            .output()
            .unwrap();
        assert!(made.status.success(), "{made:?}");

        let src = t.path().join("src.json");
        std::fs::write(&src, b"{}").unwrap();
        let rel = Path::new("inputs").join("a.json");
        assert!(write_atomic_under(&cache, &rel, b"{}", Replace::Any).is_err());
        assert!(super::copy_atomic_under(&cache, &src, &rel, Replace::Any).is_err());
        assert!(open_regular_under(&cache, &rel).is_err());
        assert!(open_or_create_lock_under(&cache, Path::new("inputs/w.lock")).is_err());
        assert!(super::create_real_dir_under(&cache, Path::new("inputs/sub")).is_err());
        assert!(super::verify_real_dir_under(&cache, Path::new("inputs")).is_err());
        assert!(matches!(
            open_existing_lock_under(&cache, Path::new("inputs/w.lock")).unwrap(),
            ExistingLock::Foreign
        ));

        assert_eq!(std::fs::read(outside.join("a.json")).unwrap(), b"keep me\n");
        let names: Vec<_> = std::fs::read_dir(&outside)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        assert_eq!(names, ["a.json"]);
    }
}
