//! Cache file operations through directory handles, opening each component with `O_NOFOLLOW`

use crate::{ExistingDir, lock::ExistingLock, replace::Found};
use std::{
    ffi::{CString, OsStr, OsString},
    fs::{File, Metadata},
    io::{self, ErrorKind},
    os::fd::{AsRawFd, FromRawFd, OwnedFd},
    path::Path,
};

/// How many times an `O_CREAT` open that fails with ENOENT is tried
const CREATE_ATTEMPTS: u32 = 16;

/// The place a write goes: the leaf `leaf` of the directory `dir` is open on
pub(crate) struct Destination {
    dir: OwnedFd,
    leaf: OsString,
}

impl Destination {
    /// The file at `comps` beneath `root`, creating every missing parent directory
    pub(crate) fn open(root: &Path, comps: &[&OsStr]) -> io::Result<Self> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        Ok(Self {
            dir: ensure_components(root, parents)?,
            leaf: leaf.to_os_string(),
        })
    }

    pub(crate) fn leaf(&self) -> &OsStr {
        &self.leaf
    }

    pub(crate) fn found(&self) -> io::Result<Found> {
        found_at(&self.dir, &self.leaf)
    }

    pub(crate) fn open_regular(&self) -> io::Result<File> {
        open_regular_at(&self.dir, &self.leaf)
    }

    /// Creates `name` beside the leaf, failing when anything already has that name
    pub(crate) fn create_partial(&self, name: &OsStr) -> io::Result<File> {
        let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL;
        Ok(File::from(open_at(&self.dir, name, flags)?))
    }

    /// The open directory handle cannot be redirected, so there is nothing to check again
    pub(crate) fn confirm_partial(&self, _name: &OsStr) -> io::Result<()> {
        Ok(())
    }

    pub(crate) fn rename_partial(&self, name: &OsStr) -> io::Result<()> {
        let from = to_cstring(name)?;
        let to = to_cstring(&self.leaf)?;
        let dir = self.dir.as_raw_fd();
        check(unsafe { libc::renameat(dir, from.as_ptr(), dir, to.as_ptr()) })
    }

    pub(crate) fn remove_partial(&self, name: &OsStr) {
        let _ = unlink_at(&self.dir, name);
    }
}

pub(crate) fn open_regular(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    open_regular_at(&open_components(root, parents)?, leaf)
}

pub(crate) fn open_existing_lock(root: &Path, comps: &[&OsStr]) -> io::Result<ExistingLock> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let dir = match walk(root, parents)? {
        Walked::Absent => return Ok(ExistingLock::Absent),
        Walked::Foreign => return Ok(ExistingLock::Foreign),
        Walked::Dir(dir) => dir,
    };
    match found_at(&dir, leaf)? {
        Found::Missing => return Ok(ExistingLock::Absent),
        Found::Dir | Found::Other => return Ok(ExistingLock::Foreign),
        Found::File => {}
    }
    let file = match open_at(&dir, leaf, libc::O_RDWR | libc::O_NONBLOCK) {
        Ok(fd) => File::from(fd),
        // replaced since it was looked at
        Err(e) => {
            return match found_at(&dir, leaf)? {
                Found::Missing => Ok(ExistingLock::Absent),
                Found::Dir | Found::Other => Ok(ExistingLock::Foreign),
                Found::File => Err(e),
            };
        }
    };
    if !file.metadata()?.is_file() {
        return Ok(ExistingLock::Foreign);
    }
    Ok(ExistingLock::Opened(file))
}

pub(crate) fn open_or_create_lock(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let dir = ensure_components(root, parents)?;
    let not_regular = || {
        io::Error::new(
            ErrorKind::InvalidInput,
            format!("{} is not a regular file", leaf.to_string_lossy()),
        )
    };
    match found_at(&dir, leaf)? {
        Found::Missing | Found::File => {}
        Found::Dir | Found::Other => return Err(not_regular()),
    }
    let file = File::from(create_lock_at(&dir, leaf)?);
    if !file.metadata()?.is_file() {
        return Err(not_regular());
    }
    Ok(file)
}

/// APFS can fail an `O_CREAT` open with ENOENT while other threads create the same name at
/// once, as every thread of a check opening one lock does, though the directory this handle
/// holds is still there. The open is tried again a few times, and only a directory that really
/// went away keeps failing
fn create_lock_at(dir: &OwnedFd, leaf: &OsStr) -> io::Result<OwnedFd> {
    let flags = libc::O_RDWR | libc::O_CREAT | libc::O_NONBLOCK;
    for _ in 1..CREATE_ATTEMPTS {
        match open_at(dir, leaf, flags) {
            Err(e) if e.kind() == ErrorKind::NotFound => std::thread::yield_now(),
            opened => return opened,
        }
    }
    open_at(dir, leaf, flags)
}

pub(crate) fn remove_regular(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let dir = open_components(root, parents)?;
    match found_at(&dir, leaf)? {
        Found::File => unlink_at(&dir, leaf),
        Found::Missing => Err(io::Error::from_raw_os_error(libc::ENOENT)),
        Found::Dir | Found::Other => Err(io::Error::new(
            ErrorKind::InvalidInput,
            "refusing to remove non-regular cache entry",
        )),
    }
}

pub(crate) fn verify_dir(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
    open_components(root, comps).map(drop)
}

pub(crate) fn probe_dir(root: &Path, comps: &[&OsStr]) -> io::Result<ExistingDir> {
    Ok(match walk(root, comps)? {
        Walked::Absent => ExistingDir::Absent,
        Walked::Foreign => ExistingDir::Foreign,
        Walked::Dir(_) => ExistingDir::Real,
    })
}

pub(crate) fn ensure_dir(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
    ensure_components(root, comps).map(drop)
}

pub(crate) fn create_dir(root: &Path, comps: &[&OsStr]) -> io::Result<bool> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let dir = ensure_components(root, parents)?;
    match make_dir_at(&dir, leaf) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {
            open_dir_at(&dir, leaf)?;
            Ok(false)
        }
        Err(e) => Err(e),
    }
}

/// Gives `file` the permission bits of `like`
pub(crate) fn keep_permissions(file: &File, like: &Metadata) -> io::Result<()> {
    file.set_permissions(like.permissions())
}

/// Where a walk that creates nothing ended
enum Walked {
    Absent,
    Foreign,
    Dir(OwnedFd),
}

/// Opens each of `comps` beneath `root` in turn. Each is looked at before it is opened, so a
/// symlink or a file in the chain is foreign whichever errno this platform's
/// `O_NOFOLLOW | O_DIRECTORY` gives
fn walk(root: &Path, comps: &[&OsStr]) -> io::Result<Walked> {
    let mut dir = match open_root(root) {
        Ok(dir) => dir,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Walked::Absent),
        Err(e) if e.kind() == ErrorKind::NotADirectory => return Ok(Walked::Foreign),
        Err(e) => return Err(e),
    };
    for comp in comps {
        match found_at(&dir, comp)? {
            Found::Missing => return Ok(Walked::Absent),
            Found::File | Found::Other => return Ok(Walked::Foreign),
            Found::Dir => {}
        }
        dir = match open_dir_at(&dir, comp) {
            Ok(next) => next,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Walked::Absent),
            // replaced by a symlink or a file since it was looked at
            Err(_) if !matches!(found_at(&dir, comp)?, Found::Dir) => return Ok(Walked::Foreign),
            Err(e) => return Err(e),
        };
    }
    Ok(Walked::Dir(dir))
}

fn open_components(root: &Path, comps: &[&OsStr]) -> io::Result<OwnedFd> {
    comps
        .iter()
        .try_fold(open_root(root)?, |dir, comp| open_dir_at(&dir, comp))
}

/// As [`open_components`], creating the root and each missing component
fn ensure_components(root: &Path, comps: &[&OsStr]) -> io::Result<OwnedFd> {
    std::fs::create_dir_all(root)?;
    comps
        .iter()
        .try_fold(open_root(root)?, |dir, comp| ensure_dir_at(&dir, comp))
}

fn ensure_dir_at(parent: &OwnedFd, name: &OsStr) -> io::Result<OwnedFd> {
    match open_dir_at(parent, name) {
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        opened => return opened,
    }
    match make_dir_at(parent, name) {
        Err(e) if e.kind() != ErrorKind::AlreadyExists => Err(e),
        _ => open_dir_at(parent, name),
    }
}

/// Opens the cache root itself, the one directory that may be reached through a symlink
fn open_root(root: &Path) -> io::Result<OwnedFd> {
    let path = to_cstring(root.as_os_str())?;
    let flags = libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC;
    owned(unsafe { libc::open(path.as_ptr(), flags) })
}

fn open_dir_at(parent: &OwnedFd, name: &OsStr) -> io::Result<OwnedFd> {
    open_at(parent, name, libc::O_RDONLY | libc::O_DIRECTORY)
}

/// Opens the regular file `leaf` in `dir` for reading
fn open_regular_at(dir: &OwnedFd, leaf: &OsStr) -> io::Result<File> {
    let file = File::from(open_at(dir, leaf, libc::O_RDONLY | libc::O_NONBLOCK)?);
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "cache entry is not a regular file",
        ));
    }
    Ok(file)
}

/// Opens `name` in `dir` with `flags`, never following a symlink there
fn open_at(dir: &OwnedFd, name: &OsStr, flags: libc::c_int) -> io::Result<OwnedFd> {
    const MODE: libc::c_uint = 0o666;
    let name = to_cstring(name)?;
    let flags = flags | libc::O_NOFOLLOW | libc::O_CLOEXEC;
    owned(unsafe { libc::openat(dir.as_raw_fd(), name.as_ptr(), flags, MODE) })
}

fn make_dir_at(dir: &OwnedFd, name: &OsStr) -> io::Result<()> {
    let name = to_cstring(name)?;
    check(unsafe { libc::mkdirat(dir.as_raw_fd(), name.as_ptr(), 0o777) })
}

fn unlink_at(dir: &OwnedFd, name: &OsStr) -> io::Result<()> {
    let name = to_cstring(name)?;
    check(unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), 0) })
}

fn found_at(dir: &OwnedFd, name: &OsStr) -> io::Result<Found> {
    let name = to_cstring(name)?;
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let flags = libc::AT_SYMLINK_NOFOLLOW;
    match check(unsafe { libc::fstatat(dir.as_raw_fd(), name.as_ptr(), &mut st, flags) }) {
        Ok(()) => {}
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Found::Missing),
        Err(e) => return Err(e),
    }
    Ok(match st.st_mode & libc::S_IFMT {
        libc::S_IFDIR => Found::Dir,
        libc::S_IFREG => Found::File,
        _ => Found::Other,
    })
}

fn to_cstring(s: &OsStr) -> io::Result<CString> {
    CString::new(s.as_encoded_bytes()).map_err(|_| {
        io::Error::new(
            ErrorKind::InvalidInput,
            "cache path component contains a NUL byte",
        )
    })
}

fn owned(fd: libc::c_int) -> io::Result<OwnedFd> {
    check(fd)?;
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

fn check(rc: libc::c_int) -> io::Result<()> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}
