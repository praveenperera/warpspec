//! Cache file operations by path, refusing every reparse point and checking containment again
//! after each open, since Windows offers no directory handle to open a child through here

use crate::{ExistingDir, lock::ExistingLock, replace::Found};
use std::{
    ffi::{OsStr, OsString},
    fs::{File, Metadata, OpenOptions},
    io::{self, ErrorKind},
    os::windows::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};

const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
const GENERIC_READ: u32 = 0x8000_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

/// The place a write goes: the leaf `leaf` of `dir`, whose components beneath `root` were real
/// directories when it was opened
pub(crate) struct Destination {
    root: PathBuf,
    parents: Vec<OsString>,
    dir: PathBuf,
    leaf: OsString,
}

impl Destination {
    /// The file at `comps` beneath `root`, creating every missing parent directory
    pub(crate) fn open(root: &Path, comps: &[&OsStr]) -> io::Result<Self> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        Ok(Self {
            dir: ensure_components(root, parents)?,
            root: root.to_path_buf(),
            parents: parents.iter().map(|p| p.to_os_string()).collect(),
            leaf: leaf.to_os_string(),
        })
    }

    pub(crate) fn leaf(&self) -> &OsStr {
        &self.leaf
    }

    pub(crate) fn found(&self) -> io::Result<Found> {
        found_at(&self.dir.join(&self.leaf))
    }

    pub(crate) fn open_regular(&self) -> io::Result<File> {
        let mut comps = self.parents();
        comps.push(&self.leaf);
        open_regular(&self.root, &comps)
    }

    /// Creates `name` beside the leaf, failing when anything already has that name
    pub(crate) fn create_partial(&self, name: &OsStr) -> io::Result<File> {
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
            .open(self.dir.join(name))
    }

    /// Whether the partial file `name` still stands beneath the root, so a directory swapped
    /// for a junction meanwhile fails the write
    pub(crate) fn confirm_partial(&self, name: &OsStr) -> io::Result<()> {
        verify_components(&self.root, &self.parents())?;
        confirm_contained(&self.root, &self.dir.join(name))
    }

    pub(crate) fn rename_partial(&self, name: &OsStr) -> io::Result<()> {
        std::fs::rename(self.dir.join(name), self.dir.join(&self.leaf))
    }

    pub(crate) fn remove_partial(&self, name: &OsStr) {
        let _ = std::fs::remove_file(self.dir.join(name));
    }

    fn parents(&self) -> Vec<&OsStr> {
        self.parents.iter().map(OsString::as_os_str).collect()
    }
}

pub(crate) fn open_regular(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let full = verify_components(root, parents)?.join(leaf);
    let file = OpenOptions::new()
        .access_mode(GENERIC_READ | FILE_WRITE_ATTRIBUTES)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(&full)?;
    confirm_regular(&file, &full)?;
    // a concurrent directory-to-junction swap must not redirect the open outside the cache
    verify_components(root, parents)?;
    confirm_contained(root, &full)?;
    Ok(file)
}

pub(crate) fn open_existing_lock(root: &Path, comps: &[&OsStr]) -> io::Result<ExistingLock> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let dir = match walk(root, parents)? {
        Walked::Absent => return Ok(ExistingLock::Absent),
        Walked::Foreign => return Ok(ExistingLock::Foreign),
        Walked::Dir(dir) => dir,
    };
    let full = dir.join(leaf);
    match found_at(&full)? {
        Found::Missing => return Ok(ExistingLock::Absent),
        Found::Dir | Found::Other => return Ok(ExistingLock::Foreign),
        Found::File => {}
    }
    let file = match OpenOptions::new()
        .access_mode(GENERIC_READ | GENERIC_WRITE)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(&full)
    {
        Ok(file) => file,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(ExistingLock::Absent),
        Err(e) => return Err(e),
    };
    // a directory swapped for a junction meanwhile is foreign rather than followed
    let still_here = is_regular(&file.metadata()?)
        && matches!(walk(root, parents)?, Walked::Dir(_))
        && is_contained(root, &full)?;
    Ok(if still_here {
        ExistingLock::Opened(file)
    } else {
        ExistingLock::Foreign
    })
}

pub(crate) fn open_or_create_lock(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let full = ensure_components(root, parents)?.join(leaf);
    match found_at(&full)? {
        Found::Missing | Found::File => {}
        Found::Dir | Found::Other => return Err(not_regular(&full)),
    }
    let file = OpenOptions::new()
        .create(true)
        .truncate(false)
        .access_mode(GENERIC_READ | GENERIC_WRITE)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(&full)?;
    confirm_regular(&file, &full)?;
    verify_components(root, parents)?;
    confirm_contained(root, &full)?;
    Ok(file)
}

pub(crate) fn remove_regular(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let full = verify_components(root, parents)?.join(leaf);
    if !is_regular(&std::fs::symlink_metadata(&full)?) {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            format!("refusing to remove non-regular {}", full.display()),
        ));
    }
    confirm_contained(root, &full)?;
    std::fs::remove_file(&full)
}

pub(crate) fn verify_dir(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
    verify_components(root, comps).map(drop)
}

pub(crate) fn probe_dir(root: &Path, comps: &[&OsStr]) -> io::Result<ExistingDir> {
    let dir = match walk(root, comps)? {
        Walked::Absent => return Ok(ExistingDir::Absent),
        Walked::Foreign => return Ok(ExistingDir::Foreign),
        Walked::Dir(dir) => dir,
    };
    // listing it makes an access error an `Err`, as opening it does on Unix
    match std::fs::read_dir(&dir) {
        Ok(_) => Ok(ExistingDir::Real),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(ExistingDir::Absent),
        Err(_) if !comps.is_empty() && !matches!(found_at(&dir)?, Found::Dir) => {
            Ok(ExistingDir::Foreign)
        }
        Err(e) => Err(e),
    }
}

pub(crate) fn ensure_dir(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
    ensure_components(root, comps).map(drop)
}

pub(crate) fn create_dir(root: &Path, comps: &[&OsStr]) -> io::Result<bool> {
    let (leaf, parents) = comps.split_last().expect("non-empty components");
    let full = ensure_components(root, parents)?.join(leaf);
    let created = match std::fs::create_dir(&full) {
        Ok(()) => true,
        Err(e) if e.kind() == ErrorKind::AlreadyExists => false,
        Err(e) => return Err(e),
    };
    check_real_dir(&full)?;
    confirm_contained(root, &full)?;
    Ok(created)
}

/// Windows has no executable bit to keep
pub(crate) fn keep_permissions(_file: &File, _like: &Metadata) -> io::Result<()> {
    Ok(())
}

/// Where a walk that creates nothing ended
enum Walked {
    Absent,
    Foreign,
    Dir(PathBuf),
}

fn walk(root: &Path, comps: &[&OsStr]) -> io::Result<Walked> {
    match std::fs::metadata(root) {
        Ok(m) if m.is_dir() => {}
        Ok(_) => return Ok(Walked::Foreign),
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Walked::Absent),
        Err(e) => return Err(e),
    }
    let mut dir = root.to_path_buf();
    for comp in comps {
        dir.push(comp);
        match found_at(&dir)? {
            Found::Missing => return Ok(Walked::Absent),
            Found::File | Found::Other => return Ok(Walked::Foreign),
            Found::Dir => {}
        }
    }
    Ok(Walked::Dir(dir))
}

/// The path of `comps` beneath `root`, each checked to be a real directory
fn verify_components(root: &Path, comps: &[&OsStr]) -> io::Result<PathBuf> {
    check_root(root)?;
    let mut dir = root.to_path_buf();
    for comp in comps {
        dir.push(comp);
        check_real_dir(&dir)?;
    }
    Ok(dir)
}

/// As [`verify_components`], creating the root and each missing component
fn ensure_components(root: &Path, comps: &[&OsStr]) -> io::Result<PathBuf> {
    std::fs::create_dir_all(root)?;
    check_root(root)?;
    let mut dir = root.to_path_buf();
    for comp in comps {
        dir.push(comp);
        ensure_real_dir(&dir)?;
    }
    Ok(dir)
}

fn ensure_real_dir(path: &Path) -> io::Result<()> {
    match check_real_dir(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        checked => return checked,
    }
    match std::fs::create_dir(path) {
        Err(e) if e.kind() != ErrorKind::AlreadyExists => Err(e),
        _ => check_real_dir(path),
    }
}

/// Whether the cache root, the one directory that may be reached through a symlink, is one
fn check_root(root: &Path) -> io::Result<()> {
    if std::fs::metadata(root)?.is_dir() {
        return Ok(());
    }
    Err(io::Error::new(
        ErrorKind::InvalidInput,
        format!("{} is not a directory", root.display()),
    ))
}

fn check_real_dir(path: &Path) -> io::Result<()> {
    let meta = std::fs::symlink_metadata(path)?;
    if !is_reparse(&meta) && meta.is_dir() {
        return Ok(());
    }
    Err(io::Error::new(
        ErrorKind::InvalidInput,
        format!("{} is not a real directory", path.display()),
    ))
}

fn confirm_contained(root: &Path, target: &Path) -> io::Result<()> {
    if is_contained(root, target)? {
        return Ok(());
    }
    Err(io::Error::new(
        ErrorKind::InvalidInput,
        format!("{} resolves outside {}", target.display(), root.display()),
    ))
}

fn is_contained(root: &Path, target: &Path) -> io::Result<bool> {
    Ok(std::fs::canonicalize(target)?.starts_with(std::fs::canonicalize(root)?))
}

fn confirm_regular(file: &File, path: &Path) -> io::Result<()> {
    if is_regular(&file.metadata()?) {
        Ok(())
    } else {
        Err(not_regular(path))
    }
}

fn not_regular(path: &Path) -> io::Error {
    io::Error::new(
        ErrorKind::InvalidInput,
        format!("{} is not a regular file", path.display()),
    )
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

fn is_regular(meta: &Metadata) -> bool {
    !is_reparse(meta) && meta.is_file()
}

fn is_reparse(meta: &Metadata) -> bool {
    meta.is_symlink() || (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
}
